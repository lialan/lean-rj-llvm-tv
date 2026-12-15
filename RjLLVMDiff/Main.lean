-- SPDX-License-Identifier: MIT
import RjLLVMDiff.Source
import RjLLVMDiff.Target
import RjLLVMCli.Gate
import RjLLVMCli.Front

/-!
# `rjdiff`: a concrete differential test (plan §9, COUNTEREXAMPLE)

```
rjdiff --source input.ll --target kernel.hsaco --kernel K --contract C.json --out DIR
       [--trials N] [--seed S] [--fuel F] [--source-fuel F] [--input inputs.json]
```

For each trial, `rjdiff` makes an input that meets the contract (`RjLLVMDiff.genInput`; with
`--input`, the one recorded input), runs the source (`runSource`: every work-item, in order, on one
memory) and the target (`runTarget`: the launch and the machine), and compares.

* The source has a static error (an unsupported intrinsic, for example): UNKNOWN
  (`unsupportedSource`).
* The source has UB, takes a choice the default oracle does not cover, or does not finish: the
  input gives no counterexample; the trial is skipped.
* The target wrote outside the writable buffers, or had a memory fault: COUNTEREXAMPLE (a safety
  failure).
* The target halted and a buffer byte differs from the source byte (each source bit that is
  concrete must be equal; a poison or undef bit allows any value): COUNTEREXAMPLE.
* The target was cancelled (an execution error or a decode failure), reached a model gap, or did
  not halt in the fuel: UNKNOWN (`unsupportedTarget` or `resourceLimit`).
* No trial gave a counterexample: UNKNOWN (`openObligation`, "no counterexample in N trials; a test
  is not a proof").

`rjdiff` never gives VERIFIED. Exit codes as `rjtv`: 1 COUNTEREXAMPLE, 2 UNKNOWN, 3 INVALID INPUT.
`DIR/result.json` has the verdict, every trial's outcome and, for a counterexample, the input, the
first differing byte and the replay command; `DIR/input.json` is the input of the counterexample.
-/

open Lean
open RjLLVMCli

namespace RjLLVMDiff

structure Opts where
  kv : List (String × String)

def Opts.get? (o : Opts) (k : String) : Option String := (o.kv.find? (·.1 == k)).map (·.2)

def parseOpts : List String → Except String Opts
  | [] => .ok ⟨[]⟩
  | k :: v :: rest =>
    if k.startsWith "--" && !v.startsWith "--" then do
      let o ← parseOpts rest
      .ok ⟨(k.drop 2 |>.toString, v) :: o.kv⟩
    else .error s!"expected an option and its value at {k}"
  | [k] => .error s!"option {k} has no value"

def usage : String :=
  "usage:
  rjdiff --source <input.ll> --target <kernel.hsaco> --kernel <name> --contract <file.json> --out <dir>
         [--trials N (16)] [--seed S (1)] [--fuel F (2000)] [--source-fuel F (100000)] [--input <input.json>]
exit codes: 1 COUNTEREXAMPLE, 2 UNKNOWN, 3 INVALID INPUT (rjdiff never gives VERIFIED)"

def readBin? (p : System.FilePath) : IO (Option ByteArray) := do
  try return some (← IO.FS.readBinFile p) catch _ => return none

def sha256? (p : System.FilePath) : IO (Option String) := do
  try
    let out ← IO.Process.output { cmd := "sha256sum", args := #[p.toString] }
    if out.exitCode != 0 then return none
    return (out.stdout.splitOn " ").head?
  catch _ => return none

def jsonOpt (o : Option String) : Json := match o with
  | some s => Json.str s
  | none => Json.null

/-- A JSON object with the fields in the given order. -/
def renderOrdered (fields : List (String × Json)) : String :=
  let item (kv : String × Json) : String :=
    let v := "\n  ".intercalate (kv.2.pretty.splitOn "\n")
    s!"  {(Json.str kv.1).compress}: {v}"
  "{\n" ++ ",\n".intercalate (fields.map item) ++ "\n}\n"

/-- `rjdiff` never reports VERIFIED: a test is not a proof. -/
def noVerified (v : Verdict) : Verdict :=
  match v with
  | .verified _ => .unknown (.openObligation "rjdiff does not prove; a test is not a proof")
  | v => v

/-! ## Comparison -/

structure Diff where
  buffer : String
  offset : Nat
  address : Nat
  src : SrcByte
  tgt : UInt8

/-- The first byte where a concrete source bit differs from the target bit. -/
def firstDiff (inp : InputSpec) (src : List (String × Array SrcByte))
    (tgt : List (String × ByteArray)) : Option Diff := Id.run do
  for (name, sb) in src do
    let tb := ((tgt.find? (·.1 == name)).map (·.2)).getD .empty
    let addr := ((inp.buffers.find? (·.name == name)).map (·.address)).getD 0
    for i in [0:sb.size] do
      let s := sb[i]!
      let t := tb.get! i
      let bad := (List.range 8).any fun k => match s[k]! with
        | some b => b != t.toNat.testBit k
        | none => false
      if bad then return some { buffer := name, offset := i, address := addr + i, src := s, tgt := t }
  return none

def Diff.render (d : Diff) : Json :=
  Json.mkObj [("buffer", Json.str d.buffer), ("offset", Lean.toJson d.offset),
    ("address", Json.str (hexNat (d.address))), ("source_byte", Json.str d.src.render),
    ("target_byte", Json.str (hexByte0x d.tgt))]

def StrayWrite.render (s : StrayWrite) : Json :=
  Json.mkObj [("address", Json.str (hexNat s.addr)), ("region", Json.str s.region),
    ("before", Json.str (hexByte0x s.before)), ("after", Json.str (hexByte0x s.after))]

/-! ## Trials -/

structure Cex where
  trial : Nat
  kind : String
  detail : String
  input : InputSpec
  diff? : Option Diff
  stray : List StrayWrite
  targetEnd : String

inductive TrialOutcome where
  | pass
  | skipped (why : String)
  | unknown (why : UnknownReason)
  | cex (c : Cex)

def TrialOutcome.render (t : Nat) : TrialOutcome → Json
  | .pass => Json.mkObj [("trial", Lean.toJson t), ("outcome", Json.str "no difference")]
  | .skipped w => Json.mkObj [("trial", Lean.toJson t), ("outcome", Json.str "skipped"),
      ("detail", Json.str w)]
  | .unknown r =>
    let (k, w) := (Verdict.unknown r).reason.getD ("?", "?")
    Json.mkObj [("trial", Lean.toJson t), ("outcome", Json.str "unknown"), ("kind", Json.str k),
      ("detail", Json.str w)]
  | .cex c => Json.mkObj [("trial", Lean.toJson t), ("outcome", Json.str "counterexample"),
      ("kind", Json.str c.kind), ("detail", Json.str c.detail)]

/-- One trial. `.error v` stops the run with the verdict `v` (a static error of the source, a
refused launch). -/
def runTrial (prog : SourceProg) (co : ByteArray) (c : ContractInfo) (t : Nat) (inp : InputSpec)
    (fuel srcFuel : Nat) : Except Verdict TrialOutcome := do
  match runSource prog c inp srcFuel with
  | .staticError msg => throw (.unknown (.unsupportedSource s!"source static error: {msg}"))
  | .ub k msg => return .skipped s!"source UB in work-item {k}: {msg}"
  | .nondet k =>
    return .skipped s!"source work-item {k} takes a nondeterministic choice; one run is not its behaviour"
  | .fuel k => return .skipped s!"source work-item {k} did not finish in {srcFuel} steps"
  | .resource k msg => return .skipped s!"source work-item {k}: resource error {msg}"
  | .ok srcBufs =>
    match runTarget co c inp fuel with
    | .launchError msg => throw (.unknown (.unsupportedTarget s!"launch: {msg}"))
    | .ran te _ tgtBufs stray =>
      let mk (kind detail : String) (d? : Option Diff) : TrialOutcome :=
        .cex { trial := t, kind, detail, input := inp, diff? := d?, stray,
               targetEnd := te.describe }
      let diff? := if te matches .halted then firstDiff inp srcBufs tgtBufs else none
      if let some s := stray.head? then
        return mk "safety" (s!"trial {t}: the target wrote {stray.length} byte(s) outside the " ++
          s!"writable buffers; first at {hexNat s.addr} ({s.region}): {hexByte0x s.before} -> " ++
          s!"{hexByte0x s.after}; the source is defined; target {te.describe}") diff?
      match te with
      | .fault pc =>
        return mk "safety" (s!"trial {t}: the target had a memory fault (wave pc {hexNat pc} " ++
          "at the end); the source is defined") none
      | .halted =>
        match diff? with
        | some d =>
          return mk "mismatch" (s!"trial {t}: buffer {d.buffer} byte {d.offset}: source " ++
            s!"{d.src.render}, target {hexByte0x d.tgt}") (some d)
        | none => return .pass
      | .cancelled .. | .gap .. =>
        return .unknown (.unsupportedTarget s!"trial {t}: target {te.describe}")
      | .fuel _ =>
        return .unknown (.resourceLimit s!"trial {t}: target {te.describe} (out of fuel)")

/-! ## Command -/

def finish (kernel : String) (v : Verdict) (extra : String := "") : IO UInt32 := do
  let v := noVerified v
  IO.println s!"rjdiff: {v.summary} kernel={kernel}{extra}"
  return v.exitCode

def run (o : Opts) : IO UInt32 := do
  let req (k : String) : Except String String := match o.get? k with
    | some v => .ok v
    | none => .error s!"rjdiff needs --{k}"
  let args := do pure (← req "source", ← req "target", ← req "kernel", ← req "contract", ← req "out")
  let (srcP, tgtP, kernel, conP, outP) ← match args with
    | .ok a => pure a
    | .error m =>
      IO.eprintln s!"rjdiff: {m}\n{usage}"
      return ← finish "?" (.invalidInput (.malformed m))
  let natOpt (k : String) (d : Nat) : Except String Nat := match o.get? k with
    | none => .ok d
    | some s => match parseNat? s with
      | some n => .ok n
      | none => .error s!"--{k} {s} is not a natural number"
  let nums := do pure (← natOpt "trials" 16, ← natOpt "seed" 1, ← natOpt "fuel" 2000,
    ← natOpt "source-fuel" 100000)
  let (trials, seed, fuel, srcFuel) ← match nums with
    | .ok a => pure a
    | .error m => return ← finish kernel (.invalidInput (.malformed m))
  let inputP? := o.get? "input"
  let out : System.FilePath := outP
  IO.FS.createDirAll out
  for f in ["result.json", "input.json"] do
    if ← (out / f).pathExists then IO.FS.removeFile (out / f)
  let replayCmd (inp : String) : String :=
    s!"lake exe rjdiff --source {srcP} --target {tgtP} --kernel {kernel} --contract {conP} " ++
    s!"--out {outP}/replay --fuel {fuel} --source-fuel {srcFuel} --input {inp}"
  let inputsJson : Json := Json.mkObj [
    ("source", Json.mkObj [("path", Json.str srcP), ("sha256", jsonOpt (← sha256? srcP))]),
    ("target", Json.mkObj [("path", Json.str tgtP), ("sha256", jsonOpt (← sha256? tgtP))]),
    ("contract", Json.mkObj [("path", Json.str conP), ("sha256", jsonOpt (← sha256? conP))]),
    ("input", jsonOpt inputP?)]
  let write (v : Verdict) (outcomes : List (Nat × TrialOutcome)) (cex? : Option Cex) :
      IO UInt32 := do
    let v := noVerified v
    let cexJson : Json := match cex? with
      | none => Json.null
      | some c => Json.mkObj [("trial", Lean.toJson c.trial), ("kind", Json.str c.kind),
          ("target_end", Json.str c.targetEnd),
          ("first_difference", match c.diff? with | some d => d.render | none => Json.null),
          ("stray_writes", Json.arr ((c.stray.take 16).toArray.map StrayWrite.render)),
          ("stray_write_count", Lean.toJson c.stray.length),
          ("input", c.input.toJson)]
    let replay : Json := match cex? with
      | some _ => Json.str (replayCmd s!"{outP}/input.json")
      | none => Json.null
    if let some c := cex? then
      IO.FS.writeFile (out / "input.json") (c.input.toJson.pretty ++ "\n")
    let fields : List (String × Json) := v.jsonFields ++ [
      ("tool", Json.str "rjdiff"),
      ("kernel", Json.str kernel),
      ("inputs", inputsJson),
      ("trials", Lean.toJson trials), ("seed", Lean.toJson seed), ("fuel", Lean.toJson fuel),
      ("source_fuel", Lean.toJson srcFuel),
      ("counterexample", cexJson),
      ("replay", replay),
      ("trial_results", Json.arr (outcomes.toArray.map fun (t, r) => r.render t)),
      ("note", Json.str "rjdiff runs concrete tests; it never reports VERIFIED")]
    IO.FS.writeFile (out / "result.json") (renderOrdered fields)
    finish kernel v s!" out={outP}"
  let invalid (r : InvalidReason) := write (.invalidInput r) [] none
  let some src ← readBin? srcP | return ← invalid (.malformed s!"cannot read {srcP}")
  let some co ← readBin? tgtP | return ← invalid (.malformed s!"cannot read {tgtP}")
  let some con ← readBin? conP | return ← invalid (.malformed s!"cannot read {conP}")
  let some ctext := String.fromUTF8? con | return ← invalid (.malformed "the contract is not UTF-8")
  let .ok cj := Json.parse ctext | return ← invalid (.malformed "the contract is not valid JSON")
  let c ← match contractInfo cj with
    | .ok c => pure c
    | .error r => return ← invalid r
  unless c.kernel == kernel do
    return ← invalid (.mismatch s!"--kernel is {kernel} but the contract is for {c.kernel}")
  let some stext := String.fromUTF8? src | return ← invalid (.malformed "the source is not UTF-8")
  -- A source with undefined behaviour gives no counterexample (RjLLVMCli.Gate).
  if let some v := gateVerdict? stext then return ← write v [] none
  let prog ← match loadSource stext c with
    | .ok p => pure p
    | .error (.static m) => return ← write (.unknown (.unsupportedSource m)) [] none
    | .error (.mismatch m) => return ← invalid (.mismatch m)
    | .error (.rejected r) => return ← write (RjLLVMCli.rejectVerdict r) [] none
  let inputs : List (Nat × InputSpec) ← match inputP? with
    | none => pure ((List.range trials).map fun t => (t, genInput c seed t))
    | some p =>
      let some b ← readBin? p | return ← invalid (.malformed s!"cannot read {p}")
      let .ok j := (String.fromUTF8? b).getD "" |> Json.parse |
        return ← invalid (.malformed s!"{p} is not valid JSON")
      let inp ← match InputSpec.ofJson? j with
        | .ok i => pure i
        | .error e => return ← invalid (.malformed s!"{p}: {e}")
      match checkInput c inp with
      | .ok () => pure [(0, inp)]
      | .error e => return ← invalid (.contractUnsat s!"the input does not meet the contract: {e}")
  let mut outcomes : List (Nat × TrialOutcome) := []
  for (t, inp) in inputs do
    unless preHolds c inp do
      let msg := "the input does not satisfy the contract pre in every work-item"
      if inputP?.isSome then return ← invalid (.contractUnsat msg)
      outcomes := outcomes ++ [(t, .skipped msg)]
      continue
    match runTrial prog co c t inp fuel srcFuel with
    | .error v => return ← write v (outcomes ++ [(t, .skipped "stopped")]) none
    | .ok r =>
      outcomes := outcomes ++ [(t, r)]
      if let .cex cx := r then
        return ← write (.counterexample cx.detail) outcomes (some cx)
  let n := outcomes.length
  let passed := (outcomes.filter fun (_, r) => r matches .pass).length
  let skipped := (outcomes.filter fun (_, r) => r matches .skipped _).length
  let firstUnknown : Option UnknownReason := outcomes.findSome? fun (_, r) => match r with
    | .unknown w => some w
    | _ => none
  let v : Verdict := match firstUnknown with
    | some w => .unknown w
    | none =>
      if passed == 0 then
        .unknown (.openObligation s!"no trial of {n} had a defined source behaviour ({skipped} skipped); no counterexample")
      else
        .unknown (.openObligation
          s!"no counterexample in {n} trials ({passed} compared, {skipped} skipped); a test is not a proof")
  write v outcomes none

end RjLLVMDiff

open RjLLVMDiff in
def main (args : List String) : IO UInt32 := do
  match args with
  | [] | ["--help"] | ["-h"] =>
    IO.println usage
    return 0
  | _ =>
    match parseOpts args with
    | .ok o => run o
    | .error m =>
      IO.eprintln s!"rjdiff: {m}\n{usage}"
      finish "?" (.invalidInput (.malformed m))
