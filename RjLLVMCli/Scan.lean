-- SPDX-License-Identifier: MIT
import Lean.Data.Json
import RjLLVMCli.Asm
import RjLLVMCli.Gate

/-!
# `rjtv scan`: which analysis accepts a kernel, and the first form it does not accept

`rjtv scan --source input.ll --kernel K [--body words.json]` prints one JSON object with one
entry for each stage of the generated path. `scripts/coverage.py` reads it.

* `contract`: the result of `rjtv contract` (the source gate, the attribute policy, the checked
  module with `srcAnalyze`);
* `source`: `srcAnalyze` on the parsed definition, without the attribute policy. On a rejection,
  `index` is the position of the first instruction of the block that the analysis does not
  accept (`decode` or the abstract step), and `reason` says which check fails;
* `target`: `tgtAnalyze` on the body words of `--body` (a JSON list of numbers: the words of the
  kernel text between the common prologue and `s_endpgm`), with the parameters of the
  signature. On a rejection, `word` is the word offset in the body of the first instruction that
  `classify` or the abstract step does not accept, and `cls` its decoder class;
* `join`: the join checks of the generated certificate (`joinCheck`);
* `class`: the kernel class of the checked module (`straight`, `obligations`, `controlFlow`,
  `vector`;
  `null` if the checked module rejects the source); `sourceCF`: `cfSrcAnalyze` on the parsed
  definition;
* `level1`, `level2`: every check that the certificate of profile `checked-sync` (level 1) or
  `checked-async` (level 2) decides passes for the class (`RjLLVMCli.classCheck` on the kernel
  text of the body: the checked module, the analyses, the join, the loads, the size bounds,
  `oblsSatB`, and for level 2 `asyncOkB`; level 2 is false for the control-flow class), with the
  first failure in `level1_reason`, `level2_reason`. Without `--body` both are false.

The command proves nothing. It runs the same analyses as `rjtv prove`, and gives the place of
the first rejection.
-/

open Lean
open LeanNanoLlvm LeanNanoLlvm.AST
open RjLLVM.Gen RjLLVM.Gen.Target RjLLVM.Gen.Source

namespace RjLLVMCli.Scan

/-! ## The source -/

/-- The parsed definition of `kernel` and the data layout, without the attribute policy. -/
def parseKernel (text kernel : String) : Except String (Definition × DataLayout) := do
  let pm ← match Parser.parseLlvmModule text with
    | .ok pm => pure pm
    | .error e => throw s!"parse error: {e}"
  let tl ← match pm.topLevel.resolveTypes with
    | .ok tl => pure tl
    | .error e => throw s!"type resolution: {e}"
  let some defn := tl.entities.findSome? (fun
      | .definition df => if df.prototype.name == .name kernel then some df else none
      | _ => none) | throw s!"no definition of @{kernel}"
  return (defn, pm.dataLayout)

/-- A short text of an instruction (its constructor and the first fields). -/
def instText (x : InstructionId × Instruction) : String :=
  let s := toString (repr x.2)
  if s.length > 160 then String.ofList (s.toList.take 160) ++ " ..." else s

/-- The result of a stage: accepted, or the reason, with the place. -/
structure Diag where
  ok : Bool
  reason : String := ""
  index : Option Nat := none
  extra : List (String × Json) := []

def Diag.json (d : Diag) : Json :=
  Json.mkObj ([("ok", Json.bool d.ok), ("reason", Json.str d.reason),
    ("index", match d.index with | some i => Lean.toJson i | none => Json.null)] ++ d.extra)

/-- Why the abstract run stops at an instruction. -/
def stepWhy (Γ : Ctx) (st : Stored) : SInstr → String
  | .wid .. => "work-item call"
  | .ext _ op src =>
    if !extOk op then "conversion" else s!"conversion of {repr (look Γ src)}, not the work-item id"
  | .gep .. => "getelementptr (base, element type or index)"
  | .load .. => if st.isSome then "load after the store" else "load (address not a slot)"
  | .bin _ op a b =>
    match absOpnd Γ a, absOpnd Γ b with
    | some _, some _ => s!"binary operation {repr op}" ++
        (match b with | .reg _ => " (register operand)" | .imm _ => "")
    | _, _ => s!"binary operation {repr op}: an operand is not an i32 value"
  | .store .. => if st.isSome then "a second store" else "store (address or value)"
  | .mm .. => "minimum or maximum: an operand is not an i32 value"
  | .abs .. => "absolute value: the operand is not an i32 value"
  | .gepc .. => "byte offset getelementptr: the base is not a pointer parameter, a slot or an offset"
  | .pf .. => "prefetch: the address is not a pointer of a parameter or an operand is not an i32 value"
  | .bload .. => if st.isSome then "raw buffer load after the store"
      else "raw buffer load (resource, or offsets not 4 * work-item + constant below 128)"
  | .bstore .. => if st.isSome then "a second store"
      else "raw buffer store (resource, value, or offsets not 4 * work-item)"

/-- **The diagnosis of `srcAnalyzeX` and of `srcAnalyze`**: the extended analysis (with
definedness obligations) and the plain one (no obligation). The plain analysis rejects at the
first instruction with an obligation. -/
def srcDiag (D : Definition) (dl : DataLayout) : Diag × Diag := Id.run do
  let bad (d : Diag) : Diag × Diag := (d, d)
  unless dlOk dl do return bad { ok := false, reason := "data layout (dlOk)" }
  unless !D.prototype.hasScalable && !D.prototype.isNoReturn && D.phisChoiceFree do
    return bad { ok := false, reason := "prototype (scalable, noreturn or phi)" }
  unless D.prototype.argAttrs.all (·.all attrOk) do
    return bad { ok := false, reason := "a parameter attribute (attrOk)" }
  match D.prototype.type, D.blocks with
  | .function .void argTys false, [⟨_, code, (_, .retVoid)⟩] =>
    let some ps := paramsOf argTys | return bad { ok := false, reason := "a parameter type" }
    let mut Γ := initCtx 0 D.args ps []
    let mut st : Stored := none
    let mut i := 0
    let mut firstObl : Option Nat := none
    for x in code do
      let some s := decodeX x |
        return bad { ok := false, reason := s!"instruction shape: {instText x}", index := some i }
      match absStep Γ st s with
      | some (Γ', st') =>
        if firstObl.isNone && !(oblOf Γ s).isEmpty then firstObl := some i
        Γ := Γ'; st := st'
      | none => return bad { ok := false, reason := stepWhy Γ st s, index := some i }
      i := i + 1
    match srcAnalyzeX D dl with
    | some (sp, obls) =>
      let x : Diag := { ok := true, extra := [("spec", Json.str (EWSpec.toLean sp)),
        ("obligations", toJson obls.length), ("obls", Json.str (oblsLean obls))] }
      let p : Diag := if obls.isEmpty then x else
        { ok := false, reason := s!"definedness obligation ({obls.length})", index := firstObl }
      return (p, x)
    | none =>
      if st.isNone then return bad { ok := false, reason := "no store" }
      return bad { ok := false, reason := "the specification is not well formed" }
  | .function .void _ false, _ =>
    return bad { ok := false, index := some 0,
                 reason := "more than one block or a terminator other than ret void" }
  | _, _ => return bad { ok := false, reason := "the function type" }

/-! ## The target -/

/-- The parameters of the signature (`ptr addrspace(1)` and `i32`). -/
def sigParams (D : Definition) : Option (List Param) :=
  match D.prototype.type with
  | .function _ argTys _ => paramsOf argTys
  | _ => none

/-- **The diagnosis of `tgtAnalyze`**: the decode and `classify` of each instruction, then the
abstract run. -/
def tgtDiag (ps : List Param) (body : Array (BitVec 32)) : Diag := Id.run do
  let mut k := 0
  let mut P : Array (Nat × TI) := #[]
  let mut fuel := body.size + 1
  while k < body.size && fuel > 0 do
    fuel := fuel - 1
    match RjIsa.Decode.Cdna5.decodeWindow RjIsa.Decode.Cdna5.gfx1250Features (body.extract k body.size) with
    | Except.ok (d, n) =>
      if n = 0 then return { ok := false, reason := "decode: empty instruction", index := some k }
      match classify d n with
      | some i => P := P.push (k, i); k := k + n
      | none => return { ok := false, reason := s!"class {d.cls}: not accepted by classify",
                         index := some k, extra := [("cls", toJson d.cls)] }
    | Except.error _ => return { ok := false, reason := "decode error", index := some k }
  let mut A := AState.init
  for (w, i) in P do
    match A.step ps i with
    | some A' => A := A'
    | none => return { ok := false, reason := s!"abstract step: {TI.toLean i}", index := some w }
  match tgtAnalyze ps body with
  | some r => return { ok := true, extra := [("expr", Json.str (LExpr.toLean r.expr)),
      ("out", toJson r.out), ("result", Json.str (TgtResult.toLean r))] }
  | none =>
    if A.out.isNone then return { ok := false, reason := "no store" }
    return { ok := false, reason := "tgtAnalyze" }

/-! ## The command -/

def readBody (f : System.FilePath) : IO (Except String (Array (BitVec 32))) := do
  try
    let j ← IO.ofExcept (Json.parse (← IO.FS.readFile f))
    let ws ← IO.ofExcept (fromJson? (α := Array Nat) j)
    return .ok (ws.map (BitVec.ofNat 32 ·))
  catch e => return .error s!"{f}: {e}"

def verdictText (v : Verdict) : String := v.summary

/-- **`rjtv scan`.** -/
def scan (srcP kernel : String) (bodyP : Option String) : IO UInt32 := do
  let source ← IO.FS.readFile srcP
  -- The contract.
  let contract : Diag :=
    match gateVerdict? source with
    | some v => { ok := false, reason := verdictText v }
    | none =>
      match analyzeSource source kernel with
      | .ok _ => { ok := true }
      | .error v => { ok := false, reason := verdictText v }
  -- The source.
  let parsed := parseKernel source kernel
  let (src, srcX) : Diag × Diag := match parsed with
    | .ok (D, dl) => srcDiag D dl
    | .error e => ({ ok := false, reason := e }, { ok := false, reason := e })
  -- The target.
  let ps? : Option (List Param) := match parsed with
    | .ok (D, _) => sigParams D
    | .error _ => none
  let mut tgt : Diag := { ok := false, reason := "no body" }
  let mut join : Diag := { ok := false, reason := "not run" }
  let mut joinX : Diag := { ok := false, reason := "not run" }
  let kernel? := (kernelOf source kernel).toOption
  let mut level1 : Option String := some "no body"
  let mut level2 : Option String := some "no body"
  if let some bp := bodyP then
    match ← readBody bp with
    | .error e => tgt := { ok := false, reason := e }
    | .ok body =>
      match ps? with
      | none => tgt := { ok := false, reason := "the parameter types" }
      | some ps =>
        tgt := tgtDiag ps body
        if let (.ok (D, dl), some r) := (parsed, tgtAnalyze ps body) then
          match srcAnalyze D dl with
          | some sp =>
            join := match joinCheck sp r with
              | .ok () => { ok := true }
              | .error v => { ok := false, reason := verdictText v }
          | none => join := { ok := false, reason := "no source specification" }
          match srcAnalyzeX D dl with
          | some (sp, _) =>
            joinX := match joinCheck sp r with
              | .ok () => { ok := true }
              | .error v => { ok := false, reason := verdictText v }
          | none => joinX := { ok := false, reason := "no source specification" }
        let lv (p : Profile) : Option String :=
          match kernel? with
          | none => some contract.reason
          | some k =>
            match classCheck k (ewTextOf body) p with
            | .ok (_, .vec ..) => some "the vector class: rjtv runs no target analysis of \
the class before Lean (vecTgtCheck: vTgtAnalyze is not integrated); only the certificate checks \
the target"
            | .ok _ => none
            | .error (v, _) => some (verdictText v)
        level1 := lv .checkedSync
        level2 := lv .checkedAsync
  let srcCF : Diag := match parsed with
    | .ok (D, dl) =>
      match RjLLVM.Gen.CFG.cfSrcAnalyze D dl with
      | some sp => { ok := true, extra := [("spec", Json.str (CFSpec.toLean sp))] }
      | none => { ok := false, reason := "cfSrcAnalyze" }
    | .error e => { ok := false, reason := e }
  let reasonJ (r : Option String) : Json := match r with
    | some t => Json.str t
    | none => Json.null
  IO.println (Json.compress (Json.mkObj [("kernel", Json.str kernel),
    ("contract", contract.json), ("source", src.json), ("target", tgt.json),
    ("join", join.json), ("sourceX", srcX.json), ("joinX", joinX.json),
    ("sourceCF", srcCF.json),
    ("class", match kernel? with
      | some k => Json.str k.checked.cls.id
      | none => Json.null),
    ("level1", Json.bool level1.isNone), ("level1_reason", reasonJ level1),
    ("level2", Json.bool level2.isNone), ("level2_reason", reasonJ level2)]))
  return 0

end RjLLVMCli.Scan
