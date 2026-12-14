-- SPDX-License-Identifier: MIT
import Lean.Data.Json
import RjLLVMCli.Gen

/-!
# The assembly path of `rjtv prove`

The certificate of the assembly path (format 3) is one theorem `RjTV.Cert.cert` of the type
`RjLLVM.Strict.StrictAsm`: the source text, the **instruction words** of the kernel, the entry,
the contract descriptor, the profile and the model. No ELF file is in the proof: the machine
state at the kernel entry is the trusted entry assumption `RjLLVM.Gen.AbiEntry`.

## The words (`extractWords`)

`scripts/asm_words.py` reads the words of the kernel symbol:

* `--asm kernel.s`: the pinned `llvm-mc` assembles the file; the words are the bytes of the
  function symbol in the object file. The assembler is a trusted component; `result.json`
  records its path, version and sha256 (`code.tool`).
* `--target kernel.hsaco`: the words are the bytes of the function symbol in the code object,
  read without proof (`code.tool.kind = "extraction"`).

The words must be the common prologue, a body and `s_endpgm` (`splitText`); otherwise the
verdict is UNKNOWN (`unsupportedTarget`).

## The generated modules (`asmModulesOf`)

`RjTV.Gen.Src` (the source and `srcAnalyze`), `RjTV.Gen.Code` (the words, the body, the
parameters), `RjTV.Gen.Tgt` (the body analysis and the per-instruction facts), `RjTV.Gen.Join`
(the join checks of `ew_tv3_entry`, the words as `ewText body`, the size bounds of
`abiEntry_sat`) and `RjTV.Gen.Strict` (`StrictAsm.sync_of_checks` or `async_of_checks`). There
is no `Hsaco`, `Parse`, `Note` or `Launch` module.
-/

open Lean
open RjLLVM.Gen RjLLVM.Gen.Target

namespace RjLLVMCli

/-- The certificate format of the assembly path. -/
def asmCertFormat : Nat := 3

/-- Where the words come from. -/
inductive CodeOrigin where
  | asm
  | hsaco
  deriving DecidableEq

def CodeOrigin.name : CodeOrigin → String
  | .asm => "asm"
  | .hsaco => "hsaco"

def CodeOrigin.parse? : String → Option CodeOrigin
  | "asm" => some .asm
  | "hsaco" => some .hsaco
  | _ => none

/-- The name of the copy of the machine-code input in a certificate directory. -/
def CodeOrigin.copyName : CodeOrigin → String
  | .asm => "kernel.s"
  | .hsaco => "kernel.hsaco"

/-- The command-line option of the machine-code input. -/
def CodeOrigin.option : CodeOrigin → String
  | .asm => "asm"
  | .hsaco => "target"

/-- The words of the kernel and how they were read. -/
structure CodeInfo where
  origin : CodeOrigin
  words : Array (BitVec 32)
  /-- The `tool` object of `scripts/asm_words.py`: the assembler or the extraction rule. -/
  tool : Json

/-- The words as `code.json` (`origin`, `words`, `tool`): the copy of the words in a certificate
directory. `tool` keeps only what identifies the assembler or the extraction on every machine
(the kind, the pinned LLVM revision, the arguments); `result.json` also records the path, the
version line and the sha256 of the binary. `replay` compares `code.json` byte for byte. -/
def CodeInfo.json (c : CodeInfo) : Json :=
  let keep := ["kind", "revision", "args", "rule"]
  let tool := match c.tool with
    | .obj kvs => Json.mkObj (keep.filterMap fun k => (kvs.get? k).map (k, ·))
    | j => j
  Json.mkObj [("origin", Json.str c.origin.name),
    ("words", Json.arr (c.words.map fun w => toJson w.toNat)),
    ("tool", tool)]

/-- Runs `scripts/asm_words.py` on `file` (in `dir`) for the kernel. -/
def extractWords (root dir : System.FilePath) (origin : CodeOrigin) (file kernel : String) :
    IO (Except Verdict CodeInfo) := do
  let script ← IO.FS.realPath (root / "scripts" / "asm_words.py")
  let py := (← IO.getEnv "RJTV_PYTHON").getD "python3"
  let flag := match origin with
    | .asm => "--asm"
    | .hsaco => "--hsaco"
  let args := #["-I", script.toString, flag, file, "--kernel", kernel]
  let out ← IO.Process.output { cmd := py, args, cwd := some dir }
  unless out.exitCode == 0 do
    let msg := (out.stderr.splitOn "\n").find? (· ≠ "") |>.getD s!"exit code {out.exitCode}"
    return .error (.unknown (.unsupportedTarget s!"the machine code: {msg}"))
  match Json.parse out.stdout with
  | .error e => return .error (.unknown (.proofFailed s!"asm_words.py: {e}"))
  | .ok j =>
    let ws := (j.getObjValAs? (Array Nat) "words").toOption.getD #[]
    let tool := (j.getObjVal? "tool").toOption.getD Json.null
    return .ok { origin, words := ws.map (BitVec.ofNat 32 ·), tool }

/-- The size of the code window of the entry assumption, `ewCodeEnd - ewCodeBase` (the
certificate checks the bound again: `Join.code_size`). -/
def codeWindow : Nat := 0x10000

/-- The body of the words: the words without the common prologue and `s_endpgm`, or `none`. -/
def splitText (ws : Array (BitVec 32)) : Option (Array (BitVec 32)) :=
  let p := RjLLVM.Fill.prologueCode
  let e := RjLLVM.Fill.endCode
  if ws.size ≥ p.size + e.size && ws.extract 0 p.size == p &&
      ws.extract (ws.size - e.size) ws.size == e then
    some (ws.extract p.size (ws.size - e.size))
  else none

/-- The words as a Lean literal, 6 words a line. -/
def wordsRows (ws : Array (BitVec 32)) (indent : String := "  ") : String :=
  let hex (w : BitVec 32) : String :=
    let s := String.mk (Nat.toDigits 16 w.toNat) |>.toUpper
    "0x" ++ String.mk (List.replicate (8 - s.length) '0') ++ s ++ "#32"
  let rows := (List.range ((ws.size + 5) / 6)).map fun r =>
    indent ++ ", ".intercalate ((ws.extract (6 * r) (6 * r + 6)).toList.map hex)
  "#[\n" ++ ",\n".intercalate rows ++ "]"

/-! ## The generated modules -/

def asmCodeModule : String := s!"{genPrefix}.Code"
def asmJoinModule : String := s!"{genPrefix}.Join"

/-- The modules of an assembly-path certificate of profile `p`, in build order. -/
def asmModulesOf (_p : Profile) : List String :=
  ["Src", "Code", "Tgt", "Join", "Strict"].map fun m => s!"{genPrefix}.{m}"

/-- The profiles that have a template on the assembly path. -/
def hasAsmTemplate : Profile → Bool
  | .checkedSync | .checkedAsync => true
  | .legacySync => false

def codeText (kernel : String) (ps : List Param) (code body : Array (BitVec 32)) : String :=
  s!"-- SPDX-License-Identifier: MIT
-- Generated by rjtv. Do not edit.
import RjLLVM.Gen.Spec

/-!
# The instruction words of `{kernel}`

`code`: the words of the kernel symbol ({code.size} words: the common prologue, the body,
`s_endpgm`). `body`: the words between the prologue and `s_endpgm`. `params`: the parameter list
of the source.
-/

namespace {asmCodeModule}

open RjLLVM.Gen

def kernelName : String := {kernel.quote}

def params : List Param := [{", ".intercalate (ps.map Param.toLean)}]

def code : Array (BitVec 32) := {wordsRows code}

def body : Array (BitVec 32) := {wordsRows body}

end {asmCodeModule}
"

def tgtAsmText (kernel : String) (r : TgtResult) : String :=
  s!"-- SPDX-License-Identifier: MIT
-- Generated by rjtv. Do not edit.
import {asmCodeModule}
import RjLLVM.Gen.Target

/-!
# The machine body of `{kernel}`

`result`: the analysis of the body words (`Code.body`). `tgt`: the analysis gives `result`.
`facts`: one fact per instruction (`tgt_facts`). `kernel`: the body theorem.
-/

namespace {genPrefix}

open RjLLVM.Gen RjLLVM.Gen.Target

set_option maxRecDepth 100000

def result : TgtResult := {TgtResult.toLean r}

theorem tgt : tgtAnalyze Code.params Code.body = some result := by kernel_rfl

theorem facts : ∀ b, BodyFacts b Code.body 0 result.prog := by tgt_facts

theorem kernel : EWKernel Code.params Code.body result := ew_kernel tgt facts

end {genPrefix}
"

def joinText (kernel : String) : String :=
  s!"-- SPDX-License-Identifier: MIT
-- Generated by rjtv. Do not edit.
import {genPrefix}.Src
import {genPrefix}.Tgt
import RjLLVM.Gen.TV3

/-!
# The join of `{kernel}`

The checks of `RjLLVM.Gen.ew_tv3_entry` (the same normal form, the same output, the bounds), the
words as `ewText body`, and the size bounds of the entry assumption (`abiEntry_sat`). `tv3`:
`RjLLVM.Gen.EWTV3E` for the source and the body: for every input of the contract and every
machine state that meets the entry assumption.
-/

namespace {genPrefix}

open RjLLVM.Gen RjLLVM.Gen.Target

set_option maxRecDepth 100000

-- `Code.params` and `spec.params` are the same literal.
theorem kernel' : EWKernel spec.params Code.body result := kernel

theorem code_eq : Code.code = ewText Code.body := by decide +kernel

theorem code_size : 4 * Code.code.size + 128 ≤ ewCodeEnd - ewCodeBase := by decide +kernel

theorem karg_size : kargSize spec.params ≤ 4096 := by decide +kernel

theorem join : rnormE spec.expr = rnormE result.expr := by decide +kernel

theorem out_eq : result.out = spec.out := by decide +kernel

theorem wf : spec.wf = true := by decide +kernel

theorem karg_read : result.kargRead ≤ 4096 := by decide +kernel

theorem loads : ∀ k ∈ result.loads, isPtrAt spec.params k = true ∧ k ≠ spec.out := by
  decide +kernel

theorem len : spec.params.length ≤ 2 ^ 20 := by decide +kernel

theorem tv3 : EWTV3E defn dl spec Code.body :=
  ew_tv3_entry src_ok kernel' join out_eq wf karg_read (fun k hk => (loads k hk).1) len

end {genPrefix}
"

/-- The constructor of `StrictAsm` of the profile. -/
def asmCtor : Profile → String
  | .legacySync => "legacy_of_checks"
  | .checkedSync => "sync_of_checks"
  | .checkedAsync => "async_of_checks"

def strictAsmText (kernel : String) (c : RjLLVM.Strict.ContractDesc) (p : Profile) : String :=
  let extra := match p with
    | .checkedAsync => s!"\n    (k0 := {asyncK0}) (by decide +kernel)"
    | _ => ""
  s!"-- SPDX-License-Identifier: MIT
-- Generated by rjtv. Do not edit.
import {asmJoinModule}
import RjLLVM.Refinement.StrictAsm

/-!
# The `StrictAsm` certificate of `{kernel}` (profile `{p.name}`)

`strict`: `RjLLVM.Strict.StrictAsm` for the source `src`, the instruction words `Code.code`, the
entry, the canonical contract descriptor of the source and the model of the library, from
`RjLLVM.Strict.StrictAsm.{asmCtor p}`. `top` is the parsed module of `src` (`ll_top_of%`).
-/

namespace {genPrefix}

open RjLLVM.Gen RjLLVM.Gen.Target RjLLVM.Strict

set_option maxRecDepth 100000

-- `Code.params` and `spec.params` are the same literal.
theorem tgt' : tgtAnalyze spec.params Code.body = some result := tgt

def top : LeanNanoLlvm.AST.TopLevel := ll_top_of% src

set_option maxHeartbeats 0 in
theorem strict : StrictAsm ⟨src, defn, dl, top⟩ Code.code {kernel.quote}
    {ContractDesc.toLean c}
    {p.leanCtor} ModelVersion.current :=
  StrictAsm.{asmCtor p} src_ok (by decide +kernel) rfl{strictModule p} code_eq code_size
    karg_size tgt' facts join out_eq wf karg_read loads len{extra}

end {genPrefix}
"

/-- What `generateAsm` found. -/
structure AsmGenInfo where
  kernel : Kernel
  spec : EWSpec
  result : TgtResult

/-- Writes the modules of the assembly-path certificate under `dir / "gen"`, from the source
`dir / "input.ll"` and the words `code`, for the profile `p`. -/
def generateAsm (dir : System.FilePath) (kernel : String) (code : Array (BitVec 32))
    (p : Profile) : IO (Except Verdict AsmGenInfo) := do
  let source ← IO.FS.readFile (dir / "input.ll")
  let (k, sp) ← match analyzeSource source kernel with
    | .ok r => pure r
    | .error v => return .error v
  let gen := dir / "gen"
  if ← gen.pathExists then IO.FS.removeDirAll gen
  let some body := splitText code |
    return .error (.unknown (.unsupportedTarget "the kernel words do not start with the common \
prologue (RjLLVM.Fill.prologueCode) or do not end with s_endpgm (docs/support.md)"))
  let r ← match analyzeTarget sp body with
    | .ok r => pure r
    | .error v => return .error v
  if let .error v := joinCheck sp r then return .error v
  if r.loads.contains sp.out then
    return .error (.unknown (.openObligation s!"profile {p.name}: the machine loads from \
the output parameter {sp.out}; the access proof needs every loaded parameter to be a buffer \
other than the output"))
  unless 4 * code.size + 128 ≤ codeWindow do
    return .error (.unknown (.unsupportedTarget s!"the kernel has {code.size} words; the entry \
assumption has room for {(codeWindow - 128) / 4}"))
  unless kargSize sp.params ≤ 4096 do
    return .error (.unknown (.unsupportedSource "the kernel arguments need more than 4096 bytes"))
  if p == .checkedAsync && !RjLLVM.Timing.Async.asyncOkB code asyncK0 r.prog then
    return .error (.unknown (.openObligation "profile checked-async: timing check: asyncOkB of \
the kernel text fails (the waits, the scoreboard or the decoded body; docs/timing.md)"))
  let base := gen / System.mkFilePath (genPrefix.splitOn ".")
  IO.FS.createDirAll base
  IO.FS.writeFile (base / "Src.lean") (srcText kernel source sp)
  IO.FS.writeFile (base / "Code.lean") (codeText kernel sp.params code body)
  IO.FS.writeFile (base / "Tgt.lean") (tgtAsmText kernel r)
  IO.FS.writeFile (base / "Join.lean") (joinText kernel)
  if hasAsmTemplate p then
    IO.FS.writeFile (base / "Strict.lean")
      (strictAsmText kernel (RjLLVM.Strict.ContractDesc.ofSpec kernel sp.params k.checked.accesses) p)
  return .ok { kernel := k, spec := sp, result := r }

/-! ## The certificate -/

/-- **The certificate type of the assembly path** (`RjLLVM.Strict.StrictAsm`) as it appears in
`Cert.lean`. -/
def asmTheoremType (kernel : String) (c : RjLLVM.Strict.ContractDesc) (p : Profile)
    (m : RjLLVM.Strict.ModelVersion) : String :=
  s!"StrictAsm (ll_source% userSource {kernel.quote}) userCode {kernel.quote}
    {ContractDesc.toLean c}
    {p.leanCtor}
    {ModelVersion.toLean m}"

/-- What a VERIFIED result of the profile claims on the assembly path. -/
def Profile.asmClaim : Profile → String
  | .legacySync => "StrictAsm ... .legacySync: EWTV3E at every machine state that meets the \
entry assumption RjLLVM.Gen.AbiEntry."
  | .checkedSync => "StrictAsm ... .checkedSync: ModuleEnv (initModuleExec of the parsed module \
gives tables that pass envOk, the entry's definition in them is the source definition, no \
inaccessible object); for every input of the contract and every machine state that meets the \
trusted entry assumption RjLLVM.Gen.AbiEntry for the instruction words: EWCheckedSyncAt (source \
defined, a target run exists, every target run completes, Refines over the common observation, \
access permissions of every instruction, NoExternalReleases) and the permitted access log, \
against the projected source and against the full module ewFullAt for every module table that \
envOk accepts and every family of well-formed layouts (SourceFidelity of ewFullAt proved: \
ewFullAt_fidelity; no hypothesis); the per-work-item theorems of PR 03. \
StrictAsm.checkedSync_module: the same against ewFullAt of the module's own tables and layout. \
The entry assumption is satisfiable on every input of the contract (EntrySat). Synchronous \
memory model only."
  | .checkedAsync => "StrictAsm ... .checkedAsync: the checked-sync claim and EWCheckedAsyncAt \
against the projected source and against the full module ewFullAt \
(StrictAsm.checkedAsync_module), at every machine state that meets the entry assumption \
RjLLVM.Gen.AbiEntry: every reachable state of the asynchronous wave machine issues safely, every \
halted run has the final state and the observation of the synchronous run, a halting run exists, \
and every Fair run halts. A-ASYNC, A-WAIT0 and A-END are theorems about the async mode of \
lean-rj-isa (RjIsa.Machine.AsyncMode; EWCheckedAsyncAt.isaProject, isaCovered); the named model \
assumptions A-CAPTURE, A-STORE-VIS, A-PREFETCH stay (isaAssumptions; the mode's R-CAPTURE, \
R-DATA)."

/-- The trusted components of the assembly path, in addition to `trustedComponents`. -/
def asmTrustedEntry : String :=
  "the entry assumption RjLLVM.Gen.AbiEntry: the machine state at the kernel entry that the \
AMDGPU ABI, the ELF encoding, the loader and the kernel descriptor give (not proved; \
satisfiable: RjLLVM.Gen.abiEntry_sat; implied by the ELF launch: \
RjLLVM.Gen.abiEntry_of_launched)"

def asmTrusted (c : CodeInfo) : List String :=
  [asmTrustedEntry,
   match c.origin with
   | .asm => s!"the assembler llvm-mc ({((c.tool.getObjValAs? String "version").toOption.getD "?")}, \
LLVM revision {((c.tool.getObjValAs? String "revision").toOption.getD "?")} (scripts/llvm-mc.pin), \
sha256 {((c.tool.getObjValAs? String "sha256").toOption.getD "?")}): the certificate is about \
the words it gives for kernel.s"
   | .hsaco => "the extraction of the words from the code object (the bytes of the kernel \
symbol in its section, scripts/asm_words.py): read without proof"]

/-- The report of the assembly path: the names of the certificate type in the texts of the
report (`StrictAsm`, `AsmSyncEvidence`), and no access-log note: on the assembly path the access
log is a field of the claim (`RjLLVM.Strict.AsmSync.log`). -/
partial def asmReportText (j : Json) : Json :=
  let fix (t : String) : String :=
    ((t.replace "StrictTV3.claim, SyncEvidence.full" "StrictAsm.claim, AsmSyncEvidence.full").replace
      "SyncEvidence.lane" "AsmSyncEvidence.lane")
  match j with
  | .str t => .str (fix t)
  | .arr a => .arr ((a.filter (· != Json.str Profile.accessLogNote)).map asmReportText)
  | .obj _ => match j.getObj? with
    | .ok kvs => Json.mkObj (kvs.toList.map fun (k, v) => (k, asmReportText v))
    | .error _ => j
  | j => j

end RjLLVMCli
