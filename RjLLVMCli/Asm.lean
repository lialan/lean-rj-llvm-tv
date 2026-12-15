-- SPDX-License-Identifier: MIT
import Lean.Data.Json
import RjLLVMCli.Gen
import RjLLVMCli.CFG
import RjLLVMCli.VecContract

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

The vector class (`KernelClass.vec`) has the same five modules with other contents and the
certificate type `RjLLVM.Strict.StrictAsmV` (`StrictAsmV.sync_of_checks`, profile `checked-sync`
only): `Src` (`vSrcAnalyze`, the canonical descriptor, `footOk`, `alignOk`), `Code`, `Tgt` (the
target certificate `VTgtCert` of the target's stores: `vecTgtText`, the one place of the target
analysis), `Join` (the source semantics `v_kernel_source` and `vjoinB`) and `Strict`.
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

`result`: the analysis of the body words (`Code.body`). `tgt_and_facts`: the analysis
gives `result` (`tgt`) and one fact per instruction holds (`facts`), from one Boolean check of
the body (`tgt_check`). `kernel`: the body theorem.
-/

namespace {genPrefix}

open RjLLVM.Gen RjLLVM.Gen.Target

set_option maxRecDepth 100000

def result : TgtResult := {TgtResult.toLean r}

theorem tgt_and_facts :
    tgtAnalyze Code.params Code.body = some result ∧
      ∀ b, BodyFacts b Code.body 0 result.prog := by
  tgt_check

theorem tgt : tgtAnalyze Code.params Code.body = some result := tgt_and_facts.1

theorem facts : ∀ b, BodyFacts b Code.body 0 result.prog := tgt_and_facts.2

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
    karg_size tgt' facts join out_eq wf karg_read loads (by decide +kernel) len{extra}

end {genPrefix}
"

/-! ## The class with definedness obligations (`AsmClaimObl`) -/

def srcOblText (kernel source : String) (sp : EWSpec) (obls : List Source.Obl) : String :=
  s!"-- SPDX-License-Identifier: MIT
-- Generated by rjtv. Do not edit.
import RjLLVM.Gen.Source
import RjLLVM.LLVM.Text

/-!
# The source of `{kernel}`

`src` is the source text, byte for byte. `defn` and `dl` are elaborated from it
(`ll_def_of%`, `ll_dl_of%`). `src_ok`: the source analysis with definedness obligations gives the
specification `spec` and the obligations `obls` (`srcAnalyzeX`).
-/

namespace {genPrefix}

open RjLLVM.Gen

set_option maxRecDepth 100000

def src : String := {source.quote}

def defn : LeanNanoLlvm.AST.Definition := ll_def_of% src {kernel.quote}

def dl : LeanNanoLlvm.AST.DataLayout := ll_dl_of% src

def spec : EWSpec := {EWSpec.toLean sp}

def obls : List Source.Obl := {oblsLean obls}

set_option maxHeartbeats 0 in
theorem src_ok : Source.srcAnalyzeX defn dl = some (spec, obls) := by decide +kernel

end {genPrefix}
"

def joinOblText (kernel : String) : String :=
  s!"-- SPDX-License-Identifier: MIT
-- Generated by rjtv. Do not edit.
import {genPrefix}.Src
import {genPrefix}.Tgt
import RjLLVM.Gen.TV3
import RjLLVM.Refinement.StrictClass

/-!
# The join of `{kernel}` (class with definedness obligations)

The checks of `RjLLVM.Strict.StrictAsm.obl_sync_of_checks`: the same normal form, the same
output, the bounds, the words as `ewText body`, the size bounds of the entry assumption, and
`sat`: the obligations hold on the all-zero input (`oblsSatB`), so the contract has an input.
-/

namespace {genPrefix}

open RjLLVM.Gen RjLLVM.Gen.Target

set_option maxRecDepth 100000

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

theorem sat : RjLLVM.Strict.oblsSatB obls = true := by decide +kernel

end {genPrefix}
"

/-! ## The control-flow class (`AsmClaimCF`) -/

/-- The `Src` module of the control-flow class. `c` is the contract descriptor of the
certificate: `acc_ok` checks it against the source accesses (`cfSrcAccesses`) in the same
kernel evaluation as `src_ok`, so the walk of the source that both take is evaluated once. -/
def srcCFText (kernel source : String) (sp : RjLLVM.Gen.CFG.CFSpec)
    (c : RjLLVM.Strict.ContractDesc) : String :=
  s!"-- SPDX-License-Identifier: MIT
-- Generated by rjtv. Do not edit.
import RjLLVM.Gen.CFG.Source
import RjLLVM.Gen.CFAccess
import RjLLVM.Refinement.StrictModel
import RjLLVM.LLVM.Text

/-!
# The source of `{kernel}` (control-flow class)

`src` is the source text, byte for byte. `defn` and `dl` are elaborated from it
(`ll_def_of%`, `ll_dl_of%`). `src_ok`: the source analysis with control flow gives the
specification `spec` (`cfSrcAnalyze`). `acc_ok`: the source accesses give the contract
descriptor of the certificate (`cfSrcAccesses`). One evaluation checks both (`src_and_acc`).
-/

namespace {genPrefix}

open RjLLVM.Gen

set_option maxRecDepth 100000

def src : String := {source.quote}

def defn : LeanNanoLlvm.AST.Definition := ll_def_of% src {kernel.quote}

def dl : LeanNanoLlvm.AST.DataLayout := ll_dl_of% src

def spec : RjLLVM.Gen.CFG.CFSpec := {CFSpec.toLean sp}

set_option maxHeartbeats 0 in
theorem src_and_acc : RjLLVM.Gen.CFG.cfSrcAnalyze defn dl = some spec ∧
    (RjLLVM.Gen.CFG.cfSrcAccesses defn spec).map
        (RjLLVM.Strict.ContractDesc.ofSpec {kernel.quote} spec.params) = some
    {ContractDesc.toLean c} := by
  decide +kernel

theorem src_ok : RjLLVM.Gen.CFG.cfSrcAnalyze defn dl = some spec := src_and_acc.1

theorem acc_ok : (RjLLVM.Gen.CFG.cfSrcAccesses defn spec).map
      (RjLLVM.Strict.ContractDesc.ofSpec {kernel.quote} spec.params) = some
    {ContractDesc.toLean c} := src_and_acc.2

end {genPrefix}
"

def tgtCFText (kernel : String) (r : RjLLVM.Gen.CFG.Target.CTgtResult) : String :=
  s!"-- SPDX-License-Identifier: MIT
-- Generated by rjtv. Do not edit.
import {asmCodeModule}
import RjLLVM.Gen.CFG.Target.Analyze
import RjLLVM.Gen.CFG.Target.Facts

/-!
# The machine body of `{kernel}` (control-flow class)

`result`: the analysis of the body words (`Code.body`) as items (`CI`: instructions, EXEC
writers, `s_cbranch_execz`, compares and `v_cndmask_b32`). `tgt_and_facts`: the analysis gives
`result` (`tgt`) and one fact per item holds (`facts`), from one Boolean check of the body
(`cfg_check`).
-/

namespace {genPrefix}

open RjLLVM.Gen RjLLVM.Gen.CFG RjLLVM.Gen.CFG.Target

-- The launch's register counts, as in `RjLLVM.Gen.CFG.Target.Isa`: the fact tactics elaborate
-- their lemmas at this instance.
set_option warn.classDefReducibility false
attribute [local instance high] RjLLVM.ISA.fillRegs

set_option maxRecDepth 100000

def result : CTgtResult := {CTgtResult.toLean r}

set_option maxHeartbeats 0 in
theorem tgt_and_facts :
    cfTgtAnalyze Code.params Code.body = some result ∧
      ∀ b, CFacts b Code.body 0 result.prog := by
  cfg_check

theorem tgt : cfTgtAnalyze Code.params Code.body = some result := tgt_and_facts.1

theorem facts : ∀ b, CFacts b Code.body 0 result.prog := tgt_and_facts.2

end {genPrefix}
"

def joinCFText (kernel : String) : String :=
  s!"-- SPDX-License-Identifier: MIT
-- Generated by rjtv. Do not edit.
import {genPrefix}.Src
import {genPrefix}.Tgt
import RjLLVM.Gen.TV3

/-!
# The join of `{kernel}` (control-flow class)

The checks of `RjLLVM.Strict.StrictAsm.cf_sync_of_checks`: the stored values agree under every
assignment of the conditions and the folds of loops (`joinF`), the same output, the bounds, the words as
`ewText body`, and the size bounds of the entry assumption.
-/

namespace {genPrefix}

open RjLLVM.Gen RjLLVM.Gen.CFG RjLLVM.Gen.CFG.Target

set_option maxRecDepth 100000

theorem code_eq : Code.code = ewText Code.body := by decide +kernel

theorem code_size : 4 * Code.code.size + 128 ≤ ewCodeEnd - ewCodeBase := by decide +kernel

theorem karg_size : kargSize spec.params ≤ 4096 := by decide +kernel

theorem join : joinF spec.val result.val = true := by decide +kernel

theorem out_eq : result.out = spec.out := by decide +kernel

theorem wf : spec.wf = true := by decide +kernel

theorem karg_read : result.kargRead ≤ 4096 := by decide +kernel

theorem loads : ∀ k ∈ result.loads, isPtrAt spec.params k = true ∧ k ≠ spec.out := by
  decide +kernel

theorem len : spec.params.length ≤ 2 ^ 20 := by decide +kernel

end {genPrefix}
"

/-- The `Strict` module of a class: the constructor of `StrictAsm` and its checks. -/
def strictAsmTextOf (cls : RjLLVM.CheckedModule.KernelClass) (kernel : String)
    (c : RjLLVM.Strict.ContractDesc) (p : Profile) : String :=
  let async := match p with
    | .checkedAsync => s!"\n    (k0 := {asyncK0}) (by decide +kernel)"
    | _ => ""
  -- The implicit arguments explicitly: else the elaboration of the checks runs into a `whnf`
  -- timeout (the specification is unified with the source analysis last).
  let impl := match cls with
    | .ew => ""
    | .obl => " (sp := spec) (obls := obls) (r := result)"
    | .cf | .vec => " (sp := spec) (r := result)"
  -- The control-flow class checks the contract against the source accesses in `Src`
  -- (`acc_ok`); the others here.
  let acc := if cls == .cf then "acc_ok" else "(by decide +kernel)"
  let (ctor, opens, tgt', args) := match cls with
    | .ew => (asmCtor p, "RjLLVM.Gen RjLLVM.Gen.Target RjLLVM.Strict",
        "theorem tgt' : tgtAnalyze spec.params Code.body = some result := tgt",
        s!"{async}")
    | .obl => ((match p with | .checkedAsync => "obl_async_of_checks" | _ => "obl_sync_of_checks"),
        "RjLLVM.Gen RjLLVM.Gen.Target RjLLVM.Strict",
        "theorem tgt' : tgtAnalyze spec.params Code.body = some result := tgt",
        s!" sat{async}")
    | .cf | .vec => ("cf_sync_of_checks",
        "RjLLVM.Gen RjLLVM.Gen.CFG RjLLVM.Gen.CFG.Target RjLLVM.Strict",
        "theorem tgt' : cfTgtAnalyze spec.params Code.body = some result := tgt", "")
  s!"-- SPDX-License-Identifier: MIT
-- Generated by rjtv. Do not edit.
import {asmJoinModule}
import RjLLVM.Refinement.StrictAsm

/-!
# The `StrictAsm` certificate of `{kernel}` (profile `{p.name}`, {cls.name} class)

`strict`: `RjLLVM.Strict.StrictAsm` for the source `src`, the instruction words `Code.code`, the
entry, the canonical contract descriptor of the source and the model of the library, from
`RjLLVM.Strict.StrictAsm.{ctor}`. `top` is the parsed module of `src` (`ll_top_of%`).
-/

namespace {genPrefix}

open {opens}

set_option maxRecDepth 100000

-- `Code.params` and `spec.params` are the same literal.
{tgt'}

def top : LeanNanoLlvm.AST.TopLevel := ll_top_of% src

set_option maxHeartbeats 0 in
theorem strict : StrictAsm ⟨src, defn, dl, top⟩ Code.code {kernel.quote}
    {ContractDesc.toLean c}
    {p.leanCtor} ModelVersion.current :=
  StrictAsm.{ctor}{impl} src_ok {acc} rfl{strictModule p} code_eq code_size
    karg_size tgt' facts join out_eq wf karg_read loads (by decide +kernel) len{args}

end {genPrefix}
"

/-! ## The vector class (`AsmClaimV`, `StrictAsmV`) -/

/-- The `Src` module of the vector class: the source, the analysis result `vsrc`
(`vSrcAnalyze`), the canonical descriptor `contract` and the checks of the source that
`StrictAsmV.sync_of_checks` and `v_kernel_source` take. -/
def srcVecText (kernel source : String) (r : RjLLVM.Gen.Vec.Source.VSrc)
    (c : RjLLVM.Gen.Vec.VContractDesc) : String :=
  s!"-- SPDX-License-Identifier: MIT
-- Generated by rjtv. Do not edit.
import RjLLVM.Gen.Vec.Source.Analyze
import RjLLVM.Gen.Vec.TV
import RjLLVM.LLVM.Text

/-!
# The source of `{kernel}` (vector class)

`src` is the source text, byte for byte. `defn` and `dl` are elaborated from it
(`ll_def_of%`, `ll_dl_of%`). `src_ok`: the source analysis of the vector class gives `vsrc`
(`vSrcAnalyze`). `contract_ok`: its canonical descriptor is `contract`. The other theorems are
the checks of the source that `StrictAsmV.sync_of_checks` and `v_kernel_source` take.
-/

namespace {genPrefix}

open RjLLVM.Gen RjLLVM.Gen.Vec RjLLVM.Gen.Vec.Source

set_option maxRecDepth 100000

def src : String := {source.quote}

def defn : LeanNanoLlvm.AST.Definition := ll_def_of% src {kernel.quote}

def dl : LeanNanoLlvm.AST.DataLayout := ll_dl_of% src

def vsrc : VSrc := {vSrcLean r}

def contract : VContractDesc :=
    {vContractDescLean c}

set_option maxHeartbeats 0 in
theorem src_ok : vSrcAnalyze defn dl = some vsrc := by decide +kernel

theorem contract_ok : vsrc.contract {kernel.quote} = contract := by decide +kernel

theorem sizes_ok : contract.sizesOk = true := by decide +kernel

theorem foot_ok : footOk vsrc.spec.params contract.buf vsrc.spec.accs = true := by decide +kernel

theorem align_ok : alignOk contract.buf vsrc.aligns = true := by decide +kernel

theorem out_ok : vsrc.spec.stores.all (·.param == vsrc.out) = true := by decide +kernel

theorem out_ptr : isPtrAt vsrc.spec.params vsrc.out = true := by decide +kernel

end {genPrefix}
"

/-- **The target part of the certificate of the vector class: the one place of the target
analysis.** The `Tgt` module defines `tgtStores : List VStore` (the stores of the target
analysis `vTgtAnalyze contract.params Code.body`, printed as a literal `tgtSpec`) and
`tgt_cert : VTgtCert Code.code contract tgtStores` (`RjLLVM.Gen.Vec.vtgt_cert`: the step facts
of the decoded body by `vtgt_body`, `accsOk` and the size bounds of the entry assumption by
`decide +kernel`); the rest of the generator uses only these two names (`joinVecText`,
`strictVecText`). -/
def vecTgtText (kernel : String) (sp : RjLLVM.Gen.Vec.VSpec) : String :=
  s!"-- SPDX-License-Identifier: MIT
-- Generated by rjtv. Do not edit.
import {asmCodeModule}
import {genPrefix}.Src
import RjLLVM.Gen.Vec.TgtCert

/-!
# The machine body of `{kernel}` (vector class)

`tgt_ok`: the target analysis of the vector class gives `tgtSpec` for the body words
(`vTgtAnalyze`). `facts`: the step facts of the decoded body (`vtgt_body`). `tgt_cert`: the target
certificate `VTgtCert` of the words for the contract and the stores `tgtStores` of the analysis
(`vtgt_cert`).
-/

namespace {genPrefix}

open RjLLVM.Gen RjLLVM.Gen.Vec RjLLVM.Gen.Vec.Target

set_option maxRecDepth 100000

def tgtSpec : VSpec :=
  {vSpecLean sp}

set_option maxHeartbeats 0 in
theorem tgt_ok : vTgtAnalyze contract.params Code.body = some tgtSpec := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem facts : ∀ P, vTgtDecode Code.body = some P → ∀ b, VBodyFacts b Code.body 0 P := by
  vtgt_body

def tgtStores : List VStore := tgtSpec.stores

set_option maxHeartbeats 0 in
theorem code_eq : Code.code = ewText Code.body := by decide +kernel

set_option maxHeartbeats 0 in
theorem tgt_cert : VTgtCert Code.code contract tgtStores := by
  rw [code_eq]
  exact vtgt_cert tgt_ok facts (by decide +kernel) (by decide +kernel) (by decide +kernel)

end {genPrefix}
"

/-- The `Join` module of the vector class: the source semantics (`v_kernel_source` for the
buffers of the contract) and the join of the source's and the target's stores (`vjoinB`). -/
def joinVecText (kernel : String) : String :=
  s!"-- SPDX-License-Identifier: MIT
-- Generated by rjtv. Do not edit.
import {genPrefix}.Src
import {genPrefix}.Tgt
import RjLLVM.Gen.Vec.Source.Kernel

/-!
# The join of `{kernel}` (vector class)

`kernel_source`: the source semantics of the kernel for the buffers of the contract
(`v_kernel_source`). `kernel_sourceE`: the same for the full module, every table that `envOk`
accepts and every well-formed layout of the buffers (`v_kernel_sourceE`); `layouts`: such a
layout exists (`v_layout_exists`). `join`: the stores of the source and of the target have the same normal
form (`vjoinB`).
-/

namespace {genPrefix}

open RjLLVM.Gen RjLLVM.Gen.Vec RjLLVM.Gen.Vec.Source

set_option maxRecDepth 100000

theorem kernel_source : VKernelSource defn dl vsrc contract.buf :=
  v_kernel_source src_ok foot_ok align_ok

theorem kernel_sourceE : VKernelSourceE defn dl vsrc contract.buf :=
  v_kernel_sourceE src_ok foot_ok align_ok

theorem layouts : ∃ Lf, VLayoutsWf vsrc.spec.params vsrc.out contract.buf Lf :=
  v_layout_exists src_ok foot_ok

set_option maxHeartbeats 0 in
theorem join : vjoinB vsrc.spec.stores tgtStores = true := by decide +kernel

end {genPrefix}
"

/-- The `Strict` module of the vector class: `StrictAsmV.sync_of_checks`. -/
def strictVecText (kernel : String) (c : RjLLVM.Gen.Vec.VContractDesc) : String :=
  s!"-- SPDX-License-Identifier: MIT
-- Generated by rjtv. Do not edit.
import {asmJoinModule}
import RjLLVM.Refinement.StrictAsm

/-!
# The `StrictAsmV` certificate of `{kernel}` (profile `checked-sync`, vector class)

`strict`: `RjLLVM.Strict.StrictAsmV` for the source `src`, the instruction words `Code.code`, the
entry, the canonical contract descriptor of the source and the model of the library, from
`RjLLVM.Strict.StrictAsmV.sync_of_checks`. `top` is the parsed module of `src` (`ll_top_of%`).
-/

namespace {genPrefix}

open RjLLVM.Gen RjLLVM.Gen.Vec RjLLVM.Gen.Vec.Source RjLLVM.Strict

set_option maxRecDepth 100000

def top : LeanNanoLlvm.AST.TopLevel := ll_top_of% src

set_option maxHeartbeats 0 in
theorem strict : StrictAsmV ⟨src, defn, dl, top⟩ Code.code {kernel.quote}
    {vContractDescLean c}
    .checkedSync ModelVersion.current :=
  StrictAsmV.sync_of_checks (r := vsrc) (tgt := tgtStores) src_ok contract_ok rfl sizes_ok
    (by decide +kernel) (by kernel_rfl) out_ok out_ptr kernel_source kernel_sourceE layouts tgt_cert
    join

end {genPrefix}
"

/-- The verdict of a request for a profile other than `checked-sync` in the vector class. -/
def vecProfileVerdict (p : Profile) : Verdict :=
  .unknown (.openObligation s!"profile {p.name}: the vector class has a certificate of profile \
checked-sync only (StrictAsmV.sync_of_checks); AsmClaimV ... is False for the other profiles \
(AsmClaimV.not_async): there is no timing check (level 2) and no legacy claim for the class")

/-- **The checks of the target of the vector class that `rjtv` runs before Lean**, with a
reason when one fails: the target analysis `vTgtAnalyze` of the body words, the step facts of
the decoded body (`vbodyB`), the contract on the target's accesses (`accsOk`), the size bounds of
the entry assumption and the join `vjoinB` of the source's and the target's stores. They are the
checks that the certificate decides; the result of the analysis is the `tgtSpec` of the `Tgt`
module. -/
def vecTgtCheck (r : RjLLVM.Gen.Vec.Source.VSrc) (c : RjLLVM.Gen.Vec.VContractDesc)
    (body : Array (BitVec 32)) : Except Verdict RjLLVM.Gen.Vec.VSpec := do
  let some sp := RjLLVM.Gen.Vec.Target.vTgtAnalyze c.params body
    | throw (.unknown (.unsupportedTarget "the target analysis of the vector class \
(vTgtAnalyze) does not accept the body: an instruction outside the subset of the class, an \
address that is not the buffer of a pointer parameter plus a work-item stride, or a store \
value that is not a function of the loaded bytes"))
  unless RjLLVM.Gen.Vec.Target.VCheck.vbodyB body do
    throw (.unknown (.unsupportedTarget "the step facts of the decoded body do not hold \
(vbodyB)"))
  unless c.accsOk sp.accs do
    throw (.unknown (.unsupportedTarget "the target's accesses do not fit the contract \
(accsOk: footOk, permOk and the strides of the contract)"))
  unless 4 * (ewText body).size + 128 ≤ ewCodeEnd - ewCodeBase && kargSize c.params ≤ 4096 do
    throw (.unknown (.unsupportedTarget "the code or the kernarg segment is too large for the \
entry assumption (vAbiEntry_sat)"))
  unless RjLLVM.Gen.Vec.vjoinB r.spec.stores sp.stores do
    throw (.unknown (.proofFailed "the target's stores do not equal the source's stores \
(vjoinB): for some work-item and byte of the written buffer, the normal forms of the two values \
differ"))
  return sp

/-- **The certificate type of the vector class** (`RjLLVM.Strict.StrictAsmV`) as it appears in
`Cert.lean`. -/
def asmTheoremTypeV (kernel : String) (c : RjLLVM.Gen.Vec.VContractDesc) (p : Profile)
    (m : RjLLVM.Strict.ModelVersion) : String :=
  s!"StrictAsmV (ll_source% userSource {kernel.quote}) userCode {kernel.quote}
    {vContractDescLean c}
    {p.leanCtor}
    {ModelVersion.toLean m}"

/-- What `generateAsm` found. -/
structure AsmGenInfo where
  kernel : Kernel
  /-- The specification, as Lean text. -/
  specText : String

/-- The verdict of a request for `checked-async` in the control-flow class. -/
def cfAsyncVerdict : Verdict :=
  .unknown (.openObligation "profile checked-async: the control-flow class has no level-2 \
claim: the timing model of level 2 (RjLLVM.Timing.Async, asyncOkB) is about a straight-line \
instruction list (List TI), and the body of the class has s_cbranch_execz and EXEC masks \
(List CI); AsmClaimCF ... .checkedAsync is False (RjLLVM.Strict.AsmClaimCF.not_async). The \
profile checked-sync has a certificate for the class")

/-- The checks of `cf_sync_of_checks` on the results of the analyses, with a reason for each. -/
def cfJoinCheck (sp : RjLLVM.Gen.CFG.CFSpec) (r : RjLLVM.Gen.CFG.Target.CTgtResult) :
    Except Verdict Unit := do
  unless sp.wf do throw (.unknown (.proofFailed "the source specification is not well formed"))
  unless r.out == sp.out do
    throw (.unknown (.openObligation
      s!"the machine stores to parameter {r.out}, the source to parameter {sp.out}"))
  unless r.loads.all (isPtrAt sp.params ·) do
    throw (.unknown (.openObligation "the machine loads from a parameter that is not a pointer"))
  unless r.kargRead ≤ 4096 do
    throw (.unknown (.unsupportedTarget s!"the body reads {r.kargRead} kernarg bytes"))
  unless sp.params.length ≤ 2 ^ 20 do
    throw (.unknown (.unsupportedSource "too many parameters"))
  unless RjLLVM.Gen.CFG.joinF sp.val r.val do
    throw (.unknown (.openObligation
      s!"the machine stores {CExpr.toLean r.val}, the source {CExpr.toLean sp.val}, and the two \
differ under some assignment of the conditions, or the folds of loops differ (joinF)"))

/-- The results of the analyses of a class. -/
inductive ClassRes where
  | ew (sp : EWSpec) (r : TgtResult)
  | cf (sp : RjLLVM.Gen.CFG.CFSpec) (r : RjLLVM.Gen.CFG.Target.CTgtResult)
  | vec (r : RjLLVM.Gen.Vec.Source.VSrc) (c : RjLLVM.Gen.Vec.VContractDesc) (sp : RjLLVM.Gen.Vec.VSpec)

/-- **The checks of the certificate of profile `p`** on the kernel `k` and the words `code`, by
the class of the kernel (`RjLLVM.CheckedModule.KernelClass`), with a reason for each failure:
the body (`splitText`), the body analysis, the join, the loads, the size bounds, `oblsSatB`
(class with obligations), `asyncOkB` (`checked-async`), no level 2 for the control-flow class;
in the vector class the checks of the source (`vecSourceCheck`), the profile `checked-sync` only
and the target checks of `vecTgtCheck`.
`rjtv prove` and `rjtv scan` run them; the certificate checks each one again in the kernel. On a
failure: the verdict, and whether a counterexample search can help (not for the profile that the
class does not have). -/
def classCheck (k : Kernel) (code : Array (BitVec 32)) (p : Profile) :
    Except (Verdict × Bool) (Array (BitVec 32) × ClassRes) := do
  let cm := k.checked
  let some body := splitText code |
    throw (.unknown (.unsupportedTarget "the kernel words do not start with the common \
prologue (RjLLVM.Fill.prologueCode) or do not end with s_endpgm (docs/support.md)"), true)
  let bounds (ps : List Param) (loads : List Nat) (out : Nat) : Except (Verdict × Bool) Unit := do
    if loads.contains out then
      throw (.unknown (.openObligation s!"profile {p.name}: the machine loads from the output \
parameter {out}; the access proof needs every loaded parameter to be a buffer other than the \
output"), true)
    if let some k := loads.find? (fun k => !(cm.perm k).allows .read) then
      throw (.unknown (.openObligation s!"profile {p.name}: the machine loads from parameter \
{k}, but the contract grants {(cm.perm k).name} access"), true)
    unless 4 * code.size + 128 ≤ codeWindow do
      throw (.unknown (.unsupportedTarget s!"the kernel has {code.size} words; the entry \
assumption has room for {(codeWindow - 128) / 4}"), true)
    unless kargSize ps ≤ 4096 do
      throw (.unknown (.unsupportedSource "the kernel arguments need more than 4096 bytes"), true)
  let tag {α} (x : Except Verdict α) : Except (Verdict × Bool) α := x.mapError (·, true)
  match cm.cls, cm.cfSpec? with
  | .vec, _ =>
    -- No counterexample search for the class: rjdiff has no vector support to rely on.
    let (r, c) ← (vecSourceCheck k).mapError (·, false)
    if p != .checkedSync then throw (vecProfileVerdict p, false)
    unless 4 * code.size + 128 ≤ codeWindow do
      throw (.unknown (.unsupportedTarget s!"the kernel has {code.size} words; the entry \
assumption has room for {(codeWindow - 128) / 4}"), false)
    let sp ← (vecTgtCheck r c body).mapError (·, false)
    return (body, .vec r c sp)
  | .cf, some csp =>
    let some r := RjLLVM.Gen.CFG.Target.cfTgtAnalyze csp.params body |
      throw (.unknown (.unsupportedTarget "the kernel body is not of the supported \
control-flow class (cfTgtAnalyze; docs/support.md)"), true)
    tag (cfJoinCheck csp r)
    bounds csp.params r.loads csp.out
    if p == .checkedAsync then throw (cfAsyncVerdict, false)
    return (body, .cf csp r)
  | cls, _ =>
    let sp := cm.spec
    let r ← tag (analyzeTarget sp body)
    tag (joinCheck sp r)
    bounds sp.params r.loads sp.out
    if cls == .obl && !oblsSat cm.obls then
      throw (.unknown (.openObligation s!"the definedness obligations do not all hold on the \
all-zero input (oblsSatB fails): the certificate cannot show that the contract with the \
precondition pre has an input; the obligations: \
{"; ".intercalate (cm.obls.map (oblText k.paramNames))}"), true)
    if p == .checkedAsync && hasBufOp r.prog then
      throw (.unknown (.openObligation bufAsyncWhy), true)
    if p == .checkedAsync && !RjLLVM.Timing.Async.asyncOkB code asyncK0 r.prog then
      throw (.unknown (.openObligation "profile checked-async: timing check: asyncOkB of the \
kernel text fails (the waits, the scoreboard or the decoded body; docs/timing.md)"), true)
    return (body, .ew sp r)

/-- Writes the modules of the assembly-path certificate under `dir / "gen"`, from the source
`dir / "input.ll"` and the words `code`, for the profile `p`, by the class of the kernel
(`classCheck`). -/
def generateAsm (dir : System.FilePath) (kernel : String) (code : Array (BitVec 32))
    (p : Profile) : IO (Except (Verdict × Bool) AsmGenInfo) := do
  let source ← IO.FS.readFile (dir / "input.ll")
  let k ← match kernelOf source kernel with
    | .ok k => pure k
    | .error v => return .error (v, true)
  let cm := k.checked
  let gen := dir / "gen"
  if ← gen.pathExists then IO.FS.removeDirAll gen
  let (body, res) ← match classCheck k code p with
    | .ok x => pure x
    | .error e => return .error e
  let base := gen / System.mkFilePath (genPrefix.splitOn ".")
  IO.FS.createDirAll base
  match res with
  | .vec r c sp =>
    IO.FS.writeFile (base / "Src.lean") (srcVecText kernel source r c)
    IO.FS.writeFile (base / "Code.lean") (codeText kernel r.spec.params code body)
    IO.FS.writeFile (base / "Tgt.lean") (vecTgtText kernel sp)
    IO.FS.writeFile (base / "Join.lean") (joinVecText kernel)
    IO.FS.writeFile (base / "Strict.lean") (strictVecText kernel c)
    return .ok { kernel := k, specText := vSrcLean r }
  | .cf csp r =>
    let c := RjLLVM.Strict.ContractDesc.ofSpec kernel csp.params cm.accesses
    IO.FS.writeFile (base / "Src.lean") (srcCFText kernel source csp c)
    IO.FS.writeFile (base / "Code.lean") (codeText kernel csp.params code body)
    IO.FS.writeFile (base / "Tgt.lean") (tgtCFText kernel r)
    IO.FS.writeFile (base / "Join.lean") (joinCFText kernel)
    IO.FS.writeFile (base / "Strict.lean") (strictAsmTextOf .cf kernel c p)
    return .ok { kernel := k, specText := CFSpec.toLean csp }
  | .ew sp r =>
    let cls := cm.cls
    if cls == .obl then
      IO.FS.writeFile (base / "Src.lean") (srcOblText kernel source sp cm.obls)
    else
      IO.FS.writeFile (base / "Src.lean") (srcText kernel source sp)
    IO.FS.writeFile (base / "Code.lean") (codeText kernel sp.params code body)
    IO.FS.writeFile (base / "Tgt.lean") (tgtAsmText kernel r)
    IO.FS.writeFile (base / "Join.lean") (if cls == .obl then joinOblText kernel else joinText kernel)
    let c := RjLLVM.Strict.ContractDesc.ofSpecX kernel sp.params cm.accesses cm.obls
    if hasAsmTemplate p then
      IO.FS.writeFile (base / "Strict.lean")
        (if cls == .ew then strictAsmText kernel c p else strictAsmTextOf cls kernel c p)
    return .ok { kernel := k, specText := EWSpec.toLean sp }

/-! ## The certificate -/

/-- **The certificate type of the assembly path** (`RjLLVM.Strict.StrictAsm`) as it appears in
`Cert.lean`. -/
def asmTheoremType (kernel : String) (c : RjLLVM.Strict.ContractDesc) (p : Profile)
    (m : RjLLVM.Strict.ModelVersion) : String :=
  s!"StrictAsm (ll_source% userSource {kernel.quote}) userCode {kernel.quote}
    {ContractDesc.toLean c}
    {p.leanCtor}
    {ModelVersion.toLean m}"

/-- The certificate type of the assembly path for a contract JSON object: `StrictAsmV` for a
contract of the vector class (`isVecContract`), else `StrictAsm`. -/
def asmTheoremTypeOf (kernel : String) (cj : Json) (p : Profile)
    (m : RjLLVM.Strict.ModelVersion) : Except String String :=
  if isVecContract cj then
    return asmTheoremTypeV kernel (← vecContractDescOf cj) p m
  else
    return asmTheoremType kernel (← contractDescOf cj) p m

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

/-- What a VERIFIED result of the profile claims on the assembly path, for the kernel class
(`RjLLVM.Strict.AsmClaim`: `AsmClaimEW`, `AsmClaimCF`, `AsmClaimObl`); `none`: the class is not
known (the source analysis failed), the text of the straight-line class. -/
def asmClaimOf : Option RjLLVM.CheckedModule.KernelClass → Profile → String
  | some .vec, .checkedSync => "StrictAsmV ... .checkedSync, vector class (AsmClaimV: \
vSrcAnalyze, the canonical descriptor VSrc.contract with size_bytes, align and stride of every \
buffer, sizesOk, the target certificate VTgtCert and the join vjoinB): ModuleEnv (initModuleExec \
of the parsed module gives tables that pass envOk, the entry's definition in them is the source \
definition, no inaccessible object; envOk covers the vector min/max intrinsics); a family of \
layouts with VLayoutsWf exists; the entry assumption is satisfiable on every input of the \
contract (VEntrySat); VRefines: for every input of the contract and every machine state that \
meets the trusted entry assumption VAbiEntry for the instruction words, the run of the words \
halts, and for every order of the 32 work-items the full module's run (VSeqRunE: every table \
that passes envOk, every well-formed layout of the buffers in the module memory, \
v_kernel_sourceE) and the projected run (VSeqRun) end with the bytes of the written buffer at the \
halt, the frame unchanged; the access log of every run has only permitted \
entries (VContractLog). Synchronous memory model only; checked-async is not claimed for the \
class (AsmClaimV ... .checkedAsync is False)."
  | some .vec, _ => "no claim: the vector class has a certificate of profile checked-sync only \
(AsmClaimV ... is False for the other profiles)."
  | some .cf, .checkedSync => "StrictAsm ... .checkedSync, control-flow class (AsmClaimCF: \
cfSrcAnalyze, cfTgtAnalyze and the per-item facts CFacts, joinF): ModuleEnv (initModuleExec of the \
parsed module gives tables that pass envOk, the entry's definition in them is the source \
definition, no inaccessible object); for every input of the contract and every machine state \
that meets the trusted entry assumption RjLLVM.Gen.AbiEntry for the instruction words: \
ClassEvidence: ClassSync (Strict: source defined, a target run exists, every target run \
completes, Refines over the common observation; the access log of every run to the halt has only \
permitted entries and no new fault; NoExternalReleases) against the projected source and against \
the full module ewFullAt for every module table that envOk accepts and every family of \
well-formed layouts (SourceFidelity of ewFullAt proved; no hypothesis), the per-work-item \
theorems (LaneFidelityW), a family of layouts. StrictAsm.checkedSync_module: the same against \
ewFullAt of the module's own tables and layout. The entry assumption is satisfiable on every \
input of the contract (EntrySat). Synchronous memory model only; level 2 (checked-async) is not \
claimed for the class (AsmClaimCF ... .checkedAsync is False)."
  | some .cf, _ => "no claim: the control-flow class has a certificate of profile checked-sync \
only (AsmClaimCF ... .checkedAsync is False; the timing model asyncOkB is about a straight-line \
instruction list, the body of the class has s_cbranch_execz and EXEC masks)."
  | some .obl, .checkedSync => "StrictAsm ... .checkedSync, class with definedness obligations \
(AsmClaimObl: srcAnalyzeX, tgtAnalyze, rnormE, oblsSatB): the contract is the inputs of the \
launch contract on which every obligation of contract.pre (ContractDesc.pre) holds in every \
work-item (oblC); it has an input (oblsSatB: the all-zero input). ModuleEnv; for every input of \
this contract and every machine state that meets the trusted entry assumption \
RjLLVM.Gen.AbiEntry for the instruction words: ClassEvidence (ClassSync: Strict refinement with \
the completion of every target run, the permitted access log, NoExternalReleases, against the \
projected source and against the full module ewFullAt for every module table that envOk accepts \
and every family of well-formed layouts; LaneFidelityW; SourceFidelity of ewFullAt proved; a \
family of layouts) and the per-instruction access permissions (OblAccess). \
StrictAsm.checkedSync_module: the same against ewFullAt of the module's own tables and layout. \
EntrySat. Synchronous memory model only. On an input that breaks an obligation the source is \
not defined, and the claim says nothing about it."
  | some .obl, .checkedAsync => "StrictAsm ... .checkedAsync, class with definedness \
obligations (AsmClaimObl): the checked-sync claim of the class (on the contract with the \
precondition contract.pre) and ClassAsyncAt (EWCheckedAsyncAt on the contract of the class) \
against the projected source and against the full module ewFullAt \
(AsmClaimObl.checkedAsync_module), at every machine state that meets the entry assumption \
RjLLVM.Gen.AbiEntry: every reachable state of the asynchronous wave machine issues safely, every \
halted run has the final state and the observation of the synchronous run, a halting run exists, \
and every Fair run halts. A-ASYNC, A-WAIT0 and A-END are theorems about the async mode of \
lean-rj-isa; the named model assumptions A-CAPTURE, A-STORE-VIS, A-PREFETCH stay."
  | some .obl, .legacySync | some .ew, .legacySync | none, .legacySync =>
    Profile.asmClaim .legacySync
  | _, p => Profile.asmClaim p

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
