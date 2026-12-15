-- SPDX-License-Identifier: MIT
import Lean.Data.Json
import RjLLVM.Gen.Source.Analyze
import RjLLVM.Gen.Target.Analyze
import RjLLVM.Gen.Ring
import RjLLVM.Timing.Completion
import RjLLVM.Fill.Code
import RjLLVMCli.Emit
import RjLLVMCli.Front
import RjLLVMCli.EWContract
import RjLLVMCli.Verdict
import RjLLVMCli.Profile
import RjLLVMCli.StrictText

/-!
# The generated certificate of an elementwise kernel

For a kernel without a hand-written certificate (`RjLLVMCli.Registry`), `rjtv prove` writes the
certificate modules from fixed templates. No step needs a person or a search:

1. `kernelOf` builds the checked module (`RjLLVM.CheckedModule`: the raw-text attribute policy,
   the entry, the target, the declarations, the parse, `srcAnalyze`, `srcAccesses`) and gives the
   specification `sp : EWSpec`. A module outside the class: UNKNOWN (`unsupportedSource`,
   `sourceUndefined`) or INVALID INPUT, with the reason.
2. `scripts/gen_ew_launch.py --generate` writes the launch modules of the code object
   (`RjTV.Gen.Kernel.{Hsaco,Defs,Parse,Note,Launch}`) and `meta.json` (kernel name, body words). A
   code object outside the class: UNKNOWN (`unsupportedTarget`).
3. `tgtAnalyze` (compiled) computes the machine result `r : TgtResult` of the body. None:
   UNKNOWN (`unsupportedTarget`).
4. The join checks of `RjLLVM.Gen.ew_tv3` (same normal form, same output, the bounds), run here
   first so that a failure gets a reason. A different normal form: UNKNOWN (`openObligation`);
   `rjdiff` can then look for a counterexample.
5. The modules `RjTV.Gen.Src`, `RjTV.Gen.Tgt` and `RjTV.Gen.TV3` (`srcText`, `tgtText`,
   `tv3Text`), and `RjTV.Gen.Strict` (`strictText`): the theorem `RjTV.Gen.strict` of type
   `RjLLVM.Strict.StrictTV3` for the requested profile (`legacy-sync`, `checked-sync`, or
   `checked-async` with the timing check `asyncOkB` of the kernel text, `ew_checked_async`). The kernel checks every fact they state; a wrong
   printer or a wrong analysis gives a failed check (UNKNOWN), never a wrong VERIFIED.

The text of every module depends only on the three input files, so `rjtv replay` writes it
again and compares.
-/

open Lean
open RjLLVM.Gen RjLLVM.Gen.Target
open RjIsa.Logic.Cdna5.Auto (SrcK)

namespace RjLLVMCli

/-! ## Printers -/

def SrcK.toLean : SrcK → String
  | .vgpr r => s!"(.vgpr {r})"
  | .sgpr k => s!"(.sgpr {k})"
  | .const v => s!"(.const {v.toNat}#32)"
  | .execLo => "(.execLo)"

def VBin.toLean (op : VBin) : String :=
  let o := (reprStr op.op).replace "RjLLVM.Gen.Target.BOp" ""
  s!"⟨{o}, {op.v3}⟩"

def VTern.toLean : VTern → String
  | .bitop3 t => s!"(.bitop3 {t.toNat}#8)"
  | op => (reprStr op).replace "RjLLVM.Gen.Target.VTern" ""

def VUn.toLean (op : VUn) : String := (reprStr op).replace "RjLLVM.Gen.Target.VUn" ""

def SOp.toLean (op : SOp) : String := (reprStr op).replace "RjLLVM.Gen.Target.SOp" ""

def DOp.toLean : DOp → String
  | .bitop2 t => s!"(.bitop2 {t.toNat}#8)"
  | op => (reprStr op).replace "RjLLVM.Gen.Target.DOp" ""

def VOp.toLean : VOp → String
  | .bin o => s!"(.bin {VBin.toLean o})"
  | .un o => s!"(.un {VUn.toLean o})"
  | .s o => s!"(.s {SOp.toLean o})"
  | .dual x y DY aY cY =>
    s!"(.dual {DOp.toLean x} {DOp.toLean y} {DY} {SrcK.toLean aY} {SrcK.toLean cY})"

def TI.toLean : TI → String
  | .sload cls n D cnt S off => s!"(.sload {cls} {n} {D} {cnt} {S} {off})"
  | .wait cls n imm => s!"(.wait {cls} {n} {imm})"
  | .nop cls n => s!"(.nop {cls} {n})"
  | .smov D S => s!"(.smov {D} {S})"
  | .vmov n D a => s!"(.vmov {n} {D} {SrcK.toLean a})"
  | .vbin op n D a b => s!"(.vbin {VOp.toLean op} {n} {D} {SrcK.toLean a} {SrcK.toLean b})"
  | .vtern op n D a b c =>
    s!"(.vtern {VTern.toLean op} {n} {D} {SrcK.toLean a} {SrcK.toLean b} {SrcK.toLean c})"
  | .lload n D S V => s!"(.lload {n} {D} {S} {V})"
  | .lstore n S V R => s!"(.lstore {n} {S} {V} {R})"
  | .bload n D V R c => s!"(.bload {n} {D} {V} {R} {c})"
  | .bstore n V R S c => s!"(.bstore {n} {V} {R} {S} {c})"

def natListLean (xs : List Nat) : String := "[" ++ ", ".intercalate (xs.map toString) ++ "]"

def TgtResult.toLean (r : TgtResult) : String :=
  let prog := ",\n      ".intercalate (r.prog.map TI.toLean)
  s!"
  \{ out := {r.out},
    expr := {LExpr.toLean r.expr},
    kargRead := {r.kargRead},
    loads := {natListLean r.loads},
    prog := [
      {prog}] }"

/-! ## The analyses -/

/-- The kernel's specification, or the reason there is none. The checked module
(`RjLLVM.CheckedModule.check`) gives the entry, the parameter layout and the specification
(`srcAnalyze`); a module outside the class is UNKNOWN or INVALID INPUT with its reason. -/
def analyzeSource (source kernel : String) : Except Verdict (Kernel × EWSpec) := do
  let k ← kernelOf source kernel
  return (k, k.checked.spec)

/-- The machine result of the body, or the reason there is none. -/
def analyzeTarget (sp : EWSpec) (body : Array (BitVec 32)) : Except Verdict TgtResult :=
  match tgtAnalyze sp.params body with
  | some r => .ok r
  | none => .error (.unknown (.unsupportedTarget
      "the kernel body is not of the supported class (docs/support.md)"))

/-- The join checks of `ew_tv3`, with a reason for each. -/
def joinCheck (sp : EWSpec) (r : TgtResult) : Except Verdict Unit := do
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
  unless rnormE sp.expr == rnormE r.expr do
    throw (.unknown (.openObligation
      s!"the machine computes {LExpr.toLean r.expr}, the source {LExpr.toLean sp.expr}, and \
the two have different normal forms; run rjdiff for a counterexample"))

/-! ## The modules -/

def genPrefix : String := "RjTV.Gen"
def genKernelModule : String := s!"{genPrefix}.Kernel"
def genTheorem : String := s!"{genPrefix}.kernel_translation_valid"
def genStrictModule : String := s!"{genPrefix}.Strict"
def genStrictTheorem : String := s!"{genPrefix}.strict"

/-- The profiles that have a template of the `Strict` module (all three). -/
def hasStrictTemplate : Profile → Bool
  | .legacySync | .checkedSync | .checkedAsync => true

/-- The index of the first body instruction in the effect list of the kernel text `ewText body`:
the common prologue has four instructions (`RjLLVM.Refinement.AsyncExamples`). -/
def asyncK0 : Nat := 4

/-- The body has a raw buffer instruction (`buffer_load_b32`, `buffer_store_b32`). -/
def hasBufOp (P : List TI) : Bool := P.any fun
  | .bload .. | .bstore .. => true
  | _ => false

/-- Why level 2 is not claimed for a body with a raw buffer instruction. -/
def bufAsyncWhy : String :=
  "profile checked-async: the body has a raw buffer instruction (buffer_load_b32 or \
buffer_store_b32, classes 1393 and 1399); the timing table has no row for them, because the \
asynchronous model of lean-rj-isa (RjIsa.Logic.Cdna5.AsyncOps) has no buffer operation and no \
schedule theorem for one: level 2 is not claimed for buffer kernels (docs/timing.md)"

/-- The kernel text of a body: `RjLLVM.Gen.ewText` (the common prologue, the body, `s_endpgm`),
without the import of the launch theorems. A different text only makes the check in the
certificate fail. -/
def ewTextOf (body : Array (BitVec 32)) : Array (BitVec 32) :=
  RjLLVM.Fill.prologueCode ++ body ++ RjLLVM.Fill.endCode

/-- The module names in build order, with their paths relative to the generated root. -/
def genModules : List String :=
  ["Kernel.Hsaco", "Kernel.Defs", "Kernel.Parse", "Kernel.Note", "Kernel.Launch", "Src", "Tgt",
    "TV3"].map
    fun m => s!"{genPrefix}.{m}"

/-- The modules of a certificate of profile `p`: `genModules`, then `Strict`. -/
def genModulesOf (p : Profile) : List String :=
  genModules ++ (if hasStrictTemplate p then [genStrictModule] else [])

def modulePath (m : String) : System.FilePath :=
  System.mkFilePath (m.splitOn ".") |>.addExtension "lean"

def srcText (kernel source : String) (sp : EWSpec) : String :=
  s!"-- SPDX-License-Identifier: MIT
-- Generated by rjtv. Do not edit.
import RjLLVM.Gen.Source
import RjLLVM.LLVM.Text

/-!
# The source of `{kernel}`

`src` is the source text, byte for byte. `defn` and `dl` are elaborated from it
(`ll_def_of%`, `ll_dl_of%`). `src_ok`: the source analysis gives the specification `spec`.
-/

namespace {genPrefix}

open RjLLVM.Gen

set_option maxRecDepth 100000

def src : String := {source.quote}

def defn : LeanNanoLlvm.AST.Definition := ll_def_of% src {kernel.quote}

def dl : LeanNanoLlvm.AST.DataLayout := ll_dl_of% src

def spec : EWSpec := {EWSpec.toLean sp}

set_option maxHeartbeats 0 in
theorem src_ok : Source.srcAnalyze defn dl = some spec := by decide +kernel

end {genPrefix}
"

def tgtText (kernel : String) (r : TgtResult) : String :=
  s!"-- SPDX-License-Identifier: MIT
-- Generated by rjtv. Do not edit.
import {genKernelModule}.Defs
import RjLLVM.Gen.Target

/-!
# The machine body of `{kernel}`

`result`: the analysis of the body words (`Kernel.body`). `tgt_and_facts`: the analysis
gives `result` (`tgt`) and one fact per instruction holds (`facts`), from one Boolean check of
the body (`tgt_check`). `kernel`: the body theorem.
-/

namespace {genPrefix}

open RjLLVM.Gen RjLLVM.Gen.Target

set_option maxRecDepth 100000

def result : TgtResult := {TgtResult.toLean r}

theorem tgt_and_facts :
    tgtAnalyze Kernel.params Kernel.body = some result ∧
      ∀ b, BodyFacts b Kernel.body 0 result.prog := by
  tgt_check

theorem tgt : tgtAnalyze Kernel.params Kernel.body = some result := tgt_and_facts.1

theorem facts : ∀ b, BodyFacts b Kernel.body 0 result.prog := tgt_and_facts.2

theorem kernel : EWKernel Kernel.params Kernel.body result := ew_kernel tgt facts

end {genPrefix}
"

def tv3Text (kernel : String) : String :=
  s!"-- SPDX-License-Identifier: MIT
-- Generated by rjtv. Do not edit.
import {genPrefix}.Src
import {genPrefix}.Tgt
import {genKernelModule}.Launch
import RjLLVM.Gen.TV3

/-!
# The TV3 certificate of `{kernel}`

`kernel_translation_valid`: `RjLLVM.Gen.EWTV3` for the source `src` and the code object
`Kernel.hsaco`, from `RjLLVM.Gen.ew_tv3`.
-/

namespace {genPrefix}

open RjLLVM.Gen RjLLVM.Gen.Target

set_option maxRecDepth 100000

-- `Kernel.params` and `spec.params` are the same literal.
theorem kernel' : EWKernel spec.params Kernel.body result := kernel

def facts' : ObjFacts Kernel.hsaco Kernel.kernelName spec.params Kernel.body := Kernel.facts

set_option maxHeartbeats 0 in
theorem kernel_translation_valid : EWTV3 defn dl Kernel.hsaco Kernel.kernelName spec facts' :=
  ew_tv3 src_ok facts' kernel' (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

end {genPrefix}
"

/-- The constructor of `StrictTV3` that the template of profile `p` uses. -/
def strictCtor : Profile → String
  | .legacySync => "legacy_of_checks"
  | .checkedSync => "sync_of_checks"
  | .checkedAsync => "async_of_checks"

/-- The module checks of the constructor (`checked-sync`, `checked-async`): `moduleOkB` (the
module's tables pass `envOk`, no inaccessible object) by evaluation, and `moduleDef` (the
module's definition of the entry is `defn`) by the kernel's unfolding. -/
def strictModule : Profile → String
  | .legacySync => ""
  | _ => " (by decide +kernel) (by kernel_rfl)"

/-- The extra arguments of the constructor: the timing check `asyncOkB` for `checked-async`. -/
def strictExtra : Profile → String
  | .checkedAsync => s!"\n    (k0 := {asyncK0}) (by decide +kernel)"
  | _ => ""

def strictText (kernel : String) (c : RjLLVM.Strict.ContractDesc) (p : Profile) : String :=
  s!"-- SPDX-License-Identifier: MIT
-- Generated by rjtv. Do not edit.
import {genPrefix}.TV3
import RjLLVM.Refinement.StrictTV3

/-!
# The `StrictTV3` certificate of `{kernel}` (profile `{p.name}`)

`strict`: `RjLLVM.Strict.StrictTV3` for the source `src`, the code object `Kernel.hsaco`, the
entry, the canonical contract descriptor of the source and the model of the library, from
`RjLLVM.Strict.StrictTV3.{strictCtor p}`. `top` is the parsed module of `src` (`ll_top_of%`).
-/

namespace {genPrefix}

open RjLLVM.Gen RjLLVM.Gen.Target RjLLVM.Strict

set_option maxRecDepth 100000

-- `Kernel.params` and `spec.params` are the same literal.
theorem tgt' : tgtAnalyze spec.params Kernel.body = some result := tgt

def top : LeanNanoLlvm.AST.TopLevel := ll_top_of% src

set_option maxHeartbeats 0 in
theorem strict : StrictTV3 ⟨src, defn, dl, top⟩ Kernel.hsaco {kernel.quote}
    {ContractDesc.toLean c}
    {p.leanCtor} ModelVersion.current :=
  StrictTV3.{strictCtor p} src_ok (by decide +kernel) rfl{strictModule p} facts' tgt' facts
    (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel){strictExtra p}

end {genPrefix}
"

/-! ## Writing the modules -/

/-- The words of the body from `meta.json`, and the kernel name. -/
def readMeta (f : System.FilePath) : IO (Except String (String × Array (BitVec 32))) := do
  try
    let j ← IO.ofExcept (Json.parse (← IO.FS.readFile f))
    let k ← IO.ofExcept (j.getObjValAs? String "kernel")
    let ws ← IO.ofExcept (j.getObjValAs? (Array Nat) "body")
    return .ok (k, ws.map (BitVec.ofNat 32 ·))
  catch e => return .error s!"{f}: {e}"

/-- What `generate` found. -/
structure GenInfo where
  kernel : Kernel
  spec : EWSpec
  result : TgtResult

/-- Writes the modules of the generated certificate under `dir / "gen"`, from the files
`dir / "input.ll"` and `dir / "kernel.hsaco"`, for the profile `p` (the `Strict` module only if
the profile has a template). -/
def generate (root dir : System.FilePath) (kernel : String) (p : Profile := .legacySync) :
    IO (Except Verdict GenInfo) := do
  let source ← IO.FS.readFile (dir / "input.ll")
  let (k, sp) ← match analyzeSource source kernel with
    | .ok r => pure r
    | .error v => return .error v
  -- The ELF path has the straight-line class only (`StrictTV3`).
  unless k.checked.cls == .ew do
    return .error (.unknown (.unsupportedSource s!"the kernel is in the {k.checked.cls.name} \
class; its certificate (StrictAsm) is on the assembly path only: use --asm or --target"))
  let gen := dir / "gen"
  if ← gen.pathExists then IO.FS.removeDirAll gen
  let params := ",".intercalate (sp.params.map fun | .ptr => "ptr" | .i32 => "i32" | .rsrc => "rsrc")
  let script ← IO.FS.realPath (root / "scripts" / "gen_ew_launch.py")
  let py := (← IO.getEnv "RJTV_PYTHON").getD "python3"
  let pyArgs : Array String :=
    #["-I", script.toString, "--generate", "kernel.hsaco", "gen", genPrefix, "Kernel", params]
  let out ← IO.Process.output { cmd := py, args := pyArgs, cwd := some dir }
  unless out.exitCode == 0 do
    let msg := (out.stderr.splitOn "\n").find? (· ≠ "") |>.getD s!"exit code {out.exitCode}"
    return .error (.unknown (.unsupportedTarget s!"the code object: {msg}"))
  let (tkernel, body) ← match ← readMeta (gen / "meta.json") with
    | .ok m => pure m
    | .error e => return .error (.unknown (.proofFailed e))
  unless tkernel == kernel do
    return .error (.invalidInput (.mismatch s!"the code object's kernel is {tkernel}, not {kernel}"))
  let r ← match analyzeTarget sp body with
    | .ok r => pure r
    | .error v => return .error v
  if let .error v := joinCheck sp r then return .error v
  -- `EWCheckedSync.access`: every loaded buffer is a read buffer, not the output.
  if p != .legacySync && r.loads.contains sp.out then
    return .error (.unknown (.openObligation s!"profile {p.name}: the machine loads from \
the output parameter {sp.out}; the access proof of EWCheckedSync needs every loaded parameter to \
be a buffer other than the output"))
  -- `ew_checked_async`: the timing check of the kernel text (`asyncOkB`, PR 06).
  if p == .checkedAsync && hasBufOp r.prog then
    return .error (.unknown (.openObligation bufAsyncWhy))
  if p == .checkedAsync && !RjLLVM.Timing.Async.asyncOkB (ewTextOf body) asyncK0 r.prog then
    return .error (.unknown (.openObligation "profile checked-async: timing check: asyncOkB of \
the kernel text fails (the waits, the scoreboard or the decoded body; docs/timing.md)"))
  let base := gen / System.mkFilePath (genPrefix.splitOn ".")
  IO.FS.writeFile (base / "Src.lean") (srcText kernel source sp)
  IO.FS.writeFile (base / "Tgt.lean") (tgtText kernel r)
  IO.FS.writeFile (base / "TV3.lean") (tv3Text kernel)
  if hasStrictTemplate p then
    IO.FS.writeFile (base / "Strict.lean")
      (strictText kernel (RjLLVM.Strict.ContractDesc.ofSpec kernel sp.params k.checked.accesses) p)
  return .ok { kernel := k, spec := sp, result := r }

/-- The canonical contract of the generated certificate, as text. -/
def genContract (kernel : String) (k : Kernel) (sp : EWSpec) : String :=
  ewContract kernel k.paramNames sp k.checked.accesses k.checked.obls

end RjLLVMCli
