-- SPDX-License-Identifier: MIT
import Lean
import RjLLVM.Refinement.CheckedSync
import RjLLVM.Refinement.Async
import RjLLVM.Refinement.FullModule
import RjLLVM.Refinement.TgtLog
import RjLLVM.Refinement.StrictModel
import RjLLVM.LLVM.Projection
import RjLLVM.LLVM.Text
import RjLLVM.LLVM.SourceGate
import RjLLVM.Tactic

/-!
# `StrictTV3`: the one certificate type (plan §1, §5.1, PR 07)

`StrictTV3 src hsaco entry contract profile model` is the type of every theorem that `rjtv`
issues, from the registry (`RjLLVM.Refinement.StrictExamples`) and from the generated
certificate (`RjLLVMCli.Gen`). The certificate file `Cert.lean` states this type with the user's
bytes, so the claim is fixed by the type, not by a theorem name:

```
theorem cert : StrictTV3 (ll_source% userSource "fill_i32") userTarget "fill_i32"
    { kernel := "fill_i32", args := [...] } .checkedSync
    { claim := 3, timingTable := "...", ... } := ...
```

## The indices

* `src : Source`: the IR text (`src.text`, byte for byte the user's file), the definition of the
  entry, the DataLayout and the parsed module (`src.top : TopLevel`). `ll_source% userSource "k"`
  makes it: at elaboration time it runs the source gate (`RjLLVM.SourceGate.findings`) and the
  checked module (`RjLLVM.CheckedModule.check`) on the text, and stops with an error if either
  rejects it; then it runs the parser (`ll_def_of%`, `ll_dl_of%`, `ll_top_of%`). The kernel does
  not relate `src.text` to `src.defn`, `src.dl` and `src.top`: the parser, the gate and the
  checked module are trusted (they run at elaboration time; their loops are `partial`). So a
  `StrictTV3` type can be written only for a source without a gate finding (no
  `amdgpu-no-workitem-id-x` with a call of the intrinsic). Everything after the parse is checked
  by the kernel: `src.defn` is the definition of the entry in the module's tables
  (`ModuleTables.entry`).
* `hsaco : ByteArray`: the code object, byte for byte. The claim is about these bytes: the loader
  (`RjIsa.Launch.launch`) runs on them (`EWCheckedSync.launch`, `ObjFacts`).
* `entry : String`: the kernel symbol.
* `contract : ContractDesc`: the variable part of the contract (`RjLLVM.Strict.ContractDesc`);
  it must be the canonical descriptor of the source (`Bound.contract`).
* `profile : Profile`: what is claimed (below).
* `model : ModelVersion`: the version of the claim (`claimVersion`), the timing table, its
  assumptions, the environment assumptions, the toolchain and the dependency pins. It must be
  the model of the library (`model_current`), so a certificate of another model or of an older
  claim does not check.

## The full module

`ModuleEnv src entry` (`ModuleTables`, checked by evaluation in the kernel, `ModuleEnv.of_checks`):
`initModuleExec` of the parsed module `src.top` (semantics configuration `.modern`, DataLayout
`src.dl`; the module `rjdiff` loads) gives a memory `mem` and the function and declaration tables
`fns`, `decls`; the tables pass `envOk` (the call of `llvm.amdgcn.workitem.id.x` is the work-item
ID, and its declaration's return attributes keep the IDs 0 to 31); the definition of `entry` in
`fns` is `src.defn`; no object of `mem` is inaccessible.

`ewFull fns decls D dl sp F Lf` (`RjLLVM.Refinement.FullModule`) is the kernel-level behaviour of
the full module: the 32 work-items, in every order, each the call `callE fns decls (Lf bases) …`
with the module's tables and the layout `Lf` of the module's memory, on one shared memory, with
the observation of `ewSrc` through the layout. `ewFull_fidelity` proves
`SourceFidelity (ewC sp) (ewSrc D dl sp F).beh (ewFull …)` for every `fns decls` with `envOk` and
every `Lf` with well-formed memories (`LayoutsWf`).

## The claim of each profile (`Claim`)

Every profile has `Bound`: the source analysis gives the specification `sp`, and the contract is
the canonical descriptor of `sp` and the source accesses.

* `legacySync` (MODEL_ONLY): `EWTV3` (`RjLLVM.Gen.TV3`): the projected source, the
  synchronous ISA model, equal outputs and frame.
* `checkedSync` (SYNC_MODEL): `ModuleEnv src entry` and `SyncEvidence`:
  - `projected`: `EWCheckedSync` against the projected source: the contract is satisfiable,
    the loader accepts the bytes, `Strict` (source defined, a target run exists, every target run
    completes, `Refines` over the common observation), access permissions, the environment model
    `NoExternalReleases`;
  - `lane`: the theorems of PR 03 for this source, per work-item (`projection_refines_full`,
    `full_source_defined`), for every module table that `envOk` accepts and every family of
    layouts with `LayoutsWf`;
  - `fidelity`: `SourceFidelity` of `ewFull fns decls …` (proved, `ewFull_fidelity`), for the
    same tables and layouts;
  - `full`: `EWCheckedSync` against `ewFull fns decls src.defn src.dl sp F Lf`, for every
    `fns decls` with `envOk fns decls = true` and every `Lf` with `LayoutsWf sp Lf`;
  - `layout_exists`: a family of layouts with `LayoutsWf` exists (the quantifier is not empty);
  - `accessLog`: `EWLogPermitted F` (`RjLLVM.Refinement.TgtLog`): from the launch to the halt,
    every entry the machine logs is `EntryPermitted`, and the faults do not change.
  With `ModuleEnv`, `StrictTV3.checkedSync_module` gives the end-to-end statement: the module's
  own tables and the layout of its own memory (`moduleLayout`, the buffers added as `rjdiff`
  adds them), and `EWCheckedSync` against `ewFull` of them.
* `checkedAsync` (ASYNC_MODEL): `ModuleEnv`, `SyncEvidence` and `AsyncEvidence`, the statement
  `EWCheckedAsync` of PR 06 (`RjLLVM.Refinement.Async`) for some body program `P` and prologue
  length `k0`: against the projected source (`projected`) and against `ewFull fns decls … Lf`
  for every `fns decls` with `envOk` and every `Lf` with `LayoutsWf` (`full`;
  `StrictTV3.checkedAsync_module` for the module's own tables and layout). `EWCheckedAsync`
  names its model assumptions and the environment model `NoExternalReleases`. The machine
  `RjLLVM.Timing.Async` is related to the asynchronous mode of lean-rj-isa
  (`RjIsa.Machine.AsyncMode`): every reachable state of the mode projects onto a reachable
  state of the machine (`EWCheckedAsync.isaProject`), so A-ASYNC, A-WAIT0 and A-END are
  theorems about the mode (`isaCovered`). A-CAPTURE, A-STORE-VIS and A-PREFETCH stay model
  assumptions (`isaAssumptions`; the mode's own assumptions R-CAPTURE, R-DATA); `Fair` is the
  hypothesis of completion only.

The boundaries that stay: the parser (`ll_source%`, `RjLLVM.LLVM.Text.parse`: the text to
`src.defn`, `src.dl`, `src.top`); the LLVM semantics of lean-nano-llvm (`initModuleExec`,
`Step`) and the ISA model of lean-rj-isa as the meaning of the two programs; the environment
assumptions of `ModelVersion.environment`; for `checkedAsync`, the model assumptions
A-CAPTURE, A-STORE-VIS, A-PREFETCH and `Fair` (completion).

## Constructors

`StrictTV3.legacy_of_checks`, `StrictTV3.sync_of_checks` and `StrictTV3.async_of_checks` take
the per-kernel checks of `ew_tv3`, `ew_checked_sync` and `ew_checked_async` (each one decided by
evaluation in a certificate) and the contract and model equations; `sync_of_checks` and
`async_of_checks` also take the module checks `moduleOkB top dl = true` (by evaluation) and
`moduleDef top dl entry = some D` (by `kernel_rfl`). `StrictTV3.async_of` takes the
`checked_async` theorems of `RjLLVM.Refinement.AsyncExamples`. The registry theorems and the
generated certificates use them.
-/

set_option maxRecDepth 100000

namespace RjLLVM.Strict

open LeanNanoLlvm LeanNanoLlvm.AST LeanNanoLlvm.Semantics
open RjLLVM.Gen RjLLVM.Gen.Target RjLLVM.Gen.Source
open RjLLVM.Refinement RjLLVM.Refinement.TV3
open RjLLVM.LLVM.Projection
open RjLLVM.CheckedModule (envOk)

/-- The source of a certificate: the IR text, and the definition of the entry, the DataLayout
and the parsed module that the trusted parser gives for it (module docstring; `ll_source%`). -/
structure Source where
  text : String
  defn : Definition
  dl : DataLayout
  top : TopLevel

/-! ## The full module of the source -/

/-- The memory and the function tables of the full module: `initModuleExec` of the parsed module
`top` (semantics configuration `.modern`, DataLayout `dl`), the module that `rjdiff` loads
(`RjLLVMDiff.loadSource`). -/
def moduleTables (top : TopLevel) (dl : DataLayout) :
    Option (MemoryState × AssocMap FunctionId Definition × AssocMap FunctionId Declaration) :=
  match initModuleExec top .modern dl with
  | .ok (mem, fns, decls, _) => some (mem, fns, decls)
  | .error _ => none

/-- The Boolean check of the module (decided by evaluation in a certificate): `initModuleExec`
accepts it, its tables pass `envOk`, and its memory has no inaccessible object. -/
def moduleOkB (top : TopLevel) (dl : DataLayout) : Bool :=
  match moduleTables top dl with
  | some (mem, fns, decls) => envOk fns decls && mem.inaccessible.isEmpty
  | none => false

/-- The definition of `entry` in the module's function table. -/
def moduleDef (top : TopLevel) (dl : DataLayout) (entry : String) : Option Definition :=
  (moduleTables top dl).bind fun (_, fns, _) => fns.get? (.name entry)

/-- **The full module of the source** (module docstring): `initModuleExec` of the parsed module
gives the memory `mem` and the tables `fns`, `decls`; the tables pass `envOk`; the definition of
the entry in `fns` is `src.defn`; no object of `mem` is inaccessible. -/
structure ModuleTables (src : Source) (entry : String) (mem : MemoryState)
    (fns : AssocMap FunctionId Definition) (decls : AssocMap FunctionId Declaration) : Prop where
  init : ∃ o, initModuleExec src.top .modern src.dl = .ok (mem, fns, decls, o)
  envOk : envOk fns decls = true
  entry : fns.get? (.name entry) = some src.defn
  inacc : mem.inaccessible = []

/-- The source's module has tables with `ModuleTables`. -/
def ModuleEnv (src : Source) (entry : String) : Prop :=
  ∃ mem fns decls, ModuleTables src entry mem fns decls

/-- The memory of the module is well-formed (`initModuleExec_wf`). -/
theorem ModuleTables.wf {src : Source} {entry : String} {mem : MemoryState}
    {fns : AssocMap FunctionId Definition} {decls : AssocMap FunctionId Declaration}
    (h : ModuleTables src entry mem fns decls) : mem.WellFormed := by
  obtain ⟨o, ho⟩ := h.init
  exact initModuleExec_wf ho

/-- The module check gives `ModuleEnv`. -/
theorem ModuleEnv.of_checks {text : String} {D : Definition} {dl : DataLayout} {top : TopLevel}
    {entry : String} (hok : moduleOkB top dl = true) (hdef : moduleDef top dl entry = some D) :
    ModuleEnv ⟨text, D, dl, top⟩ entry := by
  unfold moduleOkB moduleDef moduleTables at *
  cases hi : initModuleExec top .modern dl with
  | error e => rw [hi] at hok; cases hok
  | ok r =>
    obtain ⟨mem, fns, decls, o⟩ := r
    rw [hi] at hok hdef
    simp only [Option.bind_some, Bool.and_eq_true, List.isEmpty_iff] at hok hdef
    exact ⟨mem, fns, decls, ⟨o, hi⟩, hok.1, hdef, hok.2⟩

/-- The layouts `Lf` of the full module have well-formed memories (the hypothesis `hLwf` of
PR 03's theorems). -/
def LayoutsWf (sp : EWSpec) (Lf : (bases : Nat → BitVec 64) → Layout sp bases) : Prop :=
  ∀ bases, SrcBases sp bases → ∀ bytes, ((Lf bases).M bytes).WellFormed

/-- **PR 03, per work-item.** For every module table that `envOk` accepts and every family of
layouts with well-formed memories: the full call and the projected call have the same
behaviours, and the full call is defined. -/
structure LaneFidelity (D : Definition) (dl : DataLayout) (sp : EWSpec) : Prop where
  projection_refines_full :
    ∀ (fns : AssocMap FunctionId Definition) (decls : AssocMap FunctionId Declaration),
      (envOk : envOk fns decls = true) →
      ∀ Lf, (layoutsWf : LayoutsWf sp Lf) →
        Equiv (LaneIn.ok sp) (fullBeh fns decls D dl sp Lf) (projBeh D dl sp)
  full_source_defined :
    ∀ (fns : AssocMap FunctionId Definition) (decls : AssocMap FunctionId Declaration),
      (envOk : envOk fns decls = true) →
      ∀ Lf, (layoutsWf : LayoutsWf sp Lf) →
        SourceDefined (LaneIn.ok sp) (fullBeh fns decls D dl sp Lf)

/-- **The checked-sync evidence** (module docstring). -/
structure SyncEvidence (D : Definition) (dl : DataLayout) (B : ByteArray) (name : String)
    (sp : EWSpec) {body : Array (BitVec 32)} (F : ObjFacts B name sp.params body) : Prop where
  projected : EWCheckedSync D dl B name sp F (ewSrc D dl sp F).beh
  lane : LaneFidelity D dl sp
  fidelity : ∀ (fns : AssocMap FunctionId Definition) (decls : AssocMap FunctionId Declaration),
    (envOk : envOk fns decls = true) → ∀ Lf, (layoutsWf : LayoutsWf sp Lf) →
      SourceFidelity (ewC sp) (ewSrc D dl sp F).beh (ewFull fns decls D dl sp F Lf)
  full : ∀ (fns : AssocMap FunctionId Definition) (decls : AssocMap FunctionId Declaration),
    (envOk : envOk fns decls = true) → ∀ Lf, (layoutsWf : LayoutsWf sp Lf) →
      EWCheckedSync D dl B name sp F (ewFull fns decls D dl sp F Lf)
  layout_exists : ∃ Lf, LayoutsWf sp Lf
  accessLog : EWLogPermitted F

/-- **The asynchronous evidence** of an elementwise kernel (PR 06): `EWCheckedAsync` against
the projected source, and against the full module `ewFull fns decls D dl sp F Lf` for every
module table that `envOk` accepts and every family of layouts with well-formed memories. -/
structure AsyncEvidence (D : Definition) (dl : DataLayout) (B : ByteArray) (name : String)
    (sp : EWSpec) {body : Array (BitVec 32)} (F : ObjFacts B name sp.params body) : Prop where
  projected : ∃ P k0, Async.EWCheckedAsync D dl B name sp F (ewSrc D dl sp F).beh P k0
  full : ∀ (fns : AssocMap FunctionId Definition) (decls : AssocMap FunctionId Declaration),
    (envOk : envOk fns decls = true) → ∀ Lf, (layoutsWf : LayoutsWf sp Lf) →
      ∃ P k0, Async.EWCheckedAsync D dl B name sp F (ewFull fns decls D dl sp F Lf) P k0

/-- The source binding of every profile: the analysis gives `sp`, and the contract is the
canonical descriptor of `sp` and of the source accesses. -/
structure Bound (src : Source) (entry : String) (c : ContractDesc) (sp : EWSpec) : Prop where
  spec : srcAnalyze src.defn src.dl = some sp
  contract : ∃ accs, srcAccesses src.defn sp = some accs ∧
    c = ContractDesc.ofSpec entry sp.params accs

/-- **The claim of each profile** (module docstring). -/
def Claim (src : Source) (B : ByteArray) (entry : String) (c : ContractDesc) : Profile → Prop
  | .legacySync => ∃ sp, Bound src entry c sp ∧
      ∃ body, ∃ F : ObjFacts B entry sp.params body, EWTV3 src.defn src.dl B entry sp F
  | .checkedSync => ∃ sp, Bound src entry c sp ∧ ModuleEnv src entry ∧
      ∃ body, ∃ F : ObjFacts B entry sp.params body, SyncEvidence src.defn src.dl B entry sp F
  | .checkedAsync => ∃ sp, Bound src entry c sp ∧ ModuleEnv src entry ∧
      ∃ body, ∃ F : ObjFacts B entry sp.params body,
        SyncEvidence src.defn src.dl B entry sp F ∧ AsyncEvidence src.defn src.dl B entry sp F

/-- **The certificate type** (module docstring). -/
structure StrictTV3 (src : Source) (hsaco : ByteArray) (entry : String) (contract : ContractDesc)
    (profile : Profile) (model : ModelVersion) : Prop where
  model_current : model = ModelVersion.current
  claim : Claim src hsaco entry contract profile

/-! ## Constructors -/

variable {text : String} {D : Definition} {dl : DataLayout} {top : TopLevel} {B : ByteArray}
  {name : String} {c : ContractDesc} {m : ModelVersion} {sp : EWSpec}
  {body : Array (BitVec 32)} {r : TgtResult}

/-- The binding of the source and the contract from the analysis and the descriptor check. -/
theorem Bound.of_checks (hsrc : srcAnalyze D dl = some sp)
    (hc : (srcAccesses D sp).map (ContractDesc.ofSpec name sp.params) = some c) :
    Bound ⟨text, D, dl, top⟩ name c sp := by
  refine ⟨hsrc, ?_⟩
  cases h : srcAccesses D sp with
  | none => simp [h] at hc
  | some accs =>
    simp only [h, Option.map_some, Option.some.injEq] at hc
    exact ⟨accs, rfl, hc.symm⟩

/-- PR 03's theorems for an analysed source. -/
theorem LaneFidelity.of_analyze (hsrc : srcAnalyze D dl = some sp) : LaneFidelity D dl sp where
  projection_refines_full _ _ henv Lf hL :=
    RjLLVM.LLVM.Projection.projection_refines_full hsrc henv Lf hL
  full_source_defined _ _ henv Lf hL :=
    (RjLLVM.LLVM.Projection.full_source_defined hsrc henv Lf hL).1

/-- **The checked-sync evidence** from the per-kernel checks of `ew_checked_sync`. -/
theorem SyncEvidence.of_checks (hsrc : srcAnalyze D dl = some sp)
    (F : ObjFacts B name sp.params body) (htgt : tgtAnalyze sp.params body = some r)
    (hfacts : ∀ b, BodyFacts b body 0 r.prog) (hjoin : rnormE sp.expr = rnormE r.expr)
    (hout : r.out = sp.out) (hwf : sp.wf = true) (hkr : r.kargRead ≤ 4096)
    (hloads : ∀ k ∈ r.loads, isPtrAt sp.params k = true ∧ k ≠ sp.out)
    (hlen : sp.params.length ≤ 2 ^ 20) : SyncEvidence D dl B name sp F := by
  have hwf' : isPtrAt sp.params sp.out = true ∧ sp.expr.wf sp.params = true := by
    simpa [EWSpec.wf] using hwf
  have h : EWTV3 D dl B name sp F := ew_tv3 hsrc F (ew_kernel htgt hfacts) hjoin hout hwf hkr
    (fun k hk => (hloads k hk).1) hlen
  exact {
    projected := ew_checked_sync hsrc F htgt hfacts hjoin hout hwf hkr hloads hlen
      ⟨Refines.refl _ _, h.src_defined hwf'.1⟩
    lane := LaneFidelity.of_analyze hsrc
    fidelity := fun _ _ henv _ hL => ewFull_fidelity hsrc henv hL
    full := fun _ _ henv _ hL => ew_checked_sync hsrc F htgt hfacts hjoin hout hwf hkr hloads hlen
      (ewFull_fidelity hsrc henv hL)
    layout_exists := RjLLVM.Refinement.TV3.layout_exists hwf'.1
    accessLog := EWLogPermitted.of_ewtv3 h hwf'.1 htgt hfacts hkr hloads hout }

/-- **A `legacySync` certificate** from the checks of `ew_tv3`, the source accesses, and the
contract and model equations. -/
theorem StrictTV3.legacy_of_checks (hsrc : srcAnalyze D dl = some sp)
    (hc : (srcAccesses D sp).map (ContractDesc.ofSpec name sp.params) = some c)
    (hm : m = ModelVersion.current) (F : ObjFacts B name sp.params body)
    (htgt : tgtAnalyze sp.params body = some r) (hfacts : ∀ b, BodyFacts b body 0 r.prog)
    (hjoin : rnormE sp.expr = rnormE r.expr) (hout : r.out = sp.out) (hwf : sp.wf = true)
    (hkr : r.kargRead ≤ 4096) (hloads : ∀ k ∈ r.loads, isPtrAt sp.params k = true)
    (hlen : sp.params.length ≤ 2 ^ 20) :
    StrictTV3 ⟨text, D, dl, top⟩ B name c .legacySync m where
  model_current := hm
  claim := ⟨sp, Bound.of_checks hsrc hc, body, F,
    ew_tv3 hsrc F (ew_kernel htgt hfacts) hjoin hout hwf hkr hloads hlen⟩

/-- **A `checkedSync` certificate** from the checks of `ew_checked_sync`, the source accesses,
and the contract and model equations. -/
theorem StrictTV3.sync_of_checks (hsrc : srcAnalyze D dl = some sp)
    (hc : (srcAccesses D sp).map (ContractDesc.ofSpec name sp.params) = some c)
    (hm : m = ModelVersion.current) (hmod : moduleOkB top dl = true)
    (hdef : moduleDef top dl name = some D) (F : ObjFacts B name sp.params body)
    (htgt : tgtAnalyze sp.params body = some r) (hfacts : ∀ b, BodyFacts b body 0 r.prog)
    (hjoin : rnormE sp.expr = rnormE r.expr) (hout : r.out = sp.out) (hwf : sp.wf = true)
    (hkr : r.kargRead ≤ 4096) (hloads : ∀ k ∈ r.loads, isPtrAt sp.params k = true ∧ k ≠ sp.out)
    (hlen : sp.params.length ≤ 2 ^ 20) :
    StrictTV3 ⟨text, D, dl, top⟩ B name c .checkedSync m where
  model_current := hm
  claim := ⟨sp, Bound.of_checks hsrc hc, ModuleEnv.of_checks hmod hdef, body, F,
    SyncEvidence.of_checks hsrc F htgt hfacts hjoin hout hwf hkr hloads hlen⟩

/-- **A `checkedAsync` certificate** from the module check, the `checkedSync` evidence and a
family of `EWCheckedAsync` theorems, one for each full-module behaviour that satisfies
`SourceFidelity` (the form of `RjLLVM.Refinement.Async.Examples.*.checked_async`), with the
`EWTV3` instance for the projected source. The family is used at the projected source and at
`ewFull fns decls D dl sp F Lf`, whose `SourceFidelity` is `ewFull_fidelity`. -/
theorem StrictTV3.async_of (hsrc : srcAnalyze D dl = some sp)
    (hc : (srcAccesses D sp).map (ContractDesc.ofSpec name sp.params) = some c)
    (hm : m = ModelVersion.current) (hmod : moduleOkB top dl = true)
    (hdef : moduleDef top dl name = some D) (F : ObjFacts B name sp.params body)
    (hs : SyncEvidence D dl B name sp F) (h3 : EWTV3 D dl B name sp F)
    (hptr : isPtrAt sp.params sp.out = true) {P : List TI} {k0 : Nat}
    (ha : ∀ Full : Beh EWIn (Refinement.Result Obs),
      SourceFidelity (ewC sp) (ewSrc D dl sp F).beh Full →
        Async.EWCheckedAsync D dl B name sp F Full P k0) :
    StrictTV3 ⟨text, D, dl, top⟩ B name c .checkedAsync m where
  model_current := hm
  claim := ⟨sp, Bound.of_checks hsrc hc, ModuleEnv.of_checks hmod hdef, body, F, hs,
    ⟨⟨P, k0, ha _ ⟨Refines.refl _ _, h3.src_defined hptr⟩⟩,
      fun _ _ henv _ hL => ⟨P, k0, ha _ (ewFull_fidelity hsrc henv hL)⟩⟩⟩

/-- **A `checkedAsync` certificate** from the checks of `ew_checked_sync` and the Boolean timing
check `asyncOkB` of the kernel text (`ew_checked_async`). -/
theorem StrictTV3.async_of_checks (hsrc : srcAnalyze D dl = some sp)
    (hc : (srcAccesses D sp).map (ContractDesc.ofSpec name sp.params) = some c)
    (hm : m = ModelVersion.current) (hmod : moduleOkB top dl = true)
    (hdef : moduleDef top dl name = some D) (F : ObjFacts B name sp.params body)
    (htgt : tgtAnalyze sp.params body = some r) (hfacts : ∀ b, BodyFacts b body 0 r.prog)
    (hjoin : rnormE sp.expr = rnormE r.expr) (hout : r.out = sp.out) (hwf : sp.wf = true)
    (hkr : r.kargRead ≤ 4096) (hloads : ∀ k ∈ r.loads, isPtrAt sp.params k = true ∧ k ≠ sp.out)
    (hlen : sp.params.length ≤ 2 ^ 20) {k0 : Nat}
    (hck : RjLLVM.Timing.Async.asyncOkB (ewText body) k0 r.prog = true) :
    StrictTV3 ⟨text, D, dl, top⟩ B name c .checkedAsync m := by
  have hwf' : isPtrAt sp.params sp.out = true ∧ sp.expr.wf sp.params = true := by
    simpa [EWSpec.wf] using hwf
  have h3 : EWTV3 D dl B name sp F := ew_tv3 hsrc F (ew_kernel htgt hfacts) hjoin hout hwf hkr
    (fun k hk => (hloads k hk).1) hlen
  exact StrictTV3.async_of hsrc hc hm hmod hdef F
    (SyncEvidence.of_checks hsrc F htgt hfacts hjoin hout hwf hkr hloads hlen) h3 hwf'.1
    (fun _ hF => Async.ew_checked_async
      (ew_checked_sync hsrc F htgt hfacts hjoin hout hwf hkr hloads hlen hF) h3 hwf'.1 htgt
      hfacts hkr hloads hout hck)

/-! ## Elementary facts -/

/-- A certificate is about the model of this library. -/
theorem StrictTV3.model_eq {src : Source} {p : Profile} (h : StrictTV3 src B name c p m) :
    m = ModelVersion.current :=
  h.model_current

/-- A `checkedSync` certificate gives `EWCheckedSync` against the projected source, with no
hypothesis. -/
theorem StrictTV3.checkedSync_projected {src : Source}
    (h : StrictTV3 src B name c .checkedSync m) :
    ∃ sp body, ∃ F : ObjFacts B name sp.params body,
      EWCheckedSync src.defn src.dl B name sp F (ewSrc src.defn src.dl sp F).beh := by
  obtain ⟨-, sp, -, -, body, F, hs⟩ := h
  exact ⟨sp, body, F, hs.projected⟩

/-- The module layout of the module memory has well-formed memories (`moduleLayout_wf`). -/
theorem ModuleTables.layoutsWf {src : Source} {entry : String} {mem : MemoryState}
    {fns : AssocMap FunctionId Definition} {decls : AssocMap FunctionId Declaration}
    (ht : ModuleTables src entry mem fns decls) (hout : isPtrAt sp.params sp.out = true) :
    LayoutsWf sp (moduleLayout mem ht.wf ht.inacc hout) :=
  moduleLayout_wf ht.wf ht.inacc hout

/-- **A `checkedSync` certificate against the full module of its source, end to end.** The
module's own tables (`initModuleExec` of the parsed module, `ModuleTables`) and its own layout
(`moduleLayout`, the buffers added to the module memory as `rjdiff` adds them): the checked-sync
statement against the kernel-level behaviour of the full module, with no hypothesis. -/
theorem StrictTV3.checkedSync_module {src : Source} (h : StrictTV3 src B name c .checkedSync m) :
    ∃ sp mem fns decls, ∃ ht : ModuleTables src name mem fns decls,
      ∃ hout : isPtrAt sp.params sp.out = true, ∃ body, ∃ F : ObjFacts B name sp.params body,
        EWCheckedSync src.defn src.dl B name sp F
          (ewFull fns decls src.defn src.dl sp F (moduleLayout mem ht.wf ht.inacc hout)) := by
  obtain ⟨-, sp, hb, ⟨mem, fns, decls, ht⟩, body, F, hs⟩ := h
  have hout := out_ptr_of_analyze hb.spec
  exact ⟨sp, mem, fns, decls, ht, hout, body, F,
    hs.full fns decls ht.envOk _ (ht.layoutsWf hout)⟩

/-- **A `checkedAsync` certificate against the full module of its source, end to end** (as
`checkedSync_module`, with `EWCheckedAsync`). -/
theorem StrictTV3.checkedAsync_module {src : Source}
    (h : StrictTV3 src B name c .checkedAsync m) :
    ∃ sp mem fns decls, ∃ ht : ModuleTables src name mem fns decls,
      ∃ hout : isPtrAt sp.params sp.out = true, ∃ body, ∃ F : ObjFacts B name sp.params body,
        ∃ P k0, Async.EWCheckedAsync src.defn src.dl B name sp F
          (ewFull fns decls src.defn src.dl sp F (moduleLayout mem ht.wf ht.inacc hout)) P k0 := by
  obtain ⟨-, sp, hb, ⟨mem, fns, decls, ht⟩, body, F, -, ha⟩ := h
  have hout := out_ptr_of_analyze hb.spec
  exact ⟨sp, mem, fns, decls, ht, hout, body, F,
    ha.full fns decls ht.envOk _ (ht.layoutsWf hout)⟩

end RjLLVM.Strict

/-! ## `ll_source%` -/

namespace RjLLVM.Strict.SourceElab

open Lean Elab Term Meta

/-- `ll_source% src "k"`: the `RjLLVM.Strict.Source` of the `String` constant `src` and the
entry `@k`. It stops with an error if the source gate (`RjLLVM.SourceGate.findings`) finds
something or the checked module (`RjLLVM.CheckedModule.check`) rejects the text. -/
elab "ll_source% " c:ident fn:str : term => do
  let n ← realizeGlobalConstNoOverloadWithInfo c
  let text ← RjLLVM.LLVM.Text.stringConstValue n
  let fs := RjLLVM.SourceGate.findings text
  unless fs.isEmpty do
    throwError "ll_source%: the source gate rejects {n}: {"; ".intercalate (fs.map (·.describe))}"
  match RjLLVM.CheckedModule.check text fn.getString with
  | .ok _ => pure ()
  | .error r => throwError "ll_source%: the checked module rejects {n}: {r.msg}"
  let d ← RjLLVM.LLVM.Text.definitionOf n fn.getString
  let pm ← RjLLVM.LLVM.Text.parse n
  return mkApp4 (mkConst ``RjLLVM.Strict.Source.mk) (mkConst n) (toExpr d) (toExpr pm.dataLayout)
    (toExpr pm.topLevel)

/-- `ll_top_of% src`: the parsed module of the `String` constant `src` (its top-level entities),
the input of `initModuleExec`; the field `top` of `ll_source%`. -/
elab "ll_top_of% " c:ident : term => do
  let n ← realizeGlobalConstNoOverloadWithInfo c
  return toExpr (← RjLLVM.LLVM.Text.parse n).topLevel

end RjLLVM.Strict.SourceElab
