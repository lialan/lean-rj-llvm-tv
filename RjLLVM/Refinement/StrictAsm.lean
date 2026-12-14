-- SPDX-License-Identifier: MIT
import RjLLVM.Refinement.StrictTV3
import RjLLVM.Refinement.TgtLog
import RjLLVM.Gen.Entry

/-!
# `StrictAsm`: the certificate type from LLVM IR to the instruction words

`StrictAsm src code entry contract profile model` is the type of the theorems that `rjtv prove`
issues on the assembly path. It is the type `RjLLVM.Strict.StrictTV3` without the code object:
the claim is about the instruction words `code` (the common prologue, the kernel body,
`s_endpgm`: `RjLLVM.Gen.ewText body`), not about ELF bytes. The ELF encoding, the loader and the
kernel descriptor are not in the proof.

## The trusted entry assumption

The claim holds for every machine state that meets the entry assumption
`RjLLVM.Gen.AbiEntry code ps bases bufs args b st` (`RjLLVM.Gen.Entry`): the state at the kernel
entry that the AMDGPU ABI and the loader promise (the PC at the code, the code words in memory,
`s[0:1]` the kernarg address, the kernarg bytes, `v0`, EXEC, MODE, the wait counters, `ReadyOn`,
`Idle`, `Scripted`, the buffer bytes and their permissions). That a real loader gives such a
state is a **trusted component**. Two theorems make the assumption safe to use:

* it is satisfiable for every input of the contract (`RjLLVM.Gen.abiEntry_sat`; the claim states
  it as `EntrySat`), so the claim is not vacuous;
* the ELF path is a special case: the launched state of every code object with `ObjFacts` meets
  it (`RjLLVM.Gen.abiEntry_of_launched`, `RjLLVM.Gen.ew_launch_abiEntry`).

## The indices

* `src : Source`: the IR text, the entry definition, the DataLayout and the parsed module (as
  for `StrictTV3`; `ll_source%`).
* `code : Array (BitVec 32)`: the instruction words, word for word. `rjtv prove` gets them from
  `kernel.s` with the pinned `llvm-mc`, or from the `.text` section of a code object; both are
  outside the proof.
* `entry`, `contract`, `profile`, `model`: as for `StrictTV3`.

## The full module

As for `StrictTV3` (`RjLLVM.Refinement.StrictTV3`, "The full module"): `ModuleEnv src entry`
(`ModuleTables`, checked by evaluation in the kernel, `ModuleEnv.of_checks`) says that
`initModuleExec` of the parsed module `src.top` gives a memory `mem` and tables `fns`, `decls`
that pass `envOk`, that the definition of `entry` in `fns` is `src.defn`, and that no object of
`mem` is inaccessible. `ewFullAt fns decls D dl sp init Lf` (`RjLLVM.Refinement.FullModule`) is
the kernel-level behaviour of the full module with the bytes of the entry states `init` outside
the buffers: the image of `ewSrcAt D dl sp init`, as `ewFull … F Lf` is the image of
`ewSrc D dl sp F`. `ewFullAt_fidelity` proves
`SourceFidelity (ewC sp) (ewSrcAt D dl sp init).beh (ewFullAt …)` for every `fns decls` with
`envOk` and every `Lf` with `LayoutsWf`.

## The claim of each profile (`AsmClaim`)

Every profile has `Bound` (the source analysis gives `sp`; the contract is the canonical
descriptor), `code = ewText body` for some `body`, and `EntrySat`. `checkedSync` and
`checkedAsync` also have `ModuleEnv src entry`. Then, for every family of entry states `init`
and code addresses `eb` that meets `AbiEntry` on every input of the contract (`EntryOn`):

* `legacySync`: `RjLLVM.Gen.EWTV3E` (for every input of the contract and every state that meets
  the entry assumption: the projected source, the synchronous ISA model, equal outputs, frame).
* `checkedSync`: `AsmSyncEvidence`:
  - `projected`: `AsmSync` against the projected source `ewSrcAt D dl sp init`;
  - `lane`: the per-work-item theorems of PR 03 (`LaneFidelity`);
  - `fidelity`: `SourceFidelity` of `ewFullAt fns decls …` (proved, `ewFullAt_fidelity`), for
    every `fns decls` with `envOk` and every `Lf` with `LayoutsWf`;
  - `full`: `AsmSync` against `ewFullAt fns decls src.defn src.dl sp init Lf`, for the same
    tables and layouts;
  - `layout_exists`: a family of layouts with `LayoutsWf` exists.
  `AsmSync` is `EWCheckedSyncAt` (the content of `EWCheckedSync` without the launch: `Strict`
  with the refinement over the common observation and the completion of every target run, the
  access permissions of every instruction, the environment model) and `log`: the access log of
  every run to the halt has only permitted entries and no new fault (`TV3At.log_permitted`, the
  content of `EWTV3.log_permitted`). There is no hypothesis `SourceFidelity` in the claim.
* `checkedAsync`: `AsmSyncEvidence` and `AsmAsyncEvidence`: `EWCheckedAsyncAt` against the
  projected source and against `ewFullAt fns decls … Lf` for every `fns decls` with `envOk` and
  every `Lf` with `LayoutsWf`. `EWCheckedAsyncAt` relates the machine `RjLLVM.Timing.Async` to
  the asynchronous mode of lean-rj-isa (`RjIsa.Machine.AsyncMode`): every reachable state of the
  mode projects onto a reachable state of the machine (`isaProject`), so A-ASYNC, A-WAIT0 and
  A-END are theorems about the mode (`isaCovered`); A-CAPTURE, A-STORE-VIS and A-PREFETCH stay
  model assumptions (`isaAssumptions`; the mode's R-CAPTURE, R-DATA); `Fair` is the hypothesis
  of completion only.

With `ModuleEnv`, `StrictAsm.checkedSync_module` and `StrictAsm.checkedAsync_module` give the
end-to-end statement: the module's own tables and the layout of its own memory
(`moduleLayout`), and `AsmSync` (or `EWCheckedAsyncAt`) against `ewFullAt` of them.

A family of states is the same as a state for each input: the claim holds for every input of
the contract and every machine state that meets the entry assumption.

## Constructors

`StrictAsm.legacy_of_checks`, `StrictAsm.sync_of_checks` and `StrictAsm.async_of_checks` take
the per-kernel checks of `ew_tv3_entry` (the source analysis, the body analysis and facts, the
join), the contract and model equations, `code = ewText body` and the size bounds of
`abiEntry_sat`; `sync_of_checks` and `async_of_checks` also take the module checks
`moduleOkB top dl = true` (by evaluation) and `moduleDef top dl entry = some D` (by
`kernel_rfl`), as `StrictTV3.sync_of_checks` does. They use `ew_tv3_entry`,
`EWCheckedSyncAt.of_tv3At`, `TV3At.log_permitted`, `ew_checked_async_at` and
`ewFullAt_fidelity`, the theorems of the ELF path without the launch step.
-/

set_option maxRecDepth 100000

namespace RjLLVM.Strict

open LeanNanoLlvm LeanNanoLlvm.AST LeanNanoLlvm.Semantics
open RjIsa RjIsa.Machine RjIsa.Exec RjIsa.Logic RjIsa.Logic.Cdna5
open RjIsa.Logic.Cdna5.Lift (mstep noExit)
open RjIsa.Verify.AccessLog (key)
open RjLLVM.Gen RjLLVM.Gen.Target RjLLVM.Gen.Source
open RjLLVM.Refinement RjLLVM.Refinement.TV3
open RjLLVM.CheckedModule (envOk)

set_option warn.classDefReducibility false
attribute [local instance high] RjLLVM.ISA.fillRegs

set_option hygiene false in
local notation "cfg" => @WaveConfig.gfx1250R RjLLVM.ISA.fillRegs

/-! ## The entry assumption on the contract -/

/-- The family of entry states `init` (code addresses `eb`) meets the entry assumption for the
words `code` on every input of the contract of `sp`. -/
def EntryOn (code : Array (BitVec 32)) (sp : EWSpec) (eb : EWIn → Nat)
    (init : EWIn → Isa.cdna5.State cfg) : Prop :=
  ∀ i, ewC sp i → AbiEntry code sp.params i.bases i.bufs i.args (eb i) (init i)

/-- **Non-vacuity**: on every input of the contract, some machine state meets the entry
assumption for the words `code`. -/
def EntrySat (code : Array (BitVec 32)) (sp : EWSpec) : Prop :=
  ∀ i, ewC sp i → ∃ b st, AbiEntry code sp.params i.bases i.bufs i.args b st

/-- `EntrySat` from the size bounds of `abiEntry_sat`. -/
theorem entrySat_of_bounds {code : Array (BitVec 32)} {sp : EWSpec}
    (hcs : 4 * code.size + 128 ≤ ewCodeEnd - ewCodeBase) (hks : kargSize sp.params ≤ 4096) :
    EntrySat code sp :=
  fun i hi => abiEntry_sat hcs hks hi i.bufs i.args

/-! ## The level-1 content -/

/-- **The level-1 claim at the entry states** (module docstring): `EWCheckedSyncAt` and the
permitted access log. -/
structure AsmSync (D : Definition) (dl : DataLayout) (sp : EWSpec) (body : Array (BitVec 32))
    (eb : EWIn → Nat) (init : EWIn → Isa.cdna5.State cfg) (Full : Beh EWIn (Result TV3.Obs)) :
    Prop where
  checked : EWCheckedSyncAt D dl sp body eb init Full
  log : ∀ i, ewC sp i → ∀ inp : Inputs, NoExternalReleases inp →
    ∃ v, Reach (mstep cfg Table.forms5 inp) noExit (init i) (.halt v) ∧
      (∀ o, Reach (mstep cfg Table.forms5 inp) noExit (init i) o → o.Done → o = .halt v) ∧
      ∃ es : List RjIsa.Mem.Access,
        v.cu.mem.vm.log = (init i).cu.mem.vm.log ++ es.toArray ∧
        v.cu.mem.vm.faults = (init i).cu.mem.vm.faults ∧
        ∀ e ∈ es, EntryPermitted sp.params i.bases sp.out (key e)

/-- **The checked-sync evidence at the entry states** (module docstring): `AsmSync` against the
projected source, PR 03's per-work-item theorems, the proved `SourceFidelity` of the full
module `ewFullAt`, `AsmSync` against `ewFullAt fns decls …` for every module table that `envOk`
accepts and every family of layouts with `LayoutsWf`, and a family of such layouts. -/
structure AsmSyncEvidence (D : Definition) (dl : DataLayout) (sp : EWSpec)
    (body : Array (BitVec 32)) (eb : EWIn → Nat) (init : EWIn → Isa.cdna5.State cfg) : Prop where
  projected : AsmSync D dl sp body eb init (ewSrcAt D dl sp init).beh
  lane : LaneFidelity D dl sp
  fidelity : ∀ (fns : AssocMap FunctionId Definition) (decls : AssocMap FunctionId Declaration),
    (envOk : envOk fns decls = true) → ∀ Lf, (layoutsWf : LayoutsWf sp Lf) →
      SourceFidelity (ewC sp) (ewSrcAt D dl sp init).beh (ewFullAt fns decls D dl sp init Lf)
  full : ∀ (fns : AssocMap FunctionId Definition) (decls : AssocMap FunctionId Declaration),
    (envOk : envOk fns decls = true) → ∀ Lf, (layoutsWf : LayoutsWf sp Lf) →
      AsmSync D dl sp body eb init (ewFullAt fns decls D dl sp init Lf)
  layout_exists : ∃ Lf, LayoutsWf sp Lf

/-- **The asynchronous evidence at the entry states**: `EWCheckedAsyncAt` against the projected
source, and against the full module `ewFullAt fns decls D dl sp init Lf` for every module table
that `envOk` accepts and every family of layouts with `LayoutsWf`. -/
structure AsmAsyncEvidence (D : Definition) (dl : DataLayout) (sp : EWSpec)
    (body : Array (BitVec 32)) (eb : EWIn → Nat) (init : EWIn → Isa.cdna5.State cfg) : Prop where
  projected : ∃ P k0, Async.EWCheckedAsyncAt D dl sp body eb init (ewSrcAt D dl sp init).beh P k0
  full : ∀ (fns : AssocMap FunctionId Definition) (decls : AssocMap FunctionId Declaration),
    (envOk : envOk fns decls = true) → ∀ Lf, (layoutsWf : LayoutsWf sp Lf) →
      ∃ P k0, Async.EWCheckedAsyncAt D dl sp body eb init (ewFullAt fns decls D dl sp init Lf) P k0

/-- **The claim of each profile** (module docstring). -/
def AsmClaim (src : Source) (code : Array (BitVec 32)) (entry : String) (c : ContractDesc) :
    Profile → Prop
  | .legacySync => ∃ sp, Bound src entry c sp ∧ ∃ body, code = ewText body ∧
      EntrySat code sp ∧ EWTV3E src.defn src.dl sp body
  | .checkedSync => ∃ sp, Bound src entry c sp ∧ ModuleEnv src entry ∧
      ∃ body, code = ewText body ∧ EntrySat code sp ∧ ∀ eb init, EntryOn code sp eb init →
        AsmSyncEvidence src.defn src.dl sp body eb init
  | .checkedAsync => ∃ sp, Bound src entry c sp ∧ ModuleEnv src entry ∧
      ∃ body, code = ewText body ∧ EntrySat code sp ∧ ∀ eb init, EntryOn code sp eb init →
        AsmSyncEvidence src.defn src.dl sp body eb init ∧
          AsmAsyncEvidence src.defn src.dl sp body eb init

/-- **The certificate type of the assembly path** (module docstring). -/
structure StrictAsm (src : Source) (code : Array (BitVec 32)) (entry : String)
    (contract : ContractDesc) (profile : Profile) (model : ModelVersion) : Prop where
  model_current : model = ModelVersion.current
  claim : AsmClaim src code entry contract profile

/-! ## Constructors -/

variable {text : String} {D : Definition} {dl : DataLayout} {top : TopLevel} {name : String}
  {c : ContractDesc} {m : ModelVersion} {sp : EWSpec}
  {code body : Array (BitVec 32)} {r : TgtResult}

/-- **`AsmSync`** from the `TV3At` instance, the entry assumption on the contract, the target
analysis facts and the bundle of PR 03. -/
theorem AsmSync.of_tv3At {eb : EWIn → Nat} {init : EWIn → Isa.cdna5.State cfg}
    (h : TV3At D dl sp init) (hE : EntryOn (ewText body) sp eb init)
    (hptr : isPtrAt sp.params sp.out = true)
    (htgt : tgtAnalyze sp.params body = some r) (hfacts : ∀ b, BodyFacts b body 0 r.prog)
    (hkr : r.kargRead ≤ 4096) (hloads : ∀ k ∈ r.loads, isPtrAt sp.params k = true ∧ k ≠ sp.out)
    (hout : r.out = sp.out) {Full : Beh EWIn (Refinement.Result TV3.Obs)}
    (hF : SourceFidelity (ewC sp) (ewSrcAt D dl sp init).beh Full) :
    AsmSync D dl sp body eb init Full where
  checked := EWCheckedSyncAt.of_tv3At h hE hptr htgt hfacts hkr hloads hout hF
  log := h.log_permitted hE hptr htgt hfacts hkr hloads hout

/-- **The checked-sync evidence at the entry states** from the per-kernel checks. -/
theorem AsmSyncEvidence.of_checks (hsrc : srcAnalyze D dl = some sp)
    (htgt : tgtAnalyze sp.params body = some r) (hfacts : ∀ b, BodyFacts b body 0 r.prog)
    (hjoin : rnormE sp.expr = rnormE r.expr) (hout : r.out = sp.out) (hwf : sp.wf = true)
    (hkr : r.kargRead ≤ 4096) (hloads : ∀ k ∈ r.loads, isPtrAt sp.params k = true ∧ k ≠ sp.out)
    (hlen : sp.params.length ≤ 2 ^ 20) {eb : EWIn → Nat} {init : EWIn → Isa.cdna5.State cfg}
    (hE : EntryOn (ewText body) sp eb init) : AsmSyncEvidence D dl sp body eb init := by
  have hwf' : isPtrAt sp.params sp.out = true ∧ sp.expr.wf sp.params = true := by
    simpa [EWSpec.wf] using hwf
  have h : TV3At D dl sp init := (ew_tv3_entry hsrc (ew_kernel htgt hfacts) hjoin hout hwf hkr
    (fun k hk => (hloads k hk).1) hlen).toAt hE
  exact {
    projected := AsmSync.of_tv3At h hE hwf'.1 htgt hfacts hkr hloads hout
      ⟨Refines.refl _ _, h.src_defined hwf'.1⟩
    lane := LaneFidelity.of_analyze hsrc
    fidelity := fun _ _ henv _ hL => ewFullAt_fidelity hsrc henv hL
    full := fun _ _ henv _ hL => AsmSync.of_tv3At h hE hwf'.1 htgt hfacts hkr hloads hout
      (ewFullAt_fidelity hsrc henv hL)
    layout_exists := RjLLVM.Refinement.TV3.layout_exists hwf'.1 }

/-- **A `legacySync` certificate of the assembly path** from the checks of `ew_tv3_entry`. -/
theorem StrictAsm.legacy_of_checks (hsrc : srcAnalyze D dl = some sp)
    (hc : (srcAccesses D sp).map (ContractDesc.ofSpec name sp.params) = some c)
    (hm : m = ModelVersion.current) (hcode : code = ewText body)
    (hcs : 4 * code.size + 128 ≤ ewCodeEnd - ewCodeBase) (hks : kargSize sp.params ≤ 4096)
    (htgt : tgtAnalyze sp.params body = some r) (hfacts : ∀ b, BodyFacts b body 0 r.prog)
    (hjoin : rnormE sp.expr = rnormE r.expr) (hout : r.out = sp.out) (hwf : sp.wf = true)
    (hkr : r.kargRead ≤ 4096) (hloads : ∀ k ∈ r.loads, isPtrAt sp.params k = true)
    (hlen : sp.params.length ≤ 2 ^ 20) :
    StrictAsm ⟨text, D, dl, top⟩ code name c .legacySync m where
  model_current := hm
  claim := ⟨sp, Bound.of_checks hsrc hc, body, hcode, entrySat_of_bounds hcs hks,
    ew_tv3_entry hsrc (ew_kernel htgt hfacts) hjoin hout hwf hkr hloads hlen⟩

/-- **A `checkedSync` certificate of the assembly path** from the checks of `ew_tv3_entry`, the
contract permission of the loads, the source accesses, the module checks (`moduleOkB`,
`moduleDef`), and the contract and model equations. -/
theorem StrictAsm.sync_of_checks (hsrc : srcAnalyze D dl = some sp)
    (hc : (srcAccesses D sp).map (ContractDesc.ofSpec name sp.params) = some c)
    (hm : m = ModelVersion.current) (hmod : moduleOkB top dl = true)
    (hdef : moduleDef top dl name = some D) (hcode : code = ewText body)
    (hcs : 4 * code.size + 128 ≤ ewCodeEnd - ewCodeBase) (hks : kargSize sp.params ≤ 4096)
    (htgt : tgtAnalyze sp.params body = some r) (hfacts : ∀ b, BodyFacts b body 0 r.prog)
    (hjoin : rnormE sp.expr = rnormE r.expr) (hout : r.out = sp.out) (hwf : sp.wf = true)
    (hkr : r.kargRead ≤ 4096) (hloads : ∀ k ∈ r.loads, isPtrAt sp.params k = true ∧ k ≠ sp.out)
    (hlen : sp.params.length ≤ 2 ^ 20) :
    StrictAsm ⟨text, D, dl, top⟩ code name c .checkedSync m where
  model_current := hm
  claim := ⟨sp, Bound.of_checks hsrc hc, ModuleEnv.of_checks hmod hdef, body, hcode,
    entrySat_of_bounds hcs hks,
    fun _ _ hE => AsmSyncEvidence.of_checks hsrc htgt hfacts hjoin hout hwf hkr hloads hlen
      (hcode ▸ hE)⟩

/-- **A `checkedAsync` certificate of the assembly path** from the checks of `sync_of_checks`
and the Boolean timing check `asyncOkB` of the kernel text (`ew_checked_async_at`). -/
theorem StrictAsm.async_of_checks (hsrc : srcAnalyze D dl = some sp)
    (hc : (srcAccesses D sp).map (ContractDesc.ofSpec name sp.params) = some c)
    (hm : m = ModelVersion.current) (hmod : moduleOkB top dl = true)
    (hdef : moduleDef top dl name = some D) (hcode : code = ewText body)
    (hcs : 4 * code.size + 128 ≤ ewCodeEnd - ewCodeBase) (hks : kargSize sp.params ≤ 4096)
    (htgt : tgtAnalyze sp.params body = some r) (hfacts : ∀ b, BodyFacts b body 0 r.prog)
    (hjoin : rnormE sp.expr = rnormE r.expr) (hout : r.out = sp.out) (hwf : sp.wf = true)
    (hkr : r.kargRead ≤ 4096) (hloads : ∀ k ∈ r.loads, isPtrAt sp.params k = true ∧ k ≠ sp.out)
    (hlen : sp.params.length ≤ 2 ^ 20) {k0 : Nat}
    (hck : RjLLVM.Timing.Async.asyncOkB (ewText body) k0 r.prog = true) :
    StrictAsm ⟨text, D, dl, top⟩ code name c .checkedAsync m where
  model_current := hm
  claim := by
    refine ⟨sp, Bound.of_checks hsrc hc, ModuleEnv.of_checks hmod hdef, body, hcode,
      entrySat_of_bounds hcs hks, fun eb init hE' => ?_⟩
    have hE : EntryOn (ewText body) sp eb init := hcode ▸ hE'
    have hwf' : isPtrAt sp.params sp.out = true ∧ sp.expr.wf sp.params = true := by
      simpa [EWSpec.wf] using hwf
    have h : TV3At D dl sp init := (ew_tv3_entry hsrc (ew_kernel htgt hfacts) hjoin hout hwf hkr
      (fun k hk => (hloads k hk).1) hlen).toAt hE
    have hs := AsmSyncEvidence.of_checks hsrc htgt hfacts hjoin hout hwf hkr hloads hlen hE
    have ha : ∀ Full : Beh EWIn (Refinement.Result TV3.Obs), AsmSync D dl sp body eb init Full →
        Async.EWCheckedAsyncAt D dl sp body eb init Full r.prog k0 := fun _ hsy =>
      Async.ew_checked_async_at hsy.checked h hE hwf'.1 htgt hfacts hkr hloads hout hck
    exact ⟨hs, ⟨⟨r.prog, k0, ha _ hs.projected⟩,
      fun fns decls henv Lf hL => ⟨r.prog, k0, ha _ (hs.full fns decls henv Lf hL)⟩⟩⟩

/-! ## Elementary facts -/

/-- A certificate of the assembly path is about the model of this library. -/
theorem StrictAsm.model_eq {src : Source} {p : Profile} (h : StrictAsm src code name c p m) :
    m = ModelVersion.current :=
  h.model_current

/-- The claim is not vacuous: on every input of the contract, some machine state meets the entry
assumption. -/
theorem StrictAsm.entry_sat {src : Source} {p : Profile} (h : StrictAsm src code name c p m) :
    ∃ sp, Bound src name c sp ∧ EntrySat code sp := by
  obtain ⟨-, hc⟩ := h
  cases p with
  | legacySync => obtain ⟨sp, hb, -, -, hs, -⟩ := hc; exact ⟨sp, hb, hs⟩
  | checkedSync => obtain ⟨sp, hb, -, -, -, hs, -⟩ := hc; exact ⟨sp, hb, hs⟩
  | checkedAsync => obtain ⟨sp, hb, -, -, -, hs, -⟩ := hc; exact ⟨sp, hb, hs⟩

/-- **The ELF path is a special case.** A `checkedSync` certificate of the assembly path, for the
text of a code object with `ObjFacts`, gives the evidence at the launched states of the code
object (`ew_launch_abiEntry`). -/
theorem StrictAsm.launched {src : Source} {B : ByteArray}
    (h : StrictAsm src code name c .checkedSync m) :
    ∃ sp, Bound src name c sp ∧ ∃ body, code = ewText body ∧
      ∀ F : ObjFacts B name sp.params body,
        AsmSyncEvidence src.defn src.dl sp body (fun _ => ewCodeBase + F.entryVaddr) (stF F) := by
  obtain ⟨-, sp, hb, -, body, hcode, -, hall⟩ := h
  exact ⟨sp, hb, body, hcode, fun F => hall _ _ fun _ hi => hcode ▸ stF_abiEntry F hi⟩

/-- **A `checkedSync` certificate of the assembly path against the full module of its source,
end to end.** The module's own tables (`ModuleTables`) and the layout of its own memory
(`moduleLayout`): for every family of entry states that meets the entry assumption on the
contract, `AsmSync` against `ewFullAt` of them, with no hypothesis. -/
theorem StrictAsm.checkedSync_module {src : Source}
    (h : StrictAsm src code name c .checkedSync m) :
    ∃ sp mem fns decls, ∃ ht : ModuleTables src name mem fns decls,
      ∃ hout : isPtrAt sp.params sp.out = true, ∃ body, code = ewText body ∧ EntrySat code sp ∧
        ∀ eb init, EntryOn code sp eb init →
          AsmSync src.defn src.dl sp body eb init
            (ewFullAt fns decls src.defn src.dl sp init (moduleLayout mem ht.wf ht.inacc hout)) := by
  obtain ⟨-, sp, hb, ⟨mem, fns, decls, ht⟩, body, hcode, hsat, hall⟩ := h
  have hout := out_ptr_of_analyze hb.spec
  exact ⟨sp, mem, fns, decls, ht, hout, body, hcode, hsat, fun eb init hE =>
    (hall eb init hE).full fns decls ht.envOk _ (ht.layoutsWf hout)⟩

/-- **A `checkedAsync` certificate of the assembly path against the full module of its source,
end to end** (as `checkedSync_module`, with `EWCheckedAsyncAt`). -/
theorem StrictAsm.checkedAsync_module {src : Source}
    (h : StrictAsm src code name c .checkedAsync m) :
    ∃ sp mem fns decls, ∃ ht : ModuleTables src name mem fns decls,
      ∃ hout : isPtrAt sp.params sp.out = true, ∃ body, code = ewText body ∧ EntrySat code sp ∧
        ∀ eb init, EntryOn code sp eb init → ∃ P k0,
          Async.EWCheckedAsyncAt src.defn src.dl sp body eb init
            (ewFullAt fns decls src.defn src.dl sp init (moduleLayout mem ht.wf ht.inacc hout))
            P k0 := by
  obtain ⟨-, sp, hb, ⟨mem, fns, decls, ht⟩, body, hcode, hsat, hall⟩ := h
  have hout := out_ptr_of_analyze hb.spec
  exact ⟨sp, mem, fns, decls, ht, hout, body, hcode, hsat, fun eb init hE =>
    (hall eb init hE).2.full fns decls ht.envOk _ (ht.layoutsWf hout)⟩

end RjLLVM.Strict
