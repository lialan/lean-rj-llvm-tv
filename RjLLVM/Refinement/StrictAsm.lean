-- SPDX-License-Identifier: MIT
import RjLLVM.Refinement.StrictClass
import RjLLVM.Gen.Vec.TV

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

## Target load permissions (claim version 5)

`StrictAsm.log` proves permission for each entry appended to the machine log on every run
to halt, including reads whose results are unused. The public module theorems identify the
class contract with `ContractDesc.domain`, including the precondition of every lane.

## The kernel classes (since claim version 4)

`AsmClaim src code entry c p` is the claim of one of three kernel classes
(`RjLLVM.Refinement.StrictClass`, module docstring):

* `AsmClaimEW`: the straight-line class; its claim is described below (claim version 3).
* `AsmClaimCF`: the control-flow class (`cfSrcAnalyze`, `cfTgtAnalyze`, `joinF`). Profile
  `checkedSync` only: `ClassEvidence` (`Strict` against the projected source and the full module
  `ewFullAt` on the launch contract, termination of every run, the permitted access log, the
  environment model, the per-work-item theorems, `SourceFidelity` of `ewFullAt`). The claim of
  `checkedAsync` and `legacySync` is `False`.
* `AsmClaimObl`: the class with definedness obligations (`srcAnalyzeX`). The obligations are the
  precondition `c.pre` of the contract descriptor; the contract of the class is `oblC sp obls`
  (the launch contract and `OblsHold obls`), and it has an input (`ClassSync.contract_sat`).
  Profiles `checkedSync` (`ClassEvidence` and the per-instruction access trace `OblAccess`) and
  `checkedAsync` (also `ClassAsyncEvidence`).

`StrictAsm.checkedSync_module` and `StrictAsm.checkedAsync_module` give the end-to-end statement
of every class against the full module of its source.

## The vector class (since claim version 6)

The vector class (`<N x i8>`, `<N x i16>`, `<N x float>` loads and stores, `llvm.smax.vN`,
`uitofp`; `RjLLVM.Gen.Vec`) has buffers of other sizes and alignments than 128 bytes and 4, so
its contract descriptor is `RjLLVM.Gen.Vec.VContractDesc`, not `ContractDesc`, and its
certificate type is `StrictAsmV src code entry contract profile model` (the fields
`model_current` and `claim : AsmClaimV …`; the access log is part of `AsmClaimV`,
`VContractLog`). `AsmClaimV` is the claim of `checkedSync` (`RjLLVM.Gen.Vec.TV`, module
docstring); the claim of the other profiles is `False`. `StrictAsmV.sync_of_checks` takes the
checks of the source analysis, the source semantics (`v_kernel_source`), the target obligation
`VTgtOk` and the join `vjoinB`.

## The claim of each profile of the straight-line class (`AsmClaimEW`)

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

`StrictAsm.cf_sync_of_checks` takes the checks of `RjLLVM.Gen.CFG.cf_tvF` (`cfSrcAnalyze`,
`cfTgtAnalyze` and `CFacts`, `joinF`) and the contract descriptor of `cfSrcAccesses`.
`StrictAsm.obl_sync_of_checks` and `StrictAsm.obl_async_of_checks` take the checks of
`RjLLVM.Gen.SeqTV.ew_seq_tv` (`srcAnalyzeX`), the satisfiability check `oblsSatB` of the
obligations, and the contract descriptor `ContractDesc.ofSpecX` with the obligations as `pre`.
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
open RjLLVM.Gen.CFG (CFSpec cfSrcAnalyze cfSrcAccesses joinF)
open RjLLVM.Gen.CFG.Target (CTgtResult cfTgtAnalyze CFacts)
open RjLLVM.LLVM.Projection (LaneIn)

set_option warn.classDefReducibility false
attribute [local instance high] RjLLVM.ISA.fillRegs

set_option hygiene false in
local notation "cfg" => @WaveConfig.gfx1250R RjLLVM.ISA.fillRegs

/-- **The claim of each profile** (module docstring): the claim of one of the three kernel
classes (`AsmClaimEW`, `AsmClaimCF`, `AsmClaimObl`; `RjLLVM.Refinement.StrictClass`). -/
def AsmClaim (src : Source) (code : Array (BitVec 32)) (entry : String) (c : ContractDesc)
    (p : Profile) : Prop :=
  AsmClaimEW src code entry c p ∨ AsmClaimCF src code entry c p ∨ AsmClaimObl src code entry c p

/-- The descriptor determines the launch constraints and all per-lane preconditions. -/
def ContractDesc.domain (c : ContractDesc) (i : EWIn) : Prop :=
  EWLaunchContract (c.args.map ArgDesc.kind) i.bases ∧ OblsHold c.pre i.bufs i.args

private theorem domain_spec (name : String) (sp : EWSpec) (accs : List Access) :
    (ContractDesc.ofSpec name sp.params accs).domain = ewC sp := by
  funext i
  simp [ContractDesc.domain, ContractDesc.ofSpec, OblsHold, ewC, Function.comp_def,
    List.zipIdx_map_fst]

private theorem domain_specX (name : String) (sp : EWSpec) (accs : List Access) (obls : List Obl) :
    (ContractDesc.ofSpecX name sp.params accs obls).domain = oblC sp obls := by
  funext i
  simp [ContractDesc.domain, ContractDesc.ofSpecX, ContractDesc.ofSpec, oblC, ewC,
    Function.comp_def, List.zipIdx_map_fst]

def ContractDesc.allows (c : ContractDesc) (kind : AccKind) (k : Nat) : Bool :=
  (c.args[k]?.bind (·.access)).any (·.allows kind)

/-- The static checks include loads whose result does not reach the output. -/
def ContractDesc.permits (c : ContractDesc) (ps : List Param) (out : Nat) (loads : List Nat) : Prop :=
  c.args.map ArgDesc.kind = ps ∧ c.allows .write out = true ∧ loads.all (c.allows .read) = true

instance (c : ContractDesc) (ps : List Param) (out : Nat) (loads : List Nat) :
    Decidable (c.permits ps out loads) := by unfold ContractDesc.permits; infer_instance

/-- Every halt reached from a matching entry appends only accesses authorized by this
descriptor. This holds even for dead loads and for paths selected by EXEC masks. -/
def ContractLog (code : Array (BitVec 32)) (c : ContractDesc) : Prop :=
  ∃ out, c.allows .write out = true ∧
    ∀ i, c.domain i → ∀ b st, AbiEntry code (c.args.map ArgDesc.kind) i.bases i.bufs i.args b st →
    ∀ inp : Inputs, NoExternalReleases inp → ∀ v,
      Reach (mstep cfg Table.forms5 inp) noExit st (.halt v) →
      ∃ es : List RjIsa.Mem.Access,
        v.cu.mem.vm.log = st.cu.mem.vm.log ++ es.toArray ∧
        v.cu.mem.vm.faults = st.cu.mem.vm.faults ∧
        ∀ e ∈ es, EntryPermitted (c.args.map ArgDesc.kind) i.bases out (key e) (c.allows .read)

/-- **The certificate type of the assembly path** (module docstring). -/
structure StrictAsm (src : Source) (code : Array (BitVec 32)) (entry : String)
    (contract : ContractDesc) (profile : Profile) (model : ModelVersion) : Prop where
  model_current : model = ModelVersion.current
  claim : AsmClaim src code entry contract profile
  log : ContractLog code contract

/-! ## Constructors -/

variable {text : String} {D : Definition} {dl : DataLayout} {top : TopLevel} {name : String}
  {c : ContractDesc} {m : ModelVersion} {sp : EWSpec}
  {code body : Array (BitVec 32)} {r : TgtResult}

private theorem contractLog_of_checks
    (htgt : tgtAnalyze sp.params body = some r) (hfacts : ∀ b, BodyFacts b body 0 r.prog)
    (hkr : r.kargRead ≤ 4096) (hloads : ∀ k ∈ r.loads, isPtrAt sp.params k = true ∧ k ≠ sp.out)
    (hout : r.out = sp.out) (hwf : sp.wf = true) (hperm : c.permits sp.params sp.out r.loads) :
    ContractLog (ewText body) c := by
  refine ⟨sp.out, hperm.2.1, ?_⟩
  unfold ContractDesc.domain
  rw [hperm.1]
  intro i hi b st hE inp hrel
  exact ew_log_permitted_entry (sp := sp) htgt hfacts hkr hloads hout
    (Bool.and_eq_true_iff.mp hwf).1 hi.1 hE hrel (c.allows .read) (List.all_eq_true.mp hperm.2.2)

/-- **A `legacySync` certificate of the assembly path** from the checks of `ew_tv3_entry`. -/
theorem StrictAsm.legacy_of_checks (hsrc : srcAnalyze D dl = some sp)
    (hc : (srcAccesses D sp).map (ContractDesc.ofSpec name sp.params) = some c)
    (hm : m = ModelVersion.current) (hcode : code = ewText body)
    (hcs : 4 * code.size + 128 ≤ ewCodeEnd - ewCodeBase) (hks : kargSize sp.params ≤ 4096)
    (htgt : tgtAnalyze sp.params body = some r) (hfacts : ∀ b, BodyFacts b body 0 r.prog)
    (hjoin : rnormE sp.expr = rnormE r.expr) (hout : r.out = sp.out) (hwf : sp.wf = true)
    (hkr : r.kargRead ≤ 4096) (hloads : ∀ k ∈ r.loads, isPtrAt sp.params k = true ∧ k ≠ sp.out)
    (hperm : c.permits sp.params sp.out r.loads)
    (hlen : sp.params.length ≤ 2 ^ 20) :
    StrictAsm ⟨text, D, dl, top⟩ code name c .legacySync m where
  model_current := hm
  log := hcode.symm ▸ contractLog_of_checks (sp := sp) htgt hfacts hkr hloads hout hwf hperm
  claim := .inl ⟨sp, Bound.of_checks hsrc hc, body, hcode, entrySat_of_bounds hcs hks,
    ew_tv3_entry hsrc (ew_kernel htgt hfacts) hjoin hout hwf hkr (fun k hk => (hloads k hk).1) hlen⟩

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
    (hperm : c.permits sp.params sp.out r.loads)
    (hlen : sp.params.length ≤ 2 ^ 20) :
    StrictAsm ⟨text, D, dl, top⟩ code name c .checkedSync m where
  model_current := hm
  log := hcode.symm ▸ contractLog_of_checks (sp := sp) htgt hfacts hkr hloads hout hwf hperm
  claim := .inl ⟨sp, Bound.of_checks hsrc hc, ModuleEnv.of_checks hmod hdef, body, hcode,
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
    (hperm : c.permits sp.params sp.out r.loads)
    (hlen : sp.params.length ≤ 2 ^ 20) {k0 : Nat}
    (hck : RjLLVM.Timing.Async.asyncOkB (ewText body) k0 r.prog = true) :
    StrictAsm ⟨text, D, dl, top⟩ code name c .checkedAsync m where
  model_current := hm
  log := hcode.symm ▸ contractLog_of_checks (sp := sp) htgt hfacts hkr hloads hout hwf hperm
  claim := by
    refine .inl ⟨sp, Bound.of_checks hsrc hc, ModuleEnv.of_checks hmod hdef, body, hcode,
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

/-- **A `checkedSync` certificate of the control-flow class** from the checks of
`RjLLVM.Gen.CFG.cf_tvF` (`cfSrcAnalyze`, `cfTgtAnalyze` and the facts, `joinF`), the contract
permission of the loads, the source accesses (`cfSrcAccesses`), the module checks, and the
contract and model equations (`ClassEvidence.of_cf_checks`). -/
theorem StrictAsm.cf_sync_of_checks {sp : CFSpec} {r : CTgtResult}
    (hsrc : cfSrcAnalyze D dl = some sp)
    (hc : (cfSrcAccesses D sp).map (ContractDesc.ofSpec name sp.params) = some c)
    (hm : m = ModelVersion.current) (hmod : moduleOkB top dl = true)
    (hdef : moduleDef top dl name = some D) (hcode : code = ewText body)
    (hcs : 4 * code.size + 128 ≤ ewCodeEnd - ewCodeBase) (hks : kargSize sp.params ≤ 4096)
    (htgt : cfTgtAnalyze sp.params body = some r) (hfacts : ∀ b, CFacts b body 0 r.prog)
    (hjoin : joinF sp.val r.val = true) (hout : r.out = sp.out) (hwf : sp.wf = true)
    (hkr : r.kargRead ≤ 4096) (hloads : ∀ k ∈ r.loads, isPtrAt sp.params k = true ∧ k ≠ sp.out)
    (hperm : c.permits sp.params sp.out r.loads)
    (hlen : sp.params.length ≤ 2 ^ 20) :
    StrictAsm ⟨text, D, dl, top⟩ code name c .checkedSync m where
  model_current := hm
  log := by
    refine ⟨sp.out, hperm.2.1, ?_⟩
    unfold ContractDesc.domain
    rw [hperm.1, hcode]
    intro i hi b st hE inp hrel
    exact cf_log_permitted_entry (sp := sp.toEW) htgt hfacts hkr hloads hout
      (Bool.and_eq_true_iff.mp hwf).1 hi.1 hE hrel (c.allows .read) (List.all_eq_true.mp hperm.2.2)
  claim := .inr (.inl ⟨sp, BoundCF.of_checks hsrc hc, ModuleEnv.of_checks hmod hdef, body, hcode,
    entrySat_of_bounds hcs hks, fun _ _ hE =>
      ClassEvidence.of_cf_checks hsrc htgt hfacts hjoin hout hwf hkr hloads hlen
        (hcode ▸ hE)⟩)

/-- **A `checkedSync` certificate of the class with obligations** from the checks of
`RjLLVM.Gen.SeqTV.ew_seq_tv` (`srcAnalyzeX`, `tgtAnalyze` and the facts, `rnormE`), the
satisfiability check of the obligations (`oblsSatB`), the contract permission of the loads, the
source accesses, the module checks, and the contract (with the obligations as `pre`) and model
equations. -/
theorem StrictAsm.obl_sync_of_checks {obls : List Obl}
    (hsrc : srcAnalyzeX D dl = some (sp, obls))
    (hc : (srcAccesses D sp).map (fun accs => ContractDesc.ofSpecX name sp.params accs obls) =
      some c)
    (hm : m = ModelVersion.current) (hmod : moduleOkB top dl = true)
    (hdef : moduleDef top dl name = some D) (hcode : code = ewText body)
    (hcs : 4 * code.size + 128 ≤ ewCodeEnd - ewCodeBase) (hks : kargSize sp.params ≤ 4096)
    (htgt : tgtAnalyze sp.params body = some r) (hfacts : ∀ b, BodyFacts b body 0 r.prog)
    (hjoin : rnormE sp.expr = rnormE r.expr) (hout : r.out = sp.out) (hwf : sp.wf = true)
    (hkr : r.kargRead ≤ 4096) (hloads : ∀ k ∈ r.loads, isPtrAt sp.params k = true ∧ k ≠ sp.out)
    (hperm : c.permits sp.params sp.out r.loads)
    (hlen : sp.params.length ≤ 2 ^ 20) (hsat : oblsSatB obls = true) :
    StrictAsm ⟨text, D, dl, top⟩ code name c .checkedSync m where
  model_current := hm
  log := hcode.symm ▸ contractLog_of_checks (sp := sp) htgt hfacts hkr hloads hout hwf hperm
  claim := .inr (.inr ⟨sp, obls, BoundObl.of_checks hsrc hc, ModuleEnv.of_checks hmod hdef, body,
    hcode, entrySat_of_bounds hcs hks, fun _ _ hE =>
      oblEvidence_of_checks hsrc htgt hfacts hjoin hout hwf hkr hloads hlen hsat (hcode ▸ hE)⟩)

/-- **A `checkedAsync` certificate of the class with obligations** from the checks of
`obl_sync_of_checks` and the Boolean timing check `asyncOkB` of the kernel text
(`ClassAsyncAt.of_checks`). -/
theorem StrictAsm.obl_async_of_checks {obls : List Obl}
    (hsrc : srcAnalyzeX D dl = some (sp, obls))
    (hc : (srcAccesses D sp).map (fun accs => ContractDesc.ofSpecX name sp.params accs obls) =
      some c)
    (hm : m = ModelVersion.current) (hmod : moduleOkB top dl = true)
    (hdef : moduleDef top dl name = some D) (hcode : code = ewText body)
    (hcs : 4 * code.size + 128 ≤ ewCodeEnd - ewCodeBase) (hks : kargSize sp.params ≤ 4096)
    (htgt : tgtAnalyze sp.params body = some r) (hfacts : ∀ b, BodyFacts b body 0 r.prog)
    (hjoin : rnormE sp.expr = rnormE r.expr) (hout : r.out = sp.out) (hwf : sp.wf = true)
    (hkr : r.kargRead ≤ 4096) (hloads : ∀ k ∈ r.loads, isPtrAt sp.params k = true ∧ k ≠ sp.out)
    (hperm : c.permits sp.params sp.out r.loads)
    (hlen : sp.params.length ≤ 2 ^ 20) (hsat : oblsSatB obls = true) {k0 : Nat}
    (hck : RjLLVM.Timing.Async.asyncOkB (ewText body) k0 r.prog = true) :
    StrictAsm ⟨text, D, dl, top⟩ code name c .checkedAsync m where
  model_current := hm
  log := hcode.symm ▸ contractLog_of_checks (sp := sp) htgt hfacts hkr hloads hout hwf hperm
  claim := .inr (.inr ⟨sp, obls, BoundObl.of_checks hsrc hc, ModuleEnv.of_checks hmod hdef, body,
    hcode, entrySat_of_bounds hcs hks, fun _ _ hE =>
      ⟨oblEvidence_of_checks hsrc htgt hfacts hjoin hout hwf hkr hloads hlen hsat (hcode ▸ hE),
        oblAsync_of_checks hsrc htgt hfacts hjoin hout hwf hkr hloads hlen hsat hck
          (hcode ▸ hE)⟩⟩)

/-! ## Elementary facts -/

/-- A certificate of the assembly path is about the model of this library. -/
theorem StrictAsm.model_eq {src : Source} {p : Profile} (h : StrictAsm src code name c p m) :
    m = ModelVersion.current :=
  h.model_current

/-- The claim is not vacuous: on every input of the launch contract, some machine state meets
the entry assumption (for the class with obligations, the contract is a part of it). -/
theorem StrictAsm.entry_sat {src : Source} {p : Profile} (h : StrictAsm src code name c p m) :
    ∃ sp : EWSpec, EntrySat code sp := by
  rcases h.claim with hc | hc | hc
  · cases p with
    | legacySync => obtain ⟨sp, -, -, -, hs, -⟩ := hc; exact ⟨sp, hs⟩
    | checkedSync => obtain ⟨sp, -, -, -, -, hs, -⟩ := hc; exact ⟨sp, hs⟩
    | checkedAsync => obtain ⟨sp, -, -, -, -, hs, -⟩ := hc; exact ⟨sp, hs⟩
  · cases p with
    | legacySync => exact hc.elim
    | checkedSync => obtain ⟨sp, -, -, -, -, hs, -⟩ := hc; exact ⟨_, hs⟩
    | checkedAsync => exact hc.elim
  · cases p with
    | legacySync => exact hc.elim
    | checkedSync => obtain ⟨sp, -, -, -, -, -, hs, -⟩ := hc; exact ⟨sp, hs⟩
    | checkedAsync => obtain ⟨sp, -, -, -, -, -, hs, -⟩ := hc; exact ⟨sp, hs⟩

/-- **The ELF path is a special case** (straight-line class). A `checkedSync` claim of the
straight-line class, for the text of a code object with `ObjFacts`, gives the evidence at the
launched states of the code object (`ew_launch_abiEntry`). -/
theorem AsmClaimEW.launched {src : Source} {B : ByteArray}
    (h : AsmClaimEW src code name c .checkedSync) :
    ∃ sp, Bound src name c sp ∧ ∃ body, code = ewText body ∧
      ∀ F : ObjFacts B name sp.params body,
        AsmSyncEvidence src.defn src.dl sp body (fun _ => ewCodeBase + F.entryVaddr) (stF F) := by
  obtain ⟨sp, hb, -, body, hcode, -, hall⟩ := h
  exact ⟨sp, hb, body, hcode, fun F => hall _ _ fun _ hi => hcode ▸ stF_abiEntry F hi⟩

/-- **A `checkedSync` certificate of the assembly path against the full module of its source,
end to end**, for each of the three classes. The module's own tables (`ModuleTables`) and the
layout of its own memory (`moduleLayout`): for every family of entry states that meets the
entry assumption on the contract `C` of the class, `Strict` against `ewFullAt` of them and the
permitted access log, with no hypothesis. -/
theorem StrictAsm.checkedSync_module {src : Source}
    (h : StrictAsm src code name c .checkedSync m) :
    ∃ (sp : EWSpec) (C : EWIn → Prop) (mem : MemoryState) (fns : AssocMap FunctionId Definition)
      (decls : AssocMap FunctionId Declaration), ∃ ht : ModuleTables src name mem fns decls,
      ∃ hout : isPtrAt sp.params sp.out = true, C = c.domain ∧ (∀ i, C i → ewC sp i) ∧ ∃ body,
        code = ewText body ∧ EntrySat code sp ∧
        ∀ eb init, EntryOnC C code sp eb init → ∃ hsat : ∃ i, C i,
          Strict (contractOf C hsat)
            (ewFullAt fns decls src.defn src.dl sp init (moduleLayout mem ht.wf ht.inacc hout))
            (ewTgtAt init) ∧
          ClassSync src.defn src.dl sp C init
            (ewFullAt fns decls src.defn src.dl sp init (moduleLayout mem ht.wf ht.inacc hout)) := by
  rcases h.claim with hc | hc | hc
  · obtain ⟨sp, hb, ⟨mem, fns, decls, ht⟩, body, hcode, hsat, hall⟩ := hc
    have hout := out_ptr_of_analyze hb.spec
    obtain ⟨accs, -, heq⟩ := hb.contract
    refine ⟨sp, ewC sp, mem, fns, decls, ht, hout, ?_, fun _ hi => hi, body, hcode, hsat,
      fun eb init hE => ?_⟩
    · rw [heq]; exact (domain_spec name sp accs).symm
    have hs := (hall eb init hE).full fns decls ht.envOk _ (ht.layoutsWf hout)
    have hcs := ClassSync.of_asmSync hs
    exact ⟨hcs.contract_sat, hcs.full, hcs⟩
  · obtain ⟨sp, hb, ⟨mem, fns, decls, ht⟩, body, hcode, hsat, hall⟩ := hc
    have hout := RjLLVM.LLVM.Projection.cf_out_ptr hb.spec
    obtain ⟨accs, -, heq⟩ := hb.contract
    refine ⟨sp.toEW, cfC sp, mem, fns, decls, ht, hout, ?_, fun _ hi => hi, body, hcode, hsat,
      fun eb init hE => ?_⟩
    · rw [heq]; exact (domain_spec name sp.toEW accs).symm
    have hs := (hall eb init hE).full fns decls ht.envOk _ (ht.layoutsWf hout)
    exact ⟨hs.contract_sat, hs.full, hs⟩
  · obtain ⟨sp, obls, hb, ⟨mem, fns, decls, ht⟩, body, hcode, hsat, hall⟩ := hc
    have hout := out_ptr_of_analyzeX hb.spec
    obtain ⟨accs, -, heq⟩ := hb.contract
    refine ⟨sp, oblC sp obls, mem, fns, decls, ht, hout, ?_, fun _ hi => hi.1, body, hcode, hsat,
      fun eb init hE => ?_⟩
    · rw [heq]; exact (domain_specX name sp accs obls).symm
    have hs := (hall eb init hE).1.full fns decls ht.envOk _ (ht.layoutsWf hout)
    exact ⟨hs.contract_sat, hs.full, hs⟩

/-- **A `checkedAsync` certificate of the assembly path against the full module of its source,
end to end**, for each class with a level-2 claim (the straight-line class and the class with
obligations; the control-flow class has none, `AsmClaimCF.not_async`): as `checkedSync_module`,
with `ClassAsyncAt` (`EWCheckedAsyncAt` on the contract `C`; `ClassAsyncAt.of_ew`). -/
theorem StrictAsm.checkedAsync_module {src : Source}
    (h : StrictAsm src code name c .checkedAsync m) :
    ∃ (sp : EWSpec) (C : EWIn → Prop) (mem : MemoryState) (fns : AssocMap FunctionId Definition)
      (decls : AssocMap FunctionId Declaration), ∃ ht : ModuleTables src name mem fns decls,
      ∃ hout : isPtrAt sp.params sp.out = true, C = c.domain ∧ (∀ i, C i → ewC sp i) ∧ ∃ body,
        code = ewText body ∧ EntrySat code sp ∧
        ∀ eb init, EntryOnC C code sp eb init → ∃ P k0,
          ClassAsyncAt src.defn src.dl sp C (oblOW sp) body init
            (ewFullAt fns decls src.defn src.dl sp init (moduleLayout mem ht.wf ht.inacc hout))
            P k0 := by
  rcases h.claim with hc | hc | hc
  · obtain ⟨sp, hb, ⟨mem, fns, decls, ht⟩, body, hcode, hsat, hall⟩ := hc
    have hout := out_ptr_of_analyze hb.spec
    obtain ⟨accs, -, heq⟩ := hb.contract
    refine ⟨sp, ewC sp, mem, fns, decls, ht, hout, ?_, fun _ hi => hi, body, hcode, hsat,
      fun eb init hE => ?_⟩
    · rw [heq]; exact (domain_spec name sp accs).symm
    obtain ⟨P, k0, ha⟩ := (hall eb init hE).2.full fns decls ht.envOk _ (ht.layoutsWf hout)
    exact ⟨P, k0, ClassAsyncAt.of_ew ((hall eb init hE).1.full fns decls ht.envOk _
      (ht.layoutsWf hout)) ha⟩
  · exact hc.elim
  · obtain ⟨sp, obls, hb, ⟨mem, fns, decls, ht⟩, body, hcode, hsat, hall⟩ := hc
    have hout := out_ptr_of_analyzeX hb.spec
    obtain ⟨accs, -, heq⟩ := hb.contract
    refine ⟨sp, oblC sp obls, mem, fns, decls, ht, hout, ?_, fun _ hi => hi.1, body, hcode, hsat,
      fun eb init hE => (hall eb init hE).2.full fns decls ht.envOk _ (ht.layoutsWf hout)⟩
    · rw [heq]; exact (domain_specX name sp accs obls).symm

/-- **A `checkedAsync` certificate of the straight-line class against the full module of its
source, end to end** (as `checkedSync_module`, with `EWCheckedAsyncAt`). -/
theorem AsmClaimEW.checkedAsync_module {src : Source}
    (h : AsmClaimEW src code name c .checkedAsync) :
    ∃ sp mem fns decls, ∃ ht : ModuleTables src name mem fns decls,
      ∃ hout : isPtrAt sp.params sp.out = true, ∃ body, code = ewText body ∧ EntrySat code sp ∧
        ∀ eb init, EntryOn code sp eb init → ∃ P k0,
          Async.EWCheckedAsyncAt src.defn src.dl sp body eb init
            (ewFullAt fns decls src.defn src.dl sp init (moduleLayout mem ht.wf ht.inacc hout))
            P k0 := by
  obtain ⟨sp, hb, ⟨mem, fns, decls, ht⟩, body, hcode, hsat, hall⟩ := h
  have hout := out_ptr_of_analyze hb.spec
  exact ⟨sp, mem, fns, decls, ht, hout, body, hcode, hsat, fun eb init hE =>
    (hall eb init hE).2.full fns decls ht.envOk _ (ht.layoutsWf hout)⟩

/-- **A `checkedAsync` certificate of the class with obligations against the full module of its
source, end to end** (as `checkedSync_module`, with `ClassAsyncAt`). -/
theorem AsmClaimObl.checkedAsync_module {src : Source}
    (h : AsmClaimObl src code name c .checkedAsync) :
    ∃ sp obls mem fns decls, ∃ ht : ModuleTables src name mem fns decls,
      ∃ hout : isPtrAt sp.params sp.out = true, ∃ body, code = ewText body ∧ EntrySat code sp ∧
        ∀ eb init, EntryOnC (oblC sp obls) code sp eb init → ∃ P k0,
          ClassAsyncAt src.defn src.dl sp (oblC sp obls) (oblOW sp) body init
            (ewFullAt fns decls src.defn src.dl sp init (moduleLayout mem ht.wf ht.inacc hout))
            P k0 := by
  obtain ⟨sp, obls, hb, ⟨mem, fns, decls, ht⟩, body, hcode, hsat, hall⟩ := h
  have hout := out_ptr_of_analyzeX hb.spec
  exact ⟨sp, obls, mem, fns, decls, ht, hout, body, hcode, hsat, fun eb init hE =>
    (hall eb init hE).2.full fns decls ht.envOk _ (ht.layoutsWf hout)⟩

/-- A `checkedAsync` certificate of the control-flow class does not exist (level 2 is not
claimed for the class; module docstring of `RjLLVM.Refinement.StrictClass`). -/
theorem AsmClaimCF.not_async {src : Source} : ¬ AsmClaimCF src code name c .checkedAsync :=
  id

/-! ## The vector class -/

/-- **The certificate type of the vector class** (module docstring, "The vector class"). -/
structure StrictAsmV (src : Source) (code : Array (BitVec 32)) (entry : String)
    (contract : RjLLVM.Gen.Vec.VContractDesc) (profile : Profile) (model : ModelVersion) :
    Prop where
  model_current : model = ModelVersion.current
  claim : AsmClaimV src code entry contract profile

/-- **A `checkedSync` certificate of the vector class** from its checks: the source analysis
and its contract descriptor, the module checks, the facts the certificate decides (`sizesOk`, the
stores to one pointer parameter), the source semantics (`v_kernel_source`), the target
certificate `VTgtCert` of the target's stores and the join `vjoinB`. -/
theorem StrictAsmV.sync_of_checks {text : String} {D : Definition} {dl : DataLayout}
    {top : TopLevel} {name : String} {c : RjLLVM.Gen.Vec.VContractDesc} {m : ModelVersion}
    {r : RjLLVM.Gen.Vec.Source.VSrc} {code : Array (BitVec 32)}
    {tgt : List RjLLVM.Gen.Vec.VStore}
    (hsrc : RjLLVM.Gen.Vec.Source.vSrcAnalyze D dl = some r) (hc : r.contract name = c)
    (hm : m = ModelVersion.current) (hsz : c.sizesOk = true) (hmod : moduleOkB top dl = true)
    (hdef : moduleDef top dl name = some D)
    (hout : r.spec.stores.all (·.param == r.out) = true) (hop : isPtrAt r.spec.params r.out = true)
    (hks : RjLLVM.Gen.Vec.Source.VKernelSource D dl r c.buf)
    (hksE : RjLLVM.Gen.Vec.Source.VKernelSourceE D dl r c.buf)
    (hlay : ∃ Lf, RjLLVM.Gen.Vec.Source.VLayoutsWf r.spec.params r.out c.buf Lf)
    (ht : RjLLVM.Gen.Vec.VTgtCert code c tgt)
    (hjoin : RjLLVM.Gen.Vec.vjoinB r.spec.stores tgt = true) :
    StrictAsmV ⟨text, D, dl, top⟩ code name c .checkedSync m where
  model_current := hm
  claim := by
    have hps : c.params = r.spec.params := hc ▸ RjLLVM.Gen.Vec.ofSpec_params _ _ _
    exact AsmClaimV.of_parts hsrc hc hsz hmod hdef hout hop hks hksE hlay ht.sat (hps ▸ ht.ok) hjoin
      ht.log

end RjLLVM.Strict
