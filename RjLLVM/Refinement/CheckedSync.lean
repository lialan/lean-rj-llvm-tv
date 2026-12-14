-- SPDX-License-Identifier: MIT
import RjLLVM.Refinement.TgtTrace

/-!
# The checked-sync theorem of the elementwise kernels (plan §1, §3, PR 04)

`EWCheckedSync D dl B name sp F Full` is the checked-sync statement (plan §0, profile
`checked-sync`: correct in the synchronous model) for the source definition `D` (DataLayout `dl`),
the code object bytes `B`, the entry `name`, the specification `sp` and the parse facts `F`:

1. `contract_sat`: the contract (`EWLaunchContract` on the bases) has an input.
2. `launch`: on every input of the contract, the loader (`launch`) accepts the code object bytes
   `B` with the entry `name` and gives the launch `F.launchOf`, whose machine state is the initial
   state of the target (`stR`).
3. `projected`: `Strict` against the projected LLVM source (`ewSrc`): the source is defined, the
   target has an execution, all target runs complete (no infinite run, no stuck state, no other
   exit), and every target observation is a source observation (`Refines` over the common
   observation `Obs`).
4. `full`: `Strict` against the full source module `Full`.
5. `access`: the body is the instruction list `P` at the body words (`BodyFacts`); on every
   input of the contract, in every machine environment, every data access of the body run is
   permitted by the contract (`Permitted`: reads from the kernarg segment and the read buffers,
   writes to the output buffer); and in every environment of the model, each instruction `j` is
   a state of the actual machine run from the launched state (`InstrAt`): the wave, the bytes
   and the PC of `trun` on the first `j` instructions, the decoded instruction `P[j]`, and its
   accesses permitted.
6. `envModel`: the named model assumption. Every initial state of the target has an environment
   with `NoExternalReleases` (`∀ k, inp.releases k = []`). It is part of the target system
   `ewTgt`, not a hypothesis of the theorem: the theorems hold for the machine in every
   environment of this model, and say nothing about other environments.

The statement has no machine-side hypothesis: `Ready`, `MInv`, `Loaded`, the launch facts and the
code bytes come from the launch theorem `ew_launch` and the contract.

* `EWCheckedSync.of_ewtv3`: from an `EWTV3` instance, the target analysis facts for `access`, and
  the hypothesis bundle of PR 03 (`SourceFidelity`).
* `ew_checked_sync`: from the per-kernel checks of `ew_tv3` (with `BodyFacts` and the analysis
  instead of `EWKernel`) and one more decidable check of the contract permission: every loaded
  parameter is a pointer other than the output.
-/

set_option maxRecDepth 100000

namespace RjLLVM.Refinement.TV3

open LeanNanoLlvm.AST (Definition DataLayout)
open RjIsa RjIsa.Launch RjIsa.Machine RjIsa.Logic RjIsa.Logic.Cdna5
open RjLLVM.Gen RjLLVM.Gen.Target RjLLVM.Gen.Source

set_option warn.classDefReducibility false
attribute [local instance high] RjLLVM.ISA.fillRegs

set_option hygiene false in
local notation "cfg" => @WaveConfig.gfx1250R RjLLVM.ISA.fillRegs

/-- **The checked-sync content at the entry** (no code object): the fields of `EWCheckedSync`
but `launch`, for the target from the entry states `init` (code addresses `eb`): the contract
is satisfiable; `Strict` against the projected source and against `Full`; the accesses of the
body (`InstrAtE`) are permitted; the environment model. -/
structure EWCheckedSyncAt (D : Definition) (dl : DataLayout) (sp : EWSpec)
    (body : Array (BitVec 32)) (eb : EWIn → Nat) (init : EWIn → Isa.cdna5.State cfg)
    (Full : Beh EWIn (Result Obs)) : Prop where
  contract_sat : ∃ bases, EWLaunchContract sp.params bases
  projected : Strict (ewContract sp.params contract_sat) (ewSrcAt D dl sp init).beh (ewTgtAt init)
  full : Strict (ewContract sp.params contract_sat) Full (ewTgtAt init)
  access : ∃ P : List TI, (∀ b, BodyFacts b body 0 P) ∧
    (∀ i, ewC sp i → ∀ inp : Inputs,
      ∀ a ∈ progAccesses P (bodyEntryE (init i) inp), Permitted sp.params i.bases sp.out a) ∧
    ∀ i, ewC sp i → ∀ inp : Inputs, NoExternalReleases inp →
      ∀ j (hj : j < P.length), InstrAtE body (eb i) (init i) P sp i.bases inp j hj
  envModel : ∀ i p, (ewTgtAt init).init i p → NoExternalReleases p.1

section At

variable {D : Definition} {dl : DataLayout} {sp : EWSpec} {body : Array (BitVec 32)}
  {eb : EWIn → Nat} {init : EWIn → Isa.cdna5.State cfg}

/-- **From `TV3At`** and the entry assumption on the contract: the checked-sync content, for the
target analysis facts of the body and the hypothesis bundle of PR 03. -/
theorem EWCheckedSyncAt.of_tv3At (h : TV3At D dl sp init)
    (hE : ∀ i, ewC sp i → AbiEntry (ewText body) sp.params i.bases i.bufs i.args (eb i) (init i))
    (hptr : isPtrAt sp.params sp.out = true) {r : TgtResult}
    (htgt : tgtAnalyze sp.params body = some r) (hfacts : ∀ b, BodyFacts b body 0 r.prog)
    (hkr : r.kargRead ≤ 4096) (hloads : ∀ k ∈ r.loads, isPtrAt sp.params k = true ∧ k ≠ sp.out)
    (hout : r.out = sp.out) {Full : Beh EWIn (Result Obs)}
    (hF : SourceFidelity (ewC sp) (ewSrcAt D dl sp init).beh Full) :
    EWCheckedSyncAt D dl sp body eb init Full where
  contract_sat := h.1
  projected := h.strict_projected hptr
  full := h.strict_full hptr hF
  access := ⟨r.prog, hfacts, fun i hi inp =>
    ew_tgt_access_entry htgt hkr hloads hout hptr hi (hE i hi) inp, fun i hi _ hrel j hj =>
    ew_tgt_trace_entry htgt hfacts hkr hloads hout hptr hi (hE i hi) hrel j hj⟩
  envModel _ _ hp := hp.1

end At

/-- **The checked-sync statement of an elementwise kernel** (module docstring). -/
structure EWCheckedSync (D : Definition) (dl : DataLayout) (B : ByteArray) (name : String)
    (sp : EWSpec) {body : Array (BitVec 32)} (F : ObjFacts B name sp.params body)
    (Full : Beh EWIn (Result Obs)) : Prop where
  contract_sat : ∃ bases, EWLaunchContract sp.params bases
  launch : ∀ i, ewC sp i →
    RjIsa.Launch.launch (ewInputs B name sp.params i.bases i.bufs i.args) =
      .ok (F.launchOf i.bases i.bufs i.args)
  projected : Strict (ewContract sp.params contract_sat) (ewSrc D dl sp F).beh (ewTgt F)
  full : Strict (ewContract sp.params contract_sat) Full (ewTgt F)
  access : ∃ P : List TI, (∀ b, BodyFacts b body 0 P) ∧
    (∀ i, ewC sp i → ∀ inp : Inputs,
      ∀ a ∈ progAccesses P (bodyEntry F i.bases i.bufs i.args inp),
        Permitted sp.params i.bases sp.out a) ∧
    ∀ i, ewC sp i → ∀ inp : Inputs, NoExternalReleases inp →
      ∀ j (hj : j < P.length), InstrAt F P i inp j hj
  envModel : ∀ i p, (ewTgt F).init i p → NoExternalReleases p.1

variable {D : Definition} {dl : DataLayout} {B : ByteArray} {name : String} {sp : EWSpec}
  {body : Array (BitVec 32)} {F : ObjFacts B name sp.params body}

/-- **From `EWTV3`.** An `EWTV3` instance, the output parameter a pointer, the target analysis of
the body (`htgt`, `hfacts`) with the contract permissions (`hkr`, `hloads`, `hout`), and the
hypothesis bundle of PR 03 give the checked-sync statement. -/
theorem EWCheckedSync.of_ewtv3 (h : EWTV3 D dl B name sp F)
    (hptr : isPtrAt sp.params sp.out = true) {r : TgtResult}
    (htgt : tgtAnalyze sp.params body = some r) (hfacts : ∀ b, BodyFacts b body 0 r.prog)
    (hkr : r.kargRead ≤ 4096) (hloads : ∀ k ∈ r.loads, isPtrAt sp.params k = true ∧ k ≠ sp.out)
    (hout : r.out = sp.out) {Full : Beh EWIn (Result Obs)}
    (hF : SourceFidelity (ewC sp) (ewSrc D dl sp F).beh Full) :
    EWCheckedSync D dl B name sp F Full :=
  have hA : EWCheckedSyncAt D dl sp body (fun _ => ewCodeBase + F.entryVaddr) (stF F) Full :=
    EWCheckedSyncAt.of_tv3At h.toAt (fun _ hi => stF_abiEntry F hi) hptr htgt hfacts hkr hloads
      hout hF
  { contract_sat := hA.contract_sat
    launch := fun i hi => (h.2 i.bases i.bufs i.args hi).2.2.1
    projected := hA.projected
    full := hA.full
    access := hA.access
    envModel := hA.envModel }

/-- The checked-sync content at the launched states of an `EWCheckedSync` instance. -/
theorem EWCheckedSync.toAt {Full : Beh EWIn (Result Obs)} (h : EWCheckedSync D dl B name sp F Full) :
    EWCheckedSyncAt D dl sp body (fun _ => ewCodeBase + F.entryVaddr) (stF F) Full :=
  ⟨h.contract_sat, h.projected, h.full, h.access, h.envModel⟩

/-- **The checked-sync theorem of the generated class.** The per-kernel checks of `ew_tv3` (each
decided by evaluation in a certificate), one check of the contract permission (`hloads`: every
loaded parameter is a pointer other than the output), and the hypothesis bundle of PR 03 give
the checked-sync statement. -/
theorem ew_checked_sync (hsrc : srcAnalyze D dl = some sp) (F : ObjFacts B name sp.params body)
    {r : TgtResult} (htgt : tgtAnalyze sp.params body = some r)
    (hfacts : ∀ b, BodyFacts b body 0 r.prog) (hjoin : rnormE sp.expr = rnormE r.expr)
    (hout : r.out = sp.out) (hwf : sp.wf = true) (hkr : r.kargRead ≤ 4096)
    (hloads : ∀ k ∈ r.loads, isPtrAt sp.params k = true ∧ k ≠ sp.out)
    (hlen : sp.params.length ≤ 2 ^ 20) {Full : Beh EWIn (Result Obs)}
    (hF : SourceFidelity (ewC sp) (ewSrc D dl sp F).beh Full) :
    EWCheckedSync D dl B name sp F Full := by
  have hwf' : isPtrAt sp.params sp.out = true ∧ sp.expr.wf sp.params = true := by
    simpa [EWSpec.wf] using hwf
  have h : EWTV3 D dl B name sp F := ew_tv3 hsrc F (ew_kernel htgt hfacts) hjoin hout hwf hkr
    (fun k hk => (hloads k hk).1) hlen
  exact EWCheckedSync.of_ewtv3 h hwf'.1 htgt hfacts hkr hloads hout hF

end RjLLVM.Refinement.TV3
