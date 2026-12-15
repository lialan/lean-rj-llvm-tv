-- SPDX-License-Identifier: MIT
import RjLLVM.Refinement.StrictAsmEW
import RjLLVM.Refinement.ClassTV
import RjLLVM.Refinement.CFGLog
import RjLLVM.LLVM.CFGProjection
import RjLLVM.Gen.CFG.TV
import RjLLVM.Gen.SeqTV
import RjLLVM.Gen.CFAccess

/-!
# The kernel classes of `StrictAsm`

`RjLLVM.Strict.AsmClaim` (claim version 4) is the claim of one of three kernel classes:

* `AsmClaimEW`: the straight-line class (`srcAnalyze`, `tgtAnalyze`, `rnormE`): the claim of
  claim version 3 (`RjLLVM.Refinement.StrictAsm`, module docstring).
* `AsmClaimCF`: the control-flow class (`cfSrcAnalyze`, `cfTgtAnalyze`, `joinF`;
  `RjLLVM.Gen.CFG.cf_tvF`): uniform and divergent branches, `select`, EXEC-masked code. Level 1
  (`checkedSync`) only: the timing model of level 2 (`RjLLVM.Timing.Async`, `asyncOkB`) is about
  a straight-line instruction list `List TI`, not about the items `List CI` of a body with
  `s_cbranch_execz` and EXEC masks. `AsmClaimCF _ _ _ _ .checkedAsync` is `False`: no certificate
  of level 2 exists for the class (`rjtv` gives UNKNOWN with this reason).
* `AsmClaimObl`: the straight-line class with definedness obligations (`srcAnalyzeX`): `nsw`,
  `nuw`, `or disjoint`, `exact`, shifts by a register, `llvm.abs` with poison. The obligations
  are the precondition `c.pre` of the contract descriptor: the contract is the inputs of the
  launch contract on which every obligation holds in every work-item (`oblC`). The claim states
  that this contract has an input (`ClassSync.contract_sat`; `rjtv` checks `oblsSatB`: the
  obligations hold on the all-zero buffers and arguments).

The level-1 content of the two new classes is `ClassSync` (from `RjLLVM.Refinement.ClassTV`):
`Strict` against the projected source and against the full module `ewFullAt`, on the contract
`C` of the class, with the completion of every target run; the access log of every run to the
halt has only permitted entries and no new fault; the environment model. `ClassEvidence` adds
the per-work-item theorems (`LaneFidelityW`), the proved `SourceFidelity` of `ewFullAt`, and a
family of layouts. The class with obligations also has the per-instruction access trace
(`OblAccess`, as `EWCheckedSyncAt.access`) and, at level 2, `ClassAsyncAt` (as
`EWCheckedAsyncAt` on the contract `C`).
-/

set_option maxRecDepth 100000

namespace RjLLVM.Strict

open LeanNanoLlvm LeanNanoLlvm.AST LeanNanoLlvm.Semantics
open RjIsa RjIsa.Machine RjIsa.Exec RjIsa.Logic RjIsa.Logic.Cdna5
open RjIsa.Logic.Cdna5.Lift (mstep noExit)
open RjIsa.Verify.AccessLog (key)
open RjLLVM.Gen RjLLVM.Gen.Target RjLLVM.Gen.Source
open RjLLVM.Gen.CFG (CFSpec cfOutWords cfSrcAnalyze cfSrcAccesses joinF CExpr BExpr)
open RjLLVM.Gen.CFG.Target (CTgtResult cfTgtAnalyze CFacts)
open RjLLVM.Refinement RjLLVM.Refinement.TV3
open RjLLVM.LLVM.Projection
open RjLLVM.CheckedModule (envOk)
open RjLLVM.LLVM.Add3K (bufOf)

set_option warn.classDefReducibility false
attribute [local instance high] RjLLVM.ISA.fillRegs

set_option hygiene false in
local notation "cfg" => @WaveConfig.gfx1250R RjLLVM.ISA.fillRegs

/-! ## The content of a class -/

/-- The family of entry states meets the entry assumption on every input of the contract `C`. -/
def EntryOnC (C : EWIn → Prop) (code : Array (BitVec 32)) (sp : EWSpec) (eb : EWIn → Nat)
    (init : EWIn → Isa.cdna5.State cfg) : Prop :=
  ∀ i, C i → AbiEntry code sp.params i.bases i.bufs i.args (eb i) (init i)

/-- **The level-1 content of a class at the entry states** (module docstring): on the contract
`C`, `Strict` against the projected source and against `Full`, the permitted access log, the
environment model. -/
structure ClassSync (D : Definition) (dl : DataLayout) (sp : EWSpec) (C : EWIn → Prop)
    (init : EWIn → Isa.cdna5.State cfg) (Full : Beh EWIn (Result TV3.Obs)) : Prop where
  contract_sat : ∃ i, C i
  contract_sub : ∀ i, C i → ewC sp i
  projected : Strict (contractOf C contract_sat) (ewSrcAt D dl sp init).beh (ewTgtAt init)
  full : Strict (contractOf C contract_sat) Full (ewTgtAt init)
  log : ∀ i, C i → ∀ inp : Inputs, NoExternalReleases inp →
    ∃ v, Reach (mstep cfg Table.forms5 inp) noExit (init i) (.halt v) ∧
      (∀ o, Reach (mstep cfg Table.forms5 inp) noExit (init i) o → o.Done → o = .halt v) ∧
      ∃ es : List RjIsa.Mem.Access,
        v.cu.mem.vm.log = (init i).cu.mem.vm.log ++ es.toArray ∧
        v.cu.mem.vm.faults = (init i).cu.mem.vm.faults ∧
        ∀ e ∈ es, EntryPermitted sp.params i.bases sp.out (key e)
  envModel : ∀ i p, (ewTgtAt init).init i p → NoExternalReleases p.1

/-- **The per-work-item theorems of a class** (`LaneFidelity` on the lane inputs `ok`). -/
structure LaneFidelityW (D : Definition) (dl : DataLayout) (sp : EWSpec) (ok : LaneIn → Prop) :
    Prop where
  projection_refines_full :
    ∀ (fns : AssocMap FunctionId Definition) (decls : AssocMap FunctionId Declaration),
      (envOk : envOk fns decls = true) →
      ∀ Lf, (layoutsWf : LayoutsWf sp Lf) →
        Equiv ok (fullBeh fns decls D dl sp Lf) (projBeh D dl sp)
  full_source_defined :
    ∀ (fns : AssocMap FunctionId Definition) (decls : AssocMap FunctionId Declaration),
      (envOk : envOk fns decls = true) →
      ∀ Lf, (layoutsWf : LayoutsWf sp Lf) →
        SourceDefined ok (fullBeh fns decls D dl sp Lf)

/-- **The level-1 evidence of a class at the entry states** (module docstring). -/
structure ClassEvidence (D : Definition) (dl : DataLayout) (sp : EWSpec) (C : EWIn → Prop)
    (ok : LaneIn → Prop) (init : EWIn → Isa.cdna5.State cfg) : Prop where
  projected : ClassSync D dl sp C init (ewSrcAt D dl sp init).beh
  lane : LaneFidelityW D dl sp ok
  fidelity : ∀ (fns : AssocMap FunctionId Definition) (decls : AssocMap FunctionId Declaration),
    (envOk : envOk fns decls = true) → ∀ Lf, (layoutsWf : LayoutsWf sp Lf) →
      SourceFidelity C (ewSrcAt D dl sp init).beh (ewFullAt fns decls D dl sp init Lf)
  full : ∀ (fns : AssocMap FunctionId Definition) (decls : AssocMap FunctionId Declaration),
    (envOk : envOk fns decls = true) → ∀ Lf, (layoutsWf : LayoutsWf sp Lf) →
      ClassSync D dl sp C init (ewFullAt fns decls D dl sp init Lf)
  layout_exists : ∃ Lf, LayoutsWf sp Lf

/-- **The per-instruction access trace of a straight-line body** on the contract `C`
(`EWCheckedSyncAt.access`). -/
def OblAccess (sp : EWSpec) (C : EWIn → Prop) (body : Array (BitVec 32)) (eb : EWIn → Nat)
    (init : EWIn → Isa.cdna5.State cfg) : Prop :=
  ∃ P : List TI, (∀ b, BodyFacts b body 0 P) ∧
    (∀ i, C i → ∀ inp : Inputs,
      ∀ a ∈ progAccesses P (bodyEntryE (init i) inp), Permitted sp.params i.bases sp.out a) ∧
    ∀ i, C i → ∀ inp : Inputs, NoExternalReleases inp →
      ∀ j (hj : j < P.length), InstrAtE body (eb i) (init i) P sp i.bases inp j hj

/-! ## The classes -/

/-- The contract of the control-flow class: the launch contract. -/
abbrev cfC (sp : CFSpec) : EWIn → Prop := ewC sp.toEW

/-- The output of the control-flow class. -/
def cfOW (sp : CFSpec) : OutW := fun i => cfOutWords sp i.bufs i.args

/-- The contract of the class with obligations: the launch contract and the obligations. -/
def oblC (sp : EWSpec) (obls : List Obl) : EWIn → Prop :=
  fun i => ewC sp i ∧ OblsHold obls i.bufs i.args

/-- The output of the class with obligations. -/
def oblOW (sp : EWSpec) : OutW := fun i => outWords sp i.bufs i.args

/-- The source analysis of the control-flow class and the canonical contract descriptor. -/
structure BoundCF (src : Source) (entry : String) (c : ContractDesc) (sp : CFSpec) : Prop where
  spec : cfSrcAnalyze src.defn src.dl = some sp
  contract : ∃ accs, cfSrcAccesses src.defn sp = some accs ∧
    c = ContractDesc.ofSpec entry sp.params accs

/-- The source analysis with obligations and the canonical contract descriptor with the
obligations as the precondition. -/
structure BoundObl (src : Source) (entry : String) (c : ContractDesc) (sp : EWSpec)
    (obls : List Obl) : Prop where
  spec : srcAnalyzeX src.defn src.dl = some (sp, obls)
  contract : ∃ accs, srcAccesses src.defn sp = some accs ∧
    c = ContractDesc.ofSpecX entry sp.params accs obls

/-! ## Level 2 of the class with obligations -/

open RjLLVM.Timing (SafeIssue checkOk ScoreboardSafe)
open RjLLVM.Timing.Async
open RjLLVM.Refinement.Async

/-- **The checked-async content of a class at the entry** (`EWCheckedAsyncAt` on the contract `C`
with the output `ow`). -/
structure ClassAsyncAt (D : Definition) (dl : DataLayout) (sp : EWSpec) (C : EWIn → Prop)
    (ow : OutW) (body : Array (BitVec 32)) (init : EWIn → Isa.cdna5.State cfg)
    (Full : Beh EWIn (Result TV3.Obs)) (P : List TI) (k0 : Nat) : Prop where
  sync : ClassSync D dl sp C init Full
  code : (∀ b, BodyFacts b body 0 P) ∧ asyncOkB (ewText body) k0 P = true ∧
    (∃ ds, RjLLVM.Timing.decodeText (ewText body) = .ok ds ∧
      RjLLVM.Timing.effects ds = .ok (ewEffects body) ∧ bodyOpsB ds k0 P = true) ∧
    checkOk (ewEffects body) = true ∧ ScoreboardSafe (ewEffects body)
  asyncSafe : ∀ (i : EWIn) (inp : Inputs) (st : WState),
    WReach (ewAProg body P k0) (bodyEntryE (init i) inp) st → st.ended = false →
    ∀ e, (ewEffects body)[k0 + st.k]? = some e →
      SafeIssue e (ewBase body P k0 ++ st.pends k0)
  asyncRefinesSync : ∀ (i : EWIn) (inp : Inputs) (st : WState),
    WReach (ewAProg body P k0) (bodyEntryE (init i) inp) st → st.Halted →
    (∀ x, x ≠ .pcLo → x ≠ .pcHi →
      st.s.readCell x = (trun P (bodyEntryE (init i) inp)).1.readCell x) ∧
    st.M = (trun P (bodyEntryE (init i) inp)).2
  asyncObs : ∀ i, C i → ∀ inp : Inputs, NoExternalReleases inp → ∀ st : WState,
    WReach (ewAProg body P k0) (bodyEntryE (init i) inp) st → st.Halted →
    ∃ v, Reach (mstep cfg Table.forms5 inp) noExit (init i) (.halt v) ∧
      (∀ o, Reach (mstep cfg Table.forms5 inp) noExit (init i) o → o.Done → o = .halt v) ∧
      v.cu.mem.vm.mem.get = st.M ∧ tgtObs st.M = ewObsAtW sp ow init i
  asyncComplete : ∀ (i : EWIn) (inp : Inputs) (f : Nat → WState),
    WRun (ewAProg body P k0) (bodyEntryE (init i) inp) f → Fair f → ∃ n, (f n).Halted
  asyncCanComplete : ∀ (i : EWIn) (inp : Inputs), ∃ st,
    WReach (ewAProg body P k0) (bodyEntryE (init i) inp) st ∧ st.Halted
  assumptions : asyncAssumptions =
      ["A-ASYNC", "A-CAPTURE", "A-WAIT0", "A-STORE-VIS", "A-PREFETCH", "A-END"] ∧
    ∀ a ∈ asyncAssumptions, a ∈ RjLLVM.Timing.assumptions.map (·.1)
  isaProject : ∀ (i : EWIn) (inp : Inputs) (st : AsyncMode.State cfg),
    AsyncMode.Reach (isaProg (ewAProg body P k0)) (bodyEntryE (init i) inp) st →
    WReach (ewAProg body P k0) (bodyEntryE (init i) inp) (toW (ewAProg body P k0) st)
  isaSafe : ∀ (i : EWIn) (inp : Inputs) (st : AsyncMode.State cfg),
    AsyncMode.Reach (isaProg (ewAProg body P k0)) (bodyEntryE (init i) inp) st →
    st.ended = false → ∀ e, (ewEffects body)[k0 + st.k]? = some e →
      SafeIssue e (ewBase body P k0 ++ (toW (ewAProg body P k0) st).pends k0)
  isaRefinesSync : ∀ (i : EWIn) (inp : Inputs) (st : AsyncMode.State cfg),
    AsyncMode.Reach (isaProg (ewAProg body P k0)) (bodyEntryE (init i) inp) st →
    st.Halted →
    (∀ x, x ≠ .pcLo → x ≠ .pcHi →
      st.s.readCell x = (trun P (bodyEntryE (init i) inp)).1.readCell x) ∧
    st.M = (trun P (bodyEntryE (init i) inp)).2
  isaObs : ∀ i, C i → ∀ inp : Inputs, NoExternalReleases inp → ∀ st : AsyncMode.State cfg,
    AsyncMode.Reach (isaProg (ewAProg body P k0)) (bodyEntryE (init i) inp) st →
    st.Halted →
    ∃ v, Reach (mstep cfg Table.forms5 inp) noExit (init i) (.halt v) ∧
      (∀ o, Reach (mstep cfg Table.forms5 inp) noExit (init i) o → o.Done →
        o = .halt v) ∧
      v.cu.mem.vm.mem.get = st.M ∧ tgtObs st.M = ewObsAtW sp ow init i
  isaComplete : ∀ (i : EWIn) (inp : Inputs) (f : Nat → AsyncMode.State cfg),
    AsyncMode.Run (isaProg (ewAProg body P k0)) (bodyEntryE (init i) inp) f →
    AsyncMode.Fair f → ∃ n, (f n).Halted
  isaCanComplete : ∀ (i : EWIn) (inp : Inputs), ∃ st,
    AsyncMode.Reach (isaProg (ewAProg body P k0)) (bodyEntryE (init i) inp) st ∧
      st.Halted
  isaModel : isaCovered = ["A-ASYNC", "A-WAIT0", "A-END"] ∧
    isaAssumptions = ["A-CAPTURE", "A-STORE-VIS", "A-PREFETCH"] ∧
    (∀ a ∈ asyncAssumptions, a ∈ isaCovered ∨ a ∈ isaAssumptions) ∧
    AsyncMode.assumed = ["R-CAPTURE", "R-DATA"]

/-- **The asynchronous evidence of a class**: `ClassAsyncAt` against the projected source and
against the full module for every module table that `envOk` accepts and every family of layouts
with `LayoutsWf`. -/
structure ClassAsyncEvidence (D : Definition) (dl : DataLayout) (sp : EWSpec) (C : EWIn → Prop)
    (ow : OutW) (body : Array (BitVec 32)) (init : EWIn → Isa.cdna5.State cfg) : Prop where
  projected : ∃ P k0, ClassAsyncAt D dl sp C ow body init (ewSrcAt D dl sp init).beh P k0
  full : ∀ (fns : AssocMap FunctionId Definition) (decls : AssocMap FunctionId Declaration),
    (envOk : envOk fns decls = true) → ∀ Lf, (layoutsWf : LayoutsWf sp Lf) →
      ∃ P k0, ClassAsyncAt D dl sp C ow body init (ewFullAt fns decls D dl sp init Lf) P k0

/-- A condition reads only its leaves. -/
theorem bexpr_eval_congr {ps : List Param} {ρ ρ' : RjLLVM.Gen.Env}
    (hb : ∀ k, isPtrAt ps k = true → ρ.buf k = ρ'.buf k)
    (ha : ∀ i, isI32At ps i = true → ρ.arg i = ρ'.arg i) (hl : ρ.lane = ρ'.lane)
    (hw : ∀ k, isRsrcAt ps k = true → ∀ j < 32, ρ.bword k j = ρ'.bword k j) :
    ∀ c : BExpr, c.wf ps = true → c.eval ρ = c.eval ρ' := by
  intro c
  induction c with
  | tt | ff => exact fun _ => rfl
  | cmp p a b =>
    intro h; simp only [BExpr.wf, Bool.and_eq_true] at h
    simp only [BExpr.eval, LExpr.eval_congr hb ha hl hw a h.1, LExpr.eval_congr hb ha hl hw b h.2]
  | not a ih => intro h; simp only [BExpr.wf] at h; simp only [BExpr.eval, ih h]
  | and a b iha ihb | or a b iha ihb | xor a b iha ihb =>
    intro h; simp only [BExpr.wf, Bool.and_eq_true] at h
    simp only [BExpr.eval, iha h.1, ihb h.2]

/-- An expression with bound placeholders `bnd` reads only its leaves. -/
theorem lexpr_eval_congrIn {ps : List Param} {bnd : List Nat} {ρ ρ' : RjLLVM.Gen.Env}
    (hb : ∀ k, isPtrAt ps k = true → ρ.buf k = ρ'.buf k)
    (ha : ∀ i, (isI32At ps i || bnd.contains i) = true → ρ.arg i = ρ'.arg i)
    (hl : ρ.lane = ρ'.lane) : ∀ e : LExpr, e.wfIn ps bnd = true → e.eval ρ = e.eval ρ' := by
  intro e
  induction e with
  | buf k => exact fun h => hb k h
  | arg i => exact fun h => ha i h
  | lane => exact fun _ => hl
  | const _ => exact fun _ => rfl
  | bld => exact fun h => by simp [LExpr.wfIn] at h
  | ac o a b iha ihb =>
    intro h; simp only [LExpr.wfIn, Bool.and_eq_true] at h
    simp only [LExpr.eval, iha h.1, ihb h.2]
  | sub a b iha ihb =>
    intro h; simp only [LExpr.wfIn, Bool.and_eq_true] at h
    simp only [LExpr.eval, iha h.1, ihb h.2]
  | not a ih => intro h; simp only [LExpr.wfIn] at h; simp only [LExpr.eval, ih h]
  | shl a k ih | lshr a k ih | ashr a k ih =>
    intro h; simp only [LExpr.wfIn, Bool.and_eq_true] at h; simp only [LExpr.eval, ih h.1]
  | shlv a b iha ihb | lshrv a b iha ihb | ashrv a b iha ihb =>
    intro h; simp only [LExpr.wfIn, Bool.and_eq_true] at h
    simp only [LExpr.eval, iha h.1, ihb h.2]

/-- A condition with bound placeholders `bnd` reads only its leaves. -/
theorem bexpr_eval_congrIn {ps : List Param} {bnd : List Nat} {ρ ρ' : RjLLVM.Gen.Env}
    (hb : ∀ k, isPtrAt ps k = true → ρ.buf k = ρ'.buf k)
    (ha : ∀ i, (isI32At ps i || bnd.contains i) = true → ρ.arg i = ρ'.arg i)
    (hl : ρ.lane = ρ'.lane) : ∀ c : BExpr, c.wfIn ps bnd = true → c.eval ρ = c.eval ρ' := by
  intro c
  induction c with
  | tt | ff => exact fun _ => rfl
  | cmp p a b =>
    intro h; simp only [BExpr.wfIn, Bool.and_eq_true] at h
    simp only [BExpr.eval, lexpr_eval_congrIn hb ha hl a h.1, lexpr_eval_congrIn hb ha hl b h.2]
  | not a ih => intro h; simp only [BExpr.wfIn] at h; simp only [BExpr.eval, ih h]
  | and a b iha ihb | or a b iha ihb | xor a b iha ihb =>
    intro h; simp only [BExpr.wfIn, Bool.and_eq_true] at h
    simp only [BExpr.eval, iha h.1, ihb h.2]

/-- Setting one argument in both environments keeps them in agreement, with that argument
bound. -/
theorem setArg_congr {ps : List Param} {bnd : List Nat} {ρ ρ' : RjLLVM.Gen.Env}
    (ha : ∀ i, (isI32At ps i || bnd.contains i) = true → ρ.arg i = ρ'.arg i) (x : Nat)
    (v : BitVec 32) :
    ∀ i, (isI32At ps i || (x :: bnd).contains i) = true →
      (ρ.setArg x v).arg i = (ρ'.setArg x v).arg i := by
  intro i hi
  simp only [RjLLVM.Gen.Env.setArg]
  by_cases h : i = x
  · simp [h]
  · simp only [h, ↓reduceIte]
    refine ha i ?_
    simpa [List.contains_cons, h] using hi

/-- The accumulator of a loop reads only the leaves of its step. -/
theorem accAt_congrIn {ps : List Param} {bnd : List Nat} {ρ ρ' : RjLLVM.Gen.Env}
    (hb : ∀ k, isPtrAt ps k = true → ρ.buf k = ρ'.buf k)
    (ha : ∀ i, (isI32At ps i || bnd.contains i) = true → ρ.arg i = ρ'.arg i)
    (hl : ρ.lane = ρ'.lane) {step : LExpr}
    (hs : step.wfIn ps (RjLLVM.Gen.CFG.accIx :: RjLLVM.Gen.CFG.idxIx :: bnd) = true)
    (a : BitVec 32) : ∀ j, RjLLVM.Gen.CFG.accAt step ρ a j = RjLLVM.Gen.CFG.accAt step ρ' a j
  | 0 => rfl
  | j + 1 => by
    simp only [RjLLVM.Gen.CFG.accAt]
    rw [accAt_congrIn hb ha hl hs a j]
    refine lexpr_eval_congrIn (ρ := ρ.iter _ j) (ρ' := ρ'.iter _ j)
      (bnd := RjLLVM.Gen.CFG.accIx :: RjLLVM.Gen.CFG.idxIx :: bnd) hb ?_ hl step hs
    intro i hi
    have h1 := setArg_congr ha RjLLVM.Gen.CFG.accIx (RjLLVM.Gen.CFG.accAt step ρ' a j)
    have h2 := setArg_congr h1 RjLLVM.Gen.CFG.idxIx (BitVec.ofNat 32 j)
    refine h2 i ?_
    simp only [List.contains_cons, Bool.or_eq_true, beq_iff_eq] at hi ⊢
    rcases hi with h | h | h | h
    · exact .inl h
    · exact .inr (.inr (.inl h))
    · exact .inr (.inl h)
    · exact .inr (.inr (.inr h))

/-- A selected value with bound placeholders `bnd` reads only its leaves. -/
theorem cexpr_evalP_congrIn {ps : List Param} :
    ∀ (e : CExpr) (bnd : List Nat) {ρ ρ' : RjLLVM.Gen.Env},
    (∀ k, isPtrAt ps k = true → ρ.buf k = ρ'.buf k) →
    (∀ i, (isI32At ps i || bnd.contains i) = true → ρ.arg i = ρ'.arg i) → ρ.lane = ρ'.lane →
    e.wfIn ps bnd = true → e.evalP ρ = e.evalP ρ'
  | .leaf e, bnd, ρ, ρ', hb, ha, hl, h => by
    simp only [CExpr.wfIn] at h
    simp only [CExpr.evalP, lexpr_eval_congrIn hb ha hl e h]
  | .ite c a b, bnd, ρ, ρ', hb, ha, hl, h => by
    simp only [CExpr.wfIn, Bool.and_eq_true] at h
    simp only [CExpr.evalP, bexpr_eval_congrIn hb ha hl c h.1.1,
      cexpr_evalP_congrIn a bnd hb ha hl h.1.2, cexpr_evalP_congrIn b bnd hb ha hl h.2]
  | .unk, _, _, _, _, _, _, h => by simp [CExpr.wfIn] at h
  | .fold bd body, bnd, ρ, ρ', hb, ha, hl, h => by
    simp only [CExpr.wfIn, Bool.and_eq_true] at h
    obtain ⟨⟨⟨hc, hi⟩, hs⟩, hbody⟩ := h
    have hval : bd.val ρ = bd.val ρ' := by
      simp only [RjLLVM.Gen.CFG.LoopBind.val, lexpr_eval_congrIn hb ha hl _ hc,
        lexpr_eval_congrIn hb ha hl _ hi]
      exact accAt_congrIn hb ha hl hs _ _
    simp only [CExpr.evalP]
    rw [hval]
    exact cexpr_evalP_congrIn body (bd.x :: bnd) hb (setArg_congr ha _ _) hl hbody

/-- A selected value reads only its leaves. -/
theorem cexpr_evalP_congr {ps : List Param} {ρ ρ' : RjLLVM.Gen.Env}
    (hb : ∀ k, isPtrAt ps k = true → ρ.buf k = ρ'.buf k)
    (ha : ∀ i, isI32At ps i = true → ρ.arg i = ρ'.arg i) (hl : ρ.lane = ρ'.lane) :
    ∀ e : CExpr, e.wf ps = true → e.evalP ρ = e.evalP ρ' :=
  fun e h => cexpr_evalP_congrIn e [] hb (fun i hi => ha i (by simpa using hi)) hl h

theorem cexpr_eval_congr {ps : List Param} {ρ ρ' : RjLLVM.Gen.Env}
    (hb : ∀ k, isPtrAt ps k = true → ρ.buf k = ρ'.buf k)
    (ha : ∀ i, isI32At ps i = true → ρ.arg i = ρ'.arg i) (hl : ρ.lane = ρ'.lane)
    (e : CExpr) (h : e.wf ps = true) : e.eval ρ = e.eval ρ' := by
  simp only [CExpr.eval, cexpr_evalP_congr hb ha hl e h]

/-- **`ClassSync` from the TV3 content of the class** (`TV3AtW`), the contract's input, the
permitted log of every run to the halt, and the source fidelity of `Full`. -/
theorem ClassSync.of_tv3AtW {D : Definition} {dl : DataLayout} {sp : EWSpec} {C : EWIn → Prop}
    {ow : OutW} {init : EWIn → Isa.cdna5.State cfg} (h : TV3AtW D dl sp C ow init)
    (hptr : isPtrAt sp.params sp.out = true) (hsat : ∃ i, C i)
    (hlog : ∀ i, C i → ∀ inp : Inputs, NoExternalReleases inp →
      ∀ v, Reach (mstep cfg Table.forms5 inp) noExit (init i) (.halt v) →
        ∃ es : List RjIsa.Mem.Access,
          v.cu.mem.vm.log = (init i).cu.mem.vm.log ++ es.toArray ∧
          v.cu.mem.vm.faults = (init i).cu.mem.vm.faults ∧
          ∀ e ∈ es, EntryPermitted sp.params i.bases sp.out (key e))
    {Full : Beh EWIn (Result TV3.Obs)}
    (hF : SourceFidelity C (ewSrcAt D dl sp init).beh Full) :
    ClassSync D dl sp C init Full where
  contract_sat := hsat
  contract_sub := h.1
  projected := h.strict_projected hptr hsat
  full := h.strict_full hptr hsat hF
  log i hi inp hrel := by
    obtain ⟨v, hrun, huniq, -⟩ := (h.2 i hi).2.2 inp hrel
    exact ⟨v, hrun, huniq, hlog i hi inp hrel v hrun⟩
  envModel _ _ hp := hp.1

/-- **`ClassAsyncAt` from the class's level-1 content, its TV3 content, the entry assumption on
the contract and the Boolean check `asyncOkB` of the kernel text** (`ew_checked_async_at` on the
contract `C`). -/
theorem ClassAsyncAt.of_tv3AtW {D : Definition} {dl : DataLayout} {sp : EWSpec}
    {C : EWIn → Prop} {ow : OutW} {body : Array (BitVec 32)} {eb : EWIn → Nat}
    {init : EWIn → Isa.cdna5.State cfg} {Full : Beh EWIn (Result TV3.Obs)}
    (hsync : ClassSync D dl sp C init Full) (h3 : TV3AtW D dl sp C ow init)
    (hE : EntryOnC C (ewText body) sp eb init)
    (hptr : isPtrAt sp.params sp.out = true) {r : TgtResult}
    (htgt : tgtAnalyze sp.params body = some r) (hfacts : ∀ b, BodyFacts b body 0 r.prog)
    (hkr : r.kargRead ≤ 4096) (hloads : ∀ k ∈ r.loads, isPtrAt sp.params k = true ∧ k ≠ sp.out)
    (hout : r.out = sp.out) {k0 : Nat} (hck : asyncOkB (ewText body) k0 r.prog = true) :
    ClassAsyncAt D dl sp C ow body init Full r.prog k0 := by
  obtain ⟨ds, hd, hEf, hops, hcheck, hsafe, hA, hb, hbase, hisa⟩ := async_of_text hck
  have hobs : ∀ i, C i → ∀ inp : Inputs, NoExternalReleases inp → ∀ st : WState,
      WReach (ewAProg body r.prog k0) (bodyEntryE (init i) inp) st → st.Halted →
      ∃ v, Reach (mstep cfg Table.forms5 inp) noExit (init i) (.halt v) ∧
        (∀ o, Reach (mstep cfg Table.forms5 inp) noExit (init i) o → o.Done → o = .halt v) ∧
        v.cu.mem.vm.mem.get = st.M ∧ tgtObs st.M = ewObsAtW sp ow init i := by
    intro i hi inp hrel st hr hH
    have hc := h3.1 i hi
    obtain ⟨v, hrun, huniq, hvm⟩ :=
      ew_trun_halt_entry htgt hfacts hkr hloads hout hptr hc (hE i hi) hrel
    have hM := (async_refines_sync hA hb hbase hsafe hr hH).2
    obtain ⟨-, hin, htv⟩ := h3.2 i hi
    obtain ⟨v', hrun', huniq', hbytes', hframe'⟩ := htv inp hrel
    have hvv : Outcome.halt v = .halt v' := huniq' _ hrun trivial
    injection hvv with hvv
    subst hvv
    refine ⟨v, hrun, huniq, by rw [hvm, hM], ?_⟩
    rw [hM, ← hvm]
    exact obs_eq hptr hc hin hbytes' hframe'
  refine ⟨hsync, ⟨hfacts, hck, ⟨ds, hd, hEf, hops⟩, hcheck, hsafe⟩, ?_, ?_, hobs, ?_, ?_,
    ⟨rfl, asyncAssumptions_named⟩, ?_, ?_, ?_, ?_, ?_, ?_,
    ⟨rfl, rfl, isa_assumptions_split.1, AsyncMode.assumed_eq⟩⟩
  · intro i inp st hr hend e he
    exact async_safe hA hb hbase hsafe hr hend he
  · intro i inp st hr hH
    exact async_refines_sync hA hb hbase hsafe hr hH
  · intro i inp f hrun hfair
    exact fair_run_halts hrun hfair
  · intro i inp
    exact can_halt hA _
  · intro i inp st hr
    exact (isa_reach hA hisa hr).2
  · intro i inp st hr hend e he
    exact isa_safe hA hisa hb hbase hsafe hr hend he
  · intro i inp st hr hH
    exact isa_refines_sync hA hisa hb hbase hsafe hr hH
  · intro i hi inp hrel st hr hH
    exact hobs i hi inp hrel _ (isa_reach hA hisa hr).2 (isa_halted hisa hr hH)
  · intro i inp f hrun hfair
    exact isa_fair_halts hA hrun hfair
  · intro i inp
    exact isa_can_halt hA _

/-! ## The checks -/

/-- **The satisfiability check of the obligations**: every obligation holds in every work-item
on the all-zero buffers and arguments. Then the contract of the class with obligations has an
input (`oblC_sat`). -/
def oblsSatB (obls : List Obl) : Bool :=
  (List.finRange 32).all fun l => obls.all fun o => o.holds (laneEnv (fun _ _ => 0) (fun _ => 0) l)

theorem BoundCF.of_checks {text : String} {D : Definition} {dl : DataLayout} {top : TopLevel}
    {name : String} {c : ContractDesc} {sp : CFSpec} (hsrc : cfSrcAnalyze D dl = some sp)
    (hc : (cfSrcAccesses D sp).map (ContractDesc.ofSpec name sp.params) = some c) :
    BoundCF ⟨text, D, dl, top⟩ name c sp := by
  refine ⟨hsrc, ?_⟩
  cases ha : cfSrcAccesses D sp with
  | none => rw [ha] at hc; cases hc
  | some accs => rw [ha] at hc; exact ⟨accs, rfl, (Option.some.inj hc).symm⟩

theorem BoundObl.of_checks {text : String} {D : Definition} {dl : DataLayout} {top : TopLevel}
    {name : String} {c : ContractDesc} {sp : EWSpec} {obls : List Obl}
    (hsrc : srcAnalyzeX D dl = some (sp, obls))
    (hc : (srcAccesses D sp).map (fun accs => ContractDesc.ofSpecX name sp.params accs obls) =
      some c) :
    BoundObl ⟨text, D, dl, top⟩ name c sp obls := by
  refine ⟨hsrc, ?_⟩
  cases ha : srcAccesses D sp with
  | none => rw [ha] at hc; cases hc
  | some accs => rw [ha] at hc; exact ⟨accs, rfl, (Option.some.inj hc).symm⟩

theorem out_ptr_of_analyzeX {D : Definition} {dl : DataLayout} {sp : EWSpec} {obls : List Obl}
    (h : srcAnalyzeX D dl = some (sp, obls)) : isPtrAt sp.params sp.out = true := by
  have := (analyzedX h).1.wf
  simp only [EWSpec.wf, Bool.and_eq_true] at this
  exact this.1

/-- The level-1 content of the straight-line class is the content of its class. -/
theorem ClassSync.of_asmSync {D : Definition} {dl : DataLayout} {sp : EWSpec}
    {body : Array (BitVec 32)} {eb : EWIn → Nat} {init : EWIn → Isa.cdna5.State cfg}
    {Full : Beh EWIn (Result TV3.Obs)} (h : AsmSync D dl sp body eb init Full) :
    ClassSync D dl sp (ewC sp) init Full where
  contract_sat := h.checked.contract_sat.elim fun b hb => ⟨⟨b, fun _ _ => 0, fun _ => 0⟩, hb⟩
  contract_sub := fun _ hi => hi
  projected := h.checked.projected
  full := h.checked.full
  log := h.log
  envModel := h.checked.envModel

section Checks

variable {D : Definition} {dl : DataLayout} {body : Array (BitVec 32)}
  {eb : EWIn → Nat} {init : EWIn → Isa.cdna5.State cfg}

/-- **The level-1 evidence of the control-flow class** from the checks of `cf_tvF` (the join
`joinF`, which accepts every pair that `joinOk` accepts, and the folds of loops). -/
theorem ClassEvidence.of_cf_checks {sp : CFSpec} {r : CTgtResult}
    (hsrc : cfSrcAnalyze D dl = some sp)
    (htgt : cfTgtAnalyze sp.params body = some r) (hfacts : ∀ b, CFacts b body 0 r.prog)
    (hjoin : joinF sp.val r.val = true) (hout : r.out = sp.out) (hwf : sp.wf = true)
    (hkr : r.kargRead ≤ 4096) (hloads : ∀ k ∈ r.loads, isPtrAt sp.params k = true ∧ k ≠ sp.out)
    (hlen : sp.params.length ≤ 2 ^ 20)
    (hE : EntryOnC (cfC sp) (ewText body) sp.toEW eb init) :
    ClassEvidence D dl sp.toEW (cfC sp) (LaneIn.ok sp.toEW) init := by
  have hwf' : isPtrAt sp.params sp.out = true ∧ sp.val.wf sp.params = true := by
    simp only [CFSpec.wf, Bool.and_eq_true] at hwf; exact ⟨hwf.1, hwf.2.1⟩
  have hptr : isPtrAt sp.toEW.params sp.toEW.out = true := hwf'.1
  have hsat : ∃ i, cfC sp i := ⟨⟨satBases, fun _ _ => 0, fun _ => 0⟩, satBases_ok hlen⟩
  have hseq : ∀ i, cfC sp i → ∀ order : List Nat, order.Perm (List.range 32) →
      SeqRun D dl sp.toEW i.ptrs i.bufs i.args order (bufOf (i.bufs sp.toEW.out))
        (bufOf (cfOW sp i)) :=
    fun i hi order hp => RjLLVM.Gen.CFG.cf_kernel_source hsrc (srcBases_of hi) i.bufs i.args order hp
  have hk : KernelV sp.toEW.params body r.kargRead r.loads r.out (fun ρ => r.val.eval ρ) := by
    intro _ hrel _ _ _ _ _ _ Pr Pb Pe hJ hpc hlb hle hw0 hv hex hload hin hout _ _
    exact RjLLVM.Gen.CFG.Target.cf_kernel htgt hfacts hrel Pr Pb Pe hJ hpc hlb hle hw0 hv hex hload
      hin hout
  have h : TV3AtW D dl sp.toEW (cfC sp) (cfOW sp) init :=
    tv3AtW_of (fun _ hi => hi) hseq hk hout hptr hkr (fun k hk => (hloads k hk).1)
      (fun i _ l ρ hb ha hl _ => by
        show r.val.eval ρ = sp.val.eval (laneEnv i.bufs i.args l)
        rw [← RjLLVM.Gen.CFG.eval_eq_of_joinF hjoin]
        exact cexpr_eval_congr (ps := sp.params) (ρ := ρ) (ρ' := laneEnv i.bufs i.args l) hb ha hl
          sp.val hwf'.2) hE
  have hlog : ∀ i, cfC sp i → ∀ inp : Inputs, NoExternalReleases inp →
      ∀ v, Reach (mstep cfg Table.forms5 inp) noExit (init i) (.halt v) →
        ∃ es : List RjIsa.Mem.Access,
          v.cu.mem.vm.log = (init i).cu.mem.vm.log ++ es.toArray ∧
          v.cu.mem.vm.faults = (init i).cu.mem.vm.faults ∧
          ∀ e ∈ es, EntryPermitted sp.toEW.params i.bases sp.toEW.out (key e) :=
    fun i hi _ hrel => cf_log_permitted_entry (sp := sp.toEW) htgt hfacts hkr hloads hout hptr hi
      (hE i hi) hrel
  have hseqE : ∀ fns decls, envOk fns decls = true → ∀ Lf, LayoutsWf sp.toEW Lf →
      ∀ i, cfC sp i → ∀ order : List Nat, order.Perm (List.range 32) →
        SeqRunE fns decls D dl (Lf i.ptrs) i.bufs i.args order (bufOf (i.bufs sp.toEW.out))
          (bufOf (cfOW sp i)) :=
    fun _ _ henv Lf hL i hi order hp =>
      cf_full_seqRun hsrc henv Lf hL i.ptrs (srcBases_of hi) i.bufs i.args order hp
  have hfid : ∀ fns decls, envOk fns decls = true → ∀ Lf, LayoutsWf sp.toEW Lf →
      SourceFidelity (cfC sp) (ewSrcAt D dl sp.toEW init).beh
        (ewFullAt fns decls D dl sp.toEW init Lf) :=
    fun fns decls henv Lf hL => fullAtW_fidelity hptr hseq (hseqE fns decls henv Lf hL)
  exact {
    projected := ClassSync.of_tv3AtW h hptr hsat hlog ⟨Refines.refl _ _, h.src_defined hptr⟩
    lane := {
      projection_refines_full := fun _ _ henv Lf hL => cf_projection_refines_full hsrc henv Lf hL
      full_source_defined := fun _ _ henv Lf hL i hi => by
        have key := cf_callE_results hsrc hi (Lf i.bases) (hL _ hi.1) (envAllow_of_envOk henv)
        exact ⟨⟨_, (key _).2 rfl⟩, fun r hr => ⟨_, (key r).1 hr⟩⟩ }
    fidelity := hfid
    full := fun fns decls henv Lf hL =>
      ClassSync.of_tv3AtW h hptr hsat hlog (hfid fns decls henv Lf hL)
    layout_exists := RjLLVM.Refinement.TV3.layout_exists hptr }

/-- The TV3 content of the class with obligations, from the checks of `ew_seq_tv`. -/
theorem oblTV3AtW {sp : EWSpec} {obls : List Obl} {r : TgtResult}
    (hsrc : srcAnalyzeX D dl = some (sp, obls))
    (htgt : tgtAnalyze sp.params body = some r) (hfacts : ∀ b, BodyFacts b body 0 r.prog)
    (hjoin : rnormE sp.expr = rnormE r.expr) (hout : r.out = sp.out) (hwf : sp.wf = true)
    (hkr : r.kargRead ≤ 4096) (hloads : ∀ k ∈ r.loads, isPtrAt sp.params k = true ∧ k ≠ sp.out)
    (hE : EntryOnC (oblC sp obls) (ewText body) sp eb init) :
    TV3AtW D dl sp (oblC sp obls) (oblOW sp) init := by
  have hwf' : isPtrAt sp.params sp.out = true ∧ sp.expr.wf sp.params = true := by
    simpa [EWSpec.wf] using hwf
  exact tv3AtW_of (fun _ hi => hi.1)
    (fun i hi order hp => ew_kernel_sourceX hsrc (srcBases_of hi.1) i.bufs i.args hi.2 order hp)
    (EWKernel.toV (ew_kernel htgt hfacts)) hout hwf'.1 hkr
      (fun k hk => (hloads k hk).1)
      (fun i _ l ρ hb ha hl hw => by
        show r.expr.eval ρ = sp.expr.eval (laneEnv i.bufs i.args l)
        rw [← eval_eq_of_rnormE_eq hjoin]
        exact LExpr.eval_congr (ps := sp.params) (ρ := ρ) (ρ' := laneEnv i.bufs i.args l) hb ha hl
          (fun k hk j hj => by rw [hw k hk j hj]; simp only [laneEnv, dif_pos hj]) sp.expr hwf'.2) hE

/-- **The level-1 evidence of the class with obligations** from the checks of `ew_seq_tv`, and
the per-instruction access trace. -/
theorem oblEvidence_of_checks {sp : EWSpec} {obls : List Obl} {r : TgtResult}
    (hsrc : srcAnalyzeX D dl = some (sp, obls))
    (htgt : tgtAnalyze sp.params body = some r) (hfacts : ∀ b, BodyFacts b body 0 r.prog)
    (hjoin : rnormE sp.expr = rnormE r.expr) (hout : r.out = sp.out) (hwf : sp.wf = true)
    (hkr : r.kargRead ≤ 4096) (hloads : ∀ k ∈ r.loads, isPtrAt sp.params k = true ∧ k ≠ sp.out)
    (hlen : sp.params.length ≤ 2 ^ 20) (hsat : oblsSatB obls = true)
    (hE : EntryOnC (oblC sp obls) (ewText body) sp eb init) :
    ClassEvidence D dl sp (oblC sp obls) (LaneIn.okX sp obls) init ∧
      OblAccess sp (oblC sp obls) body eb init := by
  have hwf' : isPtrAt sp.params sp.out = true ∧ sp.expr.wf sp.params = true := by
    simpa [EWSpec.wf] using hwf
  have hptr := hwf'.1
  have hsat' : ∃ i, oblC sp obls i := ⟨⟨satBases, fun _ _ => 0, fun _ => 0⟩, satBases_ok hlen,
    fun l o ho => by
      have := List.all_eq_true.1 hsat l (List.mem_finRange l)
      exact List.all_eq_true.1 this o ho⟩
  have hseq : ∀ i, oblC sp obls i → ∀ order : List Nat, order.Perm (List.range 32) →
      SeqRun D dl sp i.ptrs i.bufs i.args order (bufOf (i.bufs sp.out)) (bufOf (oblOW sp i)) :=
    fun i hi order hp => ew_kernel_sourceX hsrc (srcBases_of hi.1) i.bufs i.args hi.2 order hp
  have h : TV3AtW D dl sp (oblC sp obls) (oblOW sp) init :=
    tv3AtW_of (fun _ hi => hi.1) hseq (EWKernel.toV (ew_kernel htgt hfacts)) hout hptr hkr
      (fun k hk => (hloads k hk).1)
      (fun i _ l ρ hb ha hl hw => by
        show r.expr.eval ρ = sp.expr.eval (laneEnv i.bufs i.args l)
        rw [← eval_eq_of_rnormE_eq hjoin]
        exact LExpr.eval_congr (ps := sp.params) (ρ := ρ) (ρ' := laneEnv i.bufs i.args l) hb ha hl
          (fun k hk j hj => by rw [hw k hk j hj]; simp only [laneEnv, dif_pos hj]) sp.expr hwf'.2) hE
  have hlog : ∀ i, oblC sp obls i → ∀ inp : Inputs, NoExternalReleases inp →
      ∀ v, Reach (mstep cfg Table.forms5 inp) noExit (init i) (.halt v) →
        ∃ es : List RjIsa.Mem.Access,
          v.cu.mem.vm.log = (init i).cu.mem.vm.log ++ es.toArray ∧
          v.cu.mem.vm.faults = (init i).cu.mem.vm.faults ∧
          ∀ e ∈ es, EntryPermitted sp.params i.bases sp.out (key e) :=
    fun i hi _ hrel => ew_log_permitted_entry htgt hfacts hkr hloads hout hptr hi.1 (hE i hi) hrel
  have hfid : ∀ fns decls, envOk fns decls = true → ∀ Lf, LayoutsWf sp Lf →
      SourceFidelity (oblC sp obls) (ewSrcAt D dl sp init).beh (ewFullAt fns decls D dl sp init Lf) :=
    fun _ _ henv Lf hL => fullAtW_fidelity hptr hseq fun i hi order hp =>
      full_seqRunX hsrc henv Lf hL i.ptrs (srcBases_of hi.1) i.bufs i.args hi.2 order hp
  refine ⟨{
    projected := ClassSync.of_tv3AtW h hptr hsat' hlog ⟨Refines.refl _ _, h.src_defined hptr⟩
    lane := {
      projection_refines_full := fun _ _ henv Lf hL => projection_refines_fullX hsrc henv Lf hL
      full_source_defined := fun _ _ henv Lf hL => (full_source_definedX hsrc henv Lf hL).1 }
    fidelity := hfid
    full := fun fns decls henv Lf hL =>
      ClassSync.of_tv3AtW h hptr hsat' hlog (hfid fns decls henv Lf hL)
    layout_exists := RjLLVM.Refinement.TV3.layout_exists hptr }, ?_⟩
  exact ⟨r.prog, hfacts, fun i hi inp =>
    ew_tgt_access_entry htgt hkr hloads hout hptr hi.1 (hE i hi) inp, fun i hi _ hrel j hj =>
    ew_tgt_trace_entry htgt hfacts hkr hloads hout hptr hi.1 (hE i hi) hrel j hj⟩

/-- **The level-2 evidence of the class with obligations** from the checks of
`oblEvidence_of_checks` and the Boolean timing check `asyncOkB`. -/
theorem oblAsync_of_checks {sp : EWSpec} {obls : List Obl} {r : TgtResult}
    (hsrc : srcAnalyzeX D dl = some (sp, obls))
    (htgt : tgtAnalyze sp.params body = some r) (hfacts : ∀ b, BodyFacts b body 0 r.prog)
    (hjoin : rnormE sp.expr = rnormE r.expr) (hout : r.out = sp.out) (hwf : sp.wf = true)
    (hkr : r.kargRead ≤ 4096) (hloads : ∀ k ∈ r.loads, isPtrAt sp.params k = true ∧ k ≠ sp.out)
    (hlen : sp.params.length ≤ 2 ^ 20) (hsat : oblsSatB obls = true) {k0 : Nat}
    (hck : asyncOkB (ewText body) k0 r.prog = true)
    (hE : EntryOnC (oblC sp obls) (ewText body) sp eb init) :
    ClassAsyncEvidence D dl sp (oblC sp obls) (oblOW sp) body init := by
  have hptr : isPtrAt sp.params sp.out = true := by
    simp only [EWSpec.wf, Bool.and_eq_true] at hwf
    exact hwf.1
  have ev := (oblEvidence_of_checks hsrc htgt hfacts hjoin hout hwf hkr hloads hlen hsat hE).1
  have h := oblTV3AtW hsrc htgt hfacts hjoin hout hwf hkr hloads hE
  exact ⟨⟨r.prog, k0, ClassAsyncAt.of_tv3AtW ev.projected h hE hptr htgt hfacts hkr hloads hout
      hck⟩, fun fns decls henv Lf hL => ⟨r.prog, k0,
    ClassAsyncAt.of_tv3AtW (ev.full fns decls henv Lf hL) h hE hptr htgt hfacts hkr hloads hout
      hck⟩⟩

end Checks

/-- The checked-async content of the straight-line class is the content of its class
(`ClassAsyncAt` on the launch contract, with `outWords`). -/
theorem ClassAsyncAt.of_ew {D : Definition} {dl : DataLayout} {sp : EWSpec}
    {body : Array (BitVec 32)} {eb : EWIn → Nat} {init : EWIn → Isa.cdna5.State cfg}
    {Full : Beh EWIn (Result TV3.Obs)} {P : List TI} {k0 : Nat}
    (hs : AsmSync D dl sp body eb init Full)
    (ha : EWCheckedAsyncAt D dl sp body eb init Full P k0) :
    ClassAsyncAt D dl sp (ewC sp) (oblOW sp) body init Full P k0 where
  sync := ClassSync.of_asmSync hs
  code := ha.code
  asyncSafe := ha.asyncSafe
  asyncRefinesSync := ha.asyncRefinesSync
  asyncObs := ha.asyncObs
  asyncComplete := ha.asyncComplete
  asyncCanComplete := ha.asyncCanComplete
  assumptions := ha.assumptions
  isaProject := ha.isaProject
  isaSafe := ha.isaSafe
  isaRefinesSync := ha.isaRefinesSync
  isaObs := ha.isaObs
  isaComplete := ha.isaComplete
  isaCanComplete := ha.isaCanComplete
  isaModel := ha.isaModel

/-! ## The claims -/

/-- **The claim of the control-flow class** (module docstring). -/
def AsmClaimCF (src : Source) (code : Array (BitVec 32)) (entry : String) (c : ContractDesc) :
    Profile → Prop
  | .legacySync => False
  | .checkedSync => ∃ sp, BoundCF src entry c sp ∧ ModuleEnv src entry ∧
      ∃ body, code = ewText body ∧ EntrySat code sp.toEW ∧ ∀ eb init,
        EntryOnC (cfC sp) code sp.toEW eb init →
          ClassEvidence src.defn src.dl sp.toEW (cfC sp) (LaneIn.ok sp.toEW) init
  | .checkedAsync => False

/-- **The claim of the class with obligations** (module docstring). -/
def AsmClaimObl (src : Source) (code : Array (BitVec 32)) (entry : String) (c : ContractDesc) :
    Profile → Prop
  | .legacySync => False
  | .checkedSync => ∃ sp obls, BoundObl src entry c sp obls ∧ ModuleEnv src entry ∧
      ∃ body, code = ewText body ∧ EntrySat code sp ∧ ∀ eb init,
        EntryOnC (oblC sp obls) code sp eb init →
          ClassEvidence src.defn src.dl sp (oblC sp obls) (LaneIn.okX sp obls) init ∧
            OblAccess sp (oblC sp obls) body eb init
  | .checkedAsync => ∃ sp obls, BoundObl src entry c sp obls ∧ ModuleEnv src entry ∧
      ∃ body, code = ewText body ∧ EntrySat code sp ∧ ∀ eb init,
        EntryOnC (oblC sp obls) code sp eb init →
          (ClassEvidence src.defn src.dl sp (oblC sp obls) (LaneIn.okX sp obls) init ∧
            OblAccess sp (oblC sp obls) body eb init) ∧
          ClassAsyncEvidence src.defn src.dl sp (oblC sp obls) (oblOW sp) body init

end RjLLVM.Strict
