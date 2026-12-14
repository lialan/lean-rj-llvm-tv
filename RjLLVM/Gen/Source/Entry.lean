-- SPDX-License-Identifier: MIT
import RjLLVM.Gen.Source.Lane

/-!
# The call of a work-item

`laneCall`: work-item `l` calls the definition with the arguments `argVals` (pointer parameter `k`
is allocation `k + 1` at base `bases k`; `i32` parameter `k` is `args k`) from the memory
`memD` (the bytes `b` for `out`, `bufOf (bufs k)` for the other pointer parameters).

`lane_detHalts`: if `srcAnalyze D dl = some sp`, the call is a state of `run_detHalts`: its only
frame runs the decoded instructions, with registers that agree with `initCtx`. So the call has
one behaviour: it halts and leaves `out` with word `l` replaced by `sp.expr` evaluated in
work-item `l`.
-/

set_option linter.unusedSimpArgs false

namespace RjLLVM.Gen.Source

open LeanNanoLlvm LeanNanoLlvm.AST LeanNanoLlvm.Semantics RjLLVM.LLVM
open RjLLVM.LLVM.Fill (valByte valBytes wrBytes laneCfg)
open RjLLVM.LLVM.Add3K (bufOf bufObj)

/-- The argument values of the parameters from parameter `k` on. -/
def argVals (bases : Nat → BitVec 64) (args : Nat → BitVec 32) : Nat → List Param →
    List RegisterValue
  | _, [] => []
  | k, .ptr :: ps => .ptr 1 (.value (basePtr k (bases k))) :: argVals bases args (k + 1) ps
  | k, .i32 :: ps => .bv 32 (.value (args k)) :: argVals bases args (k + 1) ps
  | k, .rsrc :: ps => .ptr 8 (.value (rsrcPtr k (bases k))) :: argVals bases args (k + 1) ps

/-- **The call of work-item `l`**, from the memory whose `out` bytes are `b`. -/
def laneCall (D : Definition) (dl : DataLayout) (sp : EWSpec) (bases : Nat → BitVec 64)
    (bufs : Nat → Fin 32 → BitVec 32) (args : Nat → BitVec 32) (b : Array MemByte) (l : Nat) :
    Config :=
  initCallConfig (laneCfg l) dl (memD sp bases bufs b) ∅ ∅ D (argVals bases args 0 sp.params)

/-! ## What the analysis checked -/

/-- The facts `srcAnalyze` checks on the declaration and the data layout. -/
structure Analyzed (D : Definition) (dl : DataLayout) (sp : EWSpec) : Prop where
  dl : dlOk dl = true
  scal : D.prototype.hasScalable = false
  nr : D.prototype.isNoReturn = false
  phi : D.phisChoiceFree = true
  attrs : D.prototype.argAttrs.all (·.all attrOk) = true
  wf : sp.wf = true

/-- The shape `srcAnalyze` checks: one block of decoded instructions whose abstract run stores
`sp.expr` to `out`. -/
def Shaped (D : Definition) (sp : EWSpec) (argTys : List LlvmType) (bid : BlockId) (code : Code)
    (tid : InstructionId) (ss : List SInstr) : Prop :=
  D.prototype.type = .function .void argTys false ∧ D.blocks = [⟨bid, code, (tid, .retVoid)⟩] ∧
  paramsOf argTys = some sp.params ∧ decodeAll code = some ss ∧
  D.args.length = sp.params.length ∧
  absRun (initCtx 0 D.args sp.params []) none ss = some (some (sp.out, sp.expr)) ∧
  absBldOk sp.out (initCtx 0 D.args sp.params []) none ss = true ∧
  rsrcAttrsOk sp.params D.prototype.argAttrs = true

theorem analyzedX {D : Definition} {dl : DataLayout} {sp : EWSpec} {obls : List Obl}
    (h : srcAnalyzeX D dl = some (sp, obls)) :
    Analyzed D dl sp ∧ ∃ argTys bid code tid ss, Shaped D sp argTys bid code tid ss ∧
      obls = absObl (initCtx 0 D.args sp.params []) none ss := by
  unfold srcAnalyzeX at h
  split at h
  · rename_i hc
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
    obtain ⟨⟨⟨⟨hdl, hsc⟩, hnr⟩, hphi⟩, hat⟩ := hc
    split at h
    · rename_i argTys bid code tid hty hbl
      split at h
      · rename_i ps ss hps hss
        split at h
        · rename_i hlen
          split at h
          · rename_i k e hrun
            split at h
            · rename_i hwf
              cases h
              simp only [Bool.and_eq_true] at hwf
              exact ⟨⟨hdl, hsc, hnr, hphi, hat, hwf.1.1⟩, argTys, bid, code, tid, ss,
                ⟨hty, hbl, hps, hss, by simpa using hlen, hrun, hwf.1.2, hwf.2⟩, rfl⟩
            · cases h
          · cases h
        · cases h
      · cases h
    · cases h
  · cases h

theorem analyzed {D : Definition} {dl : DataLayout} {sp : EWSpec} (h : srcAnalyze D dl = some sp) :
    Analyzed D dl sp ∧ ∃ argTys bid code tid ss, Shaped D sp argTys bid code tid ss := by
  obtain ⟨hA, argTys, bid, code, tid, ss, hS, -⟩ := analyzedX (srcAnalyze_X h)
  exact ⟨hA, argTys, bid, code, tid, ss, hS⟩

/-- `analyzed`, with the obligations of the abstract run: there are none. -/
theorem analyzed0 {D : Definition} {dl : DataLayout} {sp : EWSpec} (h : srcAnalyze D dl = some sp) :
    Analyzed D dl sp ∧ ∃ argTys bid code tid ss, Shaped D sp argTys bid code tid ss ∧
      absObl (initCtx 0 D.args sp.params []) none ss = [] := by
  obtain ⟨hA, argTys, bid, code, tid, ss, hS, ho⟩ := analyzedX (srcAnalyze_X h)
  exact ⟨hA, argTys, bid, code, tid, ss, hS, ho.symm⟩

/-! ## Binding the arguments -/

/-- An argument value that every attribute of `attrOk` leaves as it is: a defined `i32`, or a
pointer to the start of a live, accessible 128-byte object at a 4-byte aligned, non-null address. -/
def ArgFine (dl : DataLayout) (mem : MemoryState) (v : RegisterValue) : Prop :=
  (∃ x : BitVec 32, v = .bv 32 (.value x)) ∨
  (∃ p : Pointer, v = .ptr 1 (.value p) ∧ p.isNull dl 1 = false ∧ p.addr.toNat % 4 = 0 ∧
    ∃ mo, mem.resolveObject? p = some mo ∧ mo.state = .alive ∧
      mem.isInaccessible mo.allocId = false ∧ mo.size = 128 ∧ mo.baseAddr = p.addr.toNat)

theorem attrOk_single {dl : DataLayout} {mem : MemoryState} {ty : LlvmType} {v : RegisterValue}
    (hv : ArgFine dl mem v) {a : ValueAttr} (ha : attrOk a = true) :
    applySingleAttrPure dl mem ty v a = .ok v := by
  rcases hv with ⟨x, rfl⟩ | ⟨p, rfl, hnull, hal, mo, hmo, hst, hacc, hsz, hbase⟩
  · cases a <;> simp [attrOk] at ha <;>
      simp [applySingleAttrPure, liftUnaryPure, RegisterValue.containsPoison]
  · cases a with
    | noundef => simp [applySingleAttrPure, RegisterValue.containsPoison]
    | nonnull => simp [applySingleAttrPure, liftUnaryPure, hnull]
    | align a =>
      simp only [attrOk, beq_iff_eq] at ha
      have : p.addr.toNat % a = 0 := Nat.mod_eq_zero_of_dvd
        (Nat.dvd_trans (Nat.dvd_of_mod_eq_zero ha) (Nat.dvd_of_mod_eq_zero hal))
      simp [applySingleAttrPure, liftUnaryPure, this]
    | dereferenceable n =>
      simp only [attrOk, decide_eq_true_eq] at ha
      simp [applySingleAttrPure, hnull, hmo, hst, hacc, hsz, hbase]
      exact ⟨by simpa [MemoryState.isInaccessible] using hacc, ha⟩
    | dereferenceableOrNull n =>
      simp only [attrOk, decide_eq_true_eq] at ha
      simp [applySingleAttrPure, hnull, hmo, hst, hacc, hsz, hbase]
      exact ⟨by simpa [MemoryState.isInaccessible] using hacc, ha⟩
    | _ => simp [attrOk] at ha <;> simp [applySingleAttrPure]

theorem attrsSeq_id {dl : DataLayout} {mem : MemoryState} {ty : LlvmType} {v : RegisterValue}
    (hv : ArgFine dl mem v) :
    ∀ attrs : List ValueAttr, (∀ a ∈ attrs, attrOk a = true) →
      applyValueAttrsSeq dl mem ty v attrs = .ok v
  | [], _ => rfl
  | a :: as, h => by
    simp only [applyValueAttrsSeq, attrOk_single hv (h a List.mem_cons_self)]
    exact attrsSeq_id hv as (fun x hx => h x (List.mem_cons_of_mem _ hx))

theorem attrs_id {dl : DataLayout} {mem : MemoryState} {ty : LlvmType} {v : RegisterValue}
    (hv : ArgFine dl mem v) (attrs : List ValueAttr) (h : attrs.all attrOk = true) :
    applyValueAttrsPure dl mem ty v attrs = .ok v := by
  have h' : ∀ a ∈ attrs, attrOk a = true := by simpa using h
  match attrs, h' with
  | [], _ => rfl
  | [a], h' => exact attrOk_single hv (h' a List.mem_cons_self)
  | a :: b :: rest, h' =>
    show applyValueAttrsSeq dl mem ty v (orderValueAttrs (a :: b :: rest)) = .ok v
    exact attrsSeq_id hv _ (fun x hx => by
      simp only [orderValueAttrs, List.mem_append, List.mem_filter] at hx
      rcases hx with ((⟨hx, _⟩ | ⟨hx, _⟩) | ⟨hx, _⟩) | ⟨hx, _⟩ <;> exact h' x hx)

theorem attrs_id8 {dl : DataLayout} {mem : MemoryState} {ty : LlvmType} (p : Pointer)
    (attrs : List ValueAttr) (h : attrs.all attrOk8 = true) :
    applyValueAttrsPure dl mem ty (.ptr 8 (.value p)) attrs = .ok (.ptr 8 (.value p)) := by
  have h' : ∀ a ∈ attrs, attrOk8 a = true := by simpa using h
  have hs : ∀ a, attrOk8 a = true →
      applySingleAttrPure dl mem ty (.ptr 8 (.value p)) a = .ok (.ptr 8 (.value p)) := by
    intro a ha
    cases a <;> simp [attrOk8] at ha <;>
      simp [applySingleAttrPure, RegisterValue.containsPoison]
  have hseq : ∀ as : List ValueAttr, (∀ a ∈ as, attrOk8 a = true) →
      applyValueAttrsSeq dl mem ty (.ptr 8 (.value p)) as = .ok (.ptr 8 (.value p)) := by
    intro as
    induction as with
    | nil => intro _; rfl
    | cons a as ih =>
      intro h
      simp only [applyValueAttrsSeq, hs a (h a List.mem_cons_self)]
      exact ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
  match attrs, h' with
  | [], _ => rfl
  | [a], h' => exact hs a (h' a List.mem_cons_self)
  | a :: b :: rest, h' =>
    show applyValueAttrsSeq dl mem ty _ (orderValueAttrs (a :: b :: rest)) = .ok _
    exact hseq _ (fun x hx => by
      simp only [orderValueAttrs, List.mem_append, List.mem_filter] at hx
      rcases hx with ((⟨hx, _⟩ | ⟨hx, _⟩) | ⟨hx, _⟩) | ⟨hx, _⟩ <;> exact h' x hx)

theorem byvalDeferred_ok8 (attrs : List ValueAttr) (h : attrs.all attrOk8 = true) :
    (byvalDeferredAttrs attrs).all attrOk8 = true := by
  unfold byvalDeferredAttrs
  split
  · rfl
  · exact h

theorem byvalDeferred_ok (attrs : List ValueAttr) (h : attrs.all attrOk = true) :
    (byvalDeferredAttrs attrs).all attrOk = true := by
  unfold byvalDeferredAttrs
  split
  · rfl
  · exact h

theorem paramsOf_length : ∀ {tys : List LlvmType} {ps : List Param}, paramsOf tys = some ps →
    tys.length = ps.length
  | [], ps, h => by simp [paramsOf] at h; subst h; rfl
  | t :: ts, ps, h => by
    simp only [paramsOf] at h
    split at h
    · rename_i p ps' _ h2
      cases h
      simp [paramsOf_length h2]
    · cases h

theorem argVals_length (bases : Nat → BitVec 64) (args : Nat → BitVec 32) :
    ∀ (k : Nat) (ps : List Param), (argVals bases args k ps).length = ps.length
  | _, [] => rfl
  | k, .ptr :: ps => by simp [argVals, argVals_length bases args (k + 1) ps]
  | k, .i32 :: ps => by simp [argVals, argVals_length bases args (k + 1) ps]
  | k, .rsrc :: ps => by simp [argVals, argVals_length bases args (k + 1) ps]

theorem bind_go (dl : DataLayout) (mem : MemoryState) (attrsL : List (List ValueAttr))
    (hattr : attrsL.all (·.all attrOk) = true) (P : List Param) (bases : Nat → BitVec 64)
    (bufs : Nat → Fin 32 → BitVec 32) (args : Nat → BitVec 32) (l : Fin 32)
    (hfine : ∀ k, isPtrAt P k = true → ArgFine dl mem (.ptr 1 (.value (basePtr k (bases k)))))
    (h8 : ∀ k, isRsrcAt P k = true → (attrsL.getD k []).all attrOk8 = true) :
    ∀ (tys : List LlvmType) (i : Nat) (nms : List RawId) (acc : AssocMap Identifier RegisterValue)
      (Γ : Ctx), paramsOf tys = some (P.drop i) → nms.length = (P.drop i).length →
      CtxOk P (laneEnv bufs args l) bases l.val Γ acc →
      ∃ regs, bindFrameArgs.go dl mem attrsL [] i tys nms (argVals bases args i (P.drop i)) acc =
          .ok regs ∧
        CtxOk P (laneEnv bufs args l) bases l.val (initCtx i nms (P.drop i) Γ) regs
  | [], i, nms, acc, Γ, hps, hlen, hΓ => by
    simp only [paramsOf, Option.some.injEq] at hps
    rw [← hps] at hlen ⊢
    cases nms with
    | nil => exact ⟨acc, by simp [argVals, bindFrameArgs.go], by simpa [initCtx] using hΓ⟩
    | cons => simp at hlen
  | t :: ts, i, nms, acc, Γ, hps, hlen, hΓ => by
    simp only [paramsOf] at hps
    split at hps
    · rename_i p ps hp hts
      cases hps' : P.drop i with
      | nil => rw [hps'] at hps; cases hps
      | cons p' ps' =>
      rw [hps'] at hps hlen
      simp only [Option.some.injEq, List.cons.injEq] at hps
      obtain ⟨rfl, rfl⟩ := hps
      have hdrop : P.drop (i + 1) = ps := by rw [← List.drop_drop, hps']; rfl
      have hget : P[i]? = some p := by
        have := congrArg (·[0]?) hps'
        simpa [List.getElem?_drop] using this
      cases nms with
      | nil => simp at hlen
      | cons nm nms =>
      have hattrs : (byvalDeferredAttrs (withSiteAttrs (attrsL.getD i []) (([] : List (List ValueAttr)).getD i []))).all attrOk = true := by
        apply byvalDeferred_ok
        simp only [List.getD_nil, withSiteAttrs_nil]
        cases hg : attrsL[i]? with
        | none => simp [List.getD, hg]
        | some as =>
          simp only [List.getD, hg, Option.getD_some]
          have := List.all_eq_true.1 hattr as (List.mem_of_getElem? hg)
          simpa using this
      have hlen' : nms.length = ps.length := by simpa using hlen
      cases p with
      | ptr =>
        simp only [paramOf] at hp
        split at hp
        · cases hp
          have hk : isPtrAt P i = true := by simp [isPtrAt, hget, Param.isPtr]
          obtain ⟨regs, h1, h2⟩ := bind_go dl mem attrsL hattr P bases bufs args l hfine h8 ts (i + 1) nms
            (acc.insert (.local_id nm) ((AVal.ptr i).conc (laneEnv bufs args l) bases l.val))
            ((nm, AVal.ptr i) :: Γ) (by rw [hdrop]; exact hts) (by rw [hdrop]; exact hlen')
            (hΓ.cons nm (.ptr i) hk)
          refine ⟨regs, ?_, ?_⟩
          · rw [hdrop] at h1
            simp only [argVals, bindFrameArgs.go, RegisterValue.matchesType, beq_self_eq_true,
              Bool.not_true, Bool.false_eq_true, ite_false]
            rw [attrs_id (hfine i hk) _ hattrs]
            exact h1
          · rw [hdrop] at h2; exact h2
        · cases hp
        · cases hp
        · cases hp
      | i32 =>
        simp only [paramOf] at hp
        split at hp
        · cases hp
        · cases hp
          obtain ⟨regs, h1, h2⟩ := bind_go dl mem attrsL hattr P bases bufs args l hfine h8 ts (i + 1) nms
            (acc.insert (.local_id nm) ((AVal.val (.arg i)).conc (laneEnv bufs args l) bases l.val))
            ((nm, AVal.val (.arg i)) :: Γ) (by rw [hdrop]; exact hts) (by rw [hdrop]; exact hlen')
            (hΓ.cons nm (.val (.arg i)) trivial)
          refine ⟨regs, ?_, ?_⟩
          · rw [hdrop] at h1
            simp only [argVals, bindFrameArgs.go, RegisterValue.matchesType, beq_self_eq_true,
              Bool.not_true, Bool.false_eq_true, ite_false]
            rw [attrs_id (v := .bv 32 (.value (args i))) (Or.inl ⟨_, rfl⟩) _ hattrs]
            exact h1
          · rw [hdrop] at h2; exact h2
        · cases hp
        · cases hp
      | rsrc =>
        simp only [paramOf] at hp
        split at hp
        · cases hp
        · cases hp
        · have hk : isRsrcAt P i = true := by simp [isRsrcAt, hget, Param.isRsrc]
          have hattrs8 : (byvalDeferredAttrs (withSiteAttrs (attrsL.getD i [])
              (([] : List (List ValueAttr)).getD i []))).all attrOk8 = true := by
            apply byvalDeferred_ok8
            simp only [List.getD_nil, withSiteAttrs_nil]
            exact h8 i hk
          obtain ⟨regs, h1, h2⟩ := bind_go dl mem attrsL hattr P bases bufs args l hfine h8 ts (i + 1) nms
            (acc.insert (.local_id nm) ((AVal.rsrc i).conc (laneEnv bufs args l) bases l.val))
            ((nm, AVal.rsrc i) :: Γ) (by rw [hdrop]; exact hts) (by rw [hdrop]; exact hlen')
            (hΓ.cons nm (.rsrc i) hk)
          refine ⟨regs, ?_, ?_⟩
          · rw [hdrop] at h1
            simp only [argVals, bindFrameArgs.go, RegisterValue.matchesType, beq_self_eq_true,
              Bool.not_true, Bool.false_eq_true, ite_false]
            rw [attrs_id8 _ _ hattrs8]
            exact h1
          · rw [hdrop] at h2; exact h2
        · cases hp
    · cases hps

/-! ## The entry frame -/

theorem splitPhis_decoded : ∀ {code : Code} {ss : List SInstr}, decodeAll code = some ss →
    splitPhis code = ([], code)
  | [], _, _ => rfl
  | x :: xs, ss, h => by
    have hm := decodeAll_sound h
    cases ss with
    | nil => cases hm
    | cons s ss' =>
      simp only [List.map_cons, List.cons.injEq] at hm
      obtain ⟨rfl, rfl⟩ := hm
      cases s <;> rfl

theorem entry {D : Definition} {dl : DataLayout} {sp : EWSpec} {argTys : List LlvmType}
    {bid : BlockId} {code : Code} {tid : InstructionId} {ss : List SInstr}
    (hA : Analyzed D dl sp) (hS : Shaped D sp argTys bid code tid ss) {bases : Nat → BitVec 64}
    (hB : SrcBases sp bases) (bufs : Nat → Fin 32 → BitVec 32) (args : Nat → BitVec 32) (b : Array MemByte) (l : Fin 32) :
    ∃ st fr, laneCall D dl sp bases bufs args b l.val = .running st ∧
      LaneSt D dl l.val st fr ss (memD sp bases bufs b) ∧
      CtxOk sp.params (laneEnv bufs args l) bases l.val (initCtx 0 D.args sp.params [])
        fr.registers := by
  obtain ⟨hty, hbl, hps, hss, hlen, -, -, hra⟩ := hS
  have h8 : ∀ k, isRsrcAt sp.params k = true →
      (D.prototype.argAttrs.getD k []).all attrOk8 = true := by
    intro k hk
    have := List.all_eq_true.1 hra k (List.mem_range.2 (isRsrcAt_lt hk))
    simpa [hk] using this
  have hfine : ∀ k, isPtrAt sp.params k = true →
      ArgFine dl (memD sp bases bufs b) (.ptr 1 (.value (basePtr k (bases k)))) := by
    intro k hk
    have h0 : (bases k).toNat ≠ 0 := fun h => hB.nonnull k hk (BitVec.eq_of_toNat_eq (by simpa using h))
    refine Or.inr ⟨_, rfl, ?_, hB.align k hk, _, memOf_get bases _ hk, rfl, rfl, rfl, rfl⟩
    have hn := (DlFacts.of hA.dl).null1
    simp only [DataLayout.getNullPtrValue] at hn
    simp [Pointer.isNull, basePtr, DataLayout.getNullPtrValue, hn, h0]
  obtain ⟨regs, hgo, hctx⟩ := bind_go dl (memD sp bases bufs b) D.prototype.argAttrs hA.attrs
    sp.params bases bufs args l hfine h8 argTys 0 D.args ∅ [] (by simpa using hps) (by simpa using hlen)
    (CtxOk.nil _ _ _ _ _)
  simp only [List.drop_zero] at hgo hctx
  have hlt := paramsOf_length hps
  have hal := argVals_length bases args 0 sp.params
  refine ⟨MachineState.mk [⟨D, bid, code, (tid, .retVoid), regs, [], none⟩]
      (memD sp bases bufs b) (laneCfg l.val) dl ∅ ∅ {} [], ⟨D, bid, code, (tid, .retVoid), regs, [], none⟩, ?_,
    ⟨rfl, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, hctx⟩
  · simp only [laneCall, initCallConfig, mkEntryFrameWithMem,
      Definition.atVScale_of_hasScalable_false hA.scal, mkEntryFrame, hty, hbl, bindFrameArgs,
      hlt, hal, hlen, bne_self_eq_false, Bool.false_or, Bool.false_eq_true, ite_false, hgo,
      splitPhis_decoded hss, List.isEmpty_nil, Bool.not_true, applyByValCopies]
    rw [ite_eq_right]
    intro hb
    · simp only [List.any_eq_true] at hb
      obtain ⟨as, has, a, ha, hab⟩ := hb
      have := List.all_eq_true.1 (List.all_eq_true.1 hA.attrs as has) a ha
      cases a <;> simp_all [attrOk]
  · exact (decodeAll_sound hss).symm

end RjLLVM.Gen.Source
