-- SPDX-License-Identifier: MIT
import RjLLVM.Gen.Vec.Source.Lane

/-!
# The entry frame of a work-item of the vector class

`ventry`: the call of work-item `l` (`vCallE`, with any tables that `envAllow` accepts and any
layout of the buffers) is a running state whose only frame runs the decoded instructions, with registers that agree with the abstract context `initCtx` of the
analysis (`VCtxOk`). The attributes `attrOk` of the parameters leave the arguments as they are:
a pointer argument is not null (`VSrcBases.nonnull`), an `i32` argument is defined. The parameter
names are distinct, so an `i32` parameter (no abstract value) does not hide a pointer register.
-/

set_option linter.unusedSimpArgs false

namespace RjLLVM.Gen.Vec.Source

open LeanNanoLlvm LeanNanoLlvm.AST LeanNanoLlvm.Semantics RjLLVM.LLVM RjLLVM.Gen.Vec
open RjLLVM.LLVM.Fill (laneCfg)
open RjLLVM.Gen.Source (basePtr DlFacts)
open RjLLVM.LLVM.Projection (argValsI argValsI_length envAllow)
open RjLLVM.CheckedModule (libNames)

/-! ## The attributes of the parameters -/

/-- An argument value that every attribute of `attrOk` leaves as it is. -/
def VArgFine (dl : DataLayout) (v : RegisterValue) : Prop :=
  (∃ x : BitVec 32, v = .bv 32 (.value x)) ∨
  (∃ p : Pointer, v = .ptr 1 (.value p) ∧ p.isNull dl 1 = false)

theorem vattr_single {dl : DataLayout} {mem : MemoryState} {ty : LlvmType} {v : RegisterValue}
    (hv : VArgFine dl v) {a : ValueAttr} (ha : attrOk a = true) :
    applySingleAttrPure dl mem ty v a = .ok v := by
  rcases hv with ⟨x, rfl⟩ | ⟨p, rfl, hnull⟩
  · cases a <;> simp [attrOk] at ha <;>
      simp [applySingleAttrPure, liftUnaryPure, RegisterValue.containsPoison]
  · cases a <;> simp [attrOk] at ha <;>
      simp [applySingleAttrPure, liftUnaryPure, RegisterValue.containsPoison, hnull]

theorem vattrsSeq_id {dl : DataLayout} {mem : MemoryState} {ty : LlvmType} {v : RegisterValue}
    (hv : VArgFine dl v) :
    ∀ attrs : List ValueAttr, (∀ a ∈ attrs, attrOk a = true) →
      applyValueAttrsSeq dl mem ty v attrs = .ok v
  | [], _ => rfl
  | a :: as, h => by
    simp only [applyValueAttrsSeq, vattr_single hv (h a List.mem_cons_self)]
    exact vattrsSeq_id hv as (fun x hx => h x (List.mem_cons_of_mem _ hx))

theorem vattrs_id {dl : DataLayout} {mem : MemoryState} {ty : LlvmType} {v : RegisterValue}
    (hv : VArgFine dl v) (attrs : List ValueAttr) (h : attrs.all attrOk = true) :
    applyValueAttrsPure dl mem ty v attrs = .ok v := by
  have h' : ∀ a ∈ attrs, attrOk a = true := by simpa using h
  match attrs, h' with
  | [], _ => rfl
  | [a], h' => exact vattr_single hv (h' a List.mem_cons_self)
  | a :: b :: rest, h' =>
    show applyValueAttrsSeq dl mem ty v (orderValueAttrs (a :: b :: rest)) = .ok v
    exact vattrsSeq_id hv _ (fun x hx => by
      simp only [orderValueAttrs, List.mem_append, List.mem_filter] at hx
      rcases hx with ((⟨hx, _⟩ | ⟨hx, _⟩) | ⟨hx, _⟩) | ⟨hx, _⟩ <;> exact h' x hx)

theorem vbyvalDeferred_ok (attrs : List ValueAttr) (h : attrs.all attrOk = true) :
    (byvalDeferredAttrs attrs).all attrOk = true := by
  unfold byvalDeferredAttrs
  split
  · rfl
  · exact h

/-! ## Binding the arguments -/

theorem vparamsOf_length : ∀ {tys : List LlvmType} {ps : List Param}, paramsOf tys = some ps →
    tys.length = ps.length
  | [], ps, h => by simp [paramsOf] at h; subst h; rfl
  | t :: ts, ps, h => by
    simp only [paramsOf] at h
    split at h
    · rename_i p ps' _ h2
      cases h
      simp [vparamsOf_length h2]
    · cases h

theorem VCtxOk.insert_fresh {ι : Nat → Nat} {ps : List Param} {bv : Nat → VBuf} {ρ : VEnv}
    {bases : Nat → BitVec 64} {l : Nat} {Γ : VCtx} {regs : AssocMap Identifier RegisterValue}
    (h : VCtxOk ι ps bv ρ bases l Γ regs) {r : RawId} (hr : look Γ r = none) (v : RegisterValue) :
    VCtxOk ι ps bv ρ bases l Γ (regs.insert (.local_id r) v) := by
  refine ⟨fun r' a h' hg => ?_, h.ok⟩
  rw [AssocMap.get?_insert]
  have hne : r' ≠ r := by rintro rfl; rw [hr] at h'; cases h'
  rw [ite_eq_right (by simpa using Ne.symm hne)]
  exact h.get r' a h' hg

theorem look_cons_none {Γ : VCtx} {r x : RawId} {a : VAV} (h : look Γ x = none) (hne : x ≠ r) :
    look ((r, a) :: Γ) x = none := by
  rw [look_cons, if_neg hne, h]

theorem vbind_go (ι : Nat → Nat) (dl : DataLayout) (mem : MemoryState) (attrsL : List (List ValueAttr))
    (hattr : attrsL.all (·.all attrOk) = true) (P : List Param) (bv : Nat → VBuf)
    (bases : Nat → BitVec 64) (ρ : VEnv) (args : Nat → BitVec 32) (l : Nat)
    (hnn : ∀ k, isPtrAt P k = true → (basePtr (ι k) (bases k)).isNull dl 1 = false) :
    ∀ (tys : List LlvmType) (i : Nat) (nms : List RawId) (acc : AssocMap Identifier RegisterValue)
      (Γ : VCtx), paramsOf tys = some (P.drop i) → nms.length = (P.drop i).length →
      nms.Nodup → (∀ x ∈ nms, look Γ x = none) →
      VCtxOk ι P bv ρ bases l Γ acc →
      ∃ regs, bindFrameArgs.go dl mem attrsL [] i tys nms (argValsI ι bases args i (P.drop i))
          acc = .ok regs ∧
        VCtxOk ι P bv ρ bases l (initCtx i nms (P.drop i) Γ) regs
  | [], i, nms, acc, Γ, hps, hlen, _, _, hΓ => by
    simp only [paramsOf, Option.some.injEq] at hps
    rw [← hps] at hlen ⊢
    cases nms with
    | nil => exact ⟨acc, by simp [argValsI, bindFrameArgs.go], by simpa [initCtx] using hΓ⟩
    | cons => simp at hlen
  | t :: ts, i, nms, acc, Γ, hps, hlen, hnd, hfr, hΓ => by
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
      have hattrs : (byvalDeferredAttrs (withSiteAttrs (attrsL.getD i [])
          (([] : List (List ValueAttr)).getD i []))).all attrOk = true := by
        apply vbyvalDeferred_ok
        simp only [List.getD_nil, withSiteAttrs_nil]
        cases hg : attrsL[i]? with
        | none => simp [List.getD, hg]
        | some as =>
          simp only [List.getD, hg, Option.getD_some]
          have := List.all_eq_true.1 hattr as (List.mem_of_getElem? hg)
          simpa using this
      have hlen' : nms.length = ps.length := by simpa using hlen
      obtain ⟨hnm, hnd'⟩ := List.nodup_cons.1 hnd
      have hfr0 : look Γ nm = none := hfr nm List.mem_cons_self
      cases p with
      | ptr =>
        simp only [paramOf] at hp
        split at hp
        · cases hp
          have hk : isPtrAt P i = true := by simp [isPtrAt, hget, Param.isPtr]
          obtain ⟨regs, h1, h2⟩ := vbind_go ι dl mem attrsL hattr P bv bases ρ args l hnn ts (i + 1)
            nms (acc.insert (.local_id nm) ((VAV.ptr i).conc ι ρ bases l)) ((nm, VAV.ptr i) :: Γ)
            (by rw [hdrop]; exact hts) (by rw [hdrop]; exact hlen') hnd'
            (fun x hx => look_cons_none (hfr x (List.mem_cons_of_mem _ hx))
              (fun h => hnm (h ▸ hx)))
            (hΓ.cons nm (.ptr i) _ (fun _ => rfl) hk)
          refine ⟨regs, ?_, ?_⟩
          · rw [hdrop] at h1
            simp only [argValsI, bindFrameArgs.go, RegisterValue.matchesType, beq_self_eq_true,
              Bool.not_true, Bool.false_eq_true, ite_false]
            rw [vattrs_id (Or.inr ⟨_, rfl, hnn i hk⟩) _ hattrs]
            exact h1
          · rw [hdrop] at h2; exact h2
        · cases hp
        · cases hp
      | i32 =>
        simp only [paramOf] at hp
        split at hp
        · cases hp
        · cases hp
          obtain ⟨regs, h1, h2⟩ := vbind_go ι dl mem attrsL hattr P bv bases ρ args l hnn ts (i + 1)
            nms (acc.insert (.local_id nm) (.bv 32 (.value (args i)))) Γ
            (by rw [hdrop]; exact hts) (by rw [hdrop]; exact hlen') hnd'
            (fun x hx => hfr x (List.mem_cons_of_mem _ hx)) (hΓ.insert_fresh hfr0 _)
          refine ⟨regs, ?_, ?_⟩
          · rw [hdrop] at h1
            simp only [argValsI, bindFrameArgs.go, RegisterValue.matchesType, beq_self_eq_true,
              Bool.not_true, Bool.false_eq_true, ite_false]
            rw [vattrs_id (v := .bv 32 (.value (args i))) (Or.inl ⟨_, rfl⟩) _ hattrs]
            exact h1
          · rw [hdrop] at h2; exact h2
        · cases hp
      | rsrc =>
        simp only [paramOf] at hp
        split at hp <;> cases hp
    · cases hps

/-! ## The entry frame -/

theorem vsplitPhis_decoded {dl : DataLayout} :
    ∀ {code : Code} {is : List VI}, decodeAll dl code = some is →
    splitPhis code = ([], code)
  | [], _, _ => rfl
  | x :: xs, is, h => by
    have hm := decodeAll_sound h
    cases is with
    | nil => cases hm
    | cons s ss' =>
      simp only [List.map_cons, List.cons.injEq] at hm
      obtain ⟨rfl, rfl⟩ := hm
      cases s <;> rfl

/-- **The call of work-item `l`** is a state of `vrun_detHalts` (module docstring). -/
theorem ventry {D : Definition} {dl : DataLayout} {ps : List Param} {argTys : List LlvmType}
    {bid : BlockId} {code : Code} {tid : InstructionId} {is : List VI}
    (hdl : DlFacts dl) (hscal : D.prototype.hasScalable = false)
    (hattrs : D.prototype.argAttrs.all (·.all attrOk) = true) (hnd : D.args.Nodup)
    (hty : D.prototype.type = .function .void argTys false)
    (hbl : D.blocks = [⟨bid, code, (tid, .retVoid)⟩]) (hps : paramsOf argTys = some ps)
    (hdec : decodeAll dl code = some is) (hlen : D.args.length = ps.length)
    {bv : Nat → VBuf} {bases : Nat → BitVec 64} (hB : VSrcBases ps bv bases) {out : Nat}
    (L : VLayout ps out bv bases) {fns : AssocMap FunctionId Definition}
    {decls : AssocMap FunctionId Declaration} (henv : envAllow fns decls = true)
    (mem : Nat → Nat → BitVec 8) (args : Nat → BitVec 32) (b : Array MemByte) (l : Nat) :
    ∃ st fr, vCallE fns decls L D dl mem args b l = .running st ∧
      VLaneSt D dl l st fr is (vmemE L mem b) ∧
      VCtxOk L.ι ps bv (laneEnv mem args l) bases l (initCtx 0 D.args ps []) fr.registers := by
  have hnn : ∀ k, isPtrAt ps k = true → (basePtr (L.ι k) (bases k)).isNull dl 1 = false := by
    intro k hk
    have h0 : (bases k).toNat ≠ 0 := fun h =>
      hB.nonnull k hk (BitVec.eq_of_toNat_eq (by simpa using h))
    have hn := hdl.null1
    simp only [DataLayout.getNullPtrValue] at hn
    simp [Pointer.isNull, basePtr, DataLayout.getNullPtrValue, hn, h0]
  obtain ⟨regs, hgo, hctx⟩ := vbind_go L.ι dl (vmemE L mem b) D.prototype.argAttrs
    hattrs ps bv bases (laneEnv mem args l) args l hnn argTys 0 D.args ∅ []
    (by simpa using hps) (by simpa using hlen) hnd (fun _ _ => rfl) (VCtxOk.nil _ _ _ _ _ _ _)
  simp only [List.drop_zero] at hgo hctx
  have hlt := vparamsOf_length hps
  have hal := argValsI_length L.ι bases args 0 ps
  simp only [envAllow, Bool.and_eq_true, List.all_eq_true] at henv
  have hwid : (MachineState.mk [] (vmemE L mem b) (laneCfg l) dl fns decls {} []).allowLibcallsFor
      RjLLVM.Gen.Source.widName = true := henv.2
  have hlib : ∀ f ∈ libNames,
      (MachineState.mk [] (vmemE L mem b) (laneCfg l) dl fns decls {} []).allowLibcallsFor f =
        true := henv.1
  refine ⟨MachineState.mk [⟨D, bid, code, (tid, .retVoid), regs, [], none⟩]
      (vmemE L mem b) (laneCfg l) dl fns decls {} [],
    ⟨D, bid, code, (tid, .retVoid), regs, [], none⟩, ?_,
    ⟨rfl, ?_, rfl, rfl, rfl, hwid, hlib, rfl, rfl, rfl⟩, hctx⟩
  · simp only [vCallE, initCallConfig, mkEntryFrameWithMem,
      Definition.atVScale_of_hasScalable_false hscal, mkEntryFrame, hty, hbl, bindFrameArgs,
      hlt, hal, hlen, bne_self_eq_false, Bool.false_or, Bool.false_eq_true, ite_false, hgo,
      vsplitPhis_decoded hdec, List.isEmpty_nil, Bool.not_true, applyByValCopies]
    rw [ite_eq_right]
    intro hb
    · simp only [List.any_eq_true] at hb
      obtain ⟨as, has, a, ha, hab⟩ := hb
      have := List.all_eq_true.1 (List.all_eq_true.1 hattrs as has) a ha
      cases a <;> simp_all [attrOk]
  · exact (decodeAll_sound hdec).symm

end RjLLVM.Gen.Vec.Source
