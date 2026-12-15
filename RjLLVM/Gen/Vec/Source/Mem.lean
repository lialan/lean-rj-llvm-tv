-- SPDX-License-Identifier: MIT
import RjLLVM.Gen.Vec.Source.ModelE

/-!
# The memory of a work-item of the vector class

The facts on `vmemOf` (`RjLLVM.Gen.Vec.Source.Model`) that the run of a work-item needs, as
`RjLLVM.Gen.Source.Model` gives them for `memOf`:

* `vmemOf_get`: pointer parameter `k` is the object `vbufObj (k + 1) (bases k) (bv k) (bytes k)`;
* `vmemOf_wf`: the memory is well formed;
* `vmemOf_write`: a write to the object of `out` changes only the bytes of `out`;
* `verify_acc`: an access of `sz` bytes at byte `off` of buffer `k` is valid when it is inside the
  buffer and its address is aligned;
* `vstdLayout`: `vmemOf` is a layout (`VLayout`, `ι k = k`), well formed (`vstdLayout_wf`).
-/

namespace RjLLVM.Gen.Vec.Source

open LeanNanoLlvm LeanNanoLlvm.AST LeanNanoLlvm.Semantics RjLLVM.LLVM
open RjLLVM.LLVM.Fill (wrBytes)
open RjLLVM.Gen.Source (isPtrAt_cons_zero isPtrAt_cons_succ isPtrAt_lt)

theorem vParamObjs_get_le (out : Nat) (bv : Nat → VBuf) (bases : Nat → BitVec 64)
    (bytes : Nat → Array MemByte) :
    ∀ (ps : List Param) (k0 : Nat) (m : AssocMap AllocId MemoryObject) (id : Nat), id ≤ k0 →
      (vParamObjs out bv bases bytes k0 ps m).get? id = m.get? id
  | [], _, _, _, _ => rfl
  | .ptr :: ps, k0, m, id, h | .rsrc :: ps, k0, m, id, h => by
    simp only [vParamObjs]
    rw [vParamObjs_get_le out bv bases bytes ps (k0 + 1) _ id (by omega)]
    split
    · rfl
    · rw [AssocMap.get?_insert]; simp [show k0 + 1 ≠ id by omega]
  | .i32 :: ps, k0, m, id, h => by
    simp only [vParamObjs]
    exact vParamObjs_get_le out bv bases bytes ps (k0 + 1) m id (by omega)

theorem vParamObjs_get_ptr (out : Nat) (bv : Nat → VBuf) (bases : Nat → BitVec 64)
    (bytes : Nat → Array MemByte) :
    ∀ (ps : List Param) (k0 j : Nat) (m : AssocMap AllocId MemoryObject),
      isPtrAt ps j = true → k0 + j ≠ out →
      (vParamObjs out bv bases bytes k0 ps m).get? (k0 + j + 1) =
        some (vbufObj (k0 + j + 1) (bases (k0 + j)) (bv (k0 + j)) (bytes (k0 + j)))
  | [], _, j, _, h, _ => by simp [isPtrAt] at h
  | p :: ps, k0, 0, m, h, hne => by
    rw [isPtrAt_cons_zero] at h
    cases p with
    | i32 => cases h
    | ptr | rsrc =>
      simp only [vParamObjs, Nat.add_zero] at hne ⊢
      rw [vParamObjs_get_le out bv bases bytes ps (k0 + 1) _ (k0 + 1) (Nat.le_refl _),
        ite_eq_right hne, AssocMap.get?_insert]
      simp
  | p :: ps, k0, j + 1, m, h, hne => by
    rw [isPtrAt_cons_succ] at h
    have := vParamObjs_get_ptr out bv bases bytes ps (k0 + 1) j
    rw [show k0 + 1 + j = k0 + (j + 1) by omega] at this
    cases p <;> exact this _ h hne

theorem vParamObjs_get_some (out : Nat) (bv : Nat → VBuf) (bases : Nat → BitVec 64)
    (bytes : Nat → Array MemByte) :
    ∀ (ps : List Param) (k0 : Nat) (m : AssocMap AllocId MemoryObject) (id : Nat)
      (mo : MemoryObject), (vParamObjs out bv bases bytes k0 ps m).get? id = some mo →
      m.get? id = some mo ∨ ∃ j, isPtrAt ps j = true ∧ id = k0 + j + 1 ∧
        mo = vbufObj (k0 + j + 1) (bases (k0 + j)) (bv (k0 + j)) (bytes (k0 + j))
  | [], _, _, _, _, h => Or.inl h
  | .ptr :: ps, k0, m, id, mo, h | .rsrc :: ps, k0, m, id, mo, h => by
    simp only [vParamObjs] at h
    rcases vParamObjs_get_some out bv bases bytes ps (k0 + 1) _ id mo h with h1 | ⟨j, hj, rfl, rfl⟩
    · split at h1
      · exact Or.inl h1
      · rw [AssocMap.get?_insert] at h1
        split at h1
        · rename_i heq
          cases h1
          have h' : (k0 + 1 : Nat) = (id : Nat) := beq_iff_eq.mp heq
          refine Or.inr ⟨0, rfl, by omega, by simp⟩
        · exact Or.inl h1
    · exact Or.inr ⟨j + 1, hj, by omega, by rw [show k0 + (j + 1) = k0 + 1 + j by omega]⟩
  | .i32 :: ps, k0, m, id, mo, h => by
    simp only [vParamObjs] at h
    rcases vParamObjs_get_some out bv bases bytes ps (k0 + 1) _ id mo h with h1 | ⟨j, hj, rfl, rfl⟩
    · exact Or.inl h1
    · exact Or.inr ⟨j + 1, hj, by omega, by rw [show k0 + (j + 1) = k0 + 1 + j by omega]⟩

theorem vParamObjs_congr (out : Nat) (bv : Nat → VBuf) (bases : Nat → BitVec 64)
    (b1 b2 : Nat → Array MemByte) (h : ∀ k, k ≠ out → b1 k = b2 k) :
    ∀ (ps : List Param) (k0 : Nat) (m : AssocMap AllocId MemoryObject),
      vParamObjs out bv bases b1 k0 ps m = vParamObjs out bv bases b2 k0 ps m
  | [], _, _ => rfl
  | .ptr :: ps, k0, m | .rsrc :: ps, k0, m => by
    simp only [vParamObjs]
    by_cases hk : k0 = out
    · simp only [hk, ↓reduceIte]; exact vParamObjs_congr out bv bases b1 b2 h ps _ _
    · simp only [hk, ↓reduceIte, h k0 hk]; exact vParamObjs_congr out bv bases b1 b2 h ps _ _
  | .i32 :: ps, k0, m => by
    simp only [vParamObjs]; exact vParamObjs_congr out bv bases b1 b2 h ps _ _

/-- The object of pointer parameter `k`. -/
theorem vmemOf_get {ps : List Param} {out k : Nat} (bv : Nat → VBuf) (bases : Nat → BitVec 64)
    (bytes : Nat → Array MemByte) (hk : isPtrAt ps k = true) :
    (vmemOf ps out bv bases bytes).objects.get? (k + 1) =
      some (vbufObj (k + 1) (bases k) (bv k) (bytes k)) := by
  simp only [vmemOf, AssocMap.get?_insert]
  by_cases h : k = out
  · subst h; simp
  · rw [ite_eq_right (by simpa using Ne.symm h)]
    have := vParamObjs_get_ptr out bv bases bytes ps 0 k ∅ hk (by simpa using h)
    simpa using this

theorem vmemOf_wf {ps : List Param} {out : Nat} {bv : Nat → VBuf} {bases : Nat → BitVec 64}
    (hB : VSrcBases ps bv bases) (hout : isPtrAt ps out = true) (bytes : Nat → Array MemByte) :
    (vmemOf ps out bv bases bytes).WellFormed where
  nextAllocId_pos := Nat.le_add_left 1 _
  nextAddr_ge := by show 8 ≤ 2 ^ 64 + 1; decide
  objects_wf := by
    intro id mo h
    have key : ∃ k, isPtrAt ps k = true ∧ id = k + 1 ∧
        mo = vbufObj (k + 1) (bases k) (bv k) (bytes k) := by
      simp only [vmemOf, AssocMap.get?_insert] at h
      split at h
      · rename_i heq
        cases h
        have h' : (out + 1 : Nat) = (id : Nat) := beq_iff_eq.mp heq
        exact ⟨out, hout, h'.symm, rfl⟩
      · rcases vParamObjs_get_some out bv bases bytes ps 0 ∅ id mo h with h1 | ⟨j, hj, h2, h3⟩
        · simp at h1
        · exact ⟨j, hj, by simpa using h2, by simpa using h3⟩
    obtain ⟨k, hk, rfl, rfl⟩ := key
    have h0 := hB.nonnull k hk
    have hf := hB.fits k hk
    have hlt := isPtrAt_lt hk
    have hpos : 1 ≤ (bases k).toNat := by
      rcases Nat.eq_zero_or_pos (bases k).toNat with h' | h'
      · exact absurd (BitVec.eq_of_toNat_eq (by simpa using h')) h0
      · exact h'
    have hlt64 := (bases k).isLt
    refine ⟨rfl, ?_, hpos, ?_⟩
    · show k + 1 < ps.length + 1; omega
    · show (bases k).toNat + max 1 (bv k).size < 2 ^ 64 + 1
      rcases Nat.eq_zero_or_pos (bv k).size with hs | hs
      · rw [hs]; simp; omega
      · rw [Nat.max_eq_right hs]; omega

/-- **A store to `out`** changes only the bytes of `out`. -/
theorem vmemOf_write (ps : List Param) (out : Nat) (bv : Nat → VBuf) (bases : Nat → BitVec 64)
    (bytes : Nat → Array MemByte) (off : Nat) (nb : Array MemByte) :
    (vmemOf ps out bv bases bytes).writeObjectBytes (out + 1) off nb =
      vmemOf ps out bv bases (fun k => if k = out then wrBytes (bytes out) off nb else bytes k) := by
  have hc : vParamObjs out bv bases bytes 0 ps ∅ =
      vParamObjs out bv bases (fun k => if k = out then wrBytes (bytes out) off nb else bytes k)
        0 ps ∅ :=
    vParamObjs_congr _ _ _ _ _ (fun k hk => by simp [hk]) _ _ _
  simp only [vmemOf, MemoryState.writeObjectBytes, AssocMap.get?_insert, beq_self_eq_true,
    ↓reduceIte, AssocMap.insert_insert_same, ← hc]
  rfl

theorem vmemOf_bindWildcard (ps : List Param) (out : Nat) (bv : Nat → VBuf)
    (bases : Nat → BitVec 64) (bytes : Nat → Array MemByte) (k a : Nat) :
    (vmemOf ps out bv bases bytes).bindWildcard (.concrete k) a = vmemOf ps out bv bases bytes :=
  rfl

theorem bindWildcard_concrete' (m : MemoryState) (k a : Nat) :
    m.bindWildcard (.concrete k) a = m := by
  rcases m with ⟨⟩; rfl

/-- **An access of `sz` bytes at byte `off` of buffer `k`** is valid, for a load or a store. -/
theorem verify_acc (mem : MemoryState) (k : Nat) (B : BitVec 64) (b : VBuf) (bs : Array MemByte)
    (p : Pointer) (off sz a : Nat) (isStore : Bool)
    (hget : mem.objects.get? (k + 1) = some (vbufObj (k + 1) B b bs))
    (hacc : mem.inaccessible = []) (hprov : p.prov = .concrete (k + 1))
    (haddr : p.addr.toNat = B.toNat + off) (ha : 0 < a) (hal : (B.toNat + off) % a = 0)
    (hin : off + sz ≤ b.size) :
    mem.verifyMemAccess p sz a isStore = .ok (vbufObj (k + 1) B b bs, off) := by
  have hres : mem.resolveObject? p = some (vbufObj (k + 1) B b bs) := by
    simp only [MemoryState.resolveObject?, hprov]; exact hget
  have hmax : max 1 a = a := Nat.max_eq_right ha
  simp only [MemoryState.verifyMemAccess, hres, MemoryState.isInaccessible, hacc]
  simp only [vbufObj, haddr, hmax, hal]
  cases isStore <;>
    simp [show ¬ (B.toNat + off < B.toNat) by omega, show ¬ (b.size < sz) by omega,
      show ¬ (b.size - sz < off) by omega]

/-! ## The layout of `vLaneCall` -/

/-- The layout of `vLaneCall`: buffer `k` at allocation `k + 1`, no other object. -/
def vstdLayout (ps : List Param) (out : Nat) (bv : Nat → VBuf) (bases : Nat → BitVec 64) :
    VLayout ps out bv bases where
  ι k := k
  M := vmemOf ps out bv bases
  get bytes _ hk := vmemOf_get bv bases bytes hk
  write := vmemOf_write ps out bv bases
  inacc _ := rfl

theorem vstdLayout_wf {ps : List Param} {out : Nat} {bv : Nat → VBuf}
    (hout : isPtrAt ps out = true) : VLayoutsWf ps out bv (vstdLayout ps out bv) :=
  fun _ hB bytes => vmemOf_wf hB hout bytes

/-- **A family of well-formed layouts exists**: `vstdLayout`. -/
theorem vlayout_exists {ps : List Param} {out : Nat} {bv : Nat → VBuf}
    (hout : isPtrAt ps out = true) :
    ∃ Lf : (bases : Nat → BitVec 64) → VLayout ps out bv bases, VLayoutsWf ps out bv Lf :=
  ⟨vstdLayout ps out bv, vstdLayout_wf hout⟩

end RjLLVM.Gen.Vec.Source
