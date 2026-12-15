-- SPDX-License-Identifier: MIT
import RjLLVM.Gen.Source.Steps

/-!
# The launch model of the source side

A work-item runs the kernel as a call of the LLVM definition from a memory with one object per
pointer parameter (`memOf`), in the style of `kMem` (`RjLLVM.LLVM.Add3Kernel`): pointer
parameter `k` is allocation `k + 1`, a global object of 128 bytes at base `bases k` in address
space 1; the argument is a pointer with provenance `k + 1` and address `bases k`
(`argVals`). The object of `out` is inserted last, so a store to `out` keeps the entry order of
the objects (`memOf_write`).

`SrcBases sp bases` is the contract on the bases: 4-byte aligned, non-null, no wrap-around, and
the 128-byte ranges of distinct pointer parameters are disjoint.
-/

set_option linter.unusedSimpArgs false

namespace RjLLVM.Gen.Source

open LeanNanoLlvm LeanNanoLlvm.AST LeanNanoLlvm.Semantics RjLLVM.LLVM
open RjLLVM.LLVM.Fill (valByte valBytes wrBytes laneCfg)
open RjLLVM.LLVM.Add3K (bufOf bufObj)

/-- **The source-side contract on the pointer bases**: for each pointer parameter, a 4-byte
aligned, non-null base whose 128 bytes do not wrap around; the ranges of distinct pointer
parameters are disjoint. -/
structure SrcBases (sp : EWSpec) (bases : Nat → BitVec 64) : Prop where
  align : ∀ k, isPtrAt sp.params k = true → (bases k).toNat % 4 = 0
  nonnull : ∀ k, isPtrAt sp.params k = true → bases k ≠ 0
  fits : ∀ k, isPtrAt sp.params k = true → (bases k).toNat + 128 ≤ 2 ^ 64
  disjoint : ∀ j k, isPtrAt sp.params j = true → isPtrAt sp.params k = true → j ≠ k →
    (bases j).toNat + 128 ≤ (bases k).toNat ∨ (bases k).toNat + 128 ≤ (bases j).toNat
  /-- The buffer of a buffer resource is below `2^57` (the 57-bit base of the gfx1250 V#). -/
  rsrc57 : ∀ k, isRsrcAt sp.params k = true → (bases k).toNat + 128 ≤ 2 ^ 57

/-- The buffer resource argument of parameter `k`: the V# of its buffer (`rsrcVal`), with the
provenance of the buffer's object. -/
def rsrcPtr (k : Nat) (B : BitVec 64) : Pointer :=
  { prov := .concrete (k + 1), addrWidth := 128, addr := BitVec.ofNat 128 (rsrcVal B.toNat) }

/-! ## Memory -/

/-- The objects of the pointer parameters other than `out`, from parameter `k` on. -/
def paramObjs (out : Nat) (bases : Nat → BitVec 64) (bytes : Nat → Array MemByte) :
    Nat → List Param → AssocMap AllocId MemoryObject → AssocMap AllocId MemoryObject
  | _, [], m => m
  | k, .ptr :: ps, m | k, .rsrc :: ps, m =>
    paramObjs out bases bytes (k + 1) ps
      (if k = out then m else m.insert (k + 1) (bufObj (k + 1) (bases k) (bytes k)))
  | k, .i32 :: ps, m => paramObjs out bases bytes (k + 1) ps m

/-- **The memory of a work-item**: pointer parameter `k` is allocation `k + 1` with the bytes
`bytes k`. -/
def memOf (sp : EWSpec) (bases : Nat → BitVec 64) (bytes : Nat → Array MemByte) : MemoryState :=
  { nextAllocId := sp.params.length + 1, nextAddr := 2 ^ 64 + 1,
    objects := (paramObjs sp.out bases bytes 0 sp.params ∅).insert (sp.out + 1)
      (bufObj (sp.out + 1) (bases sp.out) (bytes sp.out)) }

theorem isPtrAt_cons_zero (p : Param) (ps : List Param) : isPtrAt (p :: ps) 0 = p.isPtr := by
  cases p <;> rfl

theorem isPtrAt_cons_succ (p : Param) (ps : List Param) (j : Nat) :
    isPtrAt (p :: ps) (j + 1) = isPtrAt ps j := rfl

theorem isPtrAt_lt {ps : List Param} {k : Nat} (h : isPtrAt ps k = true) : k < ps.length := by
  unfold isPtrAt at h
  cases hk : ps[k]? with
  | none => rw [hk] at h; cases h
  | some p => exact (List.getElem?_eq_some_iff.1 hk).1

theorem isRsrcAt_lt {ps : List Param} {k : Nat} (h : isRsrcAt ps k = true) : k < ps.length := by
  unfold isRsrcAt at h
  cases hk : ps[k]? with
  | none => rw [hk] at h; cases h
  | some p => exact (List.getElem?_eq_some_iff.1 hk).1

theorem isPtrAt_of_rsrc {ps : List Param} {k : Nat} (h : isRsrcAt ps k = true) :
    isPtrAt ps k = true := by
  unfold isRsrcAt at h
  unfold isPtrAt
  cases hk : ps[k]? with
  | none => rw [hk] at h; cases h
  | some p => rw [hk] at h; cases p <;> first | rfl | cases h

/-- The contract can be met: the bases `256 (k + 1)`. -/
theorem srcBases_spaced (sp : EWSpec) (h : sp.params.length ≤ 2 ^ 32) :
    SrcBases sp (fun k => BitVec.ofNat 64 (256 * (k + 1))) := by
  have ht : ∀ k, isPtrAt sp.params k = true → (BitVec.ofNat 64 (256 * (k + 1))).toNat = 256 * (k + 1) :=
    fun k hk => by
      have := isPtrAt_lt hk
      rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  refine ⟨fun k hk => ?_, fun k hk h0 => ?_, fun k hk => ?_, fun j k hj hk hjk => ?_,
    fun k hk => ?_⟩
  · rw [ht k hk]; omega
  · have := congrArg BitVec.toNat h0; rw [ht k hk] at this; simp at this
  · have := isPtrAt_lt hk; rw [ht k hk]; omega
  · rw [ht j hj, ht k hk]; omega
  · have := isRsrcAt_lt hk; rw [ht k (isPtrAt_of_rsrc hk)]; omega

theorem paramObjs_get_le (out : Nat) (bases : Nat → BitVec 64) (bytes : Nat → Array MemByte) :
    ∀ (ps : List Param) (k0 : Nat) (m : AssocMap AllocId MemoryObject) (id : Nat), id ≤ k0 →
      (paramObjs out bases bytes k0 ps m).get? id = m.get? id
  | [], _, _, _, _ => rfl
  | .ptr :: ps, k0, m, id, h | .rsrc :: ps, k0, m, id, h => by
    simp only [paramObjs]
    rw [paramObjs_get_le out bases bytes ps (k0 + 1) _ id (by omega)]
    split
    · rfl
    · rw [AssocMap.get?_insert]; simp [show k0 + 1 ≠ id by omega]
  | .i32 :: ps, k0, m, id, h => by
    simp only [paramObjs]
    exact paramObjs_get_le out bases bytes ps (k0 + 1) m id (by omega)

theorem paramObjs_get_ptr (out : Nat) (bases : Nat → BitVec 64) (bytes : Nat → Array MemByte) :
    ∀ (ps : List Param) (k0 j : Nat) (m : AssocMap AllocId MemoryObject),
      isPtrAt ps j = true → k0 + j ≠ out →
      (paramObjs out bases bytes k0 ps m).get? (k0 + j + 1) =
        some (bufObj (k0 + j + 1) (bases (k0 + j)) (bytes (k0 + j)))
  | [], _, j, _, h, _ => by simp [isPtrAt] at h
  | p :: ps, k0, 0, m, h, hne => by
    rw [isPtrAt_cons_zero] at h
    cases p with
    | i32 => cases h
    | ptr | rsrc =>
      simp only [paramObjs, Nat.add_zero] at hne ⊢
      rw [paramObjs_get_le out bases bytes ps (k0 + 1) _ (k0 + 1) (Nat.le_refl _), ite_eq_right hne,
        AssocMap.get?_insert]
      simp
  | p :: ps, k0, j + 1, m, h, hne => by
    rw [isPtrAt_cons_succ] at h
    have := paramObjs_get_ptr out bases bytes ps (k0 + 1) j
    rw [show k0 + 1 + j = k0 + (j + 1) by omega] at this
    cases p <;> exact this _ h hne

theorem paramObjs_get_some (out : Nat) (bases : Nat → BitVec 64) (bytes : Nat → Array MemByte) :
    ∀ (ps : List Param) (k0 : Nat) (m : AssocMap AllocId MemoryObject) (id : Nat)
      (mo : MemoryObject), (paramObjs out bases bytes k0 ps m).get? id = some mo →
      m.get? id = some mo ∨ ∃ j, isPtrAt ps j = true ∧ id = k0 + j + 1 ∧
        mo = bufObj (k0 + j + 1) (bases (k0 + j)) (bytes (k0 + j))
  | [], _, _, _, _, h => Or.inl h
  | .ptr :: ps, k0, m, id, mo, h | .rsrc :: ps, k0, m, id, mo, h => by
    simp only [paramObjs] at h
    rcases paramObjs_get_some out bases bytes ps (k0 + 1) _ id mo h with h1 | ⟨j, hj, rfl, rfl⟩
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
    simp only [paramObjs] at h
    rcases paramObjs_get_some out bases bytes ps (k0 + 1) _ id mo h with h1 | ⟨j, hj, rfl, rfl⟩
    · exact Or.inl h1
    · exact Or.inr ⟨j + 1, hj, by omega, by rw [show k0 + (j + 1) = k0 + 1 + j by omega]⟩

theorem paramObjs_congr (out : Nat) (bases : Nat → BitVec 64) (b1 b2 : Nat → Array MemByte)
    (h : ∀ k, k ≠ out → b1 k = b2 k) :
    ∀ (ps : List Param) (k0 : Nat) (m : AssocMap AllocId MemoryObject),
      paramObjs out bases b1 k0 ps m = paramObjs out bases b2 k0 ps m
  | [], _, _ => rfl
  | .ptr :: ps, k0, m | .rsrc :: ps, k0, m => by
    simp only [paramObjs]
    by_cases hk : k0 = out
    · simp only [hk, ↓reduceIte]; exact paramObjs_congr out bases b1 b2 h ps _ _
    · simp only [hk, ↓reduceIte, h k0 hk]; exact paramObjs_congr out bases b1 b2 h ps _ _
  | .i32 :: ps, k0, m => by
    simp only [paramObjs]; exact paramObjs_congr out bases b1 b2 h ps _ _

/-- The object of pointer parameter `k`. -/
theorem memOf_get {sp : EWSpec} {k : Nat} (bases : Nat → BitVec 64) (bytes : Nat → Array MemByte)
    (hk : isPtrAt sp.params k = true) :
    (memOf sp bases bytes).objects.get? (k + 1) = some (bufObj (k + 1) (bases k) (bytes k)) := by
  simp only [memOf, AssocMap.get?_insert]
  by_cases h : k = sp.out
  · subst h; simp
  · rw [ite_eq_right (by simpa using Ne.symm h)]
    have := paramObjs_get_ptr sp.out bases bytes sp.params 0 k ∅ hk (by simpa using h)
    simpa using this

theorem memOf_wf {sp : EWSpec} {bases : Nat → BitVec 64} (hB : SrcBases sp bases)
    (hout : isPtrAt sp.params sp.out = true) (bytes : Nat → Array MemByte) :
    (memOf sp bases bytes).WellFormed where
  nextAllocId_pos := Nat.le_add_left 1 _
  nextAddr_ge := by show 8 ≤ 2 ^ 64 + 1; decide
  objects_wf := by
    intro id mo h
    have key : ∃ k, isPtrAt sp.params k = true ∧ id = k + 1 ∧
        mo = bufObj (k + 1) (bases k) (bytes k) := by
      simp only [memOf, AssocMap.get?_insert] at h
      split at h
      · rename_i heq
        cases h
        have h' : (sp.out + 1 : Nat) = (id : Nat) := beq_iff_eq.mp heq
        exact ⟨sp.out, hout, h'.symm, rfl⟩
      · rcases paramObjs_get_some sp.out bases bytes sp.params 0 ∅ id mo h with h1 | ⟨j, hj, h2, h3⟩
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
    refine ⟨rfl, ?_, hpos, ?_⟩
    · show k + 1 < sp.params.length + 1; omega
    · show (bases k).toNat + max 1 128 < 2 ^ 64 + 1; omega

/-- **A store to `out`** changes only the bytes of `out`. -/
theorem memOf_write (sp : EWSpec) (bases : Nat → BitVec 64) (bytes : Nat → Array MemByte)
    (off : Nat) (nb : Array MemByte) :
    (memOf sp bases bytes).writeObjectBytes (sp.out + 1) off nb =
      memOf sp bases (fun k => if k = sp.out then wrBytes (bytes sp.out) off nb else bytes k) := by
  have hc : paramObjs sp.out bases bytes 0 sp.params ∅ =
      paramObjs sp.out bases (fun k => if k = sp.out then wrBytes (bytes sp.out) off nb else bytes k)
        0 sp.params ∅ :=
    paramObjs_congr _ _ _ _ (fun k hk => by simp [hk]) _ _ _
  simp only [memOf, MemoryState.writeObjectBytes, AssocMap.get?_insert, beq_self_eq_true,
    ↓reduceIte, AssocMap.insert_insert_same, ← hc]
  rfl

theorem memOf_bindWildcard (sp : EWSpec) (bases : Nat → BitVec 64) (bytes : Nat → Array MemByte)
    (k a : Nat) : (memOf sp bases bytes).bindWildcard (.concrete k) a = memOf sp bases bytes := rfl

theorem memOf_inaccessible (sp : EWSpec) (bases : Nat → BitVec 64) (bytes : Nat → Array MemByte) :
    (memOf sp bases bytes).inaccessible = [] := rfl

/-- **An access to word `l` of pointer parameter `k`** is valid, for a load or a store. -/
theorem verify_slot (mem : MemoryState) (k : Nat) (B : BitVec 64) (bs : Array MemByte) (l : Nat)
    (isStore : Bool) (hget : mem.objects.get? (k + 1) = some (bufObj (k + 1) B bs))
    (hacc : mem.inaccessible = []) (hB4 : B.toNat % 4 = 0) (hB : B.toNat + 128 ≤ 2 ^ 64)
    (hl : l < 32) :
    mem.verifyMemAccess (slotP k B l) 4 4 isStore = .ok (bufObj (k + 1) B bs, 4 * l) := by
  have ha : (B + BitVec.ofNat 64 (4 * l)).toNat = B.toNat + 4 * l := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 4 * l < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega)]
  have hres : mem.resolveObject? (slotP k B l) = some (bufObj (k + 1) B bs) := hget
  simp only [MemoryState.verifyMemAccess, hres, MemoryState.isInaccessible, hacc]
  simp only [bufObj, slotP, ha]
  cases isStore <;>
    simp [hB4, show ¬ (B.toNat + 4 * l < B.toNat) by omega, show ¬ (124 < 4 * l) by omega]

end RjLLVM.Gen.Source
