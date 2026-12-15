-- SPDX-License-Identifier: MIT
import RjLLVM.Gen.Vec.Source.Mem
import RjLLVM.Gen.Vec.Source.Bytes
import RjLLVM.Gen.Vec.Source.F32

/-!
# Step rules of the vector class

* `vgep_val`: `getelementptr T, ptr addrspace(1) %p, i64 l` with `S` the alloc size of `T` gives
  byte `S * l` of buffer `p` (`vslotP`), when the byte is inside the buffer and below `2 ^ 63`;
* `exec_vmm`: the vector min/max call, element by element;
* `loadValueChecks_vec`: a plain load of a vector keeps its value.
-/

set_option linter.unusedSimpArgs false

namespace RjLLVM.Gen.Vec.Source

open LeanNanoLlvm LeanNanoLlvm.AST LeanNanoLlvm.Semantics RjLLVM.LLVM
open RjLLVM.Gen.Source (basePtr MM)

/-- Byte `a` of pointer parameter `k` at base `B`. -/
def vslotP (k : Nat) (B : BitVec 64) (a : Nat) : Pointer :=
  { prov := .concrete (k + 1), addrWidth := 64, addr := B + BitVec.ofNat 64 a }

theorem vslotP_zero (k : Nat) (B : BitVec 64) : vslotP k B 0 = basePtr k B := by
  simp [vslotP, basePtr]

/-! ## `getelementptr` -/

theorem ptrStep_val (mem : MemoryState) (flags : GEPFlags) (k : Nat) (B : BitVec 64)
    (mo : MemoryObject) (a : Nat) (hobj : mem.resolveObject? (basePtr k B) = some mo)
    (hbase : mo.baseAddr = B.toNat) (ha0 : 0 < a) (hin : a < mo.size)
    (hfit : B.toNat + mo.size ≤ 2 ^ 64) (h63 : a < 2 ^ 63) :
    (computePtrAddStep mem flags (basePtr k B) (BitVec.ofNat 64 a) (.value 0)).1 =
      .value (vslotP k B a) := by
  have hoff : (BitVec.ofNat 64 a).toNat = a := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have hadd : (B + BitVec.ofNat 64 a).toNat = B.toNat + a := by
    rw [BitVec.toNat_add, hoff]; exact Nat.mod_eq_of_lt (by omega)
  have hne : (BitVec.ofNat 64 a == 0) = false := by
    simp only [beq_eq_false_iff_ne, ne_eq]
    intro h; have := congrArg BitVec.toNat h; rw [hoff] at this; simp at this; omega
  have hu : B.uaddOverflow (BitVec.ofNat 64 a) = false := by
    simp only [BitVec.uaddOverflow, hoff]; simp; omega
  have hmsb : (BitVec.ofNat 64 a).msb = false := by
    rw [BitVec.msb_eq_decide, hoff]; simp; omega
  have hlt : ¬ (B + BitVec.ofNat 64 a < B) := by
    rw [BitVec.lt_def, hadd]; omega
  have hshr : B.toNat >>> 64 = 0 := Nat.shiftRight_eq_zero _ _ B.isLt
  have hin1 : mo.inBounds B.toNat = true := by
    simp [MemoryObject.inBounds, hbase]
  have hin2 : mo.inBounds (B + BitVec.ofNat 64 a).toNat = true := by
    simp [MemoryObject.inBounds, hbase, hadd]; omega
  have hs1 : BitVec.saddOverflow (0 : BitVec 64) (BitVec.ofNat 64 a) = false := by
    simp only [BitVec.saddOverflow, BitVec.toInt_zero, Int.zero_add]
    rw [BitVec.toInt_eq_toNat_of_msb hmsb, hoff]
    simp; omega
  have hs2 : BitVec.uaddOverflow (0 : BitVec 64) (BitVec.ofNat 64 a) = false := by
    simp only [BitVec.uaddOverflow, hoff]; simp; omega
  simp only [basePtr] at hobj
  unfold computePtrAddStep
  simp (config := { decide := true }) only [hne, Bool.false_eq_true, ↓reduceIte, basePtr,
    BitVec.truncate_eq_setWidth, BitVec.setWidth_eq, hu, Bool.and_false, hmsb, Bool.not_false,
    hlt, decide_false, hshr, Nat.zero_shiftLeft, Nat.zero_or, BitVec.ofNat_toNat, hobj, hin1, hin2,
    Bool.and_self, hs1, hs2, Bool.not_true, Bool.false_and, Bool.and_true, Bool.true_and,
    BitVec.zero_add]
  cases flags.inbounds <;> rfl

theorem small_mul (l S : Nat) (h : S * l < 2 ^ 63) (hl : l < 2 ^ 63) (hS : S < 2 ^ 63) :
    BitVec.smulOverflow (BitVec.ofNat 64 l) (BitVec.ofNat 64 S) = false ∧
    BitVec.umulOverflow (BitVec.ofNat 64 l) (BitVec.ofNat 64 S) = false ∧
    BitVec.ofNat 64 l * BitVec.ofNat 64 S = BitVec.ofNat 64 (S * l) := by
  have hlt : (BitVec.ofNat 64 l).toNat = l := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have hSt : (BitVec.ofNat 64 S).toNat = S := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have hm1 : (BitVec.ofNat 64 l).msb = false := by rw [BitVec.msb_eq_decide, hlt]; simp; omega
  have hm2 : (BitVec.ofNat 64 S).msb = false := by rw [BitVec.msb_eq_decide, hSt]; simp; omega
  refine ⟨?_, ?_, ?_⟩
  · simp only [BitVec.smulOverflow]
    rw [BitVec.toInt_eq_toNat_of_msb hm1, BitVec.toInt_eq_toNat_of_msb hm2, hlt, hSt]
    have : (l : Int) * S = ((S * l : Nat) : Int) := by rw [Int.natCast_mul, Int.mul_comm]
    rw [this]
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]
    omega
  · unfold BitVec.umulOverflow
    rw [hlt, hSt, Nat.mul_comm]
    simp only [decide_eq_false_iff_not]
    omega
  · apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_mul, hlt, hSt, BitVec.toNat_ofNat, Nat.mul_comm]

/-- **The slot `getelementptr`** `[S x i8]` at index `l`: byte `S * l` of the buffer, when it is
inside the buffer and below `2 ^ 63`. -/
theorem vgep_val (dl : DataLayout) (hidx : dl.getIndexSizeInBits 1 = 64) (bt : LlvmType) (S : Nat)
    (hS : dl.typeAllocSize bt = S) (mem : MemoryState) (flags : GEPFlags)
    (k : Nat) (B : BitVec 64) (l : Nat) (mo : MemoryObject)
    (hobj : mem.resolveObject? (basePtr k B) = some mo) (hbase : mo.baseAddr = B.toNat)
    (hin : S * l < mo.size) (hfit : B.toNat + mo.size ≤ 2 ^ 64) (h63 : S * l < 2 ^ 63)
    (hl : l < 32) :
    evalGEPValuesPure dl mem flags bt (.ptr 1) (.ptr 1 (.value (basePtr k B)))
      [.bv 64 (.value (BitVec.ofNat 64 l))] = .ok (.ptr 1 (.value (vslotP k B (S * l)))) := by
  unfold evalGEPValuesPure
  simp only [LlvmType.scalarType, evalGEPValuesPure.stepIdxs, hS, ite_true, List.headD_cons]
  show Except.ok (RegisterValue.ptr 1 (computeScaledPtrAdd mem flags (PoisonOr.value (basePtr k B))
      (canonicalizeGEPIndex (dl.getIndexSizeInBits 1) flags
        (RegisterValue.bv 64 (PoisonOr.value (BitVec.ofNat 64 l)))) S
      (PoisonOr.value 0#(dl.getIndexSizeInBits 1))).fst) = _
  generalize dl.getIndexSizeInBits 1 = W at hidx ⊢
  subst hidx
  have hcan : canonicalizeGEPIndex 64 flags (.bv 64 (.value (BitVec.ofNat 64 l))) =
      .value (BitVec.ofNat 64 l) := rfl
  rw [hcan]
  congr 2
  unfold computeScaledPtrAdd
  by_cases hS0 : S = 0
  · subst hS0; simp [vslotP_zero]
  by_cases hl0 : l = 0
  · subst hl0
    have h0 : ∀ acc, computePtrAddStep mem flags (basePtr k B) (BitVec.ofNat 64 0) acc =
        (.value (basePtr k B), acc) := by
      intro acc; unfold computePtrAddStep; simp
    by_cases hS1 : S = 1
    · subst hS1
      simp only [beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, Nat.one_mul, vslotP_zero]
      rw [h0]; split <;> rfl
    · have h1 : BitVec.smulOverflow (BitVec.ofNat 64 0) (BitVec.ofNat 64 S) = false := by
        simp [BitVec.smulOverflow]
      have h2 : BitVec.umulOverflow (BitVec.ofNat 64 0) (BitVec.ofNat 64 S) = false := by
        simp [BitVec.umulOverflow]
      have h3 : BitVec.ofNat 64 0 * BitVec.ofNat 64 S = BitVec.ofNat 64 (S * 0) := by simp
      have hS1' : (S == 1) = false := by simpa using hS1
      have hS0' : (S == 0) = false := by simpa using hS0
      simp only [hS0', hS1', Bool.false_eq_true, ↓reduceIte, h1, h2, Bool.and_false, h3,
        Nat.mul_zero, h0, vslotP_zero]
  · have hS63 : S < 2 ^ 63 := by
      have : S ≤ S * l := Nat.le_mul_of_pos_right _ (by omega)
      omega
    by_cases hS1 : S = 1
    · subst hS1
      have := ptrStep_val mem flags k B mo l hobj hbase (by omega) (by omega) hfit (by omega)
      simp only [beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, Nat.one_mul] at this ⊢
      simpa using this
    · obtain ⟨h1, h2, h3⟩ := small_mul l S h63 (by omega) hS63
      have hS1' : (S == 1) = false := by simpa using hS1
      have hS0' : (S == 0) = false := by simpa using hS0
      have hpos : 0 < S * l := Nat.mul_pos (by omega) (by omega)
      simp only [hS0', hS1', Bool.false_eq_true, ↓reduceIte, h1, h2, Bool.and_false, h3]
      exact ptrStep_val mem flags k B mo (S * l) hobj hbase hpos hin hfit h63


/-! ## The vector min/max calls -/

/-- A vector of defined integers of `w` bits. -/
def vecVal (w : Nat) (xs : List (BitVec w)) : RegisterValue :=
  .vector (.int w) (xs.map fun x => .bv w (.value x))

theorem vmmName_cases {f : String} {k : MM} {n w : Nat} (h : vmmName f = some (k, n, w)) :
    w = 16 ∧ ((f = "llvm.smin.v2i16" ∧ k = .smin ∧ n = 2) ∨
      (f = "llvm.smin.v3i16" ∧ k = .smin ∧ n = 3) ∨
      (f = "llvm.smin.v4i16" ∧ k = .smin ∧ n = 4) ∨
      (f = "llvm.smax.v2i16" ∧ k = .smax ∧ n = 2) ∨
      (f = "llvm.smax.v3i16" ∧ k = .smax ∧ n = 3) ∨
      (f = "llvm.smax.v4i16" ∧ k = .smax ∧ n = 4) ∨
      (f = "llvm.umin.v2i16" ∧ k = .umin ∧ n = 2) ∨
      (f = "llvm.umin.v3i16" ∧ k = .umin ∧ n = 3) ∨
      (f = "llvm.umin.v4i16" ∧ k = .umin ∧ n = 4) ∨
      (f = "llvm.umax.v2i16" ∧ k = .umax ∧ n = 2) ∨
      (f = "llvm.umax.v3i16" ∧ k = .umax ∧ n = 3) ∨
      (f = "llvm.umax.v4i16" ∧ k = .umax ∧ n = 4)) := by
  unfold vmmName at h
  by_cases hs0 : strEq f "llvm.smin.v2i16" = true
  · rw [if_pos hs0] at h; cases h; rw [eq_of_strEq hs0]; exact ⟨rfl, Or.inl ⟨rfl, rfl, rfl⟩⟩
  rw [if_neg hs0] at h
  by_cases hs1 : strEq f "llvm.smin.v3i16" = true
  · rw [if_pos hs1] at h; cases h; rw [eq_of_strEq hs1]; exact ⟨rfl, Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)⟩
  rw [if_neg hs1] at h
  by_cases hs2 : strEq f "llvm.smin.v4i16" = true
  · rw [if_pos hs2] at h; cases h; rw [eq_of_strEq hs2]; exact ⟨rfl, Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))⟩
  rw [if_neg hs2] at h
  by_cases hs3 : strEq f "llvm.smax.v2i16" = true
  · rw [if_pos hs3] at h; cases h; rw [eq_of_strEq hs3]; exact ⟨rfl, Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))⟩
  rw [if_neg hs3] at h
  by_cases hs4 : strEq f "llvm.smax.v3i16" = true
  · rw [if_pos hs4] at h; cases h; rw [eq_of_strEq hs4]; exact ⟨rfl, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))))⟩
  rw [if_neg hs4] at h
  by_cases hs5 : strEq f "llvm.smax.v4i16" = true
  · rw [if_pos hs5] at h; cases h; rw [eq_of_strEq hs5]; exact ⟨rfl, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))))⟩
  rw [if_neg hs5] at h
  by_cases hs6 : strEq f "llvm.umin.v2i16" = true
  · rw [if_pos hs6] at h; cases h; rw [eq_of_strEq hs6]; exact ⟨rfl, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))))))⟩
  rw [if_neg hs6] at h
  by_cases hs7 : strEq f "llvm.umin.v3i16" = true
  · rw [if_pos hs7] at h; cases h; rw [eq_of_strEq hs7]; exact ⟨rfl, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))))))⟩
  rw [if_neg hs7] at h
  by_cases hs8 : strEq f "llvm.umin.v4i16" = true
  · rw [if_pos hs8] at h; cases h; rw [eq_of_strEq hs8]; exact ⟨rfl, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))))))))⟩
  rw [if_neg hs8] at h
  by_cases hs9 : strEq f "llvm.umax.v2i16" = true
  · rw [if_pos hs9] at h; cases h; rw [eq_of_strEq hs9]; exact ⟨rfl, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))))))))⟩
  rw [if_neg hs9] at h
  by_cases hs10 : strEq f "llvm.umax.v3i16" = true
  · rw [if_pos hs10] at h; cases h; rw [eq_of_strEq hs10]; exact ⟨rfl, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))))))))))⟩
  rw [if_neg hs10] at h
  by_cases hs11 : strEq f "llvm.umax.v4i16" = true
  · rw [if_pos hs11] at h; cases h; rw [eq_of_strEq hs11]; exact ⟨rfl, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))))))))))⟩
  rw [if_neg hs11] at h
  cases h

theorem liftBin_go (g : RegisterValue → RegisterValue → Except ExecError RegisterValue) {w : Nat}
    (f : BitVec w → BitVec w → BitVec w)
    (hg : ∀ x y : BitVec w, g (.bv w (.value x)) (.bv w (.value y)) = .ok (.bv w (.value (f x y)))) :
    ∀ xs ys : List (BitVec w),
      liftBinaryPure.go g (xs.map fun x => .bv w (.value x)) (ys.map fun y => .bv w (.value y)) =
        .ok ((List.zipWith f xs ys).map fun z => .bv w (.value z))
  | [], _ => rfl
  | _ :: _, [] => rfl
  | x :: xs, y :: ys => by
    simp only [List.map_cons, liftBinaryPure.go, hg, List.zipWith_cons_cons]
    rw [liftBin_go g f hg xs ys]; rfl

theorem liftUn_go_id (g : RegisterValue → Except ExecError RegisterValue) {w : Nat}
    (hg : ∀ x : BitVec w, g (.bv w (.value x)) = .ok (.bv w (.value x))) :
    ∀ xs : List (BitVec w),
      liftUnaryPure.go g (xs.map fun x => .bv w (.value x)) = .ok (xs.map fun x => .bv w (.value x))
  | [] => rfl
  | x :: xs => by
    simp only [List.map_cons, liftUnaryPure.go, hg]
    rw [liftUn_go_id g hg xs]; rfl

theorem applyRet_vec (dl : DataLayout) (mem : MemoryState) (fmf : FastMathFlags) (n w : Nat)
    (xs : List (BitVec w)) :
    applyRetFMFAndAttrsPure dl mem (.ret (.vector n (.int w))) fmf [] (vecVal w xs) =
      .ok (vecVal w xs) := by
  unfold applyRetFMFAndAttrsPure
  cases fmf.any
  · rfl
  · simp only [ite_true, vecVal, liftUnaryPure, LlvmType.scalarType]
    rw [liftUn_go_id (w := w) _ ?hg xs]
    · rfl
    · intro x; rfl

/-- **The vector min/max intrinsics**, element by element. -/
theorem vmm_intr (dl : DataLayout) (cfg : SemanticsConfig) (mem : MemoryState)
    (fmf : FastMathFlags) (o : OracleState) (allow : Bool) (attrs : List (List ValueAttr))
    {f : String} {k : MM} {n w : Nat} (hname : vmmName f = some (k, n, w))
    (xs ys : List (BitVec w)) (hlen : xs.length = ys.length) :
    evalNonAllocIntrinsicExec? dl cfg mem f (.ret (.vector n (.int w))) fmf
      [vecVal w xs, vecVal w ys] o allow attrs =
      some (.ok (vecVal w (List.zipWith k.vop.f xs ys), mem, o)) := by
  obtain ⟨rfl, h⟩ := vmmName_cases hname
  have h4 : evalPureIntrinsicExec? cfg f (.ret (.vector n (.int 16))) fmf
      [vecVal 16 xs, vecVal 16 ys] o = some (.ok (vecVal 16 (List.zipWith k.vop.f xs ys), o)) := by
    rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
    · unfold evalPureIntrinsicExec?
      simp (config := { decide := true }) only [ite_false, ite_true]
      simp only [vecVal, liftBinaryPure, List.length_map, hlen, bne_self_eq_false,
        Bool.false_eq_true, ite_false]
      rw [liftBin_go _ _ ?_]
      · rfl
      · intro x y; simp [VBin.f, MM.vop]
  have h1 : evalVecMemRead? dl cfg mem f (.ret (.vector n (.int 16))) [vecVal 16 xs, vecVal 16 ys]
      o attrs = none := by
    rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> (unfold evalVecMemRead?; rfl)
  have h2 : evalVecMemWrite? dl cfg mem f [vecVal 16 xs, vecVal 16 ys] attrs = none := by
    rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> (unfold evalVecMemWrite?; rfl)
  have h3 : evalNonAllocLibcall? dl mem f [vecVal 16 xs, vecVal 16 ys] = none := by
    rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> (unfold evalNonAllocLibcall?; rfl)
  rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
  · unfold evalNonAllocIntrinsicExec?
    simp (config := { decide := true }) only [h1, h2, h3, h4, ite_false]
    cases allow <;> rfl


theorem vmm_names {f : String} {k : MM} {n w : Nat} (hname : vmmName f = some (k, n, w)) :
    isAllocLibcall f = false ∧ strHasPrefix f "llvm.speculative.load" = false := by
  obtain ⟨-, h⟩ := vmmName_cases hname
  rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> exact ⟨by decide, by decide⟩

theorem vmm_specLoad (st : MachineState) (m : MemoryState) {f : String} {k : MM} {n w : Nat}
    (hname : vmmName f = some (k, n, w)) (args : List RegisterValue) :
    specLoadOracleCall? st m f args = none := by
  obtain ⟨-, h⟩ := vmmName_cases hname
  rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> (unfold specLoadOracleCall?; rfl)

/-- **A vector min/max call** `%dst = call <n x iw> @llvm.<k>.v<n>i<w>(a, b)`: binds the
elementwise result. -/
theorem exec_vmm {st : MachineState} {fr : CallFrame} {rest : Code} {dst : RawId} {f : String}
    {k : MM} {n w : Nat} {fmf : FastMathFlags} {a b : RawId} {nr : Bool} {site : CallSiteInfo}
    {xs ys : List (BitVec w)} (o : OracleState)
    (hf : st.frames = [fr]) (hc : fr.remainingCode = (VI.mm dst f k n w fmf a b nr site).enc :: rest)
    (hfa : fr.frameAllocas = []) (hal : st.allowLibcallsFor (.name f) = true)
    (hname : vmmName f = some (k, n, w)) (hlen : xs.length = ys.length)
    (ha : fr.registers.get? (.local_id a) = some (vecVal w xs))
    (hb : fr.registers.get? (.local_id b) = some (vecVal w ys)) :
    execStep o (.running st) = (none, .running (st.withFramesAndMemory
      [fr.advance rest (fr.registers.insert (.local_id dst) (vecVal w (List.zipWith k.vop.f xs ys)))
        fr.frameAllocas] st.memory), o) := by
  have hint := vmm_intr st.dataLayout (frameDenormalCfg st fr) st.memory fmf o true [[], []] hname
    xs ys hlen
  have hn : RawId.toString (.name f) = f := rfl
  have hia := (vmm_names hname).1
  have hsl := vmm_specLoad st st.memory hname [vecVal w xs, vecVal w ys]
  have hat : ∀ m v, applyValueAttrsPure st.dataLayout m (.vector n (.int w)) v
      (byvalDeferredAttrs []) = .ok v := fun _ _ => rfl
  rcases site with ⟨isTail, cc, fnTy, nw⟩
  cases isTail <;>
  simp only [execStep, hf, hc, VI.enc, lid, execInstr, tailHidden, hfa, MemoryState.hide,
    MemoryState.unhide, execCallArgs, RjLLVM.Gen.Source.reg_exec o ha,
    RjLLVM.Gen.Source.reg_exec o hb, hat, execCallee, hn, hal, hia, Bool.and_false,
    Bool.false_eq_true, ite_false, hsl, List.map_cons, List.map_nil, hint, ite_self,
    execAssumeBundles, applyRet_vec, finishCallResult]

/-- The vector min/max intrinsics are names of `libNames`. -/
theorem vmm_lib {f : String} {k : MM} {n w : Nat} (hname : vmmName f = some (k, n, w)) :
    (.name f : FunctionId) ∈ RjLLVM.CheckedModule.libNames := by
  obtain ⟨-, h⟩ := vmmName_cases hname
  rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
    simp [RjLLVM.CheckedModule.libNames, RjLLVM.CheckedModule.vecMMNames]

theorem ncf_vmm {st : MachineState} {fr : CallFrame} {rest : Code} {dst : RawId} {f : String}
    {k : MM} {n w : Nat} {fmf : FastMathFlags} {a b : RawId} {nr : Bool} {site : CallSiteInfo}
    (hf : st.frames = [fr]) (hc : fr.remainingCode = (VI.mm dst f k n w fmf a b nr site).enc :: rest)
    (hphi : fr.defn.phisChoiceFree = true) (hname : vmmName f = some (k, n, w)) :
    (Config.running st).nextChoiceFree = true := by
  have h1 : isAllocLibcall (RawId.toString (.name f)) = false := (vmm_names hname).1
  have h2 : strHasPrefix (RawId.toString (.name f)) "llvm.speculative.load" = false :=
    (vmm_names hname).2
  simp [Config.nextChoiceFree, hf, hc, VI.enc, lid, hphi, Instruction.choiceFreeSyn,
    callArgsChoiceFree, bundlesChoiceFree, freezeChoiceFree, h1, h2, Exp.choiceFree]

theorem loadValueChecks_vec (dl : DataLayout) (mem : MemoryState) (n w : Nat) (v : RegisterValue) :
    loadValueChecks dl mem (.vector n (.int w)) v false false [] = .ok v := rfl


/-- Every slot `getelementptr` has a value (`poison` or a pointer). -/
theorem gep_ok (dl : DataLayout) (mem : MemoryState) (flags : GEPFlags) (bt : LlvmType) (p : Pointer)
    (x : BitVec 64) :
    ∃ r, evalGEPValuesPure dl mem flags bt (.ptr 1) (.ptr 1 (.value p))
      [.bv 64 (.value x)] = .ok r := by
  unfold evalGEPValuesPure
  simp only [LlvmType.scalarType, evalGEPValuesPure.stepIdxs, ite_true, List.headD_cons]
  exact ⟨_, rfl⟩

end RjLLVM.Gen.Vec.Source
