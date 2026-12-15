-- SPDX-License-Identifier: MIT

/-!
# Per-lane expressions and their normal form

The generated certificates (`rjtv gen`) describe what one work-item stores as an `LExpr`: a
32-bit expression over the words the work-item reads (`buf b`: the word of buffer argument `b` at
the work-item's slot), the 32-bit scalar arguments (`arg i`), the work-item's index (`lane`) and
constants. The source side and the target side each prove that the stored word is the value of
their own `LExpr`. The join needs the two values to be equal; it checks `norm eS = norm eT` by
evaluation and uses `norm_sound`.

`norm` puts every chain of one associative and commutative operation (`add`, `mul`, `and`, `or`,
`xor`) into one canonical form: the operands, each in normal form, without the identity, sorted
by `compare`, folded from the identity. Every other node keeps its shape, with normal operands.
Two expressions with the same normal form have the same value for every environment
(`eval_eq_of_norm_eq`). The converse is false: `norm` is not a decision procedure for equality;
a join it cannot prove is UNKNOWN.

All functions here are structurally recursive, so the kernel evaluates them (`decide`,
`kernel_rfl`).
-/

namespace RjLLVM.Gen

/-! ## Minimum and maximum -/

/-- The unsigned minimum. -/
def uminV (x y : BitVec 32) : BitVec 32 := if x ≤ y then x else y

/-- The unsigned maximum. -/
def umaxV (x y : BitVec 32) : BitVec 32 := if x ≤ y then y else x

/-- The sign bit: `x ^^^ sbias` maps the signed order to the unsigned order. -/
def sbias : BitVec 32 := 0x80000000#32

/-- The signed minimum, as the hardware computes it: the unsigned minimum of the biased values. -/
def sminV (x y : BitVec 32) : BitVec 32 := uminV (x ^^^ sbias) (y ^^^ sbias) ^^^ sbias

/-- The signed maximum: the unsigned maximum of the biased values. -/
def smaxV (x y : BitVec 32) : BitVec 32 := umaxV (x ^^^ sbias) (y ^^^ sbias) ^^^ sbias

theorem uminV_toNat (x y : BitVec 32) : (uminV x y).toNat = min x.toNat y.toNat := by
  unfold uminV; split <;> rename_i h <;> rw [BitVec.le_def] at h <;> omega

theorem umaxV_toNat (x y : BitVec 32) : (umaxV x y).toNat = max x.toNat y.toNat := by
  unfold umaxV; split <;> rename_i h <;> rw [BitVec.le_def] at h <;> omega

theorem uminV_assoc (x y z : BitVec 32) : uminV (uminV x y) z = uminV x (uminV y z) :=
  BitVec.eq_of_toNat_eq (by simp only [uminV_toNat]; omega)

theorem uminV_comm (x y : BitVec 32) : uminV x y = uminV y x :=
  BitVec.eq_of_toNat_eq (by simp only [uminV_toNat]; omega)

theorem umaxV_assoc (x y z : BitVec 32) : umaxV (umaxV x y) z = umaxV x (umaxV y z) :=
  BitVec.eq_of_toNat_eq (by simp only [umaxV_toNat]; omega)

theorem umaxV_comm (x y : BitVec 32) : umaxV x y = umaxV y x :=
  BitVec.eq_of_toNat_eq (by simp only [umaxV_toNat]; omega)

theorem uminV_ones (x : BitVec 32) : uminV (BitVec.ofNat 32 (2 ^ 32 - 1)) x = x :=
  BitVec.eq_of_toNat_eq (by have := x.isLt; simp only [uminV_toNat]; simp; omega)

theorem umaxV_zero (x : BitVec 32) : umaxV (BitVec.ofNat 32 0) x = x :=
  BitVec.eq_of_toNat_eq (by simp only [umaxV_toNat]; simp)

theorem xor_sbias_sbias (x : BitVec 32) : x ^^^ sbias ^^^ sbias = x := by
  rw [BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]

theorem sminV_assoc (x y z : BitVec 32) : sminV (sminV x y) z = sminV x (sminV y z) := by
  simp only [sminV, xor_sbias_sbias, uminV_assoc]

theorem sminV_comm (x y : BitVec 32) : sminV x y = sminV y x := by
  simp only [sminV, uminV_comm]

theorem smaxV_assoc (x y z : BitVec 32) : smaxV (smaxV x y) z = smaxV x (smaxV y z) := by
  simp only [smaxV, xor_sbias_sbias, umaxV_assoc]

theorem smaxV_comm (x y : BitVec 32) : smaxV x y = smaxV y x := by
  simp only [smaxV, umaxV_comm]

theorem sminV_unit (x : BitVec 32) : sminV (BitVec.ofNat 32 (2 ^ 31 - 1)) x = x := by
  have h : BitVec.ofNat 32 (2 ^ 31 - 1) ^^^ sbias = BitVec.ofNat 32 (2 ^ 32 - 1) := by decide
  simp only [sminV, h, uminV_ones, xor_sbias_sbias]

theorem smaxV_unit (x : BitVec 32) : smaxV (BitVec.ofNat 32 (2 ^ 31)) x = x := by
  have h : BitVec.ofNat 32 (2 ^ 31) ^^^ sbias = BitVec.ofNat 32 0 := by decide
  simp only [smaxV, h, umaxV_zero, xor_sbias_sbias]

/-! ## LLVM's forms of minimum, maximum and absolute value -/

theorem sbias_cons : sbias = BitVec.cons true (0#31) := by decide

theorem bias_toNat (x : BitVec 32) :
    (x ^^^ sbias).toNat = if x.msb then x.toNat - 2 ^ 31 else x.toNat + 2 ^ 31 := by
  have hx : x = BitVec.cons x.msb (x.setWidth 31) := (BitVec.cons_msb_setWidth x).symm
  have hlt := (x.setWidth 31).isLt
  rw [sbias_cons]
  conv => lhs; rw [hx]
  rw [BitVec.cons_xor_cons, BitVec.xor_zero, BitVec.toNat_cons']
  conv => rhs; rw [hx, BitVec.toNat_cons']
  cases x.msb <;> simp [Nat.shiftLeft_eq] <;> omega

theorem toInt_eq (x : BitVec 32) :
    x.toInt = if x.msb then (x.toNat : Int) - 2 ^ 32 else (x.toNat : Int) := by
  rw [BitVec.toInt_eq_toNat_cond]
  have := BitVec.msb_eq_decide x
  have hlt := x.isLt
  by_cases h : 2 * x.toNat < 2 ^ 32
  · have : x.msb = false := by rw [this]; simp; omega
    simp [h, this]
  · have : x.msb = true := by rw [this]; simp; omega
    simp [h, this]

/-- `y ≤ₛ x` is the unsigned order of the biased values. -/
theorem sle_bias (x y : BitVec 32) : y.sle x = decide ((y ^^^ sbias) ≤ (x ^^^ sbias)) := by
  have h1 := BitVec.sle_iff_toInt_le (x := y) (y := x)
  rw [Bool.eq_iff_iff, h1, decide_eq_true_eq, BitVec.le_def, bias_toNat, bias_toNat, toInt_eq,
    toInt_eq]
  have := BitVec.msb_eq_decide x
  have := BitVec.msb_eq_decide y
  have := x.isLt
  have := y.isLt
  cases hx : x.msb <;> cases hy : y.msb <;> simp_all <;> omega

/-- `llvm.smax` picks `x` when `y ≤ₛ x`. -/
theorem smaxV_eq (x y : BitVec 32) : smaxV x y = if y.sle x then x else y := by
  rw [sle_bias]
  unfold smaxV umaxV
  by_cases h : (x ^^^ sbias) ≤ (y ^^^ sbias)
  · by_cases h' : (y ^^^ sbias) ≤ (x ^^^ sbias)
    · have : (x ^^^ sbias) = (y ^^^ sbias) := by
        apply BitVec.eq_of_toNat_eq; rw [BitVec.le_def] at h h'; omega
      simp [h, h', xor_sbias_sbias]
      have := congrArg (· ^^^ sbias) this; simpa [xor_sbias_sbias] using this.symm
    · simp [h, h', xor_sbias_sbias]
  · have h' : (y ^^^ sbias) ≤ (x ^^^ sbias) := by
      rw [BitVec.le_def] at h ⊢; omega
    simp [h, h', xor_sbias_sbias]

theorem sminV_eq (x y : BitVec 32) : sminV x y = if x.sle y then x else y := by
  rw [sle_bias]
  unfold sminV uminV
  by_cases h : (x ^^^ sbias) ≤ (y ^^^ sbias)
  · simp [h, xor_sbias_sbias]
  · simp [h, xor_sbias_sbias]

theorem umaxV_eq (x y : BitVec 32) : umaxV x y = if y ≤ x then x else y := by
  unfold umaxV
  by_cases h : x ≤ y
  · by_cases h' : y ≤ x
    · have : x = y := by apply BitVec.eq_of_toNat_eq; rw [BitVec.le_def] at h h'; omega
      subst this; simp
    · simp [h, h']
  · have h' : y ≤ x := by rw [BitVec.le_def] at h ⊢; omega
    simp [h, h']

theorem uminV_eq (x y : BitVec 32) : uminV x y = if x ≤ y then x else y := rfl

/-- `llvm.abs` (without the poison case) is `smax (0 - x) x`. -/
theorem abs_eq (x : BitVec 32) : smaxV (0 - x) x = if x.msb then -x else x := by
  rw [smaxV_eq]
  have hneg : (0 : BitVec 32) - x = -x := by simp
  rw [hneg]
  have hs := BitVec.sle_iff_toInt_le (x := x) (y := -x)
  have hn : (-x).toNat = (2 ^ 32 - x.toNat) % 2 ^ 32 := by simp [BitVec.toNat_neg]
  have hmx := BitVec.msb_eq_decide x
  have hmn := BitVec.msb_eq_decide (-x)
  have hlt := x.isLt
  rw [toInt_eq, toInt_eq, hn] at hs
  rw [hn] at hmn
  -- `-x = x` exactly at 0 and at the minimum
  have hfix : x.toNat = 0 ∨ x.toNat = 2 ^ 31 → -x = x := by
    intro h; apply BitVec.eq_of_toNat_eq; rw [hn]; omega
  by_cases hsle : x.sle (-x) = true
  · simp only [hsle, ↓reduceIte]
    have h1 := hs.mp hsle
    cases hm : x.msb
    · simp only [Bool.false_eq_true, ↓reduceIte]
      simp only [hm, Bool.false_eq_true, ↓reduceIte] at h1
      simp only [hm, Bool.false_eq, decide_eq_false_iff_not, Nat.not_le] at hmx
      apply hfix
      cases hm' : (-x).msb <;> simp only [hm', Bool.false_eq_true, ↓reduceIte] at h1 <;>
        simp only [hm', Bool.true_eq, Bool.false_eq, decide_eq_true_eq, decide_eq_false_iff_not,
          Nat.not_le] at hmn <;> omega
    · rfl
  · simp only [Bool.not_eq_true] at hsle
    simp only [hsle, Bool.false_eq_true, ↓reduceIte]
    have h1 : ¬ _ := fun h => by have := hs.mpr h; simp_all
    cases hm : x.msb
    · rfl
    · simp only [↓reduceIte]
      simp only [hm, ↓reduceIte] at h1
      simp only [hm, Bool.true_eq, decide_eq_true_eq] at hmx
      symm; apply hfix
      cases hm' : (-x).msb <;> simp only [hm', Bool.false_eq_true, ↓reduceIte] at h1 <;>
        simp only [hm', Bool.true_eq, Bool.false_eq, decide_eq_true_eq, decide_eq_false_iff_not,
          Nat.not_le] at hmn <;> omega

/-- The associative and commutative operations. -/
inductive ACOp where
  | add
  | mul
  | and
  | or
  | xor
  /-- Signed minimum (`llvm.smin`, `v_min_i32`). -/
  | smin
  /-- Signed maximum (`llvm.smax`, `v_max_i32`). -/
  | smax
  /-- Unsigned minimum (`llvm.umin`, `v_min_u32`). -/
  | umin
  /-- Unsigned maximum (`llvm.umax`, `v_max_u32`). -/
  | umax
  deriving DecidableEq, Repr

/-- Per-lane 32-bit expressions. -/
inductive LExpr where
  /-- The word of buffer argument `b` at the work-item's slot. -/
  | buf (b : Nat)
  /-- The 32-bit scalar argument `i`. -/
  | arg (i : Nat)
  /-- The work-item's index (`workitem.id.x`). -/
  | lane
  /-- The constant `v mod 2^32`. -/
  | const (v : Nat)
  | ac (o : ACOp) (a b : LExpr)
  | sub (a b : LExpr)
  | not (a : LExpr)
  /-- Shift left by the constant `k < 32`. -/
  | shl (a : LExpr) (k : Nat)
  /-- Logical shift right by the constant `k < 32`. -/
  | lshr (a : LExpr) (k : Nat)
  /-- Arithmetic shift right by the constant `k < 32`. -/
  | ashr (a : LExpr) (k : Nat)
  /-- Shift left by the value of `b`, modulo 32 (`v_lshlrev_b32`; LLVM `shl` when `b < 32`). -/
  | shlv (a b : LExpr)
  /-- Logical shift right by the value of `b`, modulo 32. -/
  | lshrv (a b : LExpr)
  /-- Arithmetic shift right by the value of `b`, modulo 32. -/
  | ashrv (a b : LExpr)
  /-- The dword that a raw buffer load (`llvm.amdgcn.raw.ptr.buffer.load.i32`, `buffer_load_b32`)
  through the buffer resource of parameter `k` returns at byte offset `4 * lane + c` of its
  128-byte buffer (`num_records = 128`): word `lane + c / 4` of the buffer when `4 * lane + c + 4 ≤
  128`, else `0` (out of range). The analyses produce it only with `c % 4 = 0`. -/
  | bld (k c : Nat)
  deriving DecidableEq, Repr

/-- The values an expression reads, for one work-item. -/
structure Env where
  buf : Nat → BitVec 32
  arg : Nat → BitVec 32
  lane : BitVec 32
  /-- Word `j` of the buffer of parameter `k` (any `j`; read by `bld` for `j < 32` only). -/
  bword : Nat → Nat → BitVec 32 := fun _ _ => 0

namespace ACOp

def idx : ACOp → Nat
  | .add => 0
  | .mul => 1
  | .and => 2
  | .or => 3
  | .xor => 4
  | .smin => 5
  | .smax => 6
  | .umin => 7
  | .umax => 8

def f : ACOp → BitVec 32 → BitVec 32 → BitVec 32
  | .add => (· + ·)
  | .mul => (· * ·)
  | .and => (· &&& ·)
  | .or => (· ||| ·)
  | .xor => (· ^^^ ·)
  | .smin => sminV
  | .smax => smaxV
  | .umin => uminV
  | .umax => umaxV

/-- The identity of the operation, as a number below `2^32`. -/
def unit : ACOp → Nat
  | .add => 0
  | .mul => 1
  | .and => 2 ^ 32 - 1
  | .or => 0
  | .xor => 0
  | .smin => 2 ^ 31 - 1
  | .smax => 2 ^ 31
  | .umin => 2 ^ 32 - 1
  | .umax => 0

theorem idx_inj : ∀ {o o' : ACOp}, o.idx = o'.idx → o = o' := by
  intro o o' h; cases o <;> cases o' <;> first | rfl | (simp [idx] at h)

theorem assoc (o : ACOp) (x y z : BitVec 32) : o.f (o.f x y) z = o.f x (o.f y z) := by
  cases o
  · simp [f, BitVec.add_assoc]
  · simp [f, BitVec.mul_assoc]
  · simp [f, BitVec.and_assoc]
  · simp [f, BitVec.or_assoc]
  · simp [f, BitVec.xor_assoc]
  · exact sminV_assoc x y z
  · exact smaxV_assoc x y z
  · exact uminV_assoc x y z
  · exact umaxV_assoc x y z

theorem comm (o : ACOp) (x y : BitVec 32) : o.f x y = o.f y x := by
  cases o
  · simp [f, BitVec.add_comm]
  · simp [f, BitVec.mul_comm]
  · simp [f, BitVec.and_comm]
  · simp [f, BitVec.or_comm]
  · simp [f, BitVec.xor_comm]
  · exact sminV_comm x y
  · exact smaxV_comm x y
  · exact uminV_comm x y
  · exact umaxV_comm x y

theorem unit_left (o : ACOp) (x : BitVec 32) : o.f (BitVec.ofNat 32 o.unit) x = x := by
  cases o
  · simp [f, unit]
  · simp [f, unit]
  · simp only [f, unit]
    rw [show (4294967295#32) = BitVec.allOnes 32 by decide]
    exact BitVec.allOnes_and
  · simp [f, unit]
  · simp [f, unit]
  · exact sminV_unit x
  · exact smaxV_unit x
  · exact uminV_ones x
  · exact umaxV_zero x

theorem unit_right (o : ACOp) (x : BitVec 32) : o.f x (BitVec.ofNat 32 o.unit) = x := by
  rw [comm, unit_left]

end ACOp

namespace LExpr

def eval (ρ : Env) : LExpr → BitVec 32
  | buf b => ρ.buf b
  | arg i => ρ.arg i
  | lane => ρ.lane
  | const v => BitVec.ofNat 32 v
  | ac o a b => o.f (a.eval ρ) (b.eval ρ)
  | sub a b => a.eval ρ - b.eval ρ
  | not a => ~~~(a.eval ρ)
  | shl a k => a.eval ρ <<< k
  | lshr a k => a.eval ρ >>> k
  | ashr a k => (a.eval ρ).sshiftRight k
  | shlv a b => a.eval ρ <<< ((b.eval ρ).toNat % 32)
  | lshrv a b => a.eval ρ >>> ((b.eval ρ).toNat % 32)
  | ashrv a b => (a.eval ρ).sshiftRight ((b.eval ρ).toNat % 32)
  | bld k c => if 4 * ρ.lane.toNat + c + 4 ≤ 128 then ρ.bword k (ρ.lane.toNat + c / 4) else 0

/-- A shift amount without the mask `31` (the shifts read the amount modulo 32). -/
def stripMask : LExpr → LExpr
  | .ac .and x (.const 31) => x
  | .ac .and (.const 31) x => x
  | e => e

theorem and31_mod (x : BitVec 32) : (x &&& BitVec.ofNat 32 31).toNat % 32 = x.toNat % 32 := by
  rw [BitVec.toNat_and, show (BitVec.ofNat 32 31).toNat = 2 ^ 5 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod]
  omega

theorem stripMask_mod (ρ : Env) (e : LExpr) :
    ((stripMask e).eval ρ).toNat % 32 = (e.eval ρ).toNat % 32 := by
  unfold stripMask
  split
  · simp only [LExpr.eval, ACOp.f]; rw [and31_mod]
  · simp only [LExpr.eval, ACOp.f]; rw [BitVec.and_comm, and31_mod]
  · rfl

/-! ## Flattening a chain -/

/-- The operands of the maximal `o`-chain at the root of `e`. -/
def leaves (o : ACOp) : LExpr → List LExpr
  | ac o' a b => if o'.idx == o.idx then leaves o a ++ leaves o b else [ac o' a b]
  | e => [e]

/-- The fold of an operation over values, from its identity. -/
def foldV (o : ACOp) (xs : List (BitVec 32)) : BitVec 32 :=
  xs.foldl o.f (BitVec.ofNat 32 o.unit)

theorem foldl_shift (o : ACOp) (x : BitVec 32) :
    ∀ xs : List (BitVec 32), xs.foldl o.f x = o.f x (xs.foldl o.f (BitVec.ofNat 32 o.unit))
  | [] => by simp [ACOp.unit_right]
  | y :: ys => by
    simp only [List.foldl_cons]
    rw [foldl_shift o (o.f x y) ys, foldl_shift o (o.f _ y) ys, ACOp.unit_left, ACOp.assoc]

theorem foldV_append (o : ACOp) (xs ys : List (BitVec 32)) :
    foldV o (xs ++ ys) = o.f (foldV o xs) (foldV o ys) := by
  simp only [foldV, List.foldl_append]
  exact foldl_shift o _ ys

theorem foldV_single (o : ACOp) (x : BitVec 32) : foldV o [x] = x := by
  simp [foldV, ACOp.unit_left]

theorem eval_leaves (ρ : Env) (o : ACOp) :
    ∀ e : LExpr, foldV o ((leaves o e).map (eval ρ)) = e.eval ρ
  | ac o' a b => by
    unfold leaves
    split
    · rename_i h
      have := ACOp.idx_inj (by simpa using h); subst this
      rw [List.map_append, foldV_append, eval_leaves ρ _ a, eval_leaves ρ _ b]
      rfl
    · simp [foldV_single]
  | buf _ | arg _ | lane | const _ | sub _ _ | not _ | shl _ _ | lshr _ _ | ashr _ _
  | shlv _ _ | lshrv _ _ | ashrv _ _ | bld _ _ => by
    simp [leaves, foldV_single]

/-! ## Sorting -/

/-- A serialization used only to order operands (any total preorder works: sorting only permutes). -/
def code : LExpr → List Nat
  | buf b => [0, b]
  | arg i => [1, i]
  | lane => [2]
  | const v => [3, v]
  | ac o a b => [4, o.idx] ++ code a ++ [999999] ++ code b
  | sub a b => [5] ++ code a ++ [999999] ++ code b
  | not a => [6] ++ code a
  | shl a k => [7, k] ++ code a
  | lshr a k => [8, k] ++ code a
  | ashr a k => [9, k] ++ code a
  | shlv a b => [10] ++ code a ++ [999999] ++ code b
  | lshrv a b => [11] ++ code a ++ [999999] ++ code b
  | ashrv a b => [12] ++ code a ++ [999999] ++ code b
  | bld k c => [13, k, c]

/-- Lexicographic `≤` on lists of numbers (structural). -/
def lexLe : List Nat → List Nat → Bool
  | [], _ => true
  | _ :: _, [] => false
  | x :: xs, y :: ys => if x < y then true else if y < x then false else lexLe xs ys

/-- Insertion into a sorted list (structural, so the kernel evaluates it). -/
def ins (x : LExpr) : List LExpr → List LExpr
  | [] => [x]
  | y :: ys => if lexLe (code x) (code y) then x :: y :: ys else y :: ins x ys

def isort : List LExpr → List LExpr
  | [] => []
  | x :: xs => ins x (isort xs)

theorem ins_perm (x : LExpr) : ∀ ys, (ins x ys).Perm (x :: ys)
  | [] => by simp [ins]
  | y :: ys => by
    unfold ins
    split
    · exact List.Perm.refl _
    · exact ((ins_perm x ys).cons y).trans (List.Perm.swap x y ys)

theorem isort_perm : ∀ xs, (isort xs).Perm xs
  | [] => List.Perm.refl _
  | x :: xs => (ins_perm x (isort xs)).trans ((isort_perm xs).cons x)

theorem foldV_perm (o : ACOp) {xs ys : List (BitVec 32)} (h : xs.Perm ys) :
    foldV o xs = foldV o ys := by
  unfold foldV
  exact h.foldl_eq' (fun x _ y _ z => by rw [o.assoc, o.comm x y, ← o.assoc]) _

/-! ## The normal form -/

/-- The fold of `o` over expressions, from the identity constant. -/
def build (o : ACOp) (xs : List LExpr) : LExpr :=
  xs.foldl (ac o) (const o.unit)

theorem eval_build (ρ : Env) (o : ACOp) (xs : List LExpr) :
    (build o xs).eval ρ = foldV o (xs.map (eval ρ)) := by
  unfold build foldV
  suffices h : ∀ (init : LExpr) (xs : List LExpr), (xs.foldl (ac o) init).eval ρ =
      (xs.map (eval ρ)).foldl o.f (init.eval ρ) by
    rw [h]; rfl
  intro init xs
  induction xs generalizing init with
  | nil => rfl
  | cons x xs ih => simp only [List.foldl_cons, List.map_cons]; rw [ih]; rfl

/-- Whether `e` is the constant `u` (structural, so the kernel evaluates it). -/
def isConst (u : Nat) : LExpr → Bool
  | const v => v == u
  | _ => false

theorem eq_of_isConst {u : Nat} : ∀ {e : LExpr}, isConst u e = true → e = const u
  | const v, h => by simp [isConst] at h; subst h; rfl
  | buf _, h | arg _, h | lane, h | ac _ _ _, h | sub _ _, h | not _, h | shl _ _, h
  | lshr _ _, h | ashr _ _, h | shlv _ _, h | lshrv _ _, h | ashrv _ _, h | bld _ _, h => by
    simp [isConst] at h

/-- `xs` without the identity constant of `o`. -/
def dropUnit (o : ACOp) : List LExpr → List LExpr
  | [] => []
  | x :: xs => if isConst o.unit x then dropUnit o xs else x :: dropUnit o xs

theorem foldV_cons (o : ACOp) (x : BitVec 32) (xs : List (BitVec 32)) :
    foldV o (x :: xs) = o.f x (foldV o xs) := by
  rw [show x :: xs = [x] ++ xs from rfl, foldV_append, foldV_single]

theorem foldV_dropUnit (ρ : Env) (o : ACOp) :
    ∀ xs : List LExpr, foldV o ((dropUnit o xs).map (eval ρ)) = foldV o (xs.map (eval ρ))
  | [] => rfl
  | x :: xs => by
    have ih := foldV_dropUnit ρ o xs
    simp only [dropUnit]
    split
    · rename_i hx
      rw [eq_of_isConst hx, ih, List.map_cons, foldV_cons]
      exact (ACOp.unit_left o _).symm
    · rw [List.map_cons, List.map_cons, foldV_cons, foldV_cons, ih]

def norm : LExpr → LExpr
  | ac o a b => build o (isort (dropUnit o (leaves o (norm a) ++ leaves o (norm b))))
  | sub a b => sub (norm a) (norm b)
  | not a => not (norm a)
  | shl a k => shl (norm a) k
  | lshr a k => lshr (norm a) k
  | ashr a k => ashr (norm a) k
  | shlv a b => shlv (norm a) (norm b)
  | lshrv a b => lshrv (norm a) (norm b)
  | ashrv a b => ashrv (norm a) (norm b)
  | e => e

theorem norm_sound (ρ : Env) : ∀ e : LExpr, (norm e).eval ρ = e.eval ρ
  | ac o a b => by
    simp only [norm]
    rw [eval_build, foldV_perm o ((isort_perm _).map _), foldV_dropUnit, List.map_append,
      foldV_append, eval_leaves, eval_leaves, norm_sound ρ a, norm_sound ρ b]
    rfl
  | sub a b => by simp only [norm, eval, norm_sound ρ a, norm_sound ρ b]
  | not a => by simp only [norm, eval, norm_sound ρ a]
  | shl a k => by simp only [norm, eval, norm_sound ρ a]
  | lshr a k => by simp only [norm, eval, norm_sound ρ a]
  | ashr a k => by simp only [norm, eval, norm_sound ρ a]
  | shlv a b | lshrv a b | ashrv a b => by simp only [norm, eval, norm_sound ρ a, norm_sound ρ b]
  | buf _ | arg _ | lane | const _ | bld _ _ => rfl

/-- **The join rule**: expressions with the same normal form have the same value. -/
theorem eval_eq_of_norm_eq {a b : LExpr} (h : norm a = norm b) (ρ : Env) : a.eval ρ = b.eval ρ := by
  rw [← norm_sound ρ a, ← norm_sound ρ b, h]

/-- The source order of `add3_i32` and the hardware's: `norm` identifies them. -/
example : norm (ac .add (ac .add (buf 2) (buf 1)) (buf 3)) =
    norm (ac .add (ac .add (buf 1) (buf 2)) (buf 3)) := rfl

end LExpr

end RjLLVM.Gen
