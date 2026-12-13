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

/-- The associative and commutative operations. -/
inductive ACOp where
  | add
  | mul
  | and
  | or
  | xor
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
  deriving DecidableEq, Repr

/-- The values an expression reads, for one work-item. -/
structure Env where
  buf : Nat → BitVec 32
  arg : Nat → BitVec 32
  lane : BitVec 32

namespace ACOp

def idx : ACOp → Nat
  | .add => 0
  | .mul => 1
  | .and => 2
  | .or => 3
  | .xor => 4

def f : ACOp → BitVec 32 → BitVec 32 → BitVec 32
  | .add => (· + ·)
  | .mul => (· * ·)
  | .and => (· &&& ·)
  | .or => (· ||| ·)
  | .xor => (· ^^^ ·)

/-- The identity of the operation, as a number below `2^32`. -/
def unit : ACOp → Nat
  | .add => 0
  | .mul => 1
  | .and => 2 ^ 32 - 1
  | .or => 0
  | .xor => 0

theorem idx_inj : ∀ {o o' : ACOp}, o.idx = o'.idx → o = o' := by
  intro o o' h; cases o <;> cases o' <;> first | rfl | (simp [idx] at h)

theorem assoc (o : ACOp) (x y z : BitVec 32) : o.f (o.f x y) z = o.f x (o.f y z) := by
  cases o <;> simp [f, BitVec.add_assoc, BitVec.mul_assoc, BitVec.and_assoc, BitVec.or_assoc,
    BitVec.xor_assoc]

theorem comm (o : ACOp) (x y : BitVec 32) : o.f x y = o.f y x := by
  cases o <;> simp [f, BitVec.add_comm, BitVec.mul_comm, BitVec.and_comm, BitVec.or_comm,
    BitVec.xor_comm]

theorem unit_left (o : ACOp) (x : BitVec 32) : o.f (BitVec.ofNat 32 o.unit) x = x := by
  cases o
  · simp [f, unit]
  · simp [f, unit]
  · simp only [f, unit]
    rw [show (4294967295#32) = BitVec.allOnes 32 by decide]
    exact BitVec.allOnes_and
  · simp [f, unit]
  · simp [f, unit]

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
  | buf _ | arg _ | lane | const _ | sub _ _ | not _ | shl _ _ | lshr _ _ | ashr _ _ => by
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
  | lshr _ _, h | ashr _ _, h => by simp [isConst] at h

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
  | buf _ | arg _ | lane | const _ => rfl

/-- **The join rule**: expressions with the same normal form have the same value. -/
theorem eval_eq_of_norm_eq {a b : LExpr} (h : norm a = norm b) (ρ : Env) : a.eval ρ = b.eval ρ := by
  rw [← norm_sound ρ a, ← norm_sound ρ b, h]

/-- The source order of `add3_i32` and the hardware's: `norm` identifies them. -/
example : norm (ac .add (ac .add (buf 2) (buf 1)) (buf 3)) =
    norm (ac .add (ac .add (buf 1) (buf 2)) (buf 3)) := rfl

end LExpr

end RjLLVM.Gen
