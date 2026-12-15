-- SPDX-License-Identifier: MIT
import RjLLVM.Gen.LExpr

/-!
# The ring normal form of per-lane expressions

`LExpr.norm` identifies expressions that differ by associativity and commutativity of one
operation. A compiler also distributes, folds constants and turns shifts into multiplications
(`madd_i32`: the IR computes `(b + 1) * a`, the machine `a * b + a`, one `v_mad_u32`). This module
gives a stronger normal form, `rnormE`.

`rnorm` reads an expression as a polynomial over `ℤ / 2^32` (`Poly`: a sum of monomials, each a
coefficient times a product of atoms):

* `add`, `mul`, `sub`, constants: the ring operations;
* `not a = -a - 1`; `shl a k = a * 2^k` (both exact in `BitVec 32`);
* every other node (`and`, `or`, `xor`, `lshr`, `ashr`) is an atom, with operands in normal form
  and, for `and`/`or`/`xor`, in the AC order of `LExpr.norm`; `buf`, `arg`, `lane` are atoms.

`canon` sorts the atoms of each monomial and the monomials, merges equal monomials and drops
zero coefficients; `rnormE e` is the canonical polynomial as an `LExpr`.

**Soundness** (`rnormE_sound`): `(rnormE e).eval ρ = e.eval ρ` for every environment, so
`rnormE a = rnormE b` gives `a.eval ρ = b.eval ρ` (`eval_eq_of_rnormE_eq`). Every function is
structurally recursive: the kernel checks `rnormE a = rnormE b` by `rfl`. The normal form is
complete for the ring fragment (two ring expressions with the same polynomial function over
`ℤ / 2^32` as formal polynomials get the same form); it is not a decision procedure beyond it.
-/

namespace RjLLVM.Gen

namespace LExpr

/-! ## Syntactic equality the kernel evaluates -/

/-- Syntactic equality (structural). -/
def beq : LExpr → LExpr → Bool
  | buf a, buf b => a == b
  | arg a, arg b => a == b
  | lane, lane => true
  | const a, const b => a == b
  | ac o a1 a2, ac p b1 b2 => o.idx == p.idx && beq a1 b1 && beq a2 b2
  | sub a1 a2, sub b1 b2 => beq a1 b1 && beq a2 b2
  | not a, not b => beq a b
  | shl a k, shl b j => k == j && beq a b
  | lshr a k, lshr b j => k == j && beq a b
  | ashr a k, ashr b j => k == j && beq a b
  | shlv a1 a2, shlv b1 b2 => beq a1 b1 && beq a2 b2
  | lshrv a1 a2, lshrv b1 b2 => beq a1 b1 && beq a2 b2
  | ashrv a1 a2, ashrv b1 b2 => beq a1 b1 && beq a2 b2
  | bld k c, bld k' c' => k == k' && c == c'
  | _, _ => false

theorem eq_of_beq : ∀ {a b : LExpr}, beq a b = true → a = b := by
  intro a
  induction a with
  | buf x => intro b h; cases b <;> simp_all [beq]
  | arg x => intro b h; cases b <;> simp_all [beq]
  | lane => intro b h; cases b <;> simp_all [beq]
  | const x => intro b h; cases b <;> simp_all [beq]
  | bld k c => intro b h; cases b <;> simp_all [beq]
  | ac o a1 a2 ih1 ih2 =>
    intro b h
    cases b <;> simp only [beq, Bool.and_eq_true, beq_iff_eq, Bool.false_eq_true] at h
    rw [ACOp.idx_inj h.1.1, ih1 h.1.2, ih2 h.2]
  | sub a1 a2 ih1 ih2 =>
    intro b h
    cases b <;> simp only [beq, Bool.and_eq_true, Bool.false_eq_true] at h
    rw [ih1 h.1, ih2 h.2]
  | not a ih =>
    intro b h
    cases b <;> simp only [beq, Bool.false_eq_true] at h
    rw [ih h]
  | shl a k ih | lshr a k ih | ashr a k ih =>
    intro b h
    cases b <;> simp only [beq, Bool.and_eq_true, beq_iff_eq, Bool.false_eq_true] at h
    rw [h.1, ih h.2]
  | shlv a1 a2 ih1 ih2 | lshrv a1 a2 ih1 ih2 | ashrv a1 a2 ih1 ih2 =>
    intro b h
    cases b <;> simp only [beq, Bool.and_eq_true, Bool.false_eq_true] at h
    rw [ih1 h.1, ih2 h.2]

/-- Syntactic equality of lists (structural). -/
def listBeq : List LExpr → List LExpr → Bool
  | [], [] => true
  | a :: as, b :: bs => beq a b && listBeq as bs
  | _, _ => false

theorem eq_of_listBeq : ∀ {as bs : List LExpr}, listBeq as bs = true → as = bs
  | [], [], _ => rfl
  | a :: as, b :: bs, h => by
    simp only [listBeq, Bool.and_eq_true] at h
    rw [eq_of_beq h.1, eq_of_listBeq h.2]
  | [], _ :: _, h | _ :: _, [], h => by simp [listBeq] at h

end LExpr

open LExpr

/-! ## Polynomials -/

/-- A monomial: `c * x₁ * … * xₙ`. -/
structure Mono where
  c : BitVec 32
  xs : List LExpr

/-- A polynomial: a sum of monomials. -/
abbrev Poly := List Mono

/-- The product of values. -/
def prodV (xs : List (BitVec 32)) : BitVec 32 := foldV .mul xs

/-- The sum of values. -/
def sumV (xs : List (BitVec 32)) : BitVec 32 := foldV .add xs

def Mono.eval (ρ : Env) (m : Mono) : BitVec 32 := m.c * prodV (m.xs.map (LExpr.eval ρ))

def Poly.eval (ρ : Env) (p : Poly) : BitVec 32 := sumV (p.map (Mono.eval ρ))

theorem sumV_nil : sumV [] = 0 := rfl

theorem sumV_cons (x : BitVec 32) (xs : List (BitVec 32)) : sumV (x :: xs) = x + sumV xs :=
  foldV_cons .add x xs

theorem sumV_append (xs ys : List (BitVec 32)) : sumV (xs ++ ys) = sumV xs + sumV ys :=
  foldV_append .add xs ys

theorem prodV_nil : prodV [] = 1 := rfl

theorem prodV_append (xs ys : List (BitVec 32)) : prodV (xs ++ ys) = prodV xs * prodV ys :=
  foldV_append .mul xs ys

theorem prodV_perm {xs ys : List (BitVec 32)} (h : xs.Perm ys) : prodV xs = prodV ys :=
  foldV_perm .mul h

theorem sumV_perm {xs ys : List (BitVec 32)} (h : xs.Perm ys) : sumV xs = sumV ys :=
  foldV_perm .add h

theorem one_mul32 (x : BitVec 32) : (1 : BitVec 32) * x = x := BitVec.one_mul x
theorem zero_mul32 (x : BitVec 32) : (0 : BitVec 32) * x = 0 := BitVec.zero_mul
theorem add_zero32 (x : BitVec 32) : x + (0 : BitVec 32) = x := BitVec.add_zero x
theorem zero_add32 (x : BitVec 32) : (0 : BitVec 32) + x = x := BitVec.zero_add x

theorem Poly.eval_nil (ρ : Env) : Poly.eval ρ [] = 0 := rfl

theorem Poly.eval_cons (ρ : Env) (m : Mono) (p : Poly) :
    Poly.eval ρ (m :: p) = m.eval ρ + Poly.eval ρ p := sumV_cons _ _

theorem Poly.eval_append (ρ : Env) (p q : Poly) :
    Poly.eval ρ (p ++ q) = Poly.eval ρ p + Poly.eval ρ q := by
  simp only [Poly.eval, List.map_append, sumV_append]

/-! ## Ring operations -/

def pconst (c : BitVec 32) : Poly := [⟨c, []⟩]

def patom (e : LExpr) : Poly := [⟨1, [e]⟩]

def padd (p q : Poly) : Poly := p ++ q

def mmul (m n : Mono) : Mono := ⟨m.c * n.c, m.xs ++ n.xs⟩

/-- `m * q`. -/
def mmulP (m : Mono) : Poly → Poly
  | [] => []
  | n :: q => mmul m n :: mmulP m q

def pmul : Poly → Poly → Poly
  | [], _ => []
  | m :: p, q => mmulP m q ++ pmul p q

def pneg : Poly → Poly
  | [] => []
  | m :: p => ⟨-m.c, m.xs⟩ :: pneg p

theorem eval_pconst (ρ : Env) (c : BitVec 32) : Poly.eval ρ (pconst c) = c := by
  simp [pconst, Poly.eval_cons, Poly.eval_nil, Mono.eval, prodV_nil]

theorem eval_patom (ρ : Env) (e : LExpr) : Poly.eval ρ (patom e) = e.eval ρ := by
  simp only [patom, Poly.eval_cons, Poly.eval_nil, Mono.eval, List.map_cons, List.map_nil]
  rw [show prodV [e.eval ρ] = e.eval ρ from foldV_single .mul _, one_mul32, add_zero32]

theorem eval_padd (ρ : Env) (p q : Poly) : Poly.eval ρ (padd p q) = p.eval ρ + q.eval ρ :=
  Poly.eval_append ρ p q

theorem eval_mmul (ρ : Env) (m n : Mono) : (mmul m n).eval ρ = m.eval ρ * n.eval ρ := by
  simp only [mmul, Mono.eval, List.map_append, prodV_append]
  rw [BitVec.mul_assoc, BitVec.mul_assoc, ← BitVec.mul_assoc (prodV _) n.c,
    BitVec.mul_comm (prodV _) n.c, BitVec.mul_assoc]

theorem eval_mmulP (ρ : Env) (m : Mono) : ∀ q : Poly, (mmulP m q).eval ρ = m.eval ρ * q.eval ρ
  | [] => by simp [mmulP, Poly.eval_nil]
  | n :: q => by
    rw [mmulP, Poly.eval_cons, Poly.eval_cons, eval_mmul, eval_mmulP ρ m q, BitVec.mul_add]

theorem eval_pmul (ρ : Env) : ∀ p q : Poly, (pmul p q).eval ρ = p.eval ρ * q.eval ρ
  | [], q => by simp [pmul, Poly.eval_nil]
  | m :: p, q => by
    rw [pmul, Poly.eval_append, eval_mmulP, eval_pmul ρ p q, Poly.eval_cons, BitVec.add_mul]

theorem eval_pneg (ρ : Env) : ∀ p : Poly, (pneg p).eval ρ = -(p.eval ρ)
  | [] => by simp [pneg, Poly.eval_nil]
  | m :: p => by
    rw [pneg, Poly.eval_cons, Poly.eval_cons, eval_pneg ρ p, BitVec.neg_add, BitVec.sub_eq_add_neg]
    simp only [Mono.eval, BitVec.neg_mul]

/-! ## The canonical form -/

/-- The sort key of a monomial. -/
def Mono.key (m : Mono) : List Nat := m.xs.flatMap (fun x => 1000000 :: x.code)

/-- The monomial with its atoms sorted. -/
def Mono.sortAtoms (m : Mono) : Mono := ⟨m.c, isort m.xs⟩

theorem Mono.eval_sortAtoms (ρ : Env) (m : Mono) : m.sortAtoms.eval ρ = m.eval ρ := by
  simp only [Mono.sortAtoms, Mono.eval]
  rw [prodV_perm ((isort_perm m.xs).map _)]

def insM (m : Mono) : Poly → Poly
  | [] => [m]
  | n :: p => if lexLe m.key n.key then m :: n :: p else n :: insM m p

def sortM : Poly → Poly
  | [] => []
  | m :: p => insM m (sortM p)

theorem insM_perm (m : Mono) : ∀ p : Poly, (insM m p).Perm (m :: p)
  | [] => List.Perm.refl _
  | n :: p => by
    unfold insM
    split
    · exact List.Perm.refl _
    · exact ((insM_perm m p).cons n).trans (List.Perm.swap m n p)

theorem sortM_perm : ∀ p : Poly, (sortM p).Perm p
  | [] => List.Perm.refl _
  | m :: p => (insM_perm m (sortM p)).trans ((sortM_perm p).cons m)

theorem eval_sortM (ρ : Env) (p : Poly) : (sortM p).eval ρ = p.eval ρ :=
  sumV_perm ((sortM_perm p).map _)

/-- Merge neighbouring monomials with the same atoms. -/
def mergeAdj : Poly → Poly
  | [] => []
  | m :: p =>
    match mergeAdj p with
    | [] => [m]
    | n :: q => if listBeq m.xs n.xs then ⟨m.c + n.c, m.xs⟩ :: q else m :: n :: q

theorem eval_mergeAdj (ρ : Env) : ∀ p : Poly, (mergeAdj p).eval ρ = p.eval ρ
  | [] => rfl
  | m :: p => by
    have ih := eval_mergeAdj ρ p
    simp only [mergeAdj]
    split
    · rename_i h
      rw [Poly.eval_cons, Poly.eval_cons, ← ih, h]
    · rename_i n q h
      split
      · rename_i hb
        rw [h] at ih
        rw [Poly.eval_cons, Poly.eval_cons, ← ih, Poly.eval_cons, ← BitVec.add_assoc]
        congr 1
        simp only [Mono.eval]
        rw [eq_of_listBeq hb, BitVec.add_mul]
      · rw [Poly.eval_cons, Poly.eval_cons, Poly.eval_cons, ← ih, h, Poly.eval_cons]

/-- Drop the monomials with coefficient `0`. -/
def dropZero : Poly → Poly
  | [] => []
  | m :: p => if m.c.toNat == 0 then dropZero p else m :: dropZero p

theorem eval_dropZero (ρ : Env) : ∀ p : Poly, (dropZero p).eval ρ = p.eval ρ
  | [] => rfl
  | m :: p => by
    have ih := eval_dropZero ρ p
    simp only [dropZero]
    split
    · rename_i h
      have hc : m.c = 0 := BitVec.eq_of_toNat_eq (by simpa using h)
      rw [ih, Poly.eval_cons, Mono.eval, hc, zero_mul32, zero_add32]
    · rw [Poly.eval_cons, Poly.eval_cons, ih]

def sortAtomsP : Poly → Poly
  | [] => []
  | m :: p => m.sortAtoms :: sortAtomsP p

theorem eval_sortAtomsP (ρ : Env) : ∀ p : Poly, (sortAtomsP p).eval ρ = p.eval ρ
  | [] => rfl
  | m :: p => by rw [sortAtomsP, Poly.eval_cons, Poly.eval_cons, Mono.eval_sortAtoms, eval_sortAtomsP ρ p]

/-- The canonical form of a polynomial. -/
def canon (p : Poly) : Poly := dropZero (mergeAdj (sortM (sortAtomsP p)))

theorem eval_canon (ρ : Env) (p : Poly) : (canon p).eval ρ = p.eval ρ := by
  rw [canon, eval_dropZero, eval_mergeAdj, eval_sortM, eval_sortAtomsP]

/-! ## Back to expressions -/

def Mono.toExpr (m : Mono) : LExpr := build .mul (const m.c.toNat :: m.xs)

def Poly.toExpr (p : Poly) : LExpr := build .add (p.map Mono.toExpr)

theorem Mono.eval_toExpr (ρ : Env) (m : Mono) : m.toExpr.eval ρ = m.eval ρ := by
  rw [Mono.toExpr, eval_build, List.map_cons, foldV_cons]
  show BitVec.ofNat 32 m.c.toNat * _ = _
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  rfl

theorem Poly.eval_toExpr (ρ : Env) (p : Poly) : p.toExpr.eval ρ = p.eval ρ := by
  rw [Poly.toExpr, eval_build, List.map_map]
  simp only [Poly.eval, sumV]
  congr 1
  apply List.map_congr_left
  intro m _
  exact Mono.eval_toExpr ρ m

/-! ## Bitwise regions

A maximal subterm of `and`, `or`, `xor` and `not` nodes (a *region*) computes each bit of its
value from the same bit of its leaves. The leaves are the operands of the region that are not
bitwise nodes, in ring normal form; a leaf whose normal form is a constant is a constant word.
`finish` gives the region a canonical form:

* `BT.vars`: the leaves (at most six), sorted by `LExpr.code` of their normal form, without
  duplicates;
* the table of the region: for each assignment `j` of all-zero or all-one words to the leaves
  (bit `i` of `j` for leaf `i`), the word of the region (`BI.wv`). The constant words take part
  bit by bit;
* `emit`: a decision tree on the leaves in their order, with the words at its ends, where a node
  whose two branches are the same is its branch (`mux`). The tree is a function of the table
  only, so two regions with the same leaves and the same value for every assignment (and every
  bit position) have the same tree. A leaf on which the region does not depend is not in the tree.

A region with more than six leaves keeps the form of `LExpr.norm` (`acAtom`). The value of the
tree is the value of the region (`finish_sound`): bit `k` of the region is the word of the
assignment of bit `k` of the leaves (`idxK`), at bit `k`.
-/

/-- The bitwise operations. -/
inductive BitOp where
  | and
  | or
  | xor

namespace BitOp

def f : BitOp → BitVec 32 → BitVec 32 → BitVec 32
  | .and => (· &&& ·)
  | .or => (· ||| ·)
  | .xor => (· ^^^ ·)

def n : BitOp → Nat → Nat → Nat
  | .and => (· &&& ·)
  | .or => (· ||| ·)
  | .xor => (· ^^^ ·)

end BitOp

/-- A region: leaves (polynomials), constant words and the bitwise operations. -/
inductive BT where
  | leaf (p : Poly)
  | cst (c : Nat)
  | not (a : BT)
  | bin (o : BitOp) (a b : BT)

/-- A region with its leaves replaced by their positions in a list of leaves. -/
inductive BI where
  | var (i : Nat)
  | cst (c : Nat)
  | not (a : BI)
  | bin (o : BitOp) (a b : BI)

namespace BT

def eval (ρ : Env) : BT → BitVec 32
  | leaf p => p.eval ρ
  | cst c => BitVec.ofNat 32 c
  | not a => ~~~(a.eval ρ)
  | bin o a b => o.f (a.eval ρ) (b.eval ρ)

def leaves : BT → List Poly
  | leaf p => [p]
  | cst _ => []
  | not a => a.leaves
  | bin _ a b => a.leaves ++ b.leaves

end BT

/-- Insertion into a list sorted by `LExpr.code` of the polynomials' expressions, without
duplicates (`LExpr.beq` of the expressions). -/
def insU (p : Poly) : List Poly → List Poly
  | [] => [p]
  | q :: qs =>
    if beq p.toExpr q.toExpr then q :: qs
    else if lexLe p.toExpr.code q.toExpr.code then p :: q :: qs
    else q :: insU p qs

/-- The leaves of a region, sorted, without duplicates. -/
def BT.vars (t : BT) : List Poly := t.leaves.foldr insU []

/-- The position of the leaf `p` in `V`, or `V.length` if `V` does not have it. -/
def pos (p : Poly) : List Poly → Nat
  | [] => 0
  | q :: qs => if beq q.toExpr p.toExpr then 0 else pos p qs + 1

/-- The word with all 32 bits set. -/
def ones32 : Nat := 4294967295

def BT.toBI (V : List Poly) : BT → BI
  | leaf p => .var (pos p V)
  | cst c => .cst c
  | not a => .not (a.toBI V)
  | bin o a b => .bin o (a.toBI V) (b.toBI V)

/-- The word of a region under the assignment `j`: leaf `i` is all ones if bit `i` of `j` is
set, else zero. -/
def BI.wv (j : Nat) : BI → Nat
  | var i => if j.testBit i then ones32 else 0
  | cst c => c % 2 ^ 32
  | not a => ones32 ^^^ a.wv j
  | bin o a b => o.n (a.wv j) (b.wv j)

/-- The assignment of bit `k` of the leaves `V`: bit `i` is bit `k` of `V[i]`. -/
def idxK (ρ : Env) (k : Nat) : List Poly → Nat
  | [] => 0
  | q :: qs => 2 * idxK ρ k qs + (if (q.eval ρ).getLsbD k then 1 else 0)

/-! ### Decision trees -/

/-- The decision trees on leaves (`var`) with constant words (`cst`). -/
inductive BE where
  | cst (c : Nat)
  | var (p : Poly)
  | not (a : BE)
  | and (a b : BE)
  | or (a b : BE)
  | xor (a b : BE)

namespace BE

def eval (ρ : Env) : BE → BitVec 32
  | cst c => BitVec.ofNat 32 c
  | var p => p.eval ρ
  | not a => ~~~(a.eval ρ)
  | and a b => a.eval ρ &&& b.eval ρ
  | or a b => a.eval ρ ||| b.eval ρ
  | xor a b => a.eval ρ ^^^ b.eval ρ

def toLE : BE → LExpr
  | cst c => .const c
  | var p => p.toExpr
  | not a => .not a.toLE
  | and a b => .ac .and a.toLE b.toLE
  | or a b => .ac .or a.toLE b.toLE
  | xor a b => .ac .xor a.toLE b.toLE

/-- The constant word `w`. -/
def isW (w : Nat) : BE → Bool
  | cst c => c == w
  | _ => false

/-- The tree as a polynomial: a leaf and its complement in ring form (`not a = -a - 1`), a
constant as a constant, any other tree as one atom. -/
def toPoly : BE → Poly
  | cst c => pconst (BitVec.ofNat 32 c)
  | var p => p
  | not (var p) => padd (pneg p) (pconst (-1))
  | e => patom e.toLE

end BE

/-- The node of a decision tree on the leaf `v`: `A` where `v` has a set bit, `B` elsewhere. -/
def mux (v : Poly) (A B : BE) : BE :=
  if beq A.toLE B.toLE then A
  else if A.isW ones32 && B.isW 0 then .var v
  else if A.isW 0 && B.isW ones32 then .not (.var v)
  else if B.isW 0 then .and (.var v) A
  else if A.isW 0 then .and (.not (.var v)) B
  else if A.isW ones32 then .or (.var v) B
  else if B.isW ones32 then .or (.not (.var v)) A
  else if beq A.toLE (.not B.toLE) then .xor (.var v) B
  else if beq B.toLE (.not A.toLE) then .xor (.not (.var v)) A
  else .or (.and (.var v) A) (.and (.not (.var v)) B)

/-- The decision tree of the table `g` on the leaves `V` (the first leaf is bit 0 of the
assignment). -/
def emit : List Poly → (Nat → Nat) → BE
  | [], g => .cst (g 0)
  | v :: vs, g => mux v (emit vs fun j => g (2 * j + 1)) (emit vs fun j => g (2 * j))

/-- The canonical form of a region `t`, or the fallback `fb` (with no region) if the region has
more than six leaves. -/
def finish (t : BT) (fb : Poly) : Poly × Option BT :=
  let V := t.vars
  if V.length ≤ 6 && t.leaves.all (fun p => decide (pos p V < V.length)) then
    ((emit V fun j => (t.toBI V).wv j).toPoly, some t)
  else (fb, none)

/-- A leaf of a region: the canonical polynomial, or its constant. -/
def leafOf (p : Poly) : BT :=
  match canon p with
  | [] => .cst 0
  | [⟨c, []⟩] => .cst c.toNat
  | q => .leaf q

/-- The region of an operand of a bitwise node: its own region, or a leaf. -/
def treeOf : Poly × Option BT → BT
  | (_, some t) => t
  | (p, none) => leafOf p

/-! ### Soundness of the canonical form of a region -/

theorem eval_of_beq_toExpr {p q : Poly} (h : beq p.toExpr q.toExpr = true) (ρ : Env) :
    p.eval ρ = q.eval ρ := by
  rw [← Poly.eval_toExpr, ← Poly.eval_toExpr, eq_of_beq h]

theorem testBit_two_mul_add (m : Nat) (b : Bool) :
    (2 * m + (if b then 1 else 0)).testBit 0 = b ∧
      ∀ i, (2 * m + (if b then 1 else 0)).testBit (i + 1) = m.testBit i := by
  refine ⟨?_, fun i => ?_⟩
  · rw [Nat.testBit_zero]; cases b <;> simp <;> omega
  · rw [Nat.testBit_succ]
    congr 1
    cases b <;> simp <;> omega

/-- Bit `pos p V` of the assignment of bit `k` is bit `k` of `p`. -/
theorem testBit_idxK (ρ : Env) (k : Nat) (p : Poly) :
    ∀ V : List Poly, pos p V < V.length → (idxK ρ k V).testBit (pos p V) = (p.eval ρ).getLsbD k
  | [], h => by simp [pos] at h
  | q :: qs, h => by
    simp only [pos, idxK] at h ⊢
    by_cases hb : beq q.toExpr p.toExpr = true
    · simp only [hb, ↓reduceIte]
      rw [(testBit_two_mul_add _ _).1, eval_of_beq_toExpr hb]
    · simp only [hb, Bool.false_eq_true, ↓reduceIte] at h ⊢
      rw [(testBit_two_mul_add _ _).2]
      exact testBit_idxK ρ k p qs (by simp at h; omega)

theorem testBit_ones32 {k : Nat} (hk : k < 32) : ones32.testBit k = true := by
  rw [show ones32 = 2 ^ 32 - 1 from rfl, Nat.testBit_two_pow_sub_one]
  simpa using hk

/-- Bit `k` of a region is bit `k` of its word under the assignment of bit `k` of its leaves. -/
theorem testBit_wv (ρ : Env) (V : List Poly) {k : Nat} (hk : k < 32) :
    ∀ t : BT, (∀ p ∈ t.leaves, pos p V < V.length) →
      ((t.toBI V).wv (idxK ρ k V)).testBit k = (t.eval ρ).getLsbD k
  | .leaf p, h => by
    simp only [BT.toBI, BI.wv, BT.eval]
    have := testBit_idxK ρ k p V (h p (by simp [BT.leaves]))
    rw [← this]
    split
    · rename_i hb; rw [hb]; exact testBit_ones32 hk
    · rename_i hb
      simp only [Nat.zero_testBit]
      simpa using hb
  | .cst c, _ => by
    simp only [BT.toBI, BI.wv, BT.eval, Nat.testBit_mod_two_pow, BitVec.getLsbD_ofNat]
  | .not a, h => by
    simp only [BT.toBI, BI.wv, BT.eval, Nat.testBit_xor, testBit_ones32 hk, BitVec.getLsbD_not,
      testBit_wv ρ V hk a (fun p hp => h p (by simpa [BT.leaves] using hp))]
    simp [hk]
  | .bin o a b, h => by
    have ha := testBit_wv ρ V hk a (fun p hp => h p (by simp [BT.leaves, hp]))
    have hb := testBit_wv ρ V hk b (fun p hp => h p (by simp [BT.leaves, hp]))
    cases o <;> simp only [BT.toBI, BI.wv, BT.eval, BitOp.n, BitOp.f, Nat.testBit_and,
      Nat.testBit_or, Nat.testBit_xor, BitVec.getLsbD_and, BitVec.getLsbD_or,
      BitVec.getLsbD_xor, ha, hb]

namespace BE

theorem eval_toLE (ρ : Env) : ∀ e : BE, e.toLE.eval ρ = e.eval ρ
  | cst _ => rfl
  | var p => Poly.eval_toExpr ρ p
  | not a => by simp only [toLE, LExpr.eval, eval, eval_toLE ρ a]
  | and a b | or a b | xor a b => by
    simp only [toLE, LExpr.eval, eval, ACOp.f, eval_toLE ρ a, eval_toLE ρ b]

theorem eq_of_isW {w : Nat} : ∀ {e : BE}, isW w e = true → e = cst w
  | cst c, h => by simp [isW] at h; rw [h]
  | var _, h | not _, h | and _ _, h | or _ _, h | xor _ _, h => by simp [isW] at h

theorem eval_toPoly (ρ : Env) : ∀ e : BE, (toPoly e).eval ρ = e.eval ρ
  | cst c => by simp only [toPoly, eval_pconst, eval]
  | var p => rfl
  | not (var p) => by
    simp only [toPoly, eval_padd, eval_pneg, eval_pconst, eval]
    rw [BitVec.not_eq_neg_add, BitVec.sub_eq_add_neg]
    rfl
  | not (cst _) | not (not _) | not (and _ _) | not (or _ _) | not (xor _ _) | and _ _
  | or _ _ | xor _ _ => by
    simp only [toPoly, eval_patom, eval_toLE]

end BE

theorem getLsbD_ofNat_ones {k : Nat} (hk : k < 32) : (BitVec.ofNat 32 ones32).getLsbD k = true := by
  rw [BitVec.getLsbD_ofNat, testBit_ones32 hk]; simpa using hk

theorem getLsbD_ofNat_zero (k : Nat) : (BitVec.ofNat 32 0).getLsbD k = false := by
  simp [BitVec.getLsbD_ofNat]

theorem eval_eq_of_beq_toLE {A B : BE} (h : beq A.toLE B.toLE = true) (ρ : Env) :
    A.eval ρ = B.eval ρ := by
  rw [← BE.eval_toLE, ← BE.eval_toLE, eq_of_beq h]

/-- Bit `k` of a node of a decision tree. -/
theorem getLsbD_mux (ρ : Env) (v : Poly) (A B : BE) {k : Nat} (hk : k < 32) :
    ((mux v A B).eval ρ).getLsbD k =
      if (v.eval ρ).getLsbD k then (A.eval ρ).getLsbD k else (B.eval ρ).getLsbD k := by
  have hn : ∀ x : BitVec 32, (~~~x).getLsbD k = !x.getLsbD k := fun x => by
    rw [BitVec.getLsbD_not]; simp [hk]
  unfold mux
  split
  · rename_i h; rw [eval_eq_of_beq_toLE h]; simp
  split
  · rename_i _ h
    simp only [Bool.and_eq_true] at h
    rw [BE.eq_of_isW h.1, BE.eq_of_isW h.2]
    simp only [BE.eval, getLsbD_ofNat_ones hk, getLsbD_ofNat_zero]
    cases (v.eval ρ).getLsbD k <;> rfl
  split
  · rename_i _ _ h
    simp only [Bool.and_eq_true] at h
    rw [BE.eq_of_isW h.1, BE.eq_of_isW h.2]
    simp only [BE.eval, getLsbD_ofNat_ones hk, getLsbD_ofNat_zero, hn]
    cases (v.eval ρ).getLsbD k <;> rfl
  split
  · rename_i _ _ _ h
    rw [BE.eq_of_isW h]
    simp only [BE.eval, BitVec.getLsbD_and, getLsbD_ofNat_zero]
    cases (v.eval ρ).getLsbD k <;> simp
  split
  · rename_i _ _ _ _ h
    rw [BE.eq_of_isW h]
    simp only [BE.eval, BitVec.getLsbD_and, getLsbD_ofNat_zero, hn]
    cases (v.eval ρ).getLsbD k <;> simp
  split
  · rename_i _ _ _ _ _ h
    rw [BE.eq_of_isW h]
    simp only [BE.eval, BitVec.getLsbD_or, getLsbD_ofNat_ones hk]
    cases (v.eval ρ).getLsbD k <;> simp
  split
  · rename_i _ _ _ _ _ _ h
    rw [BE.eq_of_isW h]
    simp only [BE.eval, BitVec.getLsbD_or, getLsbD_ofNat_ones hk, hn]
    cases (v.eval ρ).getLsbD k <;> simp
  split
  · rename_i _ _ _ _ _ _ _ h
    have := eval_eq_of_beq_toLE (A := A) (B := .not B) h ρ
    simp only [BE.eval] at this
    simp only [BE.eval, BitVec.getLsbD_xor, this, hn]
    cases (v.eval ρ).getLsbD k <;> simp
  split
  · rename_i _ _ _ _ _ _ _ _ h
    have := eval_eq_of_beq_toLE (A := B) (B := .not A) h ρ
    simp only [BE.eval] at this
    simp only [BE.eval, BitVec.getLsbD_xor, this, hn]
    cases (v.eval ρ).getLsbD k <;> simp
  · simp only [BE.eval, BitVec.getLsbD_or, BitVec.getLsbD_and, hn]
    cases (v.eval ρ).getLsbD k <;> simp

/-- Bit `k` of a decision tree is the word of the assignment of bit `k` of the leaves. -/
theorem getLsbD_emit (ρ : Env) {k : Nat} (hk : k < 32) :
    ∀ (V : List Poly) (g : Nat → Nat), ((emit V g).eval ρ).getLsbD k = (g (idxK ρ k V)).testBit k
  | [], g => by
    simp only [emit, BE.eval, BitVec.getLsbD_ofNat, idxK]
    simp [hk]
  | v :: vs, g => by
    simp only [emit, idxK]
    rw [getLsbD_mux ρ _ _ _ hk, getLsbD_emit ρ hk vs, getLsbD_emit ρ hk vs]
    cases (v.eval ρ).getLsbD k <;> simp

/-- **The canonical form of a region has the value of the region.** -/
theorem finish_sound (ρ : Env) {t : BT} {fb : Poly} {x : BitVec 32} (ht : t.eval ρ = x)
    (hf : fb.eval ρ = x) :
    (finish t fb).1.eval ρ = x ∧ ∀ t', (finish t fb).2 = some t' → t'.eval ρ = x := by
  unfold finish
  simp only
  split
  · rename_i h
    simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
    refine ⟨?_, fun t' h' => by cases h'; exact ht⟩
    rw [BE.eval_toPoly, ← ht]
    apply BitVec.eq_of_getLsbD_eq
    intro k hk
    rw [getLsbD_emit ρ hk, testBit_wv ρ _ hk t h.2]
  · exact ⟨hf, fun t' h' => by cases h'⟩

theorem leafOf_eval (ρ : Env) (p : Poly) : (leafOf p).eval ρ = p.eval ρ := by
  rw [← eval_canon ρ p]
  unfold leafOf
  split
  · rename_i h; rw [h]; rfl
  · rename_i c h
    rw [h]
    simp only [BT.eval, Poly.eval_cons, Poly.eval_nil, Mono.eval, List.map_nil, prodV_nil]
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
    simp
  · rfl

/-! ## Reading an expression as a polynomial -/

/-- The polynomial is the constant `-1` (all ones), in canonical form. -/
def isOnes (p : Poly) : Bool :=
  match canon p with
  | [⟨c, []⟩] => c == -1
  | _ => false

theorem eval_isOnes (ρ : Env) {p : Poly} (h : isOnes p = true) : p.eval ρ = -1 := by
  rw [← eval_canon]
  unfold isOnes at h
  split at h
  · rename_i c hc
    rw [hc]
    simp only [beq_iff_eq] at h
    subst h
    simp [Poly.eval, sumV, Mono.eval, prodV, foldV, ACOp.f, ACOp.unit]
  · cases h

/-- An operation node as an atom, its operands in normal form, in AC order. -/
def acAtom (o : ACOp) (pa pb : Poly) : Poly := patom (norm (ac o (canon pa).toExpr (canon pb).toExpr))

/-- The polynomial of an expression and, for a bitwise node in a region of at most six leaves,
the region. -/
def rn : LExpr → Poly × Option BT
  | ac .add a b => (padd (rn a).1 (rn b).1, none)
  | ac .mul a b => (pmul (rn a).1 (rn b).1, none)
  | ac .and a b => finish (.bin .and (treeOf (rn a)) (treeOf (rn b))) (acAtom .and (rn a).1 (rn b).1)
  | ac .or a b => finish (.bin .or (treeOf (rn a)) (treeOf (rn b))) (acAtom .or (rn a).1 (rn b).1)
  | ac .xor a b => finish (.bin .xor (treeOf (rn a)) (treeOf (rn b))) (acAtom .xor (rn a).1 (rn b).1)
  | ac .smin a b => (acAtom .smin (rn a).1 (rn b).1, none)
  | ac .smax a b => (acAtom .smax (rn a).1 (rn b).1, none)
  | ac .umin a b => (acAtom .umin (rn a).1 (rn b).1, none)
  | ac .umax a b => (acAtom .umax (rn a).1 (rn b).1, none)
  | sub a b => (padd (rn a).1 (pneg (rn b).1), none)
  | LExpr.not a => finish (.not (treeOf (rn a))) (padd (pneg (rn a).1) (pconst (-1)))
  | shl a k => (pmul (rn a).1 (pconst (BitVec.twoPow 32 k)), none)
  | lshr a k => (patom (lshr (canon (rn a).1).toExpr k), none)
  | ashr a k => (patom (ashr (canon (rn a).1).toExpr k), none)
  | shlv a b => (patom (shlv (canon (rn a).1).toExpr (canon (rn b).1).toExpr), none)
  | lshrv a b => (patom (lshrv (canon (rn a).1).toExpr (canon (rn b).1).toExpr), none)
  | ashrv a b => (patom (ashrv (canon (rn a).1).toExpr (canon (rn b).1).toExpr), none)
  | const v => (pconst (BitVec.ofNat 32 v), none)
  | buf b => (patom (buf b), none)
  | arg i => (patom (arg i), none)
  | lane => (patom lane, none)
  | bld k c => (patom (bld k c), none)

/-- The polynomial of an expression. -/
def rnorm (e : LExpr) : Poly := (rn e).1

theorem eval_acAtom (ρ : Env) (o : ACOp) (a b : LExpr) (pa pb : Poly) (ha : pa.eval ρ = a.eval ρ)
    (hb : pb.eval ρ = b.eval ρ) : (acAtom o pa pb).eval ρ = (ac o a b).eval ρ := by
  rw [acAtom, eval_patom, norm_sound]
  simp only [eval, Poly.eval_toExpr, eval_canon, ha, hb]

/-- The polynomial and the region (if any) have the value of the expression. -/
def RSound (ρ : Env) (e : LExpr) (r : Poly × Option BT) : Prop :=
  r.1.eval ρ = e.eval ρ ∧ ∀ t, r.2 = some t → t.eval ρ = e.eval ρ

theorem treeOf_eval {ρ : Env} {e : LExpr} {r : Poly × Option BT} (h : RSound ρ e r) :
    (treeOf r).eval ρ = e.eval ρ := by
  obtain ⟨p, o⟩ := r
  cases o with
  | some t => exact h.2 t rfl
  | none => rw [treeOf, leafOf_eval]; exact h.1

theorem rsound_bin (ρ : Env) (o : ACOp) (bo : BitOp) (hf : ∀ x y, bo.f x y = o.f x y)
    {a b : LExpr} {ra rb : Poly × Option BT} (ha : RSound ρ a ra) (hb : RSound ρ b rb) :
    RSound ρ (ac o a b) (finish (.bin bo (treeOf ra) (treeOf rb)) (acAtom o ra.1 rb.1)) :=
  finish_sound ρ (by simp only [BT.eval, treeOf_eval ha, treeOf_eval hb, hf]; rfl)
    (eval_acAtom ρ o a b _ _ ha.1 hb.1)

theorem rn_sound (ρ : Env) : ∀ e : LExpr, RSound ρ e (rn e)
  | ac .add a b => by
    refine ⟨?_, fun t h => by simp [rn] at h⟩
    rw [rn, eval_padd, (rn_sound ρ a).1, (rn_sound ρ b).1]; rfl
  | ac .mul a b => by
    refine ⟨?_, fun t h => by simp [rn] at h⟩
    rw [rn, eval_pmul, (rn_sound ρ a).1, (rn_sound ρ b).1]; rfl
  | ac .and a b => by
    rw [rn]; exact rsound_bin ρ .and .and (fun _ _ => rfl) (rn_sound ρ a) (rn_sound ρ b)
  | ac .or a b => by
    rw [rn]; exact rsound_bin ρ .or .or (fun _ _ => rfl) (rn_sound ρ a) (rn_sound ρ b)
  | ac .xor a b => by
    rw [rn]; exact rsound_bin ρ .xor .xor (fun _ _ => rfl) (rn_sound ρ a) (rn_sound ρ b)
  | ac .smin a b | ac .smax a b | ac .umin a b | ac .umax a b => by
    refine ⟨?_, fun t h => by simp [rn] at h⟩
    rw [rn]; exact eval_acAtom ρ _ a b _ _ (rn_sound ρ a).1 (rn_sound ρ b).1
  | sub a b => by
    refine ⟨?_, fun t h => by simp [rn] at h⟩
    rw [rn, eval_padd, eval_pneg, (rn_sound ρ a).1, (rn_sound ρ b).1, eval,
      BitVec.sub_eq_add_neg]
  | LExpr.not a => by
    rw [rn]
    refine finish_sound ρ ?_ ?_
    · simp only [BT.eval, treeOf_eval (rn_sound ρ a)]; rfl
    · rw [eval_padd, eval_pneg, eval_pconst, (rn_sound ρ a).1, eval, BitVec.not_eq_neg_add,
        BitVec.sub_eq_add_neg]
      rfl
  | shl a k => by
    refine ⟨?_, fun t h => by simp [rn] at h⟩
    rw [rn, eval_pmul, eval_pconst, (rn_sound ρ a).1, eval, BitVec.shiftLeft_eq_mul_twoPow]
  | lshr a k | ashr a k => by
    refine ⟨?_, fun t h => by simp [rn] at h⟩
    rw [rn, eval_patom]
    simp only [eval, Poly.eval_toExpr, eval_canon, (rn_sound ρ a).1]
  | shlv a b | lshrv a b | ashrv a b => by
    refine ⟨?_, fun t h => by simp [rn] at h⟩
    rw [rn, eval_patom]
    simp only [eval, Poly.eval_toExpr, eval_canon, (rn_sound ρ a).1, (rn_sound ρ b).1]
  | const v => ⟨by rw [rn, eval_pconst]; rfl, fun t h => by simp [rn] at h⟩
  | buf _ | arg _ | lane | bld _ _ => ⟨by rw [rn, eval_patom], fun t h => by simp [rn] at h⟩

theorem rnorm_sound (ρ : Env) (e : LExpr) : (rnorm e).eval ρ = e.eval ρ := (rn_sound ρ e).1

/-- The ring normal form of an expression. -/
def rnormE (e : LExpr) : LExpr := (canon (rnorm e)).toExpr

theorem rnormE_sound (ρ : Env) (e : LExpr) : (rnormE e).eval ρ = e.eval ρ := by
  rw [rnormE, Poly.eval_toExpr, eval_canon, rnorm_sound]

/-- **The join rule** with the ring normal form. -/
theorem eval_eq_of_rnormE_eq {a b : LExpr} (h : rnormE a = rnormE b) (ρ : Env) :
    a.eval ρ = b.eval ρ := by
  rw [← rnormE_sound ρ a, ← rnormE_sound ρ b, h]

/-- `madd_i32`: the IR's `(b + 1) * a` and the machine's `a * b + a` (`v_mad_u32`). -/
example : rnormE (.ac .mul (.ac .add (.buf 2) (.const 1)) (.buf 1)) =
    rnormE (.ac .add (.ac .mul (.buf 1) (.buf 2)) (.buf 1)) := rfl

/-- `add3_i32`: `(b + a) + c` and `a + b + c`. -/
example : rnormE (.ac .add (.ac .add (.buf 2) (.buf 1)) (.buf 3)) =
    rnormE (.ac .add (.ac .add (.buf 1) (.buf 2)) (.buf 3)) := rfl

/-- `xorsub_i32`: `(b ^ a) - k` and `(a ^ b) + (-1) * k`. -/
example : rnormE (.sub (.ac .xor (.buf 2) (.buf 1)) (.arg 3)) =
    rnormE (.ac .add (.ac .xor (.buf 1) (.buf 2)) (.ac .mul (.const 0xFFFFFFFF) (.arg 3))) := rfl

/-- `shlor_i32`: `(a << 3) | s` and `s | (a * 8)`. -/
example : rnormE (.ac .or (.shl (.buf 1) 3) (.arg 2)) =
    rnormE (.ac .or (.arg 2) (.ac .mul (.buf 1) (.const 8))) := rfl

/-- `relu`: the IR's `smax(x, 0)` and the machine's `v_max_i32 v, 0, v`. -/
example : rnormE (.ac .smax (.buf 1) (.const 0)) = rnormE (.ac .smax (.const 0) (.buf 1)) := rfl

/-- `abs`: `smax(x, 0 - x)` (the IR's `llvm.abs`) and the machine's `v_sub_nc_u32` then
`v_max_i32` in the other order. -/
example : rnormE (.ac .smax (.buf 1) (.sub (.const 0) (.buf 1))) =
    rnormE (.ac .smax (.sub (.const 0) (.buf 1)) (.buf 1)) := rfl

/-- A clamp: `smin(smax(x, -100), 100)`, the min-max chains in either order of the operands. -/
example : rnormE (.ac .smin (.ac .smax (.buf 1) (.const 0xFFFFFF9C)) (.const 100)) =
    rnormE (.ac .smin (.const 100) (.ac .smax (.const 0xFFFFFF9C) (.buf 1))) := rfl

/-- `not`: the IR's `xor x, -1` and the machine's `v_not_b32`. -/
example : rnormE (.ac .xor (.buf 1) (.const 4294967295)) = rnormE (.not (.buf 1)) := rfl

/-- A wrong join is not identified: a signed and an unsigned minimum. -/
example : LExpr.beq (rnormE (.ac .smin (.buf 1) (.buf 2))) (rnormE (.ac .umin (.buf 1) (.buf 2))) =
    false := rfl

/-- `not`: the IR's `xor x, -1` and the machine's `v_not_b32`. -/
example : rnormE (.ac .xor (.buf 1) (.const 4294967295)) = rnormE (.not (.buf 1)) := rfl

/-- A wrong join is not identified: `a - b` and `b - a`. -/
example : LExpr.beq (rnormE (.sub (.buf 1) (.buf 2))) (rnormE (.sub (.buf 2) (.buf 1))) = false :=
  rfl

end RjLLVM.Gen
