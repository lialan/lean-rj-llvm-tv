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

/-- An `and`/`or`/`xor` node as an atom, its operands in normal form, in AC order. -/
def acAtom (o : ACOp) (pa pb : Poly) : Poly := patom (norm (ac o (canon pa).toExpr (canon pb).toExpr))

def rnorm : LExpr → Poly
  | ac .add a b => padd (rnorm a) (rnorm b)
  | ac .mul a b => pmul (rnorm a) (rnorm b)
  | ac .and a b => acAtom .and (rnorm a) (rnorm b)
  | ac .or a b => acAtom .or (rnorm a) (rnorm b)
  | ac .xor a b =>
    if isOnes (rnorm b) then padd (pneg (rnorm a)) (pconst (-1))
    else if isOnes (rnorm a) then padd (pneg (rnorm b)) (pconst (-1))
    else acAtom .xor (rnorm a) (rnorm b)
  | ac .smin a b => acAtom .smin (rnorm a) (rnorm b)
  | ac .smax a b => acAtom .smax (rnorm a) (rnorm b)
  | ac .umin a b => acAtom .umin (rnorm a) (rnorm b)
  | ac .umax a b => acAtom .umax (rnorm a) (rnorm b)
  | sub a b => padd (rnorm a) (pneg (rnorm b))
  | LExpr.not a => padd (pneg (rnorm a)) (pconst (-1))
  | shl a k => pmul (rnorm a) (pconst (BitVec.twoPow 32 k))
  | lshr a k => patom (lshr (canon (rnorm a)).toExpr k)
  | ashr a k => patom (ashr (canon (rnorm a)).toExpr k)
  | shlv a b => patom (shlv (canon (rnorm a)).toExpr (canon (rnorm b)).toExpr)
  | lshrv a b => patom (lshrv (canon (rnorm a)).toExpr (canon (rnorm b)).toExpr)
  | ashrv a b => patom (ashrv (canon (rnorm a)).toExpr (canon (rnorm b)).toExpr)
  | const v => pconst (BitVec.ofNat 32 v)
  | buf b => patom (buf b)
  | arg i => patom (arg i)
  | lane => patom lane
  | bld k c => patom (bld k c)

theorem eval_acAtom (ρ : Env) (o : ACOp) (a b : LExpr) (pa pb : Poly) (ha : pa.eval ρ = a.eval ρ)
    (hb : pb.eval ρ = b.eval ρ) : (acAtom o pa pb).eval ρ = (ac o a b).eval ρ := by
  rw [acAtom, eval_patom, norm_sound]
  simp only [eval, Poly.eval_toExpr, eval_canon, ha, hb]

theorem rnorm_sound (ρ : Env) : ∀ e : LExpr, (rnorm e).eval ρ = e.eval ρ
  | ac .add a b => by
    rw [rnorm, eval_padd, rnorm_sound ρ a, rnorm_sound ρ b]; rfl
  | ac .mul a b => by
    rw [rnorm, eval_pmul, rnorm_sound ρ a, rnorm_sound ρ b]; rfl
  | ac .and a b => by rw [rnorm]; exact eval_acAtom ρ _ a b _ _ (rnorm_sound ρ a) (rnorm_sound ρ b)
  | ac .or a b => by rw [rnorm]; exact eval_acAtom ρ _ a b _ _ (rnorm_sound ρ a) (rnorm_sound ρ b)
  | ac .xor a b => by
    rw [rnorm]
    have hnot : ∀ x : BitVec 32, x ^^^ (-1) = -x + -1 := fun x => by
      rw [show (-1 : BitVec 32) = BitVec.allOnes 32 from rfl, BitVec.xor_allOnes,
        BitVec.not_eq_neg_add, BitVec.sub_eq_add_neg]
      rfl
    split
    · rename_i h
      rw [eval_padd, eval_pneg, eval_pconst, rnorm_sound ρ a]
      show _ = a.eval ρ ^^^ b.eval ρ
      rw [← rnorm_sound ρ b, eval_isOnes ρ h, hnot]
    split
    · rename_i _ h
      rw [eval_padd, eval_pneg, eval_pconst, rnorm_sound ρ b]
      show _ = a.eval ρ ^^^ b.eval ρ
      rw [← rnorm_sound ρ a, eval_isOnes ρ h, BitVec.xor_comm, hnot]
    exact eval_acAtom ρ _ a b _ _ (rnorm_sound ρ a) (rnorm_sound ρ b)
  | ac .smin a b => by rw [rnorm]; exact eval_acAtom ρ _ a b _ _ (rnorm_sound ρ a) (rnorm_sound ρ b)
  | ac .smax a b => by rw [rnorm]; exact eval_acAtom ρ _ a b _ _ (rnorm_sound ρ a) (rnorm_sound ρ b)
  | ac .umin a b => by rw [rnorm]; exact eval_acAtom ρ _ a b _ _ (rnorm_sound ρ a) (rnorm_sound ρ b)
  | ac .umax a b => by rw [rnorm]; exact eval_acAtom ρ _ a b _ _ (rnorm_sound ρ a) (rnorm_sound ρ b)
  | sub a b => by
    rw [rnorm, eval_padd, eval_pneg, rnorm_sound ρ a, rnorm_sound ρ b, eval,
      BitVec.sub_eq_add_neg]
  | LExpr.not a => by
    rw [rnorm, eval_padd, eval_pneg, eval_pconst, rnorm_sound ρ a, eval, BitVec.not_eq_neg_add,
      BitVec.sub_eq_add_neg]
    rfl
  | shl a k => by
    rw [rnorm, eval_pmul, eval_pconst, rnorm_sound ρ a, eval, BitVec.shiftLeft_eq_mul_twoPow]
  | lshr a k => by
    rw [rnorm, eval_patom]
    simp only [eval, Poly.eval_toExpr, eval_canon, rnorm_sound ρ a]
  | ashr a k => by
    rw [rnorm, eval_patom]
    simp only [eval, Poly.eval_toExpr, eval_canon, rnorm_sound ρ a]
  | shlv a b | lshrv a b | ashrv a b => by
    rw [rnorm, eval_patom]
    simp only [eval, Poly.eval_toExpr, eval_canon, rnorm_sound ρ a, rnorm_sound ρ b]
  | const v => by rw [rnorm, eval_pconst]; rfl
  | buf _ => by rw [rnorm, eval_patom]
  | arg _ => by rw [rnorm, eval_patom]
  | lane => by rw [rnorm, eval_patom]
  | bld _ _ => by rw [rnorm, eval_patom]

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
