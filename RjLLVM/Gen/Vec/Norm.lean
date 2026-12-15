-- SPDX-License-Identifier: MIT
import RjLLVM.Gen.Vec.Foot

/-!
# The join of the vector class: normal forms of `VExpr` and the byte-map comparison

`VExpr.nrm` is a normal form of `VExpr` that keeps the width and the value (`nrm_eval`,
`nrm_width`). It represents a value as a list of **pieces**, low bits first (`VExpr.np`): each
piece is a constant `const w v` (`v < 2 ^ w`) or a slice `slice lo w a` of an **atom** `a` (a
leaf, or an operation node with normalized operands). `concat` appends the lists, `slice`
cuts them (`sliceP`), `zext` cuts them or appends a zero constant. The operation nodes
(`bin`, `not`, the shifts, `sext`, `ucvtF32`) stay atoms; their operands are normalized, the
operands of a commutative `bin` of one width are sorted (`VExpr.ser`, `lexLt`), and the operand
of `ucvtF32` loses its high zero constants (the conversion reads only the value).

`vjoinB src tgt` compares two store lists byte for byte:

* every store to one parameter has one stride, in both lists (`strideOk`);
* the byte map of a list (`entries`) maps the key `(param, stride, off + j)` to the normal form
  of byte `j` of the stored value; the two maps give the same value for every key of either.

`vjoinB_sound : vjoinB src tgt = true → VJoinOk ps bv src tgt`: `outByte` of a list is the
lookup of its byte map at `(k, S, n % S)` in work-item `n / S` (`outByte_lookup`), and the normal
form keeps the value.
-/

set_option linter.unusedSimpArgs false

namespace RjLLVM.Gen.Vec

namespace VExpr

/-! ## Arithmetic of bit fields -/

theorem mod_split {q m k R : Nat} (hq : q < 2 ^ m) :
    (q + 2 ^ m * R) % 2 ^ (m + k) = q + 2 ^ m * (R % 2 ^ k) := by
  rw [Nat.pow_add, Nat.mod_mul]
  have h1 : (q + 2 ^ m * R) % 2 ^ m = q := by
    rw [Nat.add_mul_mod_self_left]; exact Nat.mod_eq_of_lt hq
  have h2 : (q + 2 ^ m * R) / 2 ^ m = R := by
    rw [Nat.add_mul_div_left _ _ (Nat.two_pow_pos m), Nat.div_eq_of_lt hq, Nat.zero_add]
  rw [h1, h2]

theorem div_low {q m R : Nat} (hq : q < 2 ^ m) : (q + 2 ^ m * R) / 2 ^ m = R := by
  rw [Nat.add_mul_div_left _ _ (Nat.two_pow_pos m), Nat.div_eq_of_lt hq, Nat.zero_add]

theorem div_div_pow (x a b : Nat) : x / 2 ^ a / 2 ^ b = x / 2 ^ (a + b) := by
  rw [Nat.div_div_eq_div_mul, ← Nat.pow_add]

/-- A field inside the low `w'` bits does not see the bits above them. -/
theorem mod_div_mod {x lo w w' : Nat} (h : lo + w ≤ w') :
    x % 2 ^ w' / 2 ^ lo % 2 ^ w = x / 2 ^ lo % 2 ^ w := by
  have e : 2 ^ w' = 2 ^ lo * 2 ^ (w' - lo) := by rw [← Nat.pow_add]; congr 1; omega
  rw [e, Nat.mod_mul_right_div_self]
  exact Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (by omega))

/-! ## Pieces -/

/-- The value of a list of pieces, low first. -/
def evalP (ρ : VEnv) : List VExpr → Nat
  | [] => 0
  | p :: ps => p.eval ρ + 2 ^ p.width * evalP ρ ps

/-- The width of a list of pieces. -/
def widthP : List VExpr → Nat
  | [] => 0
  | p :: ps => p.width + widthP ps

theorem evalP_lt (ρ : VEnv) : ∀ ps : List VExpr, evalP ρ ps < 2 ^ widthP ps
  | [] => by simp [evalP, widthP]
  | p :: ps => by
    simp only [evalP, widthP]
    have := concat_lt (evalP_lt ρ ps) (eval_lt ρ p)
    rw [Nat.add_comm (widthP ps)] at this
    rw [Nat.mul_comm]; omega

theorem evalP_append (ρ : VEnv) :
    ∀ xs ys : List VExpr, evalP ρ (xs ++ ys) = evalP ρ xs + 2 ^ widthP xs * evalP ρ ys
  | [], ys => by simp [evalP, widthP]
  | x :: xs, ys => by
    simp only [List.cons_append, evalP, widthP, evalP_append ρ xs ys, Nat.pow_add]
    rw [Nat.mul_add, Nat.mul_assoc]; omega

theorem widthP_append : ∀ xs ys : List VExpr, widthP (xs ++ ys) = widthP xs + widthP ys
  | [], ys => by simp [widthP]
  | x :: xs, ys => by simp only [List.cons_append, widthP, widthP_append xs ys]; omega

/-- Bits `lo` to `lo + w - 1` of one piece (`lo + w` at most its width). -/
def sliceOne (lo w : Nat) : VExpr → VExpr
  | const _ v => const w (v / 2 ^ lo % 2 ^ w)
  | slice lo' _ a => slice (lo' + lo) w a
  | p => slice lo w p

theorem sliceOne_width (lo w : Nat) (p : VExpr) : (sliceOne lo w p).width = w := by
  unfold sliceOne; split <;> rfl

theorem sliceOne_eval (ρ : VEnv) {lo w : Nat} {p : VExpr} (h : lo + w ≤ p.width) :
    (sliceOne lo w p).eval ρ = p.eval ρ / 2 ^ lo % 2 ^ w := by
  unfold sliceOne
  split
  · simp only [eval, width] at h ⊢
    rw [Nat.mod_mod, mod_div_mod h]
  · simp only [eval, width] at h ⊢
    rw [mod_div_mod h, div_div_pow]
  · rfl

/-- Bits `lo` to `lo + w - 1` of a list of pieces (zero past its width). -/
def sliceP (lo w : Nat) : List VExpr → List VExpr
  | [] => if w = 0 then [] else [const w 0]
  | p :: ps =>
    if p.width ≤ lo then sliceP (lo - p.width) w ps
    else if lo + w ≤ p.width then (if w = 0 then [] else [sliceOne lo w p])
    else sliceOne lo (p.width - lo) p :: sliceP 0 (w - (p.width - lo)) ps

theorem sliceP_spec (ρ : VEnv) : ∀ (ps : List VExpr) (lo w : Nat),
    widthP (sliceP lo w ps) = w ∧ evalP ρ (sliceP lo w ps) = evalP ρ ps / 2 ^ lo % 2 ^ w
  | [], lo, w => by
    by_cases hw : w = 0
    · subst hw; simp [sliceP, widthP, evalP]
    · simp [sliceP, hw, widthP, evalP, eval, width]
  | p :: ps, lo, w => by
    have hp := eval_lt ρ p
    by_cases h1 : p.width ≤ lo
    · have ih := sliceP_spec ρ ps (lo - p.width) w
      simp only [sliceP, h1, ↓reduceIte, evalP]
      refine ⟨ih.1, ?_⟩
      rw [ih.2]
      have e : lo = p.width + (lo - p.width) := by omega
      conv => rhs; rw [e, ← div_div_pow, div_low hp]
    · by_cases h2 : lo + w ≤ p.width
      · have hV : (p.eval ρ + 2 ^ p.width * evalP ρ ps) / 2 ^ lo % 2 ^ w =
            p.eval ρ / 2 ^ lo % 2 ^ w := by
          rw [← mod_div_mod h2, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hp]
        by_cases hw : w = 0
        · subst hw; simp [sliceP, h1, widthP, evalP, show lo ≤ p.width by omega, Nat.mod_one]
        · simp only [sliceP, h1, h2, hw, ↓reduceIte, widthP, evalP, sliceOne_width,
            sliceOne_eval ρ h2, Nat.mul_zero, Nat.add_zero, hV]
          exact ⟨trivial, trivial⟩
      · have ih := sliceP_spec ρ ps 0 (w - (p.width - lo))
        simp only [sliceP, h1, h2, ↓reduceIte, widthP, evalP, sliceOne_width]
        refine ⟨by omega, ?_⟩
        have hs := sliceOne_eval ρ (lo := lo) (w := p.width - lo) (p := p) (by omega)
        rw [hs, ih.2]
        simp only [Nat.pow_zero, Nat.div_one]
        have hq : p.eval ρ / 2 ^ lo < 2 ^ (p.width - lo) := by
          rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← Nat.pow_add]
          rw [show p.width - lo + lo = p.width by omega]; exact hp
        have e1 : 2 ^ p.width = 2 ^ lo * 2 ^ (p.width - lo) := by
          rw [← Nat.pow_add]; congr 1; omega
        have e2 : (p.eval ρ + 2 ^ p.width * evalP ρ ps) / 2 ^ lo =
            p.eval ρ / 2 ^ lo + 2 ^ (p.width - lo) * evalP ρ ps := by
          rw [e1, Nat.mul_assoc, Nat.add_mul_div_left _ _ (Nat.two_pow_pos _)]
        rw [e2, Nat.mod_eq_of_lt hq]
        have e3 : w = (p.width - lo) + (w - (p.width - lo)) := by omega
        conv => rhs; rw [e3]
        rw [mod_split hq]

/-! ## Serialization and the order of commutative operands -/

/-- A serialization (to order the operands of a commutative operation). -/
def ser : VExpr → List Nat
  | ld p s o => [0, p, s, o]
  | arg i => [1, i]
  | lane => [2]
  | const w v => [3, w, v]
  | concat a b => [4] ++ ser a ++ [100] ++ ser b ++ [101]
  | slice lo w a => [5, lo, w] ++ ser a
  | zext w a => [6, w] ++ ser a
  | sext w a => [7, w] ++ ser a
  | bin o a b => [8, o.idx] ++ ser a ++ [100] ++ ser b ++ [101]
  | not a => [9] ++ ser a
  | shl a k => [10, k] ++ ser a
  | lshr a k => [11, k] ++ ser a
  | ashr a k => [12, k] ++ ser a
  | ucvtF32 a => [13] ++ ser a

/-- The lexicographic order of lists of naturals. -/
def lexLt : List Nat → List Nat → Bool
  | [], _ :: _ => true
  | _, [] => false
  | x :: xs, y :: ys => decide (x < y) || (x == y && lexLt xs ys)

/-! ## The normal form -/

/-- A list of pieces as one expression (`const 0 0` for the empty list). -/
def rebuild : List VExpr → VExpr
  | [] => const 0 0
  | [p] => p
  | p :: ps => concat (rebuild ps) p

theorem rebuild_spec (ρ : VEnv) : ∀ ps : List VExpr,
    (rebuild ps).width = widthP ps ∧ (rebuild ps).eval ρ = evalP ρ ps
  | [] => by simp [rebuild, widthP, evalP, eval, width]
  | [p] => by simp [rebuild, widthP, evalP]
  | p :: q :: ps => by
    have ih := rebuild_spec ρ (q :: ps)
    have e : rebuild (p :: q :: ps) = concat (rebuild (q :: ps)) p := rfl
    rw [e]
    simp only [width, eval, ih.1, ih.2]
    refine ⟨by simp only [widthP]; omega, ?_⟩
    simp only [evalP]; rw [Nat.mul_comm]; omega

/-- An atom as a list of one piece (none for a width of 0). -/
def atom (a : VExpr) : List VExpr := if a.width = 0 then [] else [slice 0 a.width a]

theorem atom_spec (ρ : VEnv) (a : VExpr) :
    widthP (atom a) = a.width ∧ evalP ρ (atom a) = a.eval ρ := by
  unfold atom
  by_cases h : a.width = 0
  · have := eval_lt ρ a; rw [h] at this
    simp [h, widthP, evalP]; omega
  · simp only [h, ↓reduceIte, widthP, evalP, width, eval, Nat.pow_zero, Nat.div_one,
      Nat.mul_zero, Nat.add_zero, Nat.mod_eq_of_lt (eval_lt ρ a)]
    constructor <;> trivial

/-- The piece is a zero constant. -/
def isZeroC : VExpr → Bool
  | const _ 0 => true
  | _ => false

/-- The list without its high zero constants (same value, maybe fewer bits). -/
def dropHiZero (ps : List VExpr) : List VExpr := (ps.reverse.dropWhile isZeroC).reverse

/-- Operands of a commutative operation of one width in the order of `ser`. -/
def binN (o : VBin) (a b : VExpr) : VExpr :=
  if o.comm && a.width == b.width && lexLt (ser b) (ser a) then bin o b a else bin o a b

/-- **The pieces of an expression** (module docstring). -/
def np : VExpr → List VExpr
  | ld p s o => atom (ld p s o)
  | arg i => atom (arg i)
  | lane => atom lane
  | const w v => if w = 0 then [] else [const w (v % 2 ^ w)]
  | concat hi lo => np lo ++ np hi
  | slice lo w a => sliceP lo w (np a)
  | zext w a =>
    if w ≤ widthP (np a) then sliceP 0 w (np a)
    else np a ++ [const (w - widthP (np a)) 0]
  | sext w a => atom (sext w (rebuild (np a)))
  | bin o a b => atom (binN o (rebuild (np a)) (rebuild (np b)))
  | not a => atom (not (rebuild (np a)))
  | shl a k => atom (shl (rebuild (np a)) k)
  | lshr a k => atom (lshr (rebuild (np a)) k)
  | ashr a k => atom (ashr (rebuild (np a)) k)
  | ucvtF32 a => atom (ucvtF32 (rebuild (dropHiZero (np a))))

/-- **The normal form.** -/
def nrm (e : VExpr) : VExpr := rebuild (np e)

/-! ## Soundness -/

theorem VBin.f_comm {w : Nat} {o : VBin} (h : o.comm = true) (x y : BitVec w) :
    o.f x y = o.f y x := by
  cases o
  · exact BitVec.add_comm x y
  · cases h
  · exact BitVec.mul_comm x y
  · exact BitVec.and_comm x y
  · exact BitVec.or_comm x y
  · exact BitVec.xor_comm x y
  all_goals simp only [VBin.f]
  all_goals
    first
    | (by_cases h1 : x.sle y <;> by_cases h2 : y.sle x <;> simp only [h1, h2, ↓reduceIte] <;>
        first
        | rfl
        | (have := BitVec.sle_iff_toInt_le.1 h1; have := BitVec.sle_iff_toInt_le.1 h2
           exact BitVec.toInt_inj.1 (by omega))
        | (exfalso
           have h1' : ¬ x.toInt ≤ y.toInt := fun h => h1 (BitVec.sle_iff_toInt_le.2 h)
           have h2' : ¬ y.toInt ≤ x.toInt := fun h => h2 (BitVec.sle_iff_toInt_le.2 h)
           omega)
        | (have := BitVec.sle_iff_toInt_le.1 h1; have := BitVec.sle_iff_toInt_le.1 h2
           exact (BitVec.toInt_inj.1 (by omega)).symm))
    | (by_cases h1 : x ≤ y <;> by_cases h2 : y ≤ x <;> simp only [h1, h2, ↓reduceIte] <;>
        first
        | rfl
        | (have := BitVec.le_def.1 h1; have := BitVec.le_def.1 h2
           exact BitVec.eq_of_toNat_eq (by omega))
        | (exfalso
           have h1' : ¬ x.toNat ≤ y.toNat := fun h => h1 (BitVec.le_def.2 h)
           have h2' : ¬ y.toNat ≤ x.toNat := fun h => h2 (BitVec.le_def.2 h)
           omega)
        | (have := BitVec.le_def.1 h1; have := BitVec.le_def.1 h2
           exact (BitVec.eq_of_toNat_eq (by omega)).symm))

theorem binN_spec (ρ : VEnv) (o : VBin) (a b : VExpr) :
    (binN o a b).width = (bin o a b).width ∧ (binN o a b).eval ρ = (bin o a b).eval ρ := by
  unfold binN
  split
  · rename_i h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    refine ⟨by simp only [width]; exact h.1.2.symm, ?_⟩
    simp only [eval]
    rw [VBin.f_comm h.1.1, h.1.2]
  · exact ⟨rfl, rfl⟩

theorem dropWhile_zero_spec (ρ : VEnv) : ∀ rs : List VExpr,
    evalP ρ (rs.dropWhile isZeroC).reverse = evalP ρ rs.reverse
  | [] => rfl
  | r :: rs => by
    rw [List.dropWhile_cons]
    cases hr : isZeroC r
    · rfl
    · simp only [↓reduceIte]
      rw [dropWhile_zero_spec ρ rs, List.reverse_cons, evalP_append]
      have : evalP ρ [r] = 0 := by
        unfold isZeroC at hr
        split at hr
        · simp [evalP, eval]
        · cases hr
      rw [this]; simp

theorem dropHiZero_eval (ρ : VEnv) (ps : List VExpr) : evalP ρ (dropHiZero ps) = evalP ρ ps := by
  unfold dropHiZero
  rw [dropWhile_zero_spec ρ ps.reverse, List.reverse_reverse]

/-- **The pieces keep the width and the value.** -/
theorem np_spec (ρ : VEnv) : ∀ e : VExpr, widthP (np e) = e.width ∧ evalP ρ (np e) = e.eval ρ
  | ld p s o => atom_spec ρ _
  | arg i => atom_spec ρ _
  | lane => atom_spec ρ _
  | const w v => by
    by_cases h : w = 0
    · subst h; simp [np, widthP, evalP, width, eval, Nat.mod_one]
    · simp [np, h, widthP, evalP, width, eval]
  | concat hi lo => by
    obtain ⟨h1, h2⟩ := np_spec ρ hi
    obtain ⟨l1, l2⟩ := np_spec ρ lo
    simp only [np, widthP_append, evalP_append, width, eval, h1, h2, l1, l2]
    refine ⟨by omega, by rw [Nat.mul_comm]; omega⟩
  | slice lo w a => by
    obtain ⟨_, a2⟩ := np_spec ρ a
    have := sliceP_spec ρ (np a) lo w
    simp only [np, width, eval]
    rw [this.1, this.2, a2]; exact ⟨rfl, rfl⟩
  | zext w a => by
    obtain ⟨a1, a2⟩ := np_spec ρ a
    simp only [np, width, eval]
    split
    · have := sliceP_spec ρ (np a) 0 w
      rw [this.1, this.2, a2]; simp
    · rename_i h
      rw [widthP_append, evalP_append, a1, a2]
      have hl := eval_lt ρ a
      simp only [widthP, evalP, width, eval, Nat.zero_mod, Nat.mul_zero, Nat.add_zero]
      rw [a1] at h
      refine ⟨by omega, ?_⟩
      rw [Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hl (Nat.pow_le_pow_right (by omega) (by omega)))]
  | sext w a => by
    obtain ⟨a1, a2⟩ := np_spec ρ a
    have r := rebuild_spec ρ (np a)
    have := atom_spec ρ (sext w (rebuild (np a)))
    simp only [np, this.1, this.2, width, eval, r.1, r.2, a1, a2]
    refine ⟨trivial, ?_⟩
    first | trivial | (rw [r.1, a1]) | (rw [ra.1, a1])
  | bin o a b => by
    obtain ⟨a1, a2⟩ := np_spec ρ a
    obtain ⟨b1, b2⟩ := np_spec ρ b
    have ra := rebuild_spec ρ (np a)
    have rb := rebuild_spec ρ (np b)
    have := atom_spec ρ (binN o (rebuild (np a)) (rebuild (np b)))
    have hb := binN_spec ρ o (rebuild (np a)) (rebuild (np b))
    simp only [np, this.1, this.2, hb.1, hb.2, width, eval, ra.1, ra.2, rb.2, a1, a2, b2]
    refine ⟨trivial, ?_⟩
    first | trivial | (rw [r.1, a1]) | (rw [ra.1, a1])
  | not a => by
    obtain ⟨a1, a2⟩ := np_spec ρ a
    have r := rebuild_spec ρ (np a)
    have := atom_spec ρ (not (rebuild (np a)))
    simp only [np, this.1, this.2, width, eval, r.1, r.2, a1, a2]
    refine ⟨trivial, ?_⟩
    first | trivial | (rw [r.1, a1]) | (rw [ra.1, a1])
  | shl a k => by
    obtain ⟨a1, a2⟩ := np_spec ρ a
    have r := rebuild_spec ρ (np a)
    have := atom_spec ρ (shl (rebuild (np a)) k)
    simp only [np, this.1, this.2, width, eval, r.1, r.2, a1, a2]
    refine ⟨trivial, ?_⟩
    first | trivial | (rw [r.1, a1]) | (rw [ra.1, a1])
  | lshr a k => by
    obtain ⟨a1, a2⟩ := np_spec ρ a
    have r := rebuild_spec ρ (np a)
    have := atom_spec ρ (lshr (rebuild (np a)) k)
    simp only [np, this.1, this.2, width, eval, r.1, r.2, a1, a2]
    refine ⟨trivial, ?_⟩
    first | trivial | (rw [r.1, a1]) | (rw [ra.1, a1])
  | ashr a k => by
    obtain ⟨a1, a2⟩ := np_spec ρ a
    have r := rebuild_spec ρ (np a)
    have := atom_spec ρ (ashr (rebuild (np a)) k)
    simp only [np, this.1, this.2, width, eval, r.1, r.2, a1, a2]
    refine ⟨trivial, ?_⟩
    first | trivial | (rw [r.1, a1]) | (rw [ra.1, a1])
  | ucvtF32 a => by
    obtain ⟨_, a2⟩ := np_spec ρ a
    have r := rebuild_spec ρ (dropHiZero (np a))
    have := atom_spec ρ (ucvtF32 (rebuild (dropHiZero (np a))))
    simp only [np, this.1, this.2, width, eval, r.2, dropHiZero_eval, a2]
    refine ⟨trivial, ?_⟩
    first | trivial | (rw [r.1, a1]) | (rw [ra.1, a1])

theorem nrm_width (e : VExpr) : (nrm e).width = e.width := by
  have ρ : VEnv := ⟨fun _ _ => 0, fun _ => 0, 0⟩
  rw [nrm, (rebuild_spec ρ (np e)).1, (np_spec ρ e).1]

/-- **The normal form keeps the value.** -/
theorem nrm_eval (ρ : VEnv) (e : VExpr) : (nrm e).eval ρ = e.eval ρ := by
  rw [nrm, (rebuild_spec ρ (np e)).2, (np_spec ρ e).2]

end VExpr

/-! ## The byte map of a store list -/

open VExpr

/-- The bytes of a store list, before normalization: key `(param, stride, off + j)`, byte `j`
of the value. -/
def rawEntries (ss : List VStore) : List ((Nat × Nat × Nat) × VExpr) :=
  ss.flatMap fun s => (List.range s.size).map fun j => ((s.param, s.stride, s.off + j), s.val.byte j)

/-- **The byte map** of a store list (module docstring). -/
def entries (ss : List VStore) : List ((Nat × Nat × Nat) × VExpr) :=
  (rawEntries ss).map fun x => (x.1, nrm x.2)

/-- Every store to one parameter has one stride. -/
def strideOk (ss : List VStore) : Bool :=
  ss.all fun s => ss.all fun t => s.param != t.param || s.stride == t.stride

/-- **The join check** (module docstring). -/
def vjoinB (src tgt : List VStore) : Bool :=
  strideOk (src ++ tgt) &&
    (entries src ++ entries tgt).all fun x => (entries src).lookup x.1 == (entries tgt).lookup x.1

theorem lookup_map {α β γ : Type} [BEq α] (f : β → γ) (k : α) :
    ∀ xs : List (α × β), (xs.map fun x => (x.1, f x.2)).lookup k = (xs.lookup k).map f
  | [] => rfl
  | (a, b) :: xs => by
    simp only [List.map_cons, List.lookup_cons]
    cases k == a
    · exact lookup_map f k xs
    · rfl

theorem lookup_range (p s off : Nat) (v : Nat → VExpr) (o : Nat) : ∀ n : Nat,
    ((List.range n).map fun j => ((p, s, off + j), v j)).lookup (p, s, o) =
      if off ≤ o ∧ o < off + n then some (v (o - off)) else none
  | 0 => by simp
  | n + 1 => by
    rw [List.range_succ, List.map_append, List.lookup_append, lookup_range p s off v o n]
    by_cases h : off ≤ o ∧ o < off + n
    · rw [ite_eq_left h, Option.some_or, ite_eq_left (show off ≤ o ∧ o < off + (n + 1) by omega)]
    · simp only [h, ↓reduceIte, Option.none_or, List.map_cons, List.map_nil, List.lookup_cons]
      by_cases ho : o = off + n
      · subst ho; simp
      · have : ((p, s, o) == (p, s, off + n)) = false := by simp [ho]
        rw [this]; simp only [List.lookup_nil]
        rw [ite_eq_right (show ¬ (off ≤ o ∧ o < off + (n + 1)) by omega)]

theorem lookup_range_ne {p p' s s' off o : Nat} (v : Nat → VExpr) (h : p ≠ p' ∨ s ≠ s') :
    ∀ n : Nat, ((List.range n).map fun j => ((p, s, off + j), v j)).lookup (p', s', o) = none
  | 0 => by simp
  | n + 1 => by
    rw [List.range_succ, List.map_append, List.lookup_append, lookup_range_ne v h n]
    have : ((p', s', o) == (p, s, off + n)) = false := by
      rw [beq_eq_false_iff_ne]; intro he; simp only [Prod.mk.injEq] at he
      rcases h with h | h
      · exact h he.1.symm
      · exact h he.2.1.symm
    simp only [List.map_cons, List.map_nil, List.lookup_cons, this, Option.none_or, List.lookup_nil]

theorem mem_of_lookup {α β : Type} [BEq α] [LawfulBEq α] {k : α} {b : β} :
    ∀ xs : List (α × β), xs.lookup k = some b → (k, b) ∈ xs
  | [], h => by cases h
  | (a, c) :: xs, h => by
    rw [List.lookup_cons] at h
    split at h
    · rename_i he
      cases h
      have : k = a := beq_iff_eq.1 he
      subst this
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (mem_of_lookup xs h)

/-- **`outByte` is a lookup in the byte map**: if every store to `k` has the stride `S`, byte `n`
of `k` is the byte of the entry at `(k, S, n % S)` in work-item `n / S`, or the launch byte. -/
theorem outByte_lookup (mem : Nat → Nat → BitVec 8) (args : Nat → BitVec 32) (k n S : Nat) :
    ∀ ss : List VStore, (∀ s ∈ ss, s.param = k → s.stride = S) →
      outByte ss mem args k n =
        if 0 < S ∧ n / S < 32 then
          match (rawEntries ss).lookup (k, S, n % S) with
          | some e => BitVec.ofNat 8 (e.eval (laneEnv mem args (n / S)))
          | none => mem k n
        else mem k n
  | [], _ => by simp [outByte, rawEntries]
  | s :: ss, hS => by
    have ih := outByte_lookup mem args k n S ss fun t ht => hS t (List.mem_cons_of_mem _ ht)
    unfold outByte at ih ⊢
    simp only [List.findSome?_cons, rawEntries, List.flatMap_cons, List.lookup_append] at ih ⊢
    rw [← rawEntries] at ih ⊢
    by_cases hk : s.param = k
    · have hs := hS s List.mem_cons_self hk
      by_cases hc : 0 < S ∧ n / S < 32
      · simp only [hc, and_self, ↓reduceIte] at ih ⊢
        have hl := lookup_range s.param s.stride s.off (fun j => s.val.byte j) (n % S) s.size
        rw [hk, hs] at hl
        rw [hk, hs, hl]
        unfold VStore.hit
        by_cases hw : s.off ≤ n % S ∧ n % S < s.off + s.size
        · simp only [hk, hs, hc, hw, and_self, ↓reduceIte, Option.map_some, Option.some_or]
        · have : ¬ (s.param = k ∧ 0 < s.stride ∧ n / s.stride < 32 ∧ s.off ≤ n % s.stride ∧
              n % s.stride < s.off + s.size) := by rw [hs]; omega
          simp only [this, ↓reduceIte, Option.map_none, hw, Option.none_or]
          exact ih
      · simp only [hc, ↓reduceIte] at ih ⊢
        have : ¬ (s.param = k ∧ 0 < s.stride ∧ n / s.stride < 32 ∧ s.off ≤ n % s.stride ∧
            n % s.stride < s.off + s.size) := by rw [hs]; omega
        unfold VStore.hit
        simp only [this, ↓reduceIte, Option.map_none]
        exact ih
    · have hn : s.hit k n = none := by unfold VStore.hit; simp [hk]
      simp only [hn, Option.map_none]
      rw [lookup_range_ne (fun j => s.val.byte j) (Or.inl hk), Option.none_or]
      exact ih

/-- The stride of the first store to `k` (0 if none). -/
def strideOf (ss : List VStore) (k : Nat) : Nat := ((ss.find? (·.param = k)).map (·.stride)).getD 0

theorem strideOk_spec {ss : List VStore} (h : strideOk ss = true) (k : Nat) :
    ∀ s ∈ ss, s.param = k → s.stride = strideOf ss k := by
  intro s hs hk
  unfold strideOf
  have hf : ∃ t, ss.find? (·.param = k) = some t := by
    cases hfi : ss.find? (·.param = k) with
    | none => exact absurd (List.find?_eq_none.1 hfi s hs) (by simp [hk])
    | some t => exact ⟨t, rfl⟩
  obtain ⟨t, ht⟩ := hf
  have htm := List.mem_of_find?_eq_some ht
  have htk : t.param = k := by simpa using List.find?_some ht
  rw [ht]
  simp only [strideOk, List.all_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at h
  rcases h s hs t htm with h' | h'
  · exact absurd (hk.trans htk.symm) h'
  · exact h'

/-- **The join check is sound.** -/
theorem vjoinB_sound {src tgt : List VStore} (h : vjoinB src tgt = true) (ps : List Param)
    (bv : Nat → VBuf) : VJoinOk ps bv src tgt := by
  intro mem args k n _ _
  simp only [vjoinB, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨hst, hall⟩ := h
  have hS := strideOk_spec hst k
  rw [outByte_lookup mem args k n (strideOf (src ++ tgt) k) src
      (fun s hs => hS s (List.mem_append_left _ hs)),
    outByte_lookup mem args k n (strideOf (src ++ tgt) k) tgt
      (fun s hs => hS s (List.mem_append_right _ hs))]
  split
  · generalize hkey : (k, strideOf (src ++ tgt) k, n % strideOf (src ++ tgt) k) = key
    have heq : (entries src).lookup key = (entries tgt).lookup key := by
      cases hs : (entries src).lookup key with
      | none =>
        cases ht : (entries tgt).lookup key with
        | none => rfl
        | some e =>
          have hm : (key, e) ∈ entries src ++ entries tgt :=
            List.mem_append_right _ (mem_of_lookup _ ht)
          have := hall _ hm
          simp only [hs, ht, beq_iff_eq] at this
          exact this
      | some e =>
        have hm : (key, e) ∈ entries src ++ entries tgt :=
          List.mem_append_left _ (mem_of_lookup _ hs)
        have := hall _ hm
        simp only [hs, beq_iff_eq] at this
        exact this
    simp only [entries, lookup_map] at heq
    cases h1 : (rawEntries src).lookup key with
    | none =>
      cases h2 : (rawEntries tgt).lookup key with
      | none => rfl
      | some e => rw [h1, h2] at heq; cases heq
    | some e1 =>
      cases h2 : (rawEntries tgt).lookup key with
      | none => rw [h1, h2] at heq; cases heq
      | some e2 =>
        rw [h1, h2] at heq
        simp only [Option.map_some, Option.some.injEq] at heq
        simp only
        rw [← nrm_eval, heq, nrm_eval]
  · rfl

end RjLLVM.Gen.Vec
