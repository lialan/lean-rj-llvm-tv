-- SPDX-License-Identifier: MIT
import RjLLVM.Gen.LExpr
import RjArith.Scalar.Shift
import RjArith.Scalar.Field
import RjArith.Scalar.Integer
import RjArith.Scalar.Boolean

/-!
# The SALU kernels in closed form

The result word (`.1`) of the `rj_arith` scalar kernels that `RjLLVM.Gen.Target.SOp` takes, as
`BitVec` operations that `LExpr.eval` gives. Every proof is by rewriting, `omega` and bit
extensionality; no `bv_decide` (lean-rj-arith's `ashr_eq` and `lshlAdd_eq` use it, so they are
not used here).

* `ashr_fst`: `S_ASHR_I32` is `BitVec.sshiftRight` by the amount modulo 32.
* `lshlAdd_fst`: `S_LSHL<n>_ADD_U32` is `(a << n) + b`.
* `absI32_fst`: `S_ABS_I32` is `smax(0 - a, a)`, the source form of `llvm.abs.i32`.
* `extract_u`, `extract_i`: `S_BFE_U32`/`S_BFE_I32` on a constant `src1 = v`. The offset is
  `o = v mod 32`, the requested width `(v >> 16) mod 128`, the width `bfeW v` the requested width
  clipped to `32 - o`. The unsigned extract is `(a >>> o) &&& (2^w - 1)`; the signed extract is
  `(a <<< (32 - o - w)).sshiftRight (32 - w)`; a width of 0 gives 0.
-/

namespace RjLLVM.Gen.Target

open RjLLVM.Gen

/-! ## Shifts -/

theorem toNat_and_31 (b : BitVec 32) : (b &&& BitVec.ofNat 32 (32 - 1)).toNat = b.toNat % 32 := by
  rw [BitVec.toNat_and, show (BitVec.ofNat 32 (32 - 1)).toNat = 2 ^ 5 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod]

/-- The fill word of an arithmetic shift: all ones when the sign is set. -/
theorem sign_mask (a : BitVec 32) :
    (0 - a >>> (32 - 1)) = if a.msb then BitVec.allOnes 32 else 0 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.msb_eq_decide]
  have := a.isLt
  by_cases hm : 2 ^ 31 ≤ a.toNat
  · simp [hm, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]; omega
  · simp [hm, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]; omega

theorem ashr_core (a K : BitVec 32) (hk32 : K.toNat < 32) :
    (a >>> K ||| if (K != 0) = true then (0 - a >>> (32 - 1)) <<< (BitVec.ofNat 32 32 - K)
      else 0) = a.sshiftRight K.toNat := by
  rw [BitVec.ushiftRight_eq']
  by_cases h0 : K = 0
  · subst h0; simp
  · have hne : (K != 0) = true := by simpa using h0
    have hk0 : K.toNat ≠ 0 := fun h => h0 (BitVec.eq_of_toNat_eq (by simpa using h))
    simp only [hne, ↓reduceIte]
    have hsh : (BitVec.ofNat 32 32 - K).toNat = 32 - K.toNat := by
      rw [BitVec.toNat_sub]; simp; omega
    rw [BitVec.shiftLeft_eq', hsh, sign_mask]
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [BitVec.getLsbD_sshiftRight, BitVec.getLsbD_or, BitVec.getLsbD_ushiftRight,
      BitVec.getLsbD_shiftLeft]
    have hkn : K.toNat + i - K.toNat = i := by omega
    by_cases hik : K.toNat + i < 32
    · have h2 : i < 32 - K.toNat := by omega
      cases a.msb <;> simp [hik, hi, h2]
    · have h2 : ¬ i < 32 - K.toNat := by omega
      have hg := BitVec.getLsbD_of_ge a (K.toNat + i) (by omega)
      cases a.msb
      · simp [hik, hg]
      · simp only [↓reduceIte, BitVec.getLsbD_allOnes, hg]
        have h3 : i - (32 - K.toNat) < 32 := by omega
        have h4 : ¬ 32 ≤ i := by omega
        simp [h2, h3, h4, hi, hik]

/-- **`S_ASHR_I32`**: the arithmetic shift by the amount modulo 32. -/
theorem ashr_fst (a b : BitVec 32) :
    (RjArith.Scalar.ashr a b).1 = a.sshiftRight (b.toNat % 32) := by
  rw [← toNat_and_31 b]
  exact ashr_core a _ (by rw [RjArith.Scalar.shiftCount, toNat_and_31]; exact Nat.mod_lt _ (by decide))

theorem lshl_fst (a b : BitVec 32) : (RjArith.Scalar.lshl a b).1 = a <<< (b.toNat % 32) := by
  show a <<< (b &&& BitVec.ofNat 32 (32 - 1)) = _
  rw [BitVec.shiftLeft_eq', toNat_and_31]

theorem lshr_fst (a b : BitVec 32) : (RjArith.Scalar.lshr a b).1 = a >>> (b.toNat % 32) := by
  show a >>> (b &&& BitVec.ofNat 32 (32 - 1)) = _
  rw [BitVec.ushiftRight_eq', toNat_and_31]

/-- **`S_LSHL<n>_ADD_U32`**: `(a << n) + b` (the carry goes to SCC only). -/
theorem lshlAdd_fst (n : Nat) (a b : BitVec 32) :
    (RjArith.Scalar.lshlAdd n a b).1 = (a <<< n) + b := by
  apply BitVec.eq_of_toNat_eq
  simp only [RjArith.Scalar.lshlAdd, BitVec.toNat_setWidth, BitVec.toNat_add,
    BitVec.toNat_shiftLeft]
  have ha : a.toNat % 2 ^ 64 = a.toNat := Nat.mod_eq_of_lt (by have := a.isLt; omega)
  have hb : b.toNat % 2 ^ 64 = b.toNat := Nat.mod_eq_of_lt (by have := b.isLt; omega)
  rw [ha, hb]
  generalize a.toNat <<< n = X
  omega

/-! ## Absolute value -/

/-- A word and a one-bit mask is nonzero exactly when the bit is set. -/
theorem and_bit_ne (r : BitVec 32) (k : Nat) (hk : k < 32) :
    (r &&& ((1 : BitVec 32) <<< k) != 0#32) = r.getLsbD k := by
  cases h : r.getLsbD k
  · have : r &&& ((1 : BitVec 32) <<< k) = 0#32 := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_zero]
      by_cases hik : i = k
      · subst hik; simp [h]
      · simp [BitVec.getLsbD_one]; intro _ _ h2; omega
    rw [this]; rfl
  · have : r &&& ((1 : BitVec 32) <<< k) ≠ 0#32 := by
      intro h0
      have := congrArg (fun x => x.getLsbD k) h0
      rw [BitVec.getLsbD_eq_getElem hk] at h
      simp [hk] at this
      simp_all
    exact bne_iff_ne.mpr this

/-- **`S_ABS_I32`** is `smax(0 - a, a)` (`LExpr` of `llvm.abs.i32`, `Source.absE`). -/
theorem absI32_fst (a : BitVec 32) :
    (RjArith.Scalar.absI32 a).1 = smaxV (0 - a) a := by
  rw [abs_eq]
  have h : (a &&& 0x80000000#32 != 0#32) = a.msb := by
    rw [show (0x80000000#32) = (1 : BitVec 32) <<< 31 from rfl, and_bit_ne a 31 (by decide),
      BitVec.msb_eq_getLsbD_last]
  simp only [RjArith.Scalar.absI32, RjArith.Scalar.withScc]
  have h' : (a &&& (2147483648 : BitVec 32) != 0) = a.msb := h
  rw [h']
  simp

/-! ## Bit-field extracts -/

theorem toNat_field_off {v : Nat} (hv : v < 2 ^ 32) :
    (BitVec.ofNat 32 v &&& (BitVec.ofNat 32 32 - 1)).toNat = v % 32 := by
  rw [show (BitVec.ofNat 32 32 - 1 : BitVec 32) = 31#32 from rfl, BitVec.toNat_and,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt hv, show (31#32).toNat = 2 ^ 5 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod]

theorem toNat_field_req {v : Nat} (hv : v < 2 ^ 32) :
    ((BitVec.ofNat 32 v >>> 16) &&& 127).toNat = v / 65536 % 128 := by
  rw [BitVec.toNat_and, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hv,
    show BitVec.toNat (127 : BitVec 32) = 2 ^ 7 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
    Nat.shiftRight_eq_div_pow]

theorem pow_mask (j : Nat) (hj : j < 32) :
    (1 : BitVec 32) <<< j - 1 = BitVec.ofNat 32 (2 ^ j - 1) := by
  have h : ∀ j : Fin 32, (1 : BitVec 32) <<< j.val - 1 = BitVec.ofNat 32 (2 ^ j.val - 1) := by
    decide
  exact h ⟨j, hj⟩

/-- The field width of a constant `S_BFE_*` operand `v`: bits [22:16], clipped to the bits
above the offset `v mod 32`. -/
def bfeW (v : Nat) : Nat := min (v / 65536 % 128) (32 - v % 32)

theorem bfeW_le (v : Nat) : v % 32 + bfeW v ≤ 32 := by
  unfold bfeW; have := Nat.mod_lt v (by decide : 32 > 0); omega

/-- The extract on a constant operand, before the sign rule. -/
theorem extract_eq (sg : Bool) (a : BitVec 32) {v : Nat} (hv : v < 2 ^ 32) :
    RjArith.Scalar.extract sg a (BitVec.ofNat 32 v) =
      if bfeW v = 0 then 0 else
        if (sg && (((a >>> (v % 32)) &&& BitVec.ofNat 32 (2 ^ bfeW v - 1)) &&&
            ((1 : BitVec 32) <<< (bfeW v - 1)) != 0)) = true then
          ((a >>> (v % 32)) &&& BitVec.ofNat 32 (2 ^ bfeW v - 1)) |||
            ~~~(BitVec.ofNat 32 (2 ^ bfeW v - 1))
        else (a >>> (v % 32)) &&& BitVec.ofNat 32 (2 ^ bfeW v - 1) := by
  have ho := toNat_field_off hv
  have hr := toNat_field_req hv
  unfold RjArith.Scalar.extract
  simp only
  generalize (BitVec.ofNat 32 v &&& (BitVec.ofNat 32 32 - 1)) = O at ho ⊢
  generalize ((BitVec.ofNat 32 v >>> 16) &&& 127) = R at hr ⊢
  have hroom : (BitVec.ofNat 32 32 - O).toNat = 32 - v % 32 := by
    rw [BitVec.toNat_sub, ho]; simp; omega
  generalize hW : (if (BitVec.ofNat 32 32 - O).ult R = true then BitVec.ofNat 32 32 - O else R) = W
  have hw : W.toNat = bfeW v := by
    subst hW; unfold bfeW
    split
    · rename_i h; rw [hroom]; simp [BitVec.ult, hroom, hr] at h; omega
    · rename_i h; rw [hr]; simp [BitVec.ult, hroom, hr] at h; omega
  have hW0 : (W == 0) = decide (bfeW v = 0) := by
    rw [← hw, Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq]
    exact ⟨fun h => by rw [h]; rfl, fun h => BitVec.eq_of_toNat_eq (by rw [h]; rfl)⟩
  rw [hW0]
  by_cases h0 : bfeW v = 0
  · simp [h0]
  · simp only [h0, decide_false, Bool.false_eq_true, ↓reduceIte]
    have hsh : a >>> O = a >>> (v % 32) := by rw [BitVec.ushiftRight_eq', ho]
    have hW1 : (1 : BitVec 32) <<< (W - 1) = (1 : BitVec 32) <<< (bfeW v - 1) := by
      rw [BitVec.shiftLeft_eq']
      congr 1
      rw [BitVec.toNat_sub, hw]; simp; omega
    have hle : bfeW v ≤ 32 := by unfold bfeW; omega
    have hmask : (if (W == BitVec.ofNat 32 32) = true then ~~~(0 : BitVec 32)
        else (1 : BitVec 32) <<< W - 1) = BitVec.ofNat 32 (2 ^ bfeW v - 1) := by
      by_cases h32 : bfeW v = 32
      · have : (W == BitVec.ofNat 32 32) = true := by
          rw [beq_iff_eq]; exact BitVec.eq_of_toNat_eq (by rw [hw, h32]; rfl)
        simp only [this, ↓reduceIte, h32]; rfl
      · have : (W == BitVec.ofNat 32 32) = false := by
          rw [beq_eq_false_iff_ne]; intro h; apply h32; rw [← hw, h]; rfl
        simp only [this, Bool.false_eq_true, ↓reduceIte]
        rw [BitVec.shiftLeft_eq', hw]
        exact pow_mask _ (by omega)
    rw [hsh, hW1, hmask]

theorem getLsbD_mask (w i : Nat) (hi : i < 32) :
    (BitVec.ofNat 32 (2 ^ w - 1)).getLsbD i = decide (i < w) := by
  rw [BitVec.getLsbD_ofNat, Nat.testBit_two_pow_sub_one]
  simp [hi]

/-- A field `(a >>> o) &&& (2^w - 1)` that reaches bit 31 is the shift alone. -/
theorem lshr_mask_top (a : BitVec 32) (o w : Nat) (h : o + w = 32) :
    (a >>> o) &&& BitVec.ofNat 32 (2 ^ w - 1) = a >>> o := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_and, getLsbD_mask w i hi, BitVec.getLsbD_ushiftRight]
  by_cases hiw : i < w
  · simp [hiw]
  · simp only [hiw, decide_false, Bool.and_false]
    exact (BitVec.getLsbD_of_ge a (o + i) (by omega)).symm

/-- The sign rule of `S_BFE_I32`: the field, sign-extended from its top bit. -/
theorem sext_field (a : BitVec 32) (o w : Nat) (hw : 0 < w) (how : o + w ≤ 32) :
    (if (((a >>> o) &&& BitVec.ofNat 32 (2 ^ w - 1)) &&& ((1 : BitVec 32) <<< (w - 1)) != 0#32)
      = true then ((a >>> o) &&& BitVec.ofNat 32 (2 ^ w - 1)) ||| ~~~(BitVec.ofNat 32 (2 ^ w - 1))
     else (a >>> o) &&& BitVec.ofNat 32 (2 ^ w - 1)) =
    (a <<< (32 - o - w)).sshiftRight (32 - w) := by
  rw [and_bit_ne _ _ (by omega)]
  have hb : ((a >>> o) &&& BitVec.ofNat 32 (2 ^ w - 1)).getLsbD (w - 1) =
      a.getLsbD (o + w - 1) := by
    rw [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, getLsbD_mask w (w - 1) (by omega)]
    simp [show w - 1 < w by omega, show o + (w - 1) = o + w - 1 by omega]
  rw [hb]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_sshiftRight]
  have hmsb : (a <<< (32 - o - w)).msb = a.getLsbD (o + w - 1) := by
    rw [BitVec.msb_eq_getLsbD_last, BitVec.getLsbD_shiftLeft]
    have h1 : ¬ 31 < 32 - o - w := by omega
    simp [h1, show 31 - (32 - o - w) = o + w - 1 by omega]
  rw [hmsb]
  have hm := getLsbD_mask w i hi
  have hm2 : (BitVec.ofNat 32 (2 ^ w - 1))[i]'hi = decide (i < w) := by
    rw [← BitVec.getLsbD_eq_getElem]; exact hm
  by_cases hiw : i < w
  · have e1 : 32 - w + i < 32 := by omega
    have e2 : ¬ 32 - w + i < 32 - o - w := by omega
    have e3 : 32 - w + i - (32 - o - w) = o + i := by omega
    simp only [BitVec.getLsbD_shiftLeft, e3]
    cases a.getLsbD (o + w - 1) <;> simp [hiw, hi, e1, e2, hm2]
  · have e1 : ¬ 32 - w + i < 32 := by omega
    cases a.getLsbD (o + w - 1) <;> simp [hiw, hi, e1, hm2]

/-- **`S_BFE_U32`** on the constant `v`. -/
theorem extract_u (a : BitVec 32) {v : Nat} (hv : v < 2 ^ 32) :
    RjArith.Scalar.extract false a (BitVec.ofNat 32 v) =
      if bfeW v = 0 then 0 else (a >>> (v % 32)) &&& BitVec.ofNat 32 (2 ^ bfeW v - 1) := by
  rw [extract_eq false a hv]
  simp

/-- **`S_BFE_I32`** on the constant `v`. -/
theorem extract_i (a : BitVec 32) {v : Nat} (hv : v < 2 ^ 32) :
    RjArith.Scalar.extract true a (BitVec.ofNat 32 v) =
      if bfeW v = 0 then 0 else
        (a <<< (32 - v % 32 - bfeW v)).sshiftRight (32 - bfeW v) := by
  rw [extract_eq true a hv]
  by_cases h0 : bfeW v = 0
  · simp [h0]
  · simp only [h0, ↓reduceIte, Bool.true_and]
    exact sext_field a _ _ (by omega) (bfeW_le v)

end RjLLVM.Gen.Target
