-- SPDX-License-Identifier: MIT
import RjLLVM.Gen.Vec.Source.Bytes

/-!
# The bits of the values of the vector class

* `ldN_testBit`: bit `t` of the little-endian load `ldN p s o c` is bit `t % 8` of byte
  `o + t / 8` of the work-item's window;
* `ofElems_testBit`: bit `b` of `ofElems xs` (all elements of `eb` bits) is `vecBit`;
* `bin_bv`, `ucvt_eval`: the value of `bin` and `ucvtF32` at the width of their operands.
-/

namespace RjLLVM.Gen.Vec.Source

open RjLLVM.Gen.Vec RjLLVM.Gen.Vec.VExpr

theorem testBit_mul_add {a b n : Nat} (hb : b < 2 ^ n) (j : Nat) :
    (a * 2 ^ n + b).testBit j = if j < n then b.testBit j else a.testBit (j - n) := by
  rw [Nat.mul_comm]; exact Nat.testBit_two_pow_mul_add a hb j

theorem ldN_width (p s o : Nat) : ∀ c, (ldN p s o c).width = 8 * c
  | 0 => rfl
  | 1 => rfl
  | c + 2 => by
    simp only [ldN, width]
    rw [ldN_width p s o (c + 1)]; omega

theorem ldN_testBit (ρ : VEnv) (p s o : Nat) : ∀ c t, t < 8 * c →
    ((ldN p s o c).eval ρ).testBit t = (ρ.mem p (s * ρ.lane + (o + t / 8))).getLsbD (t % 8)
  | 0, t, h => by omega
  | 1, t, h => by
    simp only [ldN, eval, BitVec.testBit_toNat]
    rw [show t / 8 = 0 by omega, show t % 8 = t by omega, Nat.add_zero]
  | c + 2, t, h => by
    simp only [ldN, eval]
    rw [testBit_mul_add (by have := eval_lt ρ (ldN p s o (c + 1)); rwa [ldN_width] at this ⊢)]
    rw [ldN_width]
    by_cases ht : t < 8 * (c + 1)
    · rw [if_pos ht]; exact ldN_testBit ρ p s o (c + 1) t ht
    · rw [if_neg ht]
      simp only [BitVec.testBit_toNat]
      rw [show t / 8 = c + 1 by omega, show t % 8 = t - 8 * (c + 1) by omega]

theorem ofElems_width (eb : Nat) : ∀ xs : List VExpr, (∀ x ∈ xs, x.width = eb) →
    (ofElems xs).width = xs.length * eb
  | [], _ => by simp [ofElems, width]
  | [x], h => by simp [ofElems, h x (by simp)]
  | x :: y :: ys, h => by
    simp only [ofElems, width]
    rw [ofElems_width eb (y :: ys) (fun z hz => h z (by simp [hz])), h x (by simp)]
    simp [Nat.succ_mul]

theorem ofElems_testBit (ρ : VEnv) (eb : Nat) (heb : 0 < eb) :
    ∀ xs : List VExpr, (∀ x ∈ xs, x.width = eb) → ∀ b,
      ((ofElems xs).eval ρ).testBit b = vecBit eb (xs.map (eval ρ)) b
  | [], _, b => by simp [ofElems, eval, vecBit]
  | [x], h, b => by
    have hx := eval_lt ρ x
    rw [h x (by simp)] at hx
    simp only [ofElems, vecBit, List.map_cons, List.map_nil]
    by_cases hb : b < eb
    · rw [Nat.div_eq_of_lt hb, Nat.mod_eq_of_lt hb]; rfl
    · have h1 : 1 ≤ b / eb := (Nat.le_div_iff_mul_le heb).2 (by omega)
      obtain ⟨q, hq⟩ : ∃ q, b / eb = q + 1 := ⟨b / eb - 1, by omega⟩
      rw [hq]
      simp only [List.getD_cons_succ, List.getD_nil, Nat.zero_testBit]
      exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by omega)
        (by omega)))
  | x :: y :: ys, h, b => by
    have hx := eval_lt ρ x
    have hw := h x (by simp)
    rw [hw] at hx
    simp only [ofElems, eval]
    rw [hw, testBit_mul_add hx]
    by_cases hb : b < eb
    · rw [if_pos hb]
      simp only [vecBit, List.map_cons]
      rw [Nat.div_eq_of_lt hb, Nat.mod_eq_of_lt hb]; rfl
    · rw [if_neg hb, ofElems_testBit ρ eb heb (y :: ys) (fun z hz => h z (by simp [hz])) (b - eb)]
      simp only [vecBit]
      have hq : b / eb = (b - eb) / eb + 1 := by
        have := Nat.add_div_right (b - eb) heb
        rwa [Nat.sub_add_cancel (by omega)] at this
      have hr : b % eb = (b - eb) % eb := by
        have := Nat.add_mod_right (b - eb) eb
        rwa [Nat.sub_add_cancel (by omega)] at this
      rw [hq, hr]
      simp only [List.map_cons, List.getD_cons_succ]

/-- `bin` at the common width `w` of its operands. -/
theorem bin_bv (ρ : VEnv) (o : VBin) (x y : VExpr) {w : Nat} (hx : x.width = w) :
    BitVec.ofNat w ((bin o x y).eval ρ) =
      o.f (BitVec.ofNat w (x.eval ρ)) (BitVec.ofNat w (y.eval ρ)) := by
  simp only [eval]
  subst hx
  simp

theorem ucvt_eval (ρ : VEnv) (x : VExpr) (hx : x.width = 8) :
    BitVec.ofNat 32 ((ucvtF32 x).eval ρ) =
      BitVec.ofNat 32 (f32OfNat (BitVec.ofNat 8 (x.eval ρ)).toNat) := by
  have h := eval_lt ρ x
  rw [hx] at h
  simp only [eval, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]
  apply BitVec.eq_of_toNat_eq
  simp

/-- Byte `j` of a value: bits `8 j` to `8 j + 7`. -/
theorem byte_bv (ρ : VEnv) (e : VExpr) (j : Nat) :
    BitVec.ofNat 8 ((e.byte j).eval ρ) = BitVec.ofNat 8 (e.eval ρ / 2 ^ (8 * j)) := by
  apply BitVec.eq_of_toNat_eq
  simp [VExpr.byte, eval]

end RjLLVM.Gen.Vec.Source
