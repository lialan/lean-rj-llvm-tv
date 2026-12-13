-- SPDX-License-Identifier: MIT
import RjLLVM.ISA.FillKernel
import RjIsa.Logic.Cdna5.MachineLift

/-!
# Loaded sub-ranges and words from bytes

`loaded_sub`: a sub-array of loaded code is loaded at its offset. `wordOf_of_nat`: a word whose
four bytes are those of a number. Used by every launch-to-halt composition (`fill_i32`,
`add3_i32`, the generated kernels); kept free of any one kernel's code object.
-/

set_option maxRecDepth 100000

namespace RjLLVM.Fill

open RjIsa RjIsa.Machine RjIsa.Exec RjIsa.Mem RjIsa.Logic RjIsa.Logic.Cdna5
open RjIsa.Logic.Cdna5.MemLift (Bytes wordOf wordAt_eq)
open RjLLVM.ISA

attribute [local instance high] RjLLVM.ISA.fillRegs
set_option warn.classDefReducibility false

set_option hygiene false in
local notation "cfg" => @WaveConfig.gfx1250R RjLLVM.ISA.fillRegs

/-! ## Loaded code ranges -/

theorem loaded_sub {b : BitVec 64} {code sub : Array (BitVec 32)} {st : Isa.cdna5.State cfg}
    (h : Loaded b code st) (o : Nat) (ho : o + sub.size ≤ code.size)
    (hs : ∀ k (hk : k < sub.size), sub[k] = code[o + k]'(by omega)) :
    Loaded (b + BitVec.ofNat 64 (4 * o)) sub st := by
  have hfit := h.fit
  have hb : (b + BitVec.ofNat 64 (4 * o)).toNat = b.toNat + 4 * o := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 4 * o < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega)]
  refine ⟨by rw [hb]; omega, fun k hk => ?_, ?_⟩
  · rw [hb, hs k hk, show b.toNat + 4 * o + 4 * k = b.toNat + 4 * (o + k) by omega]
    exact h.words (o + k) (by omega)
  · obtain ⟨hp, hl⟩ := h.lines
    refine ⟨hp, fun x hx1 hx2 => hl x ?_ ?_⟩
    · rw [hb] at hx1
      simp only [MachineLift.lineOf] at hx1 ⊢
      omega
    · rw [hb] at hx2
      simp only [MachineLift.lineOf] at hx2 ⊢
      omega

/-! ## Bytes to words -/

theorem byte_shift_mod {x : Nat} {i : Nat} (hi : i < 4) :
    BitVec.ofNat 8 (x >>> (8 * i)) = BitVec.ofNat 8 ((x % 2 ^ 32) >>> (8 * i)) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl <;>
    simp <;> omega

/-- A word whose four bytes are those of `x`. -/
theorem wordOf_of_nat {m : Backing} {a x : Nat}
    (h : ∀ i < 4, m.get (a + i) = BitVec.ofNat 8 (x >>> (8 * i))) :
    wordOf m.get a = BitVec.ofNat 32 x := by
  rw [← wordAt_eq]
  apply MachineLift.wordAt_of_bytes
  intro i hi
  rw [h i hi, byte_shift_mod hi, BitVec.toNat_ofNat]

end RjLLVM.Fill
