-- SPDX-License-Identifier: MIT
import RjLLVM.Fill.Launch
import RjLLVM.ISA.FillKernel
import RjLLVM.Tactic

/-!
# `fill_i32`: from the code object to the halt

`fill_launch_halt` joins the launch theorem (`fill_launch`) and the kernel run
(`fill_kernel_ids`). For every output address `A`, value `value` and output buffer `buf` that
meet `Contract`, and for any machine inputs with no external release:

* `launch (fillInputs A value buf)` succeeds with `fillLaunch A value buf`;
* from the launched machine state `fillState A value buf`, the single-wave gfx1250 machine halts
  in `v`, and every finished run ends in that halt;
* byte `j < 4` of slot `l < 32` at `A + 4 l` is byte `j` of `value`;
* every byte outside `[A, A + 128)` is the byte of the launch image.

The launch's wave configuration is `WaveConfig.gfx1250R` at `fillRegs` (128 SGPRs, 16 VGPRs) by
definition, so the launched state is a state of the machine of `fill_kernel_ids` with no cast.
-/

set_option maxRecDepth 100000

namespace RjLLVM.Fill

open RjIsa RjIsa.Launch RjIsa.Machine RjIsa.Exec RjIsa.Mem RjIsa.Logic RjIsa.Logic.Cdna5
open RjIsa.Logic.Examples.Cdna5 (Ready execOf)
open RjIsa.Logic.Cdna5.MemLift (MInv AccessOk Bytes smemAddr wordOf wordAt_eq)
open RjIsa.Verify.MachineMem (Scripted DataOk)
open RjLLVM.ISA

attribute [local instance high] RjLLVM.ISA.fillRegs
set_option warn.classDefReducibility false

set_option hygiene false in
local notation "cfg" => @WaveConfig.gfx1250R RjLLVM.ISA.fillRegs

/-- The launch's configuration is `cfg`. -/
theorem fillConfig_eq (A : Nat) (value : BitVec 32) (buf : ByteArray) :
    (fillLaunch A value buf).config = cfg := rfl

/-- The launched machine state, as a state of the `cfg` machine. -/
abbrev fillStateR (A : Nat) (value : BitVec 32) (buf : ByteArray) : Isa.cdna5.State cfg :=
  fillState A value buf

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

/-! ## The launched state -/

section
variable {A : Nat} {value : BitVec 32} {buf : ByteArray} (inp : Inputs)

/-- The entry wave with the inputs' clocks. -/
abbrev s0 (A : Nat) (value : BitVec 32) (buf : ByteArray) : WaveState cfg :=
  withClocks inp (fillStateR A value buf).cu.cursor (fillStateR A value buf).slot.wave

theorem s0_readCell (x : Cell) : (s0 inp A value buf).readCell x = fillWave.readCell x := by
  cases x <;> rfl

theorem s0_pc : (s0 inp A value buf).pc = 0x11500#64 := fillWave_pc

theorem s0_exec : execOf (s0 inp A value buf) = 0xFFFFFFFF#64 := by
  rw [Examples.Cdna5.execOf_eq, s0_readCell, s0_readCell]
  decide +kernel

theorem s0_kernAddr : kernAddr (s0 inp A value buf) = 0x400000#64 := by
  rw [kernAddr_eq, s0_readCell, s0_readCell, fillWave_s0, fillWave_s1]
  decide

end

/-! ## The output pointer and the value -/

section
variable {A : Nat} {value : BitVec 32} {buf : ByteArray}

theorem s0_outPtr (h : Contract A buf) (inp : Inputs) :
    outPtr (fillStateR A value buf).cu.mem.vm.mem.get (s0 inp A value buf) = BitVec.ofNat 64 A := by
  have hfits := h.fits
  rw [outPtr, s0_kernAddr]
  have hlo : wordOf (fillStateR A value buf).cu.mem.vm.mem.get (0x400000#64).toNat =
      BitVec.ofNat 32 A :=
    wordOf_of_nat fun i hi => fillState_kernarg_A h (by omega)
  have hhi : wordOf (fillStateR A value buf).cu.mem.vm.mem.get ((0x400000#64).toNat + 4) =
      BitVec.ofNat 32 (A >>> 32) := by
    refine wordOf_of_nat fun i hi => ?_
    rw [show (0x400000#64).toNat + 4 + i = kernargAddr + (4 + i) by
        rw [show (0x400000#64).toNat = kernargAddr from rfl]; omega,
      fillState_kernarg_A h (by omega), ← Nat.shiftRight_add]
    congr 2
    omega
  rw [hlo, hhi, ← pack_hi_lo (BitVec.ofNat 64 A)]
  have hA64 : A % 2 ^ 64 = A := Nat.mod_eq_of_lt (by omega)
  congr 1 <;> apply BitVec.eq_of_toNat_eq <;>
    simp only [hi32, lo32, BitVec.extractLsb'_toNat, BitVec.toNat_ofNat, hA64,
      Nat.shiftRight_zero]

theorem s0_fillValue (h : Contract A buf) (inp : Inputs) :
    fillValue (fillStateR A value buf).cu.mem.vm.mem.get (s0 inp A value buf) = value := by
  rw [fillValue, s0_kernAddr]
  have := wordOf_of_nat (m := (fillStateR A value buf).cu.mem.vm.mem)
    (a := (0x400000#64).toNat + 8) (x := value.toNat) fun i hi => by
      rw [show (0x400000#64).toNat + 8 + i = kernargAddr + (8 + i) by
        rw [show (0x400000#64).toNat = kernargAddr from rfl]; omega]
      exact fillState_kernarg_value h hi
  rw [this, BitVec.ofNat_toNat, BitVec.setWidth_eq]

end

/-! ## The launch to the halt -/

/-- **`fill_i32` from the code object to the halt** (module docstring). -/
theorem fill_launch_halt {A : Nat} {value : BitVec 32} {buf : ByteArray} (h : Contract A buf)
    {inp : Inputs} (hrel : ∀ k, inp.releases k = []) :
    launch (fillInputs A value buf) = .ok (fillLaunch A value buf) ∧
    ∃ v, Reach (mstep cfg Table.forms5 inp) noExit (fillStateR A value buf) (.halt v) ∧
      (∀ o, Reach (mstep cfg Table.forms5 inp) noExit (fillStateR A value buf) o → o.Done →
        o = .halt v) ∧
      (∀ l < 32, ∀ j < 4, v.cu.mem.vm.mem.get (A + 4 * l + j) = dwordByte value j) ∧
      (∀ x, x < A ∨ A + 128 ≤ x → v.cu.mem.vm.mem.get x = (fillImage A value buf).byte x) := by
  obtain ⟨hok, -, -, -, -, -, -, hv0, -, -, hwait, hready, -, hidle, hloaded, hscript, -, -,
    hkread, hbufw⟩ := fill_launch (value := value) h
  refine ⟨hok, ?_⟩
  have hfits := h.fits
  have hl : Loaded 0x11500#64 textCode (fillStateR A value buf) := hloaded
  have hlp : Loaded 0x11500#64 prologueCode (fillStateR A value buf) :=
    loaded_sub hl 0 (by decide) (by decide)
  have hlb : Loaded (bodyBase 0x11500#64) bodyCode (fillStateR A value buf) :=
    loaded_sub hl 7 (by decide) (by decide)
  have hle : Loaded (endBase 0x11500#64) endCode (fillStateR A value buf) :=
    loaded_sub hl 14 (by decide) (by decide)
  have hJ : MInv inp 0x11500#64 prologueCode {} (fillStateR A value buf).cu.mem.vm.layout
      (fillStateR A value buf) (s0 inp A value buf) (fillStateR A value buf).cu.mem.vm.mem.get :=
    ⟨rfl, rfl, ⟨hready.iss, hready.bank, hready.wm, hready.pend⟩, hwait, hidle, hlp, hscript,
      rfl⟩
  have hP := s0_outPtr (value := value) h inp
  have hA : (BitVec.ofNat 64 A).toNat = A := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  obtain ⟨v, hrun, huniq, hbytes, hframe⟩ := fill_kernel_ids hrel (fun _ => True)
    (fun _ => True) (fun _ => True) hJ (s0_pc inp) hlb hle (by decide)
    (fun l hl => by rw [s0_readCell]; exact hv0 l hl)
    (fun l hl => by rw [s0_exec]; revert l; decide)
    (by rw [s0_kernAddr]; exact ⟨by decide, fun i hi => hkread i hi⟩)
    (by rw [hP, hA]; omega)
    (fun i hi => by rw [hP, hA]; exact hbufw i hi)
  refine ⟨v, hrun, huniq, fun l hl j hj => ?_, fun x hx => ?_⟩
  · have := (hbytes l hl j hj).1
    rw [hP, hA, s0_fillValue h inp] at this
    exact this
  · rw [hframe x (by rw [hP, hA]; exact hx), fillState_get]

end RjLLVM.Fill
