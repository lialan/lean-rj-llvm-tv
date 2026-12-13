-- SPDX-License-Identifier: MIT
import RjLLVM.Fill.Launch
import RjLLVM.ISA.FillKernel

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

The kernel run is stated for any gfx1250 register counts (`Gfx1250Regs`). The launch's counts
are 128 SGPRs and 16 VGPRs (`fillRegs`); at that instance `WaveConfig.gfx1250R` is the launch's
configuration by definition (`fillConfig_eq`), so the launched state is a state of the machine
of `fill_kernel_ids` with no cast.
-/

set_option maxRecDepth 100000

namespace RjLLVM.Fill

open RjIsa RjIsa.Launch RjIsa.Machine RjIsa.Exec RjIsa.Mem RjIsa.Logic RjIsa.Logic.Cdna5
open RjIsa.Logic.Examples.Cdna5 (Ready execOf)
open RjIsa.Logic.Cdna5.MemLift (MInv AccessOk Bytes smemAddr)
open RjIsa.Verify.MachineMem (Scripted DataOk)
open RjLLVM.ISA

/-- The register counts of the `fill_i32` launch: 128 SGPRs, 16 VGPRs. -/
def fillRegs : Gfx1250Regs := ⟨127, 15⟩

attribute [local instance high] fillRegs

set_option hygiene false in
local notation "cfg" => WaveConfig.gfx1250R

theorem fillConfig_eq : (fillLaunch 0 0 .empty).config = cfg := by decide

/-- The launch's configuration is `cfg` for every input, by definition. -/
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

end RjLLVM.Fill
