-- SPDX-License-Identifier: MIT
import RjLLVM.Add3Kernel.Launch
import RjLLVM.ISA.Add3Kernel
import RjLLVM.Fill.KernelISA

/-!
# `add3_i32`: from the code object to the halt

`add3_launch_halt` joins the launch theorem (`add3_launch` facts) and the kernel run
(`add3_kernel_ids`). For every `d`, `a`, `b`, `c` and buffers that meet `Contract`, and for any
machine inputs with no external release:

* `launch (add3Inputs …)` succeeds with `add3Launch …`;
* from the launched machine state, the single-wave gfx1250 machine halts in `v`, and every
  finished run ends in that halt;
* byte `j < 4` of slot `l < 32` at `Ad + 4 l` is byte `j` of the 32-bit sum of the words at
  `Aa + 4 l`, `Ab + 4 l`, `Ac + 4 l` of the launch image;
* every byte outside `[Ad, Ad + 128)` is the byte of the launch image.

The launch's wave configuration is `WaveConfig.gfx1250R` at `fillRegs` (128 SGPRs, 16 VGPRs) by
definition (`add3Launch_config_regs`), so the launched state is a state of the machine of
`add3_kernel_ids` with no cast.
-/

set_option maxRecDepth 100000

namespace RjLLVM.Add3Kernel

open RjIsa RjIsa.Launch RjIsa.Machine RjIsa.Exec RjIsa.Mem RjIsa.Logic RjIsa.Logic.Cdna5
open RjIsa.Logic.Examples.Cdna5 (Ready execOf)
open RjIsa.Logic.Cdna5.MemLift (MInv AccessOk Bytes smemAddr wordOf wordAt_eq)
open RjIsa.Verify.MachineMem (Scripted DataOk)
open RjLLVM.ISA
open RjIsa.Logic.Cdna5.Lift
open RjLLVM.Fill (loaded_sub wordOf_of_nat kernAddr_eq dwordByte)

attribute [local instance high] RjLLVM.ISA.fillRegs
set_option warn.classDefReducibility false

set_option hygiene false in
local notation "cfg" => @WaveConfig.gfx1250R RjLLVM.ISA.fillRegs

/-- The launched machine state, as a state of the `cfg` machine. -/
abbrev add3StateR (Ad Aa Ab Ac : Nat) (bd ba bb bc : ByteArray) : Isa.cdna5.State cfg :=
  add3State Ad Aa Ab Ac bd ba bb bc

/-! ## The launched state -/

section
variable {Ad Aa Ab Ac : Nat} {bd ba bb bc : ByteArray} (inp : Inputs)

/-- The entry wave with the inputs' clocks. -/
abbrev s0 (Ad Aa Ab Ac : Nat) (bd ba bb bc : ByteArray) : WaveState cfg :=
  withClocks inp (add3StateR Ad Aa Ab Ac bd ba bb bc).cu.cursor
    (add3StateR Ad Aa Ab Ac bd ba bb bc).slot.wave

theorem s0_readCell (x : Cell) : (s0 inp Ad Aa Ab Ac bd ba bb bc).readCell x = add3Wave.readCell x := by
  cases x <;> rfl

theorem s0_pc : (s0 inp Ad Aa Ab Ac bd ba bb bc).pc = 0x11600#64 := add3Wave_pc

theorem s0_exec : execOf (s0 inp Ad Aa Ab Ac bd ba bb bc) = 0xFFFFFFFF#64 := by
  rw [Examples.Cdna5.execOf_eq, s0_readCell, s0_readCell]
  decide +kernel

theorem s0_kernAddr : kernAddr (s0 inp Ad Aa Ab Ac bd ba bb bc) = 0x400000#64 := by
  rw [RjLLVM.Add3Kernel.kernAddr, kernAddr_eq, s0_readCell, s0_readCell, add3Wave_s0, add3Wave_s1]
  decide

end

/-! ## The four pointers -/

/-- A 64-bit pointer whose eight bytes are those of `A`. -/
theorem ptr_of_bytes {m : Backing} {a A : Nat} (hA : A < 2 ^ 64)
    (h : ∀ i < 8, m.get (a + i) = BitVec.ofNat 8 (A >>> (8 * i))) :
    pack (wordOf m.get (a + 4)) (wordOf m.get a) = BitVec.ofNat 64 A := by
  have hlo : wordOf m.get a = BitVec.ofNat 32 A :=
    wordOf_of_nat fun i hi => h i (by omega)
  have hhi : wordOf m.get (a + 4) = BitVec.ofNat 32 (A >>> 32) := by
    refine wordOf_of_nat fun i hi => ?_
    rw [show a + 4 + i = a + (4 + i) by omega, h (4 + i) (by omega), ← Nat.shiftRight_add]
    congr 2
    omega
  rw [hlo, hhi, ← pack_hi_lo (BitVec.ofNat 64 A)]
  have hA64 : A % 2 ^ 64 = A := Nat.mod_eq_of_lt hA
  congr 1 <;> apply BitVec.eq_of_toNat_eq <;>
    simp only [hi32, lo32, BitVec.extractLsb'_toNat, BitVec.toNat_ofNat, hA64,
      Nat.shiftRight_zero]

section
variable {Ad Aa Ab Ac : Nat} {bd ba bb bc : ByteArray}

theorem s0_argPtr (h : Contract Ad Aa Ab Ac bd ba bb bc) (inp : Inputs) :
    let M := (add3StateR Ad Aa Ab Ac bd ba bb bc).cu.mem.vm.mem.get
    let s := s0 inp Ad Aa Ab Ac bd ba bb bc
    argPtr M s 0 = BitVec.ofNat 64 Ad ∧ argPtr M s 1 = BitVec.ofNat 64 Aa ∧
      argPtr M s 2 = BitVec.ofNat 64 Ab ∧ argPtr M s 3 = BitVec.ofNat 64 Ac := by
  have hd := h.d.fits; have ha := h.a.fits; have hb := h.b.fits; have hc := h.c.fits
  have hk : (0x400000#64).toNat = kernargAddr := rfl
  have key : ∀ (i A : Nat), A < 2 ^ 64 →
      (∀ j < 8, (add3StateR Ad Aa Ab Ac bd ba bb bc).cu.mem.vm.mem.get (kernargAddr + 8 * i + j) =
        BitVec.ofNat 8 (A >>> (8 * j))) →
      argPtr (add3StateR Ad Aa Ab Ac bd ba bb bc).cu.mem.vm.mem.get
        (s0 inp Ad Aa Ab Ac bd ba bb bc) i = BitVec.ofNat 64 A := by
    intro i A hA hj
    unfold argPtr
    rw [s0_kernAddr, hk]
    exact ptr_of_bytes hA hj
  refine ⟨key 0 Ad (by omega) fun j hj => ?_, key 1 Aa (by omega) fun j hj => ?_,
    key 2 Ab (by omega) fun j hj => ?_, key 3 Ac (by omega) fun j hj => ?_⟩
  · rw [← (add3State_kernarg_ptrs h hj).1]; congr 1
  · rw [← (add3State_kernarg_ptrs h hj).2.1]; congr 1; omega
  · rw [← (add3State_kernarg_ptrs h hj).2.2.1]; congr 1; omega
  · rw [← (add3State_kernarg_ptrs h hj).2.2.2]; congr 1; omega

theorem toNat_ofNat_of_fits {A : Nat} (h : A + 128 ≤ 2 ^ 64) : (BitVec.ofNat 64 A).toNat = A := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

end

/-! ## The launch to the halt -/

/-- **`add3_i32` from the code object to the halt** (module docstring). -/
theorem add3_launch_halt {Ad Aa Ab Ac : Nat} {bd ba bb bc : ByteArray}
    (h : Contract Ad Aa Ab Ac bd ba bb bc) {inp : Inputs} (hrel : ∀ k, inp.releases k = []) :
    launch (add3Inputs Ad Aa Ab Ac bd ba bb bc) = .ok (add3Launch Ad Aa Ab Ac bd ba bb bc) ∧
    ∃ v, Reach (mstep cfg Table.forms5 inp) noExit (add3StateR Ad Aa Ab Ac bd ba bb bc) (.halt v) ∧
      (∀ o, Reach (mstep cfg Table.forms5 inp) noExit (add3StateR Ad Aa Ab Ac bd ba bb bc) o →
        o.Done → o = .halt v) ∧
      (∀ l < 32, ∀ j < 4, v.cu.mem.vm.mem.get (Ad + 4 * l + j) =
        dwordByte (wordOf (add3Image Ad Aa Ab Ac bd ba bb bc).byte (Aa + 4 * l) +
          wordOf (add3Image Ad Aa Ab Ac bd ba bb bc).byte (Ab + 4 * l) +
          wordOf (add3Image Ad Aa Ab Ac bd ba bb bc).byte (Ac + 4 * l)) j) ∧
      (∀ x, x < Ad ∨ Ad + 128 ≤ x →
        v.cu.mem.vm.mem.get x = (add3Image Ad Aa Ab Ac bd ba bb bc).byte x) := by
  refine ⟨add3_launch_ok h, ?_⟩
  have hfd := h.d.fits; have hfa := h.a.fits; have hfb := h.b.fits; have hfc := h.c.fits
  have hl : Loaded 0x11600#64 textCode (add3StateR Ad Aa Ab Ac bd ba bb bc) := add3State_loaded h
  have hlp : Loaded 0x11600#64 prologueCode (add3StateR Ad Aa Ab Ac bd ba bb bc) :=
    loaded_sub hl 0 (by decide) (by decide)
  have hlb : Loaded (bodyBase 0x11600#64) bodyCode (add3StateR Ad Aa Ab Ac bd ba bb bc) :=
    loaded_sub hl 7 (by decide) (by decide)
  have hle : Loaded (endBase 0x11600#64) endCode (add3StateR Ad Aa Ab Ac bd ba bb bc) :=
    loaded_sub hl 26 (by decide) (by decide)
  have hready := add3Wave_ready
  have hJ : MInv inp 0x11600#64 prologueCode {} (add3StateR Ad Aa Ab Ac bd ba bb bc).cu.mem.vm.layout
      (add3StateR Ad Aa Ab Ac bd ba bb bc) (s0 inp Ad Aa Ab Ac bd ba bb bc)
      (add3StateR Ad Aa Ab Ac bd ba bb bc).cu.mem.vm.mem.get :=
    ⟨rfl, rfl, ⟨hready.iss, hready.bank, hready.wm, hready.pend⟩, add3Wave_wait, add3State_idle,
      hlp, add3State_scripted, rfl⟩
  obtain ⟨hP0, hP1, hP2, hP3⟩ := s0_argPtr h inp
  have hM : (add3StateR Ad Aa Ab Ac bd ba bb bc).cu.mem.vm.mem.get =
      (add3Image Ad Aa Ab Ac bd ba bb bc).byte := funext fun x => add3State_get x
  have hd := toNat_ofNat_of_fits hfd; have ha := toNat_ofNat_of_fits hfa
  have hb := toNat_ofNat_of_fits hfb; have hc := toNat_ofNat_of_fits hfc
  have hne : ∀ k : AccessKind, k = .read ∨ k = .write → k ≠ .execute := by
    rintro k (rfl | rfl) <;> decide
  obtain ⟨v, hrun, huniq, hbytes, hframe⟩ := add3_kernel_ids hrel (fun _ => True)
    (fun _ => True) (fun _ => True) hJ (s0_pc inp) hlb hle (by decide)
    (fun l hl => by rw [s0_readCell]; exact add3Wave_v0 hl)
    (fun l hl => by rw [s0_exec]; revert l; decide)
    (by rw [s0_kernAddr]; exact ⟨by decide, fun i hi => add3State_kernarg_read hi⟩)
    (by
      rw [hP0]
      exact ⟨by simp only [hd]; omega,
        fun i hi => by simp only [hd]; exact add3State_buf_access h.d (hne _ (.inr rfl)) hi⟩)
    (fun i h1 h4 => by
      rcases (by omega : i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl
      · rw [hP1]
        exact ⟨by simp only [ha]; omega,
          fun i hi => by simp only [ha]; exact add3State_buf_access h.a (hne _ (.inl rfl)) hi⟩
      · rw [hP2]
        exact ⟨by simp only [hb]; omega,
          fun i hi => by simp only [hb]; exact add3State_buf_access h.b (hne _ (.inl rfl)) hi⟩
      · rw [hP3]
        exact ⟨by simp only [hc]; omega,
          fun i hi => by simp only [hc]; exact add3State_buf_access h.c (hne _ (.inl rfl)) hi⟩)
    (fun i hi j hj hij => by
      have := h.sep_da; have := h.sep_db; have := h.sep_dc
      have := h.sep_ab; have := h.sep_ac; have := h.sep_bc
      rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl <;>
      rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl <;>
      simp only [hP0, hP1, hP2, hP3, hd, ha, hb, hc] <;> omega)
  refine ⟨v, hrun, huniq, fun l hl j hj => ?_, fun x hx => ?_⟩
  · have := hbytes l hl j hj
    rw [hP0, hP1, hP2, hP3, hd, ha, hb, hc, hM] at this
    exact this
  · rw [hframe x (by rw [hP0, hd]; exact hx), hM]

end RjLLVM.Add3Kernel
