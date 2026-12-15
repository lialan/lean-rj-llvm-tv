-- SPDX-License-Identifier: MIT
import RjLLVM.Gen.Target.Prog
import RjLLVM.Gen.Vec.Expr

/-!
# The vector class, target side: the shared definitions of the step facts

The machine-level step facts of the vector class (`RjLLVM.Gen.Vec.Target.MemLoad`,
`MemStore`, `Alu`) and the analysis (`RjLLVM.Gen.Vec.Target.Prog`, `Analyze`, `Sound`) meet in
these definitions:

* `leBytes g x n`, `ldVal g x sz`: the little-endian value of the `sz` bytes of `g` at `x`,
  zero-extended to 32 bits (the VGPR value of `global_load_u8` (`sz = 1`), `global_load_u16`
  (`sz = 2`) and `global_load_b32` (`sz = 4`));
* `vloadW g E a D sz`: the VGPR writes of such a load into `v[D]`, lane `l` of `E` at `a l`;
* `pkMaxLane`: the lane function of `v_pk_max_i16` without modifiers (`VBin.f .smax` on each
  16-bit half);
* `cvtU16Lane`: the lane function of `v_cvt_u32_u16_e32 vD, vS.l` (the low 16 bits,
  zero-extended);
* `f32Byte N`: the lane function of `v_cvt_f32_ubyteN_e32` under the body's MODE (`bodyMode`):
  the binary32 bits of byte `N` of the source (`f32OfNat`);
* `InstOkM`: `InstOk` on the waves whose MODE register is `m` (an instruction whose lane
  function reads MODE).
-/

set_option maxRecDepth 100000

namespace RjLLVM.Gen.Vec.Target

open RjIsa RjIsa.Machine RjIsa.Exec RjIsa.Logic RjIsa.Logic.Cdna5 RjIsa.Logic.Cdna5.Auto
open RjIsa.Logic.Examples.Cdna5 (Ready)

set_option warn.classDefReducibility false
attribute [local instance high] RjLLVM.ISA.fillRegs
set_option hygiene false in
local notation "cfg" => @WaveConfig.gfx1250R RjLLVM.ISA.fillRegs

/-! ## Sub-dword and dword loads -/

/-- The little-endian value of the `n` bytes of `g` from `x`. -/
def leBytes (g : Nat → BitVec 8) (x : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => leBytes g x n + (g (x + n)).toNat * 2 ^ (8 * n)

/-- The VGPR value of a load of `sz ≤ 4` bytes at `x`: the bytes, zero-extended. -/
def ldVal (g : Nat → BitVec 8) (x sz : Nat) : BitVec 32 := BitVec.ofNat 32 (leBytes g x sz)

/-- The VGPR writes of a per-lane load of `sz` bytes into `v[D]`: lane `l` of `E` gets `ldVal`
of the bytes `g` at `a l`. -/
def vloadW (g : Nat → BitVec 8) (E : BitVec 64) (a : Nat → Nat) (D sz : Nat) :
    List Operand.Write :=
  RjIsa.Logic.Examples.Cdna5.vWrites D E (fun l => ldVal g (a l) sz) (List.range 32)

/-! ## The lane functions of the VALU operations -/

/-- `v_pk_max_i16` without modifiers: the signed maximum of each 16-bit half (as `VBin.f .smax`:
`x` when `y ≤ₛ x`). -/
def pkMaxLane (x y : BitVec 32) : BitVec 32 :=
  VBin.f .smax (x.extractLsb' 16 16) (y.extractLsb' 16 16) ++
    VBin.f .smax (x.extractLsb' 0 16) (y.extractLsb' 0 16)

/-- `v_cvt_u32_u16_e32 vD, vS.l`: the low 16 bits, zero-extended. -/
def cvtU16Lane (x : BitVec 32) : BitVec 32 := (x.extractLsb' 0 16).setWidth 32

/-- The MODE register in the body of a kernel: `0xF0` at the launch, bit 25 set by the
prologue's `s_setreg_imm32_b32 hwreg(HW_REG_WAVE_MODE, 25, 1), 1`
(`RjLLVM.Fill.prologueWave_mode_of_ready`). -/
def bodyMode : BitVec 32 := 0x020000F0#32

/-- `v_cvt_f32_ubyteN_e32` under `bodyMode`: the binary32 bits of byte `N` of the source. -/
def f32Byte (N : Nat) (x : BitVec 32) : BitVec 32 :=
  BitVec.ofNat 32 (f32OfNat (x.toNat / 2 ^ (8 * N) % 256))

/-! ## Instructions that read MODE -/

/-- `InstOk` on the `Ready` waves whose MODE is `m`. -/
def InstOkM (b : BitVec 64) (code : Array (BitVec 32)) (k n : Nat)
    (W : WaveState cfg → List Operand.Write) (m : BitVec 32) : Prop :=
  k < code.size ∧ ∀ s : WaveState cfg, Ready s → s.mode = m →
    s.pc = b + BitVec.ofNat 64 (4 * k) →
    PlainW (W s) ∧ (aluMachine cfg).step b code s = .next (issuePost s (W s) n)

/-- An instruction that is `InstOk` is `InstOkM` for every MODE. -/
theorem InstOk.m {b : BitVec 64} {code : Array (BitVec 32)} {k n : Nat}
    {W : WaveState cfg → List Operand.Write} (h : InstOk b code k n W) (m : BitVec 32) :
    InstOkM b code k n W m :=
  ⟨h.1, fun s hr _ hpc => h.2 s hr hpc⟩

end RjLLVM.Gen.Vec.Target
