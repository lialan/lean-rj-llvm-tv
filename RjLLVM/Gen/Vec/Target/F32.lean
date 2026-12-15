-- SPDX-License-Identifier: MIT
import RjLLVM.Gen.Vec.Target.Defs

/-!
# The vector class, target side: `v_cvt_f32_ubyteN` is `f32OfNat` under the body's MODE

`v_cvt_f32_ubyteN_e32` (classes 307-310) reads MODE: its body
(`RjIsa.Exec.Gen.Cdna5.Vfp.vCvtF32Ubyte0Vop1`, ...) computes the flags of the rj-arith entry
`rj_arith_v_cvt_f32_ubyteN_w32_gfx12` from the IEEE bit and the FP32 denormal field
(`ubyteFlags`). The entry runs `RjArith.Amdgpu.Conversion.cvtByteW32 .gfx12 (.ubyte N)`.

* `exactF32_byte`: the exact binary32 encoding that lean-rj-arith rounds a byte to
  (`exactF32 false v 0`, `RjArith.Float.Convert.round .f32 {}`) is `f32OfNat v` for every
  `v < 256`. The kernel evaluates the 256 cases (`decide +kernel`).
* `byteLane_eq`: lane `i` of the conversion without OMOD and CLAMP (modifier word 0) is
  `f32Byte N`.
* `cvtByteW32_bodyMode`: under the flags of `bodyMode` and the modifier word 0, the entry's kernel
  succeeds and writes `f32Byte N` of the source on the EXEC lanes, for every `N < 4`.

The conversion does not read the rounding or denormal controls (the byte value is exact), so the
result is the same under every MODE that passes the entry's flag validation.
-/

set_option maxRecDepth 100000

namespace RjLLVM.Gen.Vec.Target

open RjIsa RjArith RjArith.Amdgpu.Conversion
open RjIsa.Glue.Vfp (modeIeee modeDenormF32)
open RjLLVM.Gen.Vec (f32OfNat)

set_option warn.classDefReducibility false
attribute [local instance high] RjLLVM.ISA.fillRegs
set_option hygiene false in
local notation "cfg" => @WaveConfig.gfx1250R RjLLVM.ISA.fillRegs

/-- The flags `v_cvt_f32_ubyteN_e32` hands its entry under MODE `gmode` (the generated body's
computation, `RjIsa.Exec.Gen.Cdna5.Vfp.vCvtF32Ubyte0Vop1`). -/
def ubyteFlags (gmode : BitVec 32) : BitVec 64 :=
  let flags : BitVec 64 := (cfg).arithmeticFlags
  let flags : BitVec 64 := if modeIeee gmode then flags ||| fpIeeeMode else flags
  if (modeDenormF32 gmode &&& (2 : BitVec 64)) == 0 then flags ||| fpFlushOutputDenormals
  else flags

/-- Under `bodyMode` (IEEE off, FP32 denormals kept) the flags are the CU flags. -/
theorem ubyteFlags_bodyMode : ubyteFlags bodyMode = 0x70000#64 := by decide

/-- **The exact binary32 encoding of a byte.** lean-rj-arith's `exactF32 false v 0` (the round
of `v * 2 ^ 0` to binary32) is `f32OfNat v`, for each of the 256 byte values. -/
theorem exactF32_byte : ∀ v : Fin 256, exactF32 false v.val 0 = BitVec.ofNat 32 (f32OfNat v.val) := by
  decide +kernel

/-- Without OMOD and CLAMP the output modifiers keep the value. -/
theorem aluOutput_zero (x : BitVec 32) : Amdgpu.aluOutput x 0 = x := rfl

/-- Byte `N` of `x` as `byteCore` selects it. -/
theorem byte_toNat (N : Nat) (x : BitVec 32) :
    ((x >>> (8 * N)) &&& 0xff).toNat = x.toNat / 2 ^ (8 * N) % 256 := by
  rw [BitVec.toNat_and, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
    show BitVec.toNat (255 : BitVec 32) = 2 ^ 8 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]

/-- Lane `i` of the byte conversion without OMOD and CLAMP is `f32Byte N`. -/
theorem byteLane_eq (N : Nat) (x : BitVec 32) :
    Amdgpu.aluOutput (exactF32 false ((x >>> (8 * N)) &&& 0xff).toNat 0) 0 = f32Byte N x := by
  rw [aluOutput_zero, byte_toNat, f32Byte]
  exact exactF32_byte ⟨_, Nat.mod_lt _ (by decide)⟩

/-- **`v_cvt_f32_ubyteN` under the body's MODE.** With the flags of `bodyMode` and the modifier
word 0, `cvtByteW32 .gfx12 (.ubyte N)` (the kernel of `rj_arith_v_cvt_f32_ubyteN_w32_gfx12`)
succeeds and writes `f32Byte N` of the source on the EXEC lanes (none on an empty EXEC). -/
theorem cvtByteW32_bodyMode (N : Nat) (exec : BitVec 32) (d a : Vgpr 32) :
    cvtByteW32 .gfx12 (.ubyte N) (ubyteFlags bodyMode) 0 exec d a =
      .ok ⟨#v[Vgpr.mapExec exec d fun i => f32Byte N a[i]], exec⟩ := by
  rw [ubyteFlags_bodyMode]
  simp only [cvtByteW32, entryByte, byteGfx12W32, byteW32, pure_bind]
  rw [show resolveAndValidate 0x70000#64 semStrict = .ok 0x20000#64 from rfl]
  simp only [bind, Except.bind]
  rw [Dpp.dispatch_noDpp _ _ _ _ (by decide)]
  unfold byteCore
  rw [show validate 0x20000#64 ((0 : BitVec 64) &&& ~~~(aluOmodMask ||| aluClamp))
      (fpRoundMask ||| fpIeeeMode ||| fpFlushInputDenormals ||| fpFlushOutputDenormals) = .ok ()
      from rfl]
  by_cases he : exec = 0
  · subst he
    simp only [Result.unchanged, beq_self_eq_true, ↓reduceIte, Vgpr.mapExec_zero]
    rfl
  · simp only [bind, Except.bind, he, beq_iff_eq, ↓reduceIte, byteLane_eq]
    exact rfl

end RjLLVM.Gen.Vec.Target
