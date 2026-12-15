-- SPDX-License-Identifier: MIT
import RjLLVM.Gen.Vec.Norm
import RjLLVM.Gen.Vec.Examples

/-!
# Checks of the join on the reference results of `RjLLVM.Gen.Vec.Examples`

The join check `vjoinB` accepts the source and the head code of the two kernels of
llvm/llvm-project#252830, and rejects wrong targets: a wrong element, `smin` for `smax`, a
store at a wrong offset.
-/

namespace RjLLVM.Gen.Vec.NormExamples

open RjLLVM.Gen.Vec.Examples VExpr

example : vjoinB maxSrc.stores maxTgt.stores = true := by decide +kernel
example : vjoinB cvtSrc.stores cvtTgt.stores = true := by decide +kernel

/-- The join of the max kernel, as `VJoinOk`. -/
theorem max_join : VJoinOk maxSrc.params maxC.buf maxSrc.stores maxTgt.stores :=
  vjoinB_sound (by decide +kernel) _ _

/-- `smin` for `smax` in the low half of the packed target. -/
def maxTgtSmin : List VStore :=
  let v1 := zext 32 (ldN 1 8 4 2)
  let v2 := zext 32 (ldN 2 8 4 2)
  let v3 := ldN 2 8 0 4
  let v4 := ldN 1 8 0 4
  [⟨0, 8, 4, slice 0 16 (pkBin .smax v1 v2)⟩, ⟨0, 8, 0, pkBin .smin v4 v3⟩]

example : vjoinB maxSrc.stores maxTgtSmin = false := by decide +kernel

/-- Element 1 and 2 of the target swapped (`v_cvt_f32_ubyte1` of the wrong register). -/
def cvtTgtSwap : List VStore :=
  let v0 := zext 32 (ld 1 8 6)
  let v8 := ldN 1 8 0 4
  let v4 := zext 32 (ldN 1 8 4 2)
  [⟨0, 32, 16, ofElems [ucvtF32 (byte v4 0), ucvtF32 (byte v4 1), ucvtF32 (byte v0 0)]⟩,
   ⟨0, 32, 0, ofElems [ucvtF32 (byte v8 0), ucvtF32 (byte v8 2), ucvtF32 (byte v8 1),
     ucvtF32 (byte v8 3)]⟩]

example : vjoinB cvtSrc.stores cvtTgtSwap = false := by decide +kernel

/-- The high store at offset 12 instead of 16. -/
def cvtTgtOff : List VStore :=
  let v0 := zext 32 (ld 1 8 6)
  let v8 := ldN 1 8 0 4
  let v4 := zext 32 (ldN 1 8 4 2)
  [⟨0, 32, 12, ofElems [ucvtF32 (byte v4 0), ucvtF32 (byte v4 1), ucvtF32 (byte v0 0)]⟩,
   ⟨0, 32, 0, ofElems [ucvtF32 (byte v8 0), ucvtF32 (byte v8 1), ucvtF32 (byte v8 2),
     ucvtF32 (byte v8 3)]⟩]

example : vjoinB cvtSrc.stores cvtTgtOff = false := by decide +kernel

end RjLLVM.Gen.Vec.NormExamples
