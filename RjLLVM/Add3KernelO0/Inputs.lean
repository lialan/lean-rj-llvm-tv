-- SPDX-License-Identifier: MIT
import RjIsa.Launch
import RjLLVM.Add3Kernel.Inputs
import RjLLVM.Add3KernelO0.Object
import RjLLVM.Add3KernelO0.Hsaco
import RjLLVM.Tactic

/-!
# `add3_i32` at `-O0`: the launch inputs

`add3Inputs Ad Aa Ab Ac bd ba bb bc` is the launch of the `-O0` code object of
`add3_i32 (ptr addrspace(1) %d, ptr addrspace(1) %a, ptr addrspace(1) %b, ptr addrspace(1) %c)`:
it is `RjLLVM.Add3Kernel.add3Inputs` (the `-O3` launch) with the code object `add3Object` of
`fixtures/add3_i32_O0/kernel.hsaco` (`add3Inputs_eq`). The kernarg bytes (`kargBytes`), the
buffers (`add3Buffers`), the code base and the kernarg address are those of
`RjLLVM.Add3Kernel.Inputs`: they do not depend on the code object. The `-O0` metadata also asks
for a 32-byte kernarg segment aligned to 8 (`RjLLVM.Add3KernelO0.parse_facts`).

`add3Hsaco_eq`: the constant `add3Hsaco` (`scripts/gen_hsaco.py add3_i32_O0`) is `add3Object`.
-/

namespace RjLLVM.Add3KernelO0

open RjIsa RjIsa.Launch
open RjLLVM.Add3Kernel (kernargAddr codeBase kargBytes add3Buffers)

/-- The launch of the `-O0` code object: `add3_i32` with `%d = Ad`, `%a = Aa`, `%b = Ab`,
`%c = Ac`, the buffer `bX` at `AX`. -/
def add3Inputs (Ad Aa Ab Ac : Nat) (bd ba bb bc : ByteArray) : LaunchInputs :=
  { codeObject := add3Object, kernel := "add3_i32", grid := ⟨32, 1, 1⟩,
    workgroup := ⟨32, 1, 1⟩, dims := 1, codeBase := codeBase, kernargAddress := kernargAddr,
    kernarg := .raw (kargBytes Ad Aa Ab Ac), buffers := add3Buffers Ad Aa Ab Ac bd ba bb bc,
    device := DeviceConfig.mi455x }

/-- The `-O0` launch is the `-O3` launch with the other code object. -/
theorem add3Inputs_eq (Ad Aa Ab Ac : Nat) (bd ba bb bc : ByteArray) :
    add3Inputs Ad Aa Ab Ac bd ba bb bc =
      { RjLLVM.Add3Kernel.add3Inputs Ad Aa Ab Ac bd ba bb bc with codeObject := add3Object } :=
  rfl

theorem add3Object_size : add3Object.size = 3688 := by decide +kernel

/-- The code object constant of `scripts/gen_hsaco.py` is the object the launch loads. -/
theorem add3Hsaco_eq : add3Hsaco = add3Object := by
  apply ByteArray.ext
  kernel_rfl

end RjLLVM.Add3KernelO0
