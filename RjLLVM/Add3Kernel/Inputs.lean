-- SPDX-License-Identifier: MIT
import RjIsa.Launch
import RjLLVM.Add3Kernel.Object
import RjLLVM.Add3Kernel.Hsaco
import RjLLVM.Tactic

/-!
# `add3_i32`: the launch inputs

`add3Inputs Ad Aa Ab Ac bd ba bb bc` is the launch of
`add3_i32 (ptr addrspace(1) %d, ptr addrspace(1) %a, ptr addrspace(1) %b, ptr addrspace(1) %c)`:
the code object `add3Object`, one workgroup of 32 work-items (grid and workgroup `(32,1,1)`, one
dimension), the code object at the default code base `0x10000`, the kernarg segment at the
default address `0x400000`, four buffers in argument order (`bd` at `Ad`, `ba` at `Aa`, `bb` at
`Ab`, `bc` at `Ac`), on the gfx1250 device `DeviceConfig.mi455x`.

The kernarg segment is raw: the 8 little-endian bytes of `Ad` (`%d`, offset 0), `Aa` (`%a`,
offset 8), `Ab` (`%b`, offset 16) and `Ac` (`%c`, offset 24). The code object's metadata asks for
a 32-byte segment (`.kernarg_segment_size` 32, `.kernarg_segment_align` 8;
`RjLLVM.Add3Kernel.parse_facts`), so there is no padding.

`add3Hsaco_eq`: the constant `add3Hsaco` (`scripts/gen_hsaco.py`) is `add3Object`.
-/

namespace RjLLVM.Add3Kernel

open RjIsa RjIsa.Launch

/-- The kernarg address of the launch (`LaunchInputs.kernargAddress`'s default). -/
def kernargAddr : Nat := 0x400000

/-- The code base of the launch (`LaunchInputs.codeBase`'s default). -/
def codeBase : Nat := 0x10000

/-- The kernarg segment: `Ad`, `Aa`, `Ab`, `Ac`, 8 little-endian bytes each. -/
def kargBytes (Ad Aa Ab Ac : Nat) : ByteArray :=
  ⟨⟨[(Ad >>> 0).toUInt8, (Ad >>> 8).toUInt8, (Ad >>> 16).toUInt8, (Ad >>> 24).toUInt8,
     (Ad >>> 32).toUInt8, (Ad >>> 40).toUInt8, (Ad >>> 48).toUInt8, (Ad >>> 56).toUInt8,
     (Aa >>> 0).toUInt8, (Aa >>> 8).toUInt8, (Aa >>> 16).toUInt8, (Aa >>> 24).toUInt8,
     (Aa >>> 32).toUInt8, (Aa >>> 40).toUInt8, (Aa >>> 48).toUInt8, (Aa >>> 56).toUInt8,
     (Ab >>> 0).toUInt8, (Ab >>> 8).toUInt8, (Ab >>> 16).toUInt8, (Ab >>> 24).toUInt8,
     (Ab >>> 32).toUInt8, (Ab >>> 40).toUInt8, (Ab >>> 48).toUInt8, (Ab >>> 56).toUInt8,
     (Ac >>> 0).toUInt8, (Ac >>> 8).toUInt8, (Ac >>> 16).toUInt8, (Ac >>> 24).toUInt8,
     (Ac >>> 32).toUInt8, (Ac >>> 40).toUInt8, (Ac >>> 48).toUInt8, (Ac >>> 56).toUInt8]⟩⟩

/-- The buffers, in argument order. -/
def add3Buffers (Ad Aa Ab Ac : Nat) (bd ba bb bc : ByteArray) : List (Nat × ByteArray) :=
  [(Ad, bd), (Aa, ba), (Ab, bb), (Ac, bc)]

/-- The launch: `add3_i32` with `%d = Ad`, `%a = Aa`, `%b = Ab`, `%c = Ac`, the buffer `bX` at
`AX`. -/
def add3Inputs (Ad Aa Ab Ac : Nat) (bd ba bb bc : ByteArray) : LaunchInputs :=
  { codeObject := add3Object, kernel := "add3_i32", grid := ⟨32, 1, 1⟩,
    workgroup := ⟨32, 1, 1⟩, dims := 1, codeBase := codeBase, kernargAddress := kernargAddr,
    kernarg := .raw (kargBytes Ad Aa Ab Ac), buffers := add3Buffers Ad Aa Ab Ac bd ba bb bc,
    device := DeviceConfig.mi455x }

theorem kargBytes_size (Ad Aa Ab Ac : Nat) : (kargBytes Ad Aa Ab Ac).size = 32 := rfl

/-- Kernarg byte `i < 8` is byte `i` of `Ad`. -/
theorem byteAt_kargBytes_d (Ad Aa Ab Ac : Nat) {i : Nat} (hi : i < 8) :
    byteAt (kargBytes Ad Aa Ab Ac) i = (Ad >>> (8 * i)) % 256 := by
  rcases i with _ | _ | _ | _ | _ | _ | _ | _ | i <;> first | omega | rfl

/-- Kernarg byte `8 + i` (`i < 8`) is byte `i` of `Aa`. -/
theorem byteAt_kargBytes_a (Ad Aa Ab Ac : Nat) {i : Nat} (hi : i < 8) :
    byteAt (kargBytes Ad Aa Ab Ac) (8 + i) = (Aa >>> (8 * i)) % 256 := by
  rcases i with _ | _ | _ | _ | _ | _ | _ | _ | i <;> first | omega | rfl

/-- Kernarg byte `16 + i` (`i < 8`) is byte `i` of `Ab`. -/
theorem byteAt_kargBytes_b (Ad Aa Ab Ac : Nat) {i : Nat} (hi : i < 8) :
    byteAt (kargBytes Ad Aa Ab Ac) (16 + i) = (Ab >>> (8 * i)) % 256 := by
  rcases i with _ | _ | _ | _ | _ | _ | _ | _ | i <;> first | omega | rfl

/-- Kernarg byte `24 + i` (`i < 8`) is byte `i` of `Ac`. -/
theorem byteAt_kargBytes_c (Ad Aa Ab Ac : Nat) {i : Nat} (hi : i < 8) :
    byteAt (kargBytes Ad Aa Ab Ac) (24 + i) = (Ac >>> (8 * i)) % 256 := by
  rcases i with _ | _ | _ | _ | _ | _ | _ | _ | i <;> first | omega | rfl

/-- The device is the gfx1250 configuration: wave32, the mi455x XCD (2 shader engines of 16
CUs, 64 wave slots, 128-word SGPR and 1,024-register VGPR blocks, 320 KiB LDS). -/
theorem device_gfx1250 :
    DeviceConfig.mi455x.arch = .gfx1250 ∧ DeviceConfig.mi455x.waveLanes = 32 ∧
      DeviceConfig.mi455x.sgprsPerWf = 128 ∧ DeviceConfig.mi455x.vgprsPerWf = 1024 ∧
      DeviceConfig.mi455x.ldsSizeKb = 320 := by
  decide

theorem add3Object_size : add3Object.size = 3560 := by decide +kernel

/-- The code object constant of `scripts/gen_hsaco.py` is the object the launch loads. -/
theorem add3Hsaco_eq : add3Hsaco = add3Object := by
  apply ByteArray.ext
  kernel_rfl

end RjLLVM.Add3Kernel
