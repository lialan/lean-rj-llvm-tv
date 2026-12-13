-- SPDX-License-Identifier: MIT
import RjIsa.Launch
import RjLLVM.Fill.Object

/-!
# `fill_i32`: the launch inputs

`fillInputs A value buf` is the launch of `fill_i32 (ptr addrspace(1) %out, i32 %value)` that
`/home/nod/rjtv-work/gap/Run.lean` runs: the code object `fillObject`, one workgroup of 32
work-items (grid and workgroup `(32,1,1)`, one dimension), the code object at the default code
base `0x10000`, the kernarg segment at the default address `0x400000`, one buffer `buf` at `A`,
on the gfx1250 device `DeviceConfig.mi455x`.

The kernarg segment is raw: the 8 little-endian bytes of `A` (`%out`, offset 0), then the 4
little-endian bytes of `value` (offset 8). The code object's metadata asks for a 12-byte segment
(`.kernarg_segment_size` 12, `.kernarg_segment_align` 8; `RjLLVM.Fill.parse_facts`), so there is
no padding.
-/

namespace RjLLVM.Fill

open RjIsa RjIsa.Launch

/-- The kernarg address of the launch (`LaunchInputs.kernargAddress`'s default). -/
def kernargAddr : Nat := 0x400000

/-- The code base of the launch (`LaunchInputs.codeBase`'s default). -/
def codeBase : Nat := 0x10000

/-- The kernarg segment: `A` (8 bytes, little-endian), then `value` (4 bytes, little-endian). -/
def kargBytes (A : Nat) (value : BitVec 32) : ByteArray :=
  ⟨⟨[(A >>> 0).toUInt8, (A >>> 8).toUInt8, (A >>> 16).toUInt8, (A >>> 24).toUInt8,
     (A >>> 32).toUInt8, (A >>> 40).toUInt8, (A >>> 48).toUInt8, (A >>> 56).toUInt8,
     (value.toNat >>> 0).toUInt8, (value.toNat >>> 8).toUInt8, (value.toNat >>> 16).toUInt8,
     (value.toNat >>> 24).toUInt8]⟩⟩

/-- The launch: `fill_i32` with `%out = A` and `%value = value`, the output buffer `buf` at `A`. -/
def fillInputs (A : Nat) (value : BitVec 32) (buf : ByteArray) : LaunchInputs :=
  { codeObject := fillObject, kernel := "fill_i32", grid := ⟨32, 1, 1⟩,
    workgroup := ⟨32, 1, 1⟩, dims := 1, codeBase := codeBase, kernargAddress := kernargAddr,
    kernarg := .raw (kargBytes A value), buffers := [(A, buf)], device := DeviceConfig.mi455x }

theorem kargBytes_size (A : Nat) (value : BitVec 32) : (kargBytes A value).size = 12 := rfl

/-- Kernarg byte `i < 8` is byte `i` of `A`. -/
theorem byteAt_kargBytes_lo (A : Nat) (value : BitVec 32) {i : Nat} (hi : i < 8) :
    byteAt (kargBytes A value) i = (A >>> (8 * i)) % 256 := by
  rcases i with _ | _ | _ | _ | _ | _ | _ | _ | i <;> first | omega | rfl

/-- Kernarg byte `8 + j` (`j < 4`) is byte `j` of `value`. -/
theorem byteAt_kargBytes_hi (A : Nat) (value : BitVec 32) {j : Nat} (hj : j < 4) :
    byteAt (kargBytes A value) (8 + j) = (value.toNat >>> (8 * j)) % 256 := by
  rcases j with _ | _ | _ | _ | j <;> first | omega | rfl

/-- The device is the gfx1250 configuration: wave32, the mi455x XCD (2 shader engines of 16
CUs, 64 wave slots, 128-word SGPR and 1,024-register VGPR blocks, 320 KiB LDS). -/
theorem device_gfx1250 :
    DeviceConfig.mi455x.arch = .gfx1250 ∧ DeviceConfig.mi455x.waveLanes = 32 ∧
      DeviceConfig.mi455x.sgprsPerWf = 128 ∧ DeviceConfig.mi455x.vgprsPerWf = 1024 ∧
      DeviceConfig.mi455x.ldsSizeKb = 320 := by
  decide

end RjLLVM.Fill
