-- SPDX-License-Identifier: MIT
import RjLLVM.Gen.Vec.Spec

/-!
# The two kernels of llvm/llvm-project#252830 in the vector model

Hand-written results of the analyses for the two kernels, the reference that Track A (source) and
Track B (target) must reproduce. They are checks of the model, not proofs about the kernels.

* `t_max_i16_v_test_imax_sge_v3i16` (parameters `out`, `aptr`, `bptr`): `maxSrc` is the IR
  (`load <3 x i16>` at `8 * tid`, `llvm.smax.v3i16`, `store <3 x i16>` at `8 * tid`); `maxTgt` is
  the `O3-sdag` head code (`global_load_u16 … offset:4`, `global_load_b32`, `v_pk_max_i16`,
  `global_store_b16 … offset:4`, `global_store_b32`).
* `t_cvt_f32_ubyte_load_v7i8_to_v7f32` (parameters `out`, `in`): `cvtSrc` is the adapted IR that
  stores `<7 x float>` at `out + 32 * tid`; `cvtTgt` is the head code with the store address
  `32 * tid` (`global_load_u8 … offset:6`, `global_load_b32`, `global_load_u16 … offset:4`,
  `v_cvt_f32_ubyte0..3`, `global_store_b96 … offset:16`, `global_store_b128`). `cvtRacy` is the
  exact IR of the PR: the store has no lane index (stride 0), and `footOk` rejects it.

The checks: the footprints pass the canonical contract (`accsOk`), the racy store does not, and on
sample buffer contents the source and the target stores give the same bytes (`outByte`).
-/

namespace RjLLVM.Gen.Vec.Examples

open VExpr

/-! ## `t_max_i16_v_test_imax_sge_v3i16` -/

/-- Element `i` of the `<3 x i16>` at `8 * lane` of buffer `p`. -/
def e16 (p i : Nat) : VExpr := ldN p 8 (2 * i) 2

def maxSrc : VSpec where
  params := [.ptr, .ptr, .ptr]
  accs := [⟨1, .read, 8, 0, 6⟩, ⟨2, .read, 8, 0, 6⟩, ⟨0, .write, 8, 0, 6⟩]
  stores := [⟨0, 8, 0, ofElems ((List.range 3).map fun i => bin .smax (e16 1 i) (e16 2 i))⟩]

/-- The head code: `v1 = a[4:5]`, `v2 = b[4:5]` (`global_load_u16`, zero-extended), `v3 = b[0:3]`,
`v4 = a[0:3]` (`global_load_b32`); `v1 = pk_max(v1, v2)`, `v2 = pk_max(v4, v3)`;
`global_store_b16 v1` at offset 4, `global_store_b32 v2` at offset 0. -/
def maxTgt : VSpec :=
  let v1 := zext 32 (ldN 1 8 4 2)
  let v2 := zext 32 (ldN 2 8 4 2)
  let v3 := ldN 2 8 0 4
  let v4 := ldN 1 8 0 4
  { params := [.ptr, .ptr, .ptr]
    accs := [⟨1, .read, 8, 4, 2⟩, ⟨2, .read, 8, 4, 2⟩, ⟨2, .read, 8, 0, 4⟩, ⟨1, .read, 8, 0, 4⟩,
      ⟨0, .write, 8, 4, 2⟩, ⟨0, .write, 8, 0, 4⟩]
    stores := [⟨0, 8, 4, slice 0 16 (pkBin .smax v1 v2)⟩, ⟨0, 8, 0, pkBin .smax v4 v3⟩] }

def maxC : VContractDesc := VContractDesc.ofSpec "t_max_i16_v_test_imax_sge_v3i16" maxSrc
  fun _ => 4

example : maxC.args.map (·.size) = [256, 256, 256] := by decide +kernel
example : maxSrc.storesOk = true := by decide +kernel
example : maxTgt.storesOk = true := by decide +kernel
example : maxSrc.leavesOk = true := by decide +kernel
example : maxTgt.leavesOk = true := by decide +kernel
example : maxC.accsOk maxSrc.accs = true := by decide +kernel
example : maxC.accsOk maxTgt.accs = true := by decide +kernel

/-- Sample buffer contents: every byte value occurs, signs mixed. -/
def sample (p n : Nat) : BitVec 8 := BitVec.ofNat 8 (p * 37 + n * 91 + 5)

/-- On the sample, the source and the head code write the same bytes in every buffer. -/
example : (List.range 3).all (fun k => (List.range 256).all fun n =>
    outByte maxSrc.stores sample (fun _ => 0) k n == outByte maxTgt.stores sample (fun _ => 0) k n)
    = true := by decide +kernel

/-! ## `t_cvt_f32_ubyte_load_v7i8_to_v7f32` -/

/-- The seven floats of the `<7 x i8>` at `8 * lane` of `in`. -/
def floats : VExpr := ofElems ((List.range 7).map fun i => ucvtF32 (ld 1 8 i))

/-- The adapted IR: the store at `out + 32 * tid`. -/
def cvtSrc : VSpec where
  params := [.ptr, .ptr]
  accs := [⟨1, .read, 8, 0, 7⟩, ⟨0, .write, 32, 0, 28⟩]
  stores := [⟨0, 32, 0, floats⟩]

/-- The IR of the PR: the store at `out`, the same 28 bytes for every work-item. -/
def cvtRacy : VSpec where
  params := [.ptr, .ptr]
  accs := [⟨1, .read, 8, 0, 7⟩, ⟨0, .write, 0, 0, 28⟩]
  stores := [⟨0, 0, 0, floats⟩]

/-- The head code with the store address `32 * tid`: `v0 = in[6]` (`global_load_u8`),
`v8 = in[0:3]`, `v4 = in[4:5]` (`global_load_u16`); `v_cvt_f32_ubyteN`; `v[4:6]` at offset 16
(`global_store_b96`), `v[0:3]` at offset 0 (`global_store_b128`). -/
def cvtTgt : VSpec :=
  let v0 := zext 32 (ld 1 8 6)
  let v8 := ldN 1 8 0 4
  let v4 := zext 32 (ldN 1 8 4 2)
  { params := [.ptr, .ptr]
    accs := [⟨1, .read, 8, 6, 1⟩, ⟨1, .read, 8, 0, 4⟩, ⟨1, .read, 8, 4, 2⟩,
      ⟨0, .write, 32, 16, 12⟩, ⟨0, .write, 32, 0, 16⟩]
    stores := [
      ⟨0, 32, 16, ofElems [ucvtF32 (byte v4 0), ucvtF32 (byte v4 1), ucvtF32 (byte v0 0)]⟩,
      ⟨0, 32, 0, ofElems [ucvtF32 (byte v8 0), ucvtF32 (byte v8 1), ucvtF32 (byte v8 2),
        ucvtF32 (byte v8 3)]⟩] }

def cvtC : VContractDesc := VContractDesc.ofSpec "t_cvt_f32_ubyte_load_v7i8_to_v7f32" cvtSrc
  fun k => if k = 0 then 16 else 1

example : cvtC.args.map (·.size) = [1024, 256] := by decide +kernel
example : cvtSrc.storesOk = true := by decide +kernel
example : cvtTgt.storesOk = true := by decide +kernel
example : cvtSrc.leavesOk = true := by decide +kernel
example : cvtTgt.leavesOk = true := by decide +kernel
example : cvtC.accsOk cvtSrc.accs = true := by decide +kernel
example : cvtC.accsOk cvtTgt.accs = true := by decide +kernel

/-- **The racy kernel is outside the class**: for every buffer layout, its write is not
windowed (stride 0), so `footOk` is false. -/
theorem racy_rejected (bv : Nat → VBuf) : footOk cvtRacy.params bv cvtRacy.accs = false := by
  simp [footOk, cvtRacy, written, VAcc.windowed]

/-- On the sample, the adapted source and the head code write the same bytes of the first four
work-items' windows of `out`. -/
example : (List.range 128).all (fun n =>
    outByte cvtSrc.stores sample (fun _ => 0) 0 n == outByte cvtTgt.stores sample (fun _ => 0) 0 n)
    = true := by decide +kernel

end RjLLVM.Gen.Vec.Examples
