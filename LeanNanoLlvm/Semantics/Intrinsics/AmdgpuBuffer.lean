import LeanNanoLlvm.AST.AST
import LeanNanoLlvm.AST.DataLayout
import LeanNanoLlvm.Semantics.Operations
import LeanNanoLlvm.Util.Text

/-!
# AMDGPU raw buffer intrinsics

`llvm.amdgcn.raw.ptr.buffer.load.i32` and `llvm.amdgcn.raw.ptr.buffer.store.i32` access memory
through a buffer resource (V#), a 128-bit `ptr addrspace(8)` (AMDGPUUsage, "Buffer resources").
The launch environment gives them a meaning only when `SemanticsConfig.amdgpuBuffers` is set;
the V# then has the gfx1250 layout (`AmdgpuRsrc.ofBits`).

An access of 4 bytes at byte offset `off = voffset + soffset` is in range when
`off + 4 ≤ AmdgpuRsrc.bound`. In range, it is an ordinary 4-byte access with alignment 1 through
the 64-bit pointer `base + off` with the provenance of the V# (`amdgpuBufferPtr`). Out of range,
a load returns 0 and a store does nothing. Swizzled resources and resources of a type other
than 0 are not supported (a static error).
-/

namespace LeanNanoLlvm.Semantics

open AST

/-- The fields of a buffer resource (V#), in the gfx1250 layout. -/
structure AmdgpuRsrc : Type where
  /-- The 57-bit base address. -/
  base : Nat
  /-- The size of the buffer in bytes (`num_records`). -/
  numRecords : Nat
  /-- The stride field as written in the V#. -/
  rawStride : Nat
  /-- The stride in bytes: `rawStride` scaled by 1, 4, 8 or 32 (`stride_scale`). -/
  stride : Nat
  swizzle : Bool
  oobSelect : Bool
  type : Nat
deriving Repr, DecidableEq

namespace AmdgpuRsrc

/-- The field of `len` bits at bit `lo` of the word `w`. -/
def field (w lo len : Nat) : Nat := (w >>> lo) % 2 ^ len

/-- Decode a V# given as the natural number of its 128 bits: words w0 = x[31:0],
w1 = x[63:32], w2 = x[95:64], w3 = x[127:96] (the gfx1250 `decodeResource` of `lean-rj-isa`). -/
def ofNat (x : Nat) : AmdgpuRsrc :=
  let w0 := x % 2 ^ 32
  let w1 := (x >>> 32) % 2 ^ 32
  let w2 := (x >>> 64) % 2 ^ 32
  let w3 := (x >>> 96) % 2 ^ 32
  let rawStride := field w3 12 14
  { base := field w1 0 25 * 2 ^ 32 + w0
    numRecords := (field w3 0 6 * 2 ^ 32 + w2) * 2 ^ 7 + field w1 25 7
    rawStride
    stride := rawStride * [1, 4, 8, 32].getD (field w3 26 2) 1
    swizzle := field w3 28 1 == 1
    oobSelect := field w3 29 1 == 1
    type := field w3 30 2 }

/-- Decode a 128-bit V#. -/
def ofBits (x : BitVec 128) : AmdgpuRsrc := ofNat x.toNat

/-- The V# a `ptr addrspace(8)` value holds (its address bits). -/
def ofPtr (p : Pointer) : AmdgpuRsrc := ofNat p.addr.toNat

theorem ofPtr_eq_ofBits (p : Pointer) (h : p.addrWidth = 128) :
    ofPtr p = ofBits (BitVec.ofNat 128 p.addr.toNat) := by
  have hlt : p.addr.toNat < 2 ^ 128 := h ▸ p.addr.isLt
  simp [ofPtr, ofBits, Nat.mod_eq_of_lt hlt]

/-- The number of bytes from the base that a raw access may reach: `num_records`, or with
`oob_select` the smaller of `num_records` and the stride. -/
def bound (r : AmdgpuRsrc) : Nat :=
  if r.oobSelect then min r.numRecords r.stride else r.numRecords

end AmdgpuRsrc

/-- The pointer of an in-range buffer access at byte offset `off`: the provenance of the V#
pointer `p`, at the 64-bit address `base + off`. -/
def amdgpuBufferPtr (p : Pointer) (rs : AmdgpuRsrc) (off : Nat) : Pointer :=
  { prov := p.prov, addrWidth := 64, addr := BitVec.ofNat 64 (rs.base + off) }

/-- The checks common to the buffer load and store of 4 bytes through the V# pointer `p` at
offsets `vo`, `so`: `.ok (some q)` when the access is in range (`q` is the pointer it goes
through), `.ok none` when it is out of range, a static error for an unsupported V#. -/
def amdgpuBufferAccess (p : Pointer) (vo so : BitVec 32) : Except ExecError (Option Pointer) :=
  if p.addrWidth = 128 then
    let rs := AmdgpuRsrc.ofPtr p
    if rs.type ≠ 0 ∨ rs.swizzle = true then
      .error (.staticError "AMDGPU buffer resource: only type 0, unswizzled resources are supported")
    else
      let off := vo.toNat + so.toNat
      if off + 4 ≤ rs.bound then .ok (some (amdgpuBufferPtr p rs off)) else .ok none
  else .error (.staticError "AMDGPU buffer resource: the pointer is not 128 bits wide")

/-- `llvm.amdgcn.raw.ptr.buffer.load.i32` through the V# pointer `p` at offsets `vo`, `so`:
in range, the 4-byte `i32` load with alignment 1 through `amdgpuBufferPtr` (its UB propagates;
the oracle draws `undef` bytes as an ordinary load does); out of range, 0. -/
def amdgpuBufferLoad (dl : DataLayout) (cfg : SemanticsConfig) (mem : MemoryState)
    (p : Pointer) (vo so : BitVec 32) (o : OracleState) :
    Except ExecError (RegisterValue × OracleState) :=
  match amdgpuBufferAccess p vo so with
  | .error e => .error e
  | .ok none => .ok (.bv 32 (.value 0), o)
  | .ok (some q) =>
    match mem.verifyMemAccess q 4 1 false with
    | .error e => .error e
    | .ok (mo, off) =>
      match bytesToValue dl cfg (MemoryState.readObjectBytes mo off 4) (.int 32) o with
      | (v, _, o') => .ok (v, o')

/-- `llvm.amdgcn.raw.ptr.buffer.store.i32` of the `i32` value `data` through the V# pointer `p`
at offsets `vo`, `so`: in range, the 4-byte store with alignment 1 through `amdgpuBufferPtr`
(its UB propagates; a poison `data` writes poison bytes); out of range, memory is unchanged. -/
def amdgpuBufferStore (dl : DataLayout) (cfg : SemanticsConfig) (mem : MemoryState)
    (data : RegisterValue) (p : Pointer) (vo so : BitVec 32) : Except ExecError MemoryState :=
  match amdgpuBufferAccess p vo so with
  | .error e => .error e
  | .ok none => .ok mem
  | .ok (some q) =>
    match mem.verifyMemAccess q 4 1 true with
    | .error e => .error e
    | .ok (mo, off) => .ok (mem.writeObjectBytes mo.allocId off (valueToBytes dl cfg data (.int 32)))

/-- The buffer intrinsics, when the launch environment has buffer resources
(`cfg.amdgpuBuffers`); `none` for every other call. The signatures are
`i32 (ptr addrspace(8) rsrc, i32 voffset, i32 soffset, i32 aux)` and
`void (i32 data, ptr addrspace(8) rsrc, i32 voffset, i32 soffset, i32 aux)`; `aux` (an
`immarg`) must be 0. A poison `rsrc`, `voffset` or `soffset` is UB. -/
def evalAmdgpuBuffer? (dl : DataLayout) (cfg : SemanticsConfig) (mem : MemoryState)
    (name : String) (retTy : LlvmRetType) (argVals : List RegisterValue) (o : OracleState) :
    Option (Except ExecError (RegisterValue × MemoryState × OracleState)) :=
  if strEq name "llvm.amdgcn.raw.ptr.buffer.load.i32" && cfg.amdgpuBuffers then
    some <| match retTy, argVals with
      | .ret (.int 32), [.ptr 8 r, .bv 32 vo, .bv 32 so, .bv 32 aux] =>
        match aux with
        | .value 0 =>
          match r, vo, so with
          | .value p, .value vo, .value so =>
            (amdgpuBufferLoad dl cfg mem p vo so o).map fun (v, o') => (v, mem, o')
          | _, _, _ =>
            .error (.immediateUB s!"{name}: poison resource or offset")
        | _ => .error (.staticError s!"{name}: only aux = 0 is supported")
      | _, _ => .error (.staticError
          s!"{name} expects the signature i32 (ptr addrspace(8), i32, i32, i32)")
  else if strEq name "llvm.amdgcn.raw.ptr.buffer.store.i32" && cfg.amdgpuBuffers then
    some <| match retTy, argVals with
      | .void, [.bv 32 data, .ptr 8 r, .bv 32 vo, .bv 32 so, .bv 32 aux] =>
        match aux with
        | .value 0 =>
          match r, vo, so with
          | .value p, .value vo, .value so =>
            (amdgpuBufferStore dl cfg mem (.bv 32 data) p vo so).map fun m' => (.void, m', o)
          | _, _, _ =>
            .error (.immediateUB s!"{name}: poison resource or offset")
        | _ => .error (.staticError s!"{name}: only aux = 0 is supported")
      | _, _ => .error (.staticError
          s!"{name} expects the signature void (i32, ptr addrspace(8), i32, i32, i32)")
  else none

/-! ## Facts -/

theorem amdgpuBufferStore_preserves_wf {dl cfg mem data p vo so mem'}
    (hwf : MemoryState.WellFormed mem)
    (h : amdgpuBufferStore dl cfg mem data p vo so = .ok mem') : MemoryState.WellFormed mem' := by
  unfold amdgpuBufferStore at h
  split at h
  · cases h
  · cases h; exact hwf
  · split at h
    · cases h
    · cases h; exact MemoryState.writeObjectBytes_preserves_wf hwf _ _ _

theorem evalAmdgpuBuffer?_preserves_wf {dl cfg mem name retTy argVals o res mem' o'}
    (hwf : MemoryState.WellFormed mem)
    (h : evalAmdgpuBuffer? dl cfg mem name retTy argVals o = some (.ok (res, mem', o'))) :
    MemoryState.WellFormed mem' := by
  unfold evalAmdgpuBuffer? at h
  split at h
  · injection h with h
    split at h
    · split at h
      · split at h
        · cases hl : amdgpuBufferLoad dl cfg mem _ _ _ o with
          | error e => rw [hl] at h; cases h
          | ok r => rw [hl] at h; cases h; exact hwf
        · cases h
      · cases h
    · cases h
  · split at h
    · injection h with h
      split at h
      · split at h
        · split at h
          · cases hs : amdgpuBufferStore dl cfg mem _ _ _ _ with
            | error e => rw [hs] at h; cases h
            | ok m1 => rw [hs] at h; cases h; exact amdgpuBufferStore_preserves_wf hwf hs
          · cases h
        · cases h
      · cases h
    · cases h

/-- Whether `evalAmdgpuBuffer?` recognizes a call is independent of the oracle. -/
theorem evalAmdgpuBuffer?_none_indep {dl cfg mem name retTy argVals o o'}
    (h : evalAmdgpuBuffer? dl cfg mem name retTy argVals o = none) :
    evalAmdgpuBuffer? dl cfg mem name retTy argVals o' = none := by
  unfold evalAmdgpuBuffer? at h ⊢
  split at h
  · cases h
  · rename_i h1; rw [ite_eq_right h1]
    split at h
    · cases h
    · rename_i h2; rw [ite_eq_right h2]

/-- An `i32` is 4 bytes in every data layout. -/
theorem typeStoreSize_i32 (dl : DataLayout) : dl.typeStoreSize (.int 32) = 4 := by
  simp only [DataLayout.typeStoreSize, DataLayout.typeSizeInBits, DataLayout.typeLayout]

/-- The load intrinsic runs `amdgpuBufferLoad` on defined operands and `aux = 0`. -/
theorem evalAmdgpuBuffer?_load (dl : DataLayout) (cfg : SemanticsConfig) (mem : MemoryState)
    (o : OracleState) (p : Pointer) (vo so : BitVec 32) (hcfg : cfg.amdgpuBuffers = true) :
    evalAmdgpuBuffer? dl cfg mem "llvm.amdgcn.raw.ptr.buffer.load.i32" (.ret (.int 32))
      [.ptr 8 (.value p), .bv 32 (.value vo), .bv 32 (.value so), .bv 32 (.value 0)] o =
      some ((amdgpuBufferLoad dl cfg mem p vo so o).map fun (v, o') => (v, mem, o')) := by
  unfold evalAmdgpuBuffer?
  simp (config := { decide := true }) only [hcfg, Bool.and_true, ite_true]
  rfl

/-- The store intrinsic runs `amdgpuBufferStore` on defined operands and `aux = 0`. -/
theorem evalAmdgpuBuffer?_store (dl : DataLayout) (cfg : SemanticsConfig) (mem : MemoryState)
    (o : OracleState) (data : IntW 32) (p : Pointer) (vo so : BitVec 32)
    (hcfg : cfg.amdgpuBuffers = true) :
    evalAmdgpuBuffer? dl cfg mem "llvm.amdgcn.raw.ptr.buffer.store.i32" .void
      [.bv 32 data, .ptr 8 (.value p), .bv 32 (.value vo), .bv 32 (.value so), .bv 32 (.value 0)] o =
      some ((amdgpuBufferStore dl cfg mem (.bv 32 data) p vo so).map fun m' => (.void, m', o)) := by
  unfold evalAmdgpuBuffer?
  simp (config := { decide := true }) only [hcfg, Bool.and_true, ite_true, ite_false]
  rfl

/-- The access of a supported V# (`type = 0`, unswizzled, no `oob_select`): in range when
`off + 4 ≤ num_records`. -/
theorem amdgpuBufferAccess_eq {p : Pointer} {vo so : BitVec 32} (hw : p.addrWidth = 128)
    (ht : (AmdgpuRsrc.ofPtr p).type = 0) (hs : (AmdgpuRsrc.ofPtr p).swizzle = false)
    (hob : (AmdgpuRsrc.ofPtr p).oobSelect = false) :
    amdgpuBufferAccess p vo so =
      if vo.toNat + so.toNat + 4 ≤ (AmdgpuRsrc.ofPtr p).numRecords then
        .ok (some (amdgpuBufferPtr p (AmdgpuRsrc.ofPtr p) (vo.toNat + so.toNat)))
      else .ok none := by
  unfold amdgpuBufferAccess
  simp [hw, ht, hs, AmdgpuRsrc.bound, hob]

/-- A load out of range (`off + 4 > num_records`) returns 0. -/
theorem amdgpuBufferLoad_oob {dl cfg mem o} {p : Pointer} {vo so : BitVec 32}
    (hw : p.addrWidth = 128)
    (ht : (AmdgpuRsrc.ofPtr p).type = 0) (hs : (AmdgpuRsrc.ofPtr p).swizzle = false)
    (hob : (AmdgpuRsrc.ofPtr p).oobSelect = false)
    (hr : ¬ vo.toNat + so.toNat + 4 ≤ (AmdgpuRsrc.ofPtr p).numRecords) :
    amdgpuBufferLoad dl cfg mem p vo so o = .ok (.bv 32 (.value 0), o) := by
  unfold amdgpuBufferLoad
  rw [amdgpuBufferAccess_eq hw ht hs hob, ite_eq_right hr]

/-- A load in range is the 4-byte `i32` load through `base + off`. -/
theorem amdgpuBufferLoad_inRange {dl cfg mem o} {p : Pointer} {vo so : BitVec 32}
    (hw : p.addrWidth = 128)
    (ht : (AmdgpuRsrc.ofPtr p).type = 0) (hs : (AmdgpuRsrc.ofPtr p).swizzle = false)
    (hob : (AmdgpuRsrc.ofPtr p).oobSelect = false)
    (hr : vo.toNat + so.toNat + 4 ≤ (AmdgpuRsrc.ofPtr p).numRecords) :
    amdgpuBufferLoad dl cfg mem p vo so o =
      match mem.verifyMemAccess
          { prov := p.prov, addrWidth := 64,
            addr := BitVec.ofNat 64 ((AmdgpuRsrc.ofPtr p).base + (vo.toNat + so.toNat)) }
          4 1 false with
      | .error e => .error e
      | .ok (mo, off) =>
        .ok ((bytesToValue dl cfg (MemoryState.readObjectBytes mo off 4) (.int 32) o).1,
          (bytesToValue dl cfg (MemoryState.readObjectBytes mo off 4) (.int 32) o).2.2) := by
  unfold amdgpuBufferLoad
  rw [amdgpuBufferAccess_eq hw ht hs hob, ite_eq_left hr]
  rfl

/-- A store out of range (`off + 4 > num_records`) leaves memory unchanged. -/
theorem amdgpuBufferStore_oob {dl cfg mem data} {p : Pointer} {vo so : BitVec 32}
    (hw : p.addrWidth = 128)
    (ht : (AmdgpuRsrc.ofPtr p).type = 0) (hs : (AmdgpuRsrc.ofPtr p).swizzle = false)
    (hob : (AmdgpuRsrc.ofPtr p).oobSelect = false)
    (hr : ¬ vo.toNat + so.toNat + 4 ≤ (AmdgpuRsrc.ofPtr p).numRecords) :
    amdgpuBufferStore dl cfg mem data p vo so = .ok mem := by
  unfold amdgpuBufferStore
  rw [amdgpuBufferAccess_eq hw ht hs hob, ite_eq_right hr]

/-- A store in range is the 4-byte `i32` store through `base + off`. -/
theorem amdgpuBufferStore_inRange {dl cfg mem data} {p : Pointer} {vo so : BitVec 32}
    (hw : p.addrWidth = 128)
    (ht : (AmdgpuRsrc.ofPtr p).type = 0) (hs : (AmdgpuRsrc.ofPtr p).swizzle = false)
    (hob : (AmdgpuRsrc.ofPtr p).oobSelect = false)
    (hr : vo.toNat + so.toNat + 4 ≤ (AmdgpuRsrc.ofPtr p).numRecords) :
    amdgpuBufferStore dl cfg mem data p vo so =
      match mem.verifyMemAccess
          { prov := p.prov, addrWidth := 64,
            addr := BitVec.ofNat 64 ((AmdgpuRsrc.ofPtr p).base + (vo.toNat + so.toNat)) }
          4 1 true with
      | .error e => .error e
      | .ok (mo, off) => .ok (mem.writeObjectBytes mo.allocId off (valueToBytes dl cfg data (.int 32))) := by
  unfold amdgpuBufferStore
  rw [amdgpuBufferAccess_eq hw ht hs hob, ite_eq_left hr]
  rfl

end LeanNanoLlvm.Semantics
