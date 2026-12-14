import LeanNanoLlvm.Semantics

/-! AMDGPU raw buffer intrinsics (`SemanticsConfig.amdgpuBuffers`) on a concrete memory: a V#
over an 8-byte object with `num_records = 16`, so offsets 0..4 are in range and in the object,
offsets 5..12 are in range but (partly) outside the object (UB), and offsets from 13 on are out of
range (a load returns 0, a store does nothing). -/

open LeanNanoLlvm
open AST
open Semantics

namespace AmdgpuBufferTest

private def cfg : SemanticsConfig := { SemanticsConfig.modern with amdgpuBuffers := true }

private def alloc : MemoryObject × MemoryState :=
  match MemoryState.empty.allocate .default64LE cfg 8 4 "buf" 1 .zeroed .heap with
  | .ok r => r
  | .error _ => (MemoryObject.mk 0 0 0 1 0 "" .freed .heap false #[], default)

private def mem0 : MemoryState := alloc.2

/-- The V# words: w0/w1[24:0] the base, w1[31:25] = 16 and w2 = w3 = 0 (`num_records = 16`,
type 0, no swizzle, no `oob_select`). -/
private def vsharp : Nat := alloc.1.baseAddr + ((16 <<< 25) <<< 32)

private def rsrc : Pointer :=
  { prov := .concrete alloc.1.allocId, addrWidth := 128, addr := BitVec.ofNat 128 vsharp }

#guard (AmdgpuRsrc.ofPtr rsrc).base == alloc.1.baseAddr
#guard (AmdgpuRsrc.ofPtr rsrc).numRecords == 16
#guard (AmdgpuRsrc.ofPtr rsrc).type == 0 && !(AmdgpuRsrc.ofPtr rsrc).swizzle

private def load (c : SemanticsConfig) (mem : MemoryState) (vo : Nat) :=
  evalNonAllocIntrinsicExec? .default64LE c mem "llvm.amdgcn.raw.ptr.buffer.load.i32"
    (.ret (.int 32)) {} [.ptr 8 (.value rsrc), .bv 32 (.value (BitVec.ofNat 32 vo)),
      .bv 32 (.value 0), .bv 32 (.value 0)] {}

private def store (c : SemanticsConfig) (mem : MemoryState) (x : BitVec 32) (vo : Nat) :=
  evalNonAllocIntrinsicExec? .default64LE c mem "llvm.amdgcn.raw.ptr.buffer.store.i32" .void {}
    [.bv 32 (.value x), .ptr 8 (.value rsrc), .bv 32 (.value (BitVec.ofNat 32 vo)),
      .bv 32 (.value 0), .bv 32 (.value 0)] {}

private def loadedI32? : Option (Except ExecError (RegisterValue × MemoryState × OracleState)) →
    Option (BitVec 32)
  | some (.ok (.bv 32 (.value v), _, _)) => some v
  | _ => none

private def isUB : Option (Except ExecError (RegisterValue × MemoryState × OracleState)) → Bool
  | some (.error (.immediateUB _)) => true
  | _ => false

private def isStaticError :
    Option (Except ExecError (RegisterValue × MemoryState × OracleState)) → Bool
  | some (.error (.staticError _)) => true
  | _ => false

/-- The memory after a store (the empty memory when it fails). -/
private def after : Option (Except ExecError (RegisterValue × MemoryState × OracleState)) →
    MemoryState
  | some (.ok (_, m, _)) => m
  | _ => default

-- a load in range reads the (zeroed) object; out of range it returns 0
#guard loadedI32? (load cfg mem0 4) == some 0
#guard loadedI32? (load cfg mem0 13) == some 0
-- in range but outside the object: UB, as for an ordinary load
#guard isUB (load cfg mem0 8)
-- a store in range writes the object; a load reads it back (little-endian bytes)
private def mem1 : MemoryState := after (store cfg mem0 0x12345678#32 4)
#guard loadedI32? (load cfg mem1 4) == some 0x12345678#32
#guard loadedI32? (load cfg mem1 2) == some 0x56780000#32
-- a store out of range does nothing; in range outside the object it is UB
#guard loadedI32? (load cfg (after (store cfg mem1 0xFFFFFFFF#32 13)) 4) == some 0x12345678#32
#guard isUB (store cfg mem1 0xFFFFFFFF#32 6)
-- `aux ≠ 0` and a wrong signature are static errors; poison offsets are UB
#guard isStaticError (evalNonAllocIntrinsicExec? .default64LE cfg mem0
  "llvm.amdgcn.raw.ptr.buffer.load.i32" (.ret (.int 32)) {} [.ptr 8 (.value rsrc),
    .bv 32 (.value 0), .bv 32 (.value 0), .bv 32 (.value 1)] {})
#guard isStaticError (evalNonAllocIntrinsicExec? .default64LE cfg mem0
  "llvm.amdgcn.raw.ptr.buffer.load.i32" (.ret (.int 64)) {} [.ptr 8 (.value rsrc),
    .bv 32 (.value 0), .bv 32 (.value 0), .bv 32 (.value 0)] {})
#guard isUB (evalNonAllocIntrinsicExec? .default64LE cfg mem0
  "llvm.amdgcn.raw.ptr.buffer.load.i32" (.ret (.int 32)) {} [.ptr 8 (.value rsrc),
    .bv 32 .poison, .bv 32 (.value 0), .bv 32 (.value 0)] {})
-- without buffer resources in the launch environment, the intrinsics are not recognized
#guard (load .modern mem0 4).isNone
#guard (store .modern mem0 0 4).isNone

-- the dispatch lemma and the characterization lemmas apply to this V#
example : (AmdgpuRsrc.ofPtr rsrc).numRecords = 16 := by decide +kernel
example (mem : MemoryState) (o : OracleState) :
    amdgpuBufferLoad .default64LE cfg mem rsrc 13#32 0#32 o = .ok (.bv 32 (.value 0), o) :=
  amdgpuBufferLoad_oob rfl (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

end AmdgpuBufferTest
