-- SPDX-License-Identifier: MIT
import RjLLVM.Gen.Vec.Source.Analyze
import RjLLVM.Gen.Source.Entry

/-!
# The launch model of the source side of the vector class

As `RjLLVM.Gen.Source.Model` for the elementwise class, with the layout `bv k : VBuf` of each
buffer: pointer parameter `k` is allocation `k + 1`, a global object of `(bv k).size` bytes at
base `bases k` in address space 1, with the bytes `bytesOf bv mem k` at the launch
(`mem k n`, `n < (bv k).size`). The object of the written buffer `out` is inserted last, so a
store to it keeps the entry order of the objects.

* `VSrcBases ps bv bases`: the contract on the bases (aligned to `(bv k).align`, non-null, no
  wrap-around, disjoint);
* `vLaneCall`: the call of work-item `l` (`initCallConfig` with `laneCfg l`), from the memory
  whose `out` bytes are `b` (`vmemD`);
* `VSeqRun`: the work-items of a list run one after another, each from the memory the previous
  one left, each run its call's only behaviour (`DetHalts`);
* `VKernelSource D dl r bv`: **the source semantics of the kernel**: for every launch content
  `mem`, every `i32` argument and every order of the 32 work-items, the sequential run ends with
  the bytes `outByte r.spec.stores mem args out n` in `out` (the other buffers keep their launch
  bytes, `vmemD`).
-/

namespace RjLLVM.Gen.Vec.Source

open LeanNanoLlvm LeanNanoLlvm.AST LeanNanoLlvm.Semantics RjLLVM.LLVM
open RjLLVM.LLVM.Fill (ofBits laneCfg)
open RjLLVM.Gen.Source (argVals)

/-- **The source-side contract on the pointer bases** (module docstring). -/
structure VSrcBases (ps : List Param) (bv : Nat → VBuf) (bases : Nat → BitVec 64) : Prop where
  align : ∀ k, isPtrAt ps k = true → (bases k).toNat % (bv k).align = 0
  nonnull : ∀ k, isPtrAt ps k = true → bases k ≠ 0
  fits : ∀ k, isPtrAt ps k = true → (bases k).toNat + (bv k).size ≤ 2 ^ 64
  disjoint : ∀ j k, isPtrAt ps j = true → isPtrAt ps k = true → j ≠ k →
    (bases j).toNat + (bv j).size ≤ (bases k).toNat ∨ (bases k).toNat + (bv k).size ≤ (bases j).toNat

/-- The launch bytes of buffer `k`. -/
def bytesOf (bv : Nat → VBuf) (mem : Nat → Nat → BitVec 8) (k : Nat) : Array MemByte :=
  Array.ofFn (n := (bv k).size) fun n => ofBits (mem k n.val)

/-- The object of buffer `k` (allocation `id`) with the bytes `bs`. -/
def vbufObj (id : Nat) (B : BitVec 64) (b : VBuf) (bs : Array MemByte) : MemoryObject :=
  { allocId := id, baseAddr := B.toNat, size := b.size, align := b.align, addrSpace := 1,
    name := "", state := .alive, allocKind := .global, bytes := bs }

/-- The objects of the pointer parameters other than `out`, from parameter `k` on. -/
def vParamObjs (out : Nat) (bv : Nat → VBuf) (bases : Nat → BitVec 64)
    (bytes : Nat → Array MemByte) :
    Nat → List Param → AssocMap AllocId MemoryObject → AssocMap AllocId MemoryObject
  | _, [], m => m
  | k, .ptr :: ps, m | k, .rsrc :: ps, m =>
    vParamObjs out bv bases bytes (k + 1) ps
      (if k = out then m else m.insert (k + 1) (vbufObj (k + 1) (bases k) (bv k) (bytes k)))
  | k, .i32 :: ps, m => vParamObjs out bv bases bytes (k + 1) ps m

/-- **The memory of a work-item**: pointer parameter `k` is allocation `k + 1` with the bytes
`bytes k`; `out` is inserted last. -/
def vmemOf (ps : List Param) (out : Nat) (bv : Nat → VBuf) (bases : Nat → BitVec 64)
    (bytes : Nat → Array MemByte) : MemoryState :=
  { nextAllocId := ps.length + 1, nextAddr := 2 ^ 64 + 1,
    objects := (vParamObjs out bv bases bytes 0 ps ∅).insert (out + 1)
      (vbufObj (out + 1) (bases out) (bv out) (bytes out)) }

/-- The memory of a work-item whose `out` bytes are `b` (the other buffers hold their launch
bytes). -/
abbrev vmemD (ps : List Param) (out : Nat) (bv : Nat → VBuf) (bases : Nat → BitVec 64)
    (mem : Nat → Nat → BitVec 8) (b : Array MemByte) : MemoryState :=
  vmemOf ps out bv bases (fun k => if k = out then b else bytesOf bv mem k)

/-- **The call of work-item `l`**, from the memory whose `out` bytes are `b`. -/
def vLaneCall (D : Definition) (dl : DataLayout) (ps : List Param) (out : Nat) (bv : Nat → VBuf)
    (bases : Nat → BitVec 64) (mem : Nat → Nat → BitVec 8) (args : Nat → BitVec 32)
    (b : Array MemByte) (l : Nat) : Config :=
  initCallConfig (laneCfg l) dl (vmemD ps out bv bases mem b) ∅ ∅ D (argVals bases args 0 ps)

/-- **The work-items of the list run one after another** (module docstring). -/
inductive VSeqRun (D : Definition) (dl : DataLayout) (ps : List Param) (out : Nat)
    (bv : Nat → VBuf) (bases : Nat → BitVec 64) (mem : Nat → Nat → BitVec 8)
    (args : Nat → BitVec 32) : List Nat → Array MemByte → Array MemByte → Prop
  | nil (b : Array MemByte) : VSeqRun D dl ps out bv bases mem args [] b b
  | cons {i : Nat} {is : List Nat} {b b₁ b₂ : Array MemByte} :
      DetHalts .void (vmemD ps out bv bases mem b₁) (vLaneCall D dl ps out bv bases mem args b i) →
      VSeqRun D dl ps out bv bases mem args is b₁ b₂ →
      VSeqRun D dl ps out bv bases mem args (i :: is) b b₂

/-- **The source semantics of a kernel of the vector class** (module docstring). -/
def VKernelSource (D : Definition) (dl : DataLayout) (r : VSrc) (bv : Nat → VBuf) : Prop :=
  ∀ (bases : Nat → BitVec 64), VSrcBases r.spec.params bv bases →
    ∀ (mem : Nat → Nat → BitVec 8) (args : Nat → BitVec 32) (order : List Nat),
      order.Perm (List.range 32) →
        VSeqRun D dl r.spec.params r.out bv bases mem args order (bytesOf bv mem r.out)
          (bytesOf bv (outByte r.spec.stores mem args) r.out)

end RjLLVM.Gen.Vec.Source
