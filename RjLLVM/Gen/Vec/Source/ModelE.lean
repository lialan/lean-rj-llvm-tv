-- SPDX-License-Identifier: MIT
import RjLLVM.Gen.Vec.Source.Model
import RjLLVM.LLVM.Projection

/-!
# The launch model of the vector class in the full module

`vLaneCall` (`RjLLVM.Gen.Vec.Source.Model`) runs a work-item with empty function and declaration
tables and the memory `vmemOf` (buffer `k` at allocation `k + 1`, no other object). This module
states the same semantics for any function tables that `envOk` accepts and any layout of the
buffers in a memory that can hold other objects, as `RjLLVM.LLVM.Projection` does for the
elementwise class:

* `VLayout ps out bv bases`: buffer `k` is the object `vbufObj (ι k + 1) (bases k) (bv k)
  (bytes k)` of the memory `M bytes` (`get`); a write to the object of `out` changes only the
  bytes of `out` (`write`); no object is inaccessible (`inacc`). These are the facts the run of
  a work-item uses: `get` for the provenance of the pointer arguments, the `getelementptr`s and
  the accesses, `write` for the store, `inacc` for `verifyMemAccess` and the attributes of the
  pointer arguments;
* `VLayoutsWf ps out bv Lf`: for every contract on the bases, every memory of the layout is well
  formed;
* `vCallE fns decls L`: the call of work-item `l` with the tables `fns`, `decls` and the layout
  `L`; `VSeqRunE`: the work-items of a list one after another;
* `VKernelSourceE D dl r bv`: **the source semantics of the kernel in the full module**: for
  every tables that `envOk` accepts and every family of well-formed layouts, the statement of
  `VKernelSource`.
-/

namespace RjLLVM.Gen.Vec.Source

open LeanNanoLlvm LeanNanoLlvm.AST LeanNanoLlvm.Semantics RjLLVM.LLVM
open RjLLVM.LLVM.Fill (wrBytes laneCfg)
open RjLLVM.LLVM.Projection (argValsI)

/-- **A layout of the buffers** (module docstring). -/
structure VLayout (ps : List Param) (out : Nat) (bv : Nat → VBuf) (bases : Nat → BitVec 64) where
  ι : Nat → Nat
  M : (Nat → Array MemByte) → MemoryState
  get : ∀ bytes k, isPtrAt ps k = true →
    (M bytes).objects.get? (ι k + 1) = some (vbufObj (ι k + 1) (bases k) (bv k) (bytes k))
  write : ∀ bytes off nb, (M bytes).writeObjectBytes (ι out + 1) off nb =
    M (fun k => if k = out then wrBytes (bytes out) off nb else bytes k)
  inacc : ∀ bytes, (M bytes).inaccessible = []

/-- Every memory of the layouts is well formed, for every contract on the bases. -/
def VLayoutsWf (ps : List Param) (out : Nat) (bv : Nat → VBuf)
    (Lf : (bases : Nat → BitVec 64) → VLayout ps out bv bases) : Prop :=
  ∀ bases, VSrcBases ps bv bases → ∀ bytes, ((Lf bases).M bytes).WellFormed

/-- The memory of a work-item in layout `L` whose `out` bytes are `b` (the other buffers hold
their launch bytes). -/
abbrev vmemE {ps : List Param} {out : Nat} {bv : Nat → VBuf} {bases : Nat → BitVec 64}
    (L : VLayout ps out bv bases) (mem : Nat → Nat → BitVec 8) (b : Array MemByte) :
    MemoryState :=
  L.M (fun k => if k = out then b else bytesOf bv mem k)

/-- **The call of work-item `l`** with the tables `fns`, `decls` and the layout `L`, from the
memory whose `out` bytes are `b`. -/
def vCallE (fns : AssocMap FunctionId Definition) (decls : AssocMap FunctionId Declaration)
    {ps : List Param} {out : Nat} {bv : Nat → VBuf} {bases : Nat → BitVec 64}
    (L : VLayout ps out bv bases) (D : Definition) (dl : DataLayout)
    (mem : Nat → Nat → BitVec 8) (args : Nat → BitVec 32) (b : Array MemByte) (l : Nat) : Config :=
  initCallConfig (laneCfg l) dl (vmemE L mem b) fns decls D (argValsI L.ι bases args 0 ps)

/-- **The work-items of the list run one after another** with the tables `fns`, `decls` and the
layout `L`, each from the memory the previous one left, each run its call's only behaviour. -/
inductive VSeqRunE (fns : AssocMap FunctionId Definition) (decls : AssocMap FunctionId Declaration)
    {ps : List Param} {out : Nat} {bv : Nat → VBuf} {bases : Nat → BitVec 64}
    (L : VLayout ps out bv bases) (D : Definition) (dl : DataLayout)
    (mem : Nat → Nat → BitVec 8) (args : Nat → BitVec 32) :
    List Nat → Array MemByte → Array MemByte → Prop
  | nil (b : Array MemByte) : VSeqRunE fns decls L D dl mem args [] b b
  | cons {i : Nat} {is : List Nat} {b b₁ b₂ : Array MemByte} :
      DetHalts .void (vmemE L mem b₁) (vCallE fns decls L D dl mem args b i) →
      VSeqRunE fns decls L D dl mem args is b₁ b₂ →
      VSeqRunE fns decls L D dl mem args (i :: is) b b₂

/-- **The source semantics of a kernel of the vector class in the full module** (module
docstring). -/
def VKernelSourceE (D : Definition) (dl : DataLayout) (r : VSrc) (bv : Nat → VBuf) : Prop :=
  ∀ (fns : AssocMap FunctionId Definition) (decls : AssocMap FunctionId Declaration),
    RjLLVM.CheckedModule.envOk fns decls = true →
    ∀ (Lf : (bases : Nat → BitVec 64) → VLayout r.spec.params r.out bv bases),
      VLayoutsWf r.spec.params r.out bv Lf →
      ∀ (bases : Nat → BitVec 64), VSrcBases r.spec.params bv bases →
        ∀ (mem : Nat → Nat → BitVec 8) (args : Nat → BitVec 32) (order : List Nat),
          order.Perm (List.range 32) →
            VSeqRunE fns decls (Lf bases) D dl mem args order (bytesOf bv mem r.out)
              (bytesOf bv (outByte r.spec.stores mem args) r.out)

end RjLLVM.Gen.Vec.Source
