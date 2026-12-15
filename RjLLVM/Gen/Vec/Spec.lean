-- SPDX-License-Identifier: MIT
import RjLLVM.Gen.Vec.Foot

/-!
# The result of an analysis of the vector class, and its contract descriptor

* `VSpec`: what the source analysis (Track A) and the target analysis (Track B) of a vector
  kernel give: the parameters, the accesses (loads with an unused result included) and the stores
  of every work-item. The join compares `src.stores` with `tgt.stores` (`VJoinOk`); the contract
  check reads `accs`.
* `VArgDesc`, `VContractDesc`: the contract descriptor of the vector class: for each parameter its
  kind, its permission, and for a buffer its size in bytes (`size_bytes`), the alignment of its
  base (`align`) and the bytes between two work-items (`stride`). The fixed part (gfx1250,
  mi455x, wave32, one workgroup of 32 work-items, no overlap with the code, the kernarg page and
  the other buffers) is `VLaunchContract`.
* `VContractDesc.accsOk c accs`: the accesses pass `footOk` for the layout of `c`, `permOk` for
  its permissions, and every access to a buffer has the buffer's stride.
* `canonSize accs k`: the canonical `size_bytes` of buffer `k`: 32 strides, or more if an access
  of work-item 31 ends past them.
-/

namespace RjLLVM.Gen.Vec

open RjLLVM.Gen.Source (AccKind Perm)

/-- The result of an analysis of a vector kernel (module docstring). -/
structure VSpec where
  params : List Param
  /-- Every access of every work-item, in program order. -/
  accs : List VAcc
  /-- The stores of every work-item, in program order. -/
  stores : List VStore
  deriving DecidableEq, Repr

/-- The stores are well formed and are accesses of the list. -/
def VSpec.storesOk (sp : VSpec) : Bool :=
  sp.stores.all fun s => s.wf sp.params && sp.accs.contains s.acc

/-- Every byte leaf `ld p s o` of a stored value is a byte of a read access of `p` with stride
`s` at work-item 0. With `footOk`, a leaf then reads a byte inside its buffer (where the entry
assumption fixes `mem`) and outside the windows of the other work-items' writes. -/
def VSpec.leavesOk (sp : VSpec) : Bool :=
  sp.stores.all fun st => st.val.lds.all fun (p, s, o) =>
    sp.accs.any fun a => a.param == p && a.kind == .read && a.stride == s &&
      decide (a.off ≤ o) && decide (o < a.off + a.size)

/-- One parameter of the contract descriptor of the vector class. `size`, `align`, `stride`
are 0 for a scalar. -/
structure VArgDesc where
  kind : Param
  access : Option Perm
  size : Nat
  align : Nat
  stride : Nat
  deriving DecidableEq, Repr

/-- The contract descriptor of the vector class (module docstring). -/
structure VContractDesc where
  kernel : String
  args : List VArgDesc
  deriving DecidableEq, Repr

namespace VContractDesc

def params (c : VContractDesc) : List Param := c.args.map VArgDesc.kind

/-- The layout of buffer `k` (`⟨0, 1⟩` past the list). -/
def buf (c : VContractDesc) (k : Nat) : VBuf :=
  match c.args[k]? with
  | some a => ⟨a.size, a.align⟩
  | none => ⟨0, 1⟩

/-- The permission of buffer `k` (`unused` for a scalar or past the list). -/
def perm (c : VContractDesc) (k : Nat) : Perm :=
  ((c.args[k]?).bind (·.access)).getD .unused

/-- The stride of buffer `k`. -/
def stride (c : VContractDesc) (k : Nat) : Nat := ((c.args[k]?).map (·.stride)).getD 0

/-- **The accesses fit the contract** (module docstring). -/
def accsOk (c : VContractDesc) (accs : List VAcc) : Bool :=
  footOk c.params c.buf accs && permOk c.perm accs && accs.all fun a => a.stride == c.stride a.param

end VContractDesc

/-- The canonical `size_bytes` of buffer `k` (module docstring). -/
def canonSize (accs : List VAcc) (k : Nat) : Nat :=
  accs.foldl (fun m a => if a.param = k then max m (max (32 * a.stride)
    (a.stride * 31 + a.off + a.size)) else m) 0

/-- The canonical stride of buffer `k`: the stride of its first access (0 if none). -/
def canonStride (accs : List VAcc) (k : Nat) : Nat :=
  ((accs.find? (·.param = k)).map (·.stride)).getD 0

/-- The smallest permission that allows every access of `accs` to buffer `k`. -/
def canonPerm (accs : List VAcc) (k : Nat) : Perm :=
  match accs.any (fun a => a.param = k && a.kind = .read),
      accs.any (fun a => a.param = k && a.kind = .write) with
  | true, true => .readWrite
  | true, false => .read
  | false, true => .write
  | false, false => .unused

/-- **The canonical descriptor** of the kernel `name` with the analysis result `sp` and the
alignment `align k` of each buffer (from the IR: the largest `align` of an access, Track A). -/
def VContractDesc.ofSpec (name : String) (sp : VSpec) (align : Nat → Nat) : VContractDesc where
  kernel := name
  args := sp.params.zipIdx.map fun (p, k) =>
    if p.isPtr then
      { kind := p, access := some (canonPerm sp.accs k), size := canonSize sp.accs k,
        align := align k, stride := canonStride sp.accs k }
    else { kind := p, access := none, size := 0, align := 0, stride := 0 }

end RjLLVM.Gen.Vec
