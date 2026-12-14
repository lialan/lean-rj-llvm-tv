-- SPDX-License-Identifier: MIT
import RjLLVM.Gen.LExpr

/-!
# Elementwise `i32` kernels: the shared specification

The generated certificates (`rjtv gen`) cover one class of kernels, the *elementwise* `i32`
kernels: one workgroup of 32 work-items; the parameters are global pointers (`ptr addrspace(1)`)
and `i32` scalars; work-item `l` reads word `l` of some pointer parameters and some scalars,
computes one 32-bit integer value and stores it as word `l` of one pointer parameter, `out`.

`EWSpec` is that description: the parameter list, the index of `out`, and the value `expr` as an
`LExpr`, where

* `buf b` is word `l` (little-endian, at byte offset `4 l`) of pointer parameter `b`, as it is
  at the launch (every buffer is read before the work-item's only store, and no two work-items
  write the same word, so no work-item sees another's store);
* `arg i` is the value of `i32` parameter `i`;
* `lane` is `l`.

The source side proves that the LLVM function computes `expr` (`srcAnalyze`), the target side
that the machine code computes some `LExpr` `eT` (`tgtAnalyze`); the join checks
`LExpr.norm expr = LExpr.norm eT` by evaluation (`LExpr.eval_eq_of_norm_eq`).

Every buffer is 128 bytes (32 words); the contract (`EWContract`, in the certificates) makes
the buffers 4-byte aligned, non-null, pairwise disjoint and disjoint from the code and the
kernarg segment.
-/

namespace RjLLVM.Gen

/-- A kernel parameter. -/
inductive Param where
  /-- `ptr addrspace(1)`: a buffer of 32 words. -/
  | ptr
  /-- `i32`: a scalar. -/
  | i32
  deriving DecidableEq, Repr

namespace Param

/-- The size of the parameter in the kernarg segment (AMDGPU explicit arguments). -/
def size : Param → Nat
  | .ptr => 8
  | .i32 => 4

/-- The alignment of the parameter in the kernarg segment. -/
def align : Param → Nat
  | .ptr => 8
  | .i32 => 4

def isPtr : Param → Bool
  | .ptr => true
  | .i32 => false

end Param

/-- `n` rounded up to a multiple of `a > 0`. -/
def alignUp (n a : Nat) : Nat := (n + a - 1) / a * a

/-- The kernarg offsets of the parameters, from offset `start`. -/
def kargOffsetsFrom : Nat → List Param → List Nat
  | _, [] => []
  | o, p :: ps => alignUp o p.align :: kargOffsetsFrom (alignUp o p.align + p.size) ps

/-- The kernarg offsets of the parameters (each at its natural alignment, in order). -/
def kargOffsets (ps : List Param) : List Nat := kargOffsetsFrom 0 ps

/-- The end of the explicit kernarg bytes. -/
def kargEndFrom : Nat → List Param → Nat
  | o, [] => o
  | o, p :: ps => kargEndFrom (alignUp o p.align + p.size) ps

def kargSize (ps : List Param) : Nat := kargEndFrom 0 ps

example : kargOffsets [.ptr, .i32] = [0, 8] := rfl
example : kargSize [.ptr, .i32] = 12 := rfl
example : kargOffsets [.ptr, .ptr, .ptr, .ptr] = [0, 8, 16, 24] := rfl
example : kargSize [.ptr, .ptr, .ptr, .ptr] = 32 := rfl

/-- An elementwise kernel. -/
structure EWSpec where
  params : List Param
  /-- The index of the output pointer parameter. -/
  out : Nat
  /-- The value work-item `l` stores at word `l` of `out`. -/
  expr : LExpr
  deriving DecidableEq, Repr

/-- Parameter `k` is a pointer. -/
def isPtrAt (ps : List Param) (k : Nat) : Bool := (ps[k]?.map Param.isPtr).getD false

/-- Parameter `k` is an `i32`. -/
def isI32At (ps : List Param) (k : Nat) : Bool := (ps[k]?.map (!·.isPtr)).getD false

/-- Every leaf of the expression names a parameter of the right kind; shift amounts are
below 32. -/
def LExpr.wf (ps : List Param) : LExpr → Bool
  | .buf b => isPtrAt ps b
  | .arg i => isI32At ps i
  | .lane => true
  | .const v => decide (v < 2 ^ 32)
  | .ac _ a b => a.wf ps && b.wf ps
  | .sub a b => a.wf ps && b.wf ps
  | .not a => a.wf ps
  | .shl a k => a.wf ps && decide (k < 32)
  | .lshr a k => a.wf ps && decide (k < 32)
  | .ashr a k => a.wf ps && decide (k < 32)
  | .shlv a b => a.wf ps && b.wf ps
  | .lshrv a b => a.wf ps && b.wf ps
  | .ashrv a b => a.wf ps && b.wf ps

/-- A well-formed specification: `out` is a pointer parameter, `expr` is well formed. -/
def EWSpec.wf (sp : EWSpec) : Bool := isPtrAt sp.params sp.out && sp.expr.wf sp.params

/-- The environment of work-item `l`: `bufs b` are the words of pointer parameter `b` at the
launch, `args i` the value of `i32` parameter `i`. -/
def laneEnv (bufs : Nat → Fin 32 → BitVec 32) (args : Nat → BitVec 32) (l : Fin 32) : Env :=
  { buf := fun b => bufs b l, arg := args, lane := BitVec.ofNat 32 l.val }

/-- The words of `out` after the kernel. -/
def outWords (sp : EWSpec) (bufs : Nat → Fin 32 → BitVec 32) (args : Nat → BitVec 32) :
    Fin 32 → BitVec 32 :=
  fun l => sp.expr.eval (laneEnv bufs args l)

/-- `fill_i32`: `out[i] = value` (parameters `out`, `value`). -/
def fillSpec : EWSpec := { params := [.ptr, .i32], out := 0, expr := .arg 1 }

/-- `add3_i32`: `d[i] = (b[i] + a[i]) + c[i]` (parameters `d`, `a`, `b`, `c`), the IR's order. -/
def add3Spec : EWSpec :=
  { params := [.ptr, .ptr, .ptr, .ptr], out := 0,
    expr := .ac .add (.ac .add (.buf 2) (.buf 1)) (.buf 3) }

example : fillSpec.wf = true := rfl
example : add3Spec.wf = true := rfl

end RjLLVM.Gen
