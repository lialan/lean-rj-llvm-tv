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
  /-- `ptr addrspace(8)`: a buffer resource (V#) of a buffer of 32 words, read and written by
  the raw buffer intrinsics. The kernarg holds the 16-byte V# (`RjLLVM.Gen.rsrcBytes`). -/
  | rsrc
  deriving DecidableEq, Repr

namespace Param

/-- The size of the parameter in the kernarg segment (AMDGPU explicit arguments). -/
def size : Param → Nat
  | .ptr => 8
  | .i32 => 4
  | .rsrc => 16

/-- The alignment of the parameter in the kernarg segment. -/
def align : Param → Nat
  | .ptr => 8
  | .i32 => 4
  | .rsrc => 16

/-- The parameter has a 32-word buffer (a global pointer or a buffer resource). -/
def isPtr : Param → Bool
  | .ptr => true
  | .i32 => false
  | .rsrc => true

def isRsrc : Param → Bool
  | .rsrc => true
  | _ => false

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

/-- The expression reads only `lane` and constants. -/
def LExpr.laneOnly : LExpr → Bool
  | .lane | .const _ => true
  | .ac _ a b | .sub a b | .shlv a b | .lshrv a b | .ashrv a b => a.laneOnly && b.laneOnly
  | .not a | .shl a _ | .lshr a _ | .ashr a _ => a.laneOnly
  | _ => false

theorem LExpr.eval_laneOnly {ρ ρ' : Env} (hl : ρ.lane = ρ'.lane) :
    ∀ {e : LExpr}, e.laneOnly = true → e.eval ρ = e.eval ρ'
  | .lane, _ => hl
  | .const _, _ => rfl
  | .ac _ a b, h | .sub a b, h | .shlv a b, h | .lshrv a b, h | .ashrv a b, h => by
    simp only [LExpr.laneOnly, Bool.and_eq_true] at h
    simp only [LExpr.eval, LExpr.eval_laneOnly hl h.1, LExpr.eval_laneOnly hl h.2]
  | .not a, h | .shl a _, h | .lshr a _, h | .ashr a _, h => by
    simp only [LExpr.laneOnly] at h
    simp only [LExpr.eval, LExpr.eval_laneOnly hl h]
  | .buf _, h | .arg _, h | .bld _ _, h => by simp [LExpr.laneOnly] at h

/-- The environment of work-item `l` with every other leaf `0`. -/
def laneOnlyEnv (l : Nat) : Env :=
  { buf := fun _ => 0, arg := fun _ => 0, lane := BitVec.ofNat 32 l }

/-- **The lane offset of an expression**: `some d` when `e` reads only `lane` and constants and
evaluates to `4 * l + d` on each work-item `l < 32`, with `d < 128` (`d` read on work-item 0). -/
def LExpr.laneOffAt (e : LExpr) (d : Nat) : Option Nat :=
  if e.laneOnly ∧ d < 128 ∧ (List.range 32).all (fun l => (e.eval (laneOnlyEnv l)).toNat == 4 * l + d)
  then some d else none

def LExpr.laneOff (e : LExpr) : Option Nat := e.laneOffAt (e.eval (laneOnlyEnv 0)).toNat

theorem LExpr.laneOff_eval {e : LExpr} {d : Nat} (h : e.laneOff = some d) {ρ : Env} {l : Nat}
    (hl : l < 32) (hρ : ρ.lane = BitVec.ofNat 32 l) :
    e.eval ρ = BitVec.ofNat 32 (4 * l + d) ∧ d < 128 := by
  unfold LExpr.laneOff LExpr.laneOffAt at h
  split at h
  · rename_i hc
    cases h
    obtain ⟨h1, h2, h3⟩ := hc
    simp only [List.all_eq_true, List.mem_range, beq_iff_eq] at h3
    refine ⟨?_, h2⟩
    rw [LExpr.eval_laneOnly (ρ' := laneOnlyEnv l) hρ h1]
    apply BitVec.eq_of_toNat_eq
    rw [h3 l hl, BitVec.toNat_ofNat]
    omega
  · cases h

/-- **The V# of a buffer resource** (gfx1250 layout, `RjIsa.Mem.Cdna5.decodeResource`), as a
128-bit number, for the 128-byte buffer at base `B < 2^57`: dword 0 the low 32 bits of `B`; dword 1
bits 32-56 of `B` (bits 25-31, `num_records[6:0]`, are 0); dword 2 `num_records >> 7 = 1`
(`num_records = 128`); dword 3 `0` (stride 0, no swizzle, `OOB_SELECT` 0, type 0). These are the
descriptor fields of the contract (`size_bytes`, `num_records`, `stride`, `flags`). -/
def rsrcVal (B : Nat) : Nat := B + 2 ^ 64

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
def isI32At (ps : List Param) (k : Nat) : Bool := (ps[k]?.map (· == .i32)).getD false

/-- Parameter `k` is a buffer resource. -/
def isRsrcAt (ps : List Param) (k : Nat) : Bool := (ps[k]?.map Param.isRsrc).getD false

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
  | .bld k c => isRsrcAt ps k && decide (c % 4 = 0) && decide (c < 128)

/-- A well-formed specification: `out` is a pointer parameter, `expr` is well formed. -/
def EWSpec.wf (sp : EWSpec) : Bool := isPtrAt sp.params sp.out && sp.expr.wf sp.params

/-- The environment of work-item `l`: `bufs b` are the words of pointer parameter `b` at the
launch, `args i` the value of `i32` parameter `i`. -/
def laneEnv (bufs : Nat → Fin 32 → BitVec 32) (args : Nat → BitVec 32) (l : Fin 32) : Env :=
  { buf := fun b => bufs b l, arg := args, lane := BitVec.ofNat 32 l.val,
    bword := fun b j => if h : j < 32 then bufs b ⟨j, h⟩ else 0 }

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
