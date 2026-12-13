-- SPDX-License-Identifier: MIT
import RjLLVM.LLVM.Definedness
import RjLLVM.LLVM.Text

/-!
# `add3`: source summaries

Two sources:

* `planSrc`: the function of the ADD3 corpus case, `(a + b) + c` without flags, under the
  default DataLayout;
* `fixtureSrc`: `fixtures/add3_fn/input.ll`, the same function after `opt -O3` for gfx1250, the
  IR `llc` compiled for `fixtures/add3_fn` (opt commuted the first add: `(b + a) + c`).

For every three argument values and every well-formed memory, the call halts silently with the
modular sum and leaves the memory unchanged, and that is its only behaviour (`DetHalts`).
-/

namespace RjLLVM.LLVM.Add3

open LeanNanoLlvm LeanNanoLlvm.Semantics

def planSrc : String := "define i32 @add3(i32 %a, i32 %b, i32 %c) {
entry:
  %x = add i32 %a, %b
  %y = add i32 %x, %c
  ret i32 %y
}
"

def planDef : AST.Definition := ll_def_of% planSrc "add3"

/-- The call of the corpus function with three `i32` values. -/
def planCall (a b c : BitVec 32) (m : MemoryState) : Config :=
  initCallConfig .modern .default64LE m ∅ ∅ planDef
    [.bv 32 (.value a), .bv 32 (.value b), .bv 32 (.value c)]

theorem planCall_detOk (a b c : BitVec 32) (m : MemoryState) :
    DetOk 3 (planCall a b c m) (.bv 32 (.value (a + b + c))) m := by
  det_ok

theorem planCall_wf {a b c : BitVec 32} {m : MemoryState} (hm : m.WellFormed) :
    Config.WellFormed (planCall a b c m) := by
  show MemoryState.WellFormed m
  exact hm

/-- **Source summary** (corpus function). -/
theorem plan_summary (a b c : BitVec 32) {m : MemoryState} (hm : m.WellFormed) :
    DetHalts (.bv 32 (.value (a + b + c))) m (planCall a b c m) :=
  (planCall_detOk a b c m).detHalts (planCall_wf hm)

def fixtureSrc : String := "; ModuleID = 'source.ll'
source_filename = \"source.ll\"
target datalayout = \"e-p:64:64-p1:64:64-p2:32:32-p3:32:32-p4:64:64-p5:32:32-p6:32:32-p7:160:256:256:32-p8:128:128:128:48-p9:192:256:256:32-i64:64-v16:16-v24:32-v32:32-v48:64-v96:128-v192:256-v256:256-v512:512-v1024:1024-v2048:2048-n32:64-S32-A5-G1-ni:7:8:9\"
target triple = \"amdgcn-amd-amdhsa\"

; Function Attrs: mustprogress nofree norecurse nosync nounwind willreturn memory(none)
define i32 @add3(i32 %a, i32 %b, i32 %c) local_unnamed_addr #0 {
entry:
  %x = add i32 %b, %a
  %y = add i32 %x, %c
  ret i32 %y
}

attributes #0 = { mustprogress nofree norecurse nosync nounwind willreturn memory(none) \"amdgpu-no-cluster-id-x\" \"amdgpu-no-cluster-id-y\" \"amdgpu-no-cluster-id-z\" \"amdgpu-no-completion-action\" \"amdgpu-no-default-queue\" \"amdgpu-no-dispatch-id\" \"amdgpu-no-dispatch-ptr\" \"amdgpu-no-flat-scratch-init\" \"amdgpu-no-heap-ptr\" \"amdgpu-no-hostcall-ptr\" \"amdgpu-no-implicitarg-ptr\" \"amdgpu-no-lds-dma\" \"amdgpu-no-lds-kernel-id\" \"amdgpu-no-multigrid-sync-arg\" \"amdgpu-no-queue-ptr\" \"amdgpu-no-workgroup-id-x\" \"amdgpu-no-workgroup-id-y\" \"amdgpu-no-workgroup-id-z\" \"amdgpu-no-workitem-id-x\" \"amdgpu-no-workitem-id-y\" \"amdgpu-no-workitem-id-z\" \"amdgpu-no-wwm\" \"target-cpu\"=\"gfx1250\" \"target-features\"=\"+wavefrontsize32\" }
"

def fixtureDef : AST.Definition := ll_def_of% fixtureSrc "add3"

def fixtureDl : AST.DataLayout := ll_dl_of% fixtureSrc

def fixtureCall (a b c : BitVec 32) (m : MemoryState) : Config :=
  initCallConfig .modern fixtureDl m ∅ ∅ fixtureDef
    [.bv 32 (.value a), .bv 32 (.value b), .bv 32 (.value c)]

theorem fixtureCall_detOk (a b c : BitVec 32) (m : MemoryState) :
    DetOk 3 (fixtureCall a b c m) (.bv 32 (.value (b + a + c))) m := by
  det_ok

/-- **Source summary** (the `opt -O3` fixture). -/
theorem fixture_summary (a b c : BitVec 32) {m : MemoryState} (hm : m.WellFormed) :
    DetHalts (.bv 32 (.value (b + a + c))) m (fixtureCall a b c m) :=
  (fixtureCall_detOk a b c m).detHalts (by show MemoryState.WellFormed m; exact hm)

end RjLLVM.LLVM.Add3
