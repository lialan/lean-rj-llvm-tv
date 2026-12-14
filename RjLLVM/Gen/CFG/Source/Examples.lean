-- SPDX-License-Identifier: MIT
import RjLLVM.Gen.CFG.Source
import RjLLVM.Gen.Source.Examples

/-!
# The source side of kernels with control flow: the fixtures

For each fixture, the per-kernel part of a certificate's source side, in the template of
`RjLLVM.Gen.Source.Examples`:

```
def K_src : String := "…"                      -- the text of input.ll, byte for byte
def K_def : Definition := ll_def_of% K_src "K"
def K_dl : DataLayout := ll_dl_of% K_src
def K_spec : CFSpec :=
  …                                             -- what cfSrcAnalyze gives
theorem K_source : CFKernelSource K_def K_dl K_spec :=
  fun _ hB bufs args order hperm => cf_kernel_source (by decide) hB bufs args order hperm
```

The only per-kernel proof is `by decide` for `cfSrcAnalyze K_def K_dl = some K_spec`.

* `ifelse_i32`: a diamond; the entry block compares the work-item id with 16
  (`icmp samesign ult`, accepted: both operands are non-negative), the two arms load from `a` and
  `b`, the join block selects the arm's value with a `phi` and stores it.
* `select_i32`: one block with `icmp slt` and `select`.

At the end: the straight-line kernels are accepted with a `leaf` value, and programs outside the
class give `none` (a loop, a path without a store, two paths that store to different
parameters, `samesign` on operands of unknown sign).
-/

namespace RjLLVM.Gen.CFG.Examples

open LeanNanoLlvm.AST RjLLVM.Gen RjLLVM.Gen.CFG

/-! ## `ifelse_i32` (`fixtures/ifelse_i32/input.ll`) -/

def ifelse_i32_src : String := "; ModuleID = 'source.ll'
source_filename = \"source.ll\"
target datalayout = \"e-p:64:64-p1:64:64-p2:32:32-p3:32:32-p4:64:64-p5:32:32-p6:32:32-p7:160:256:256:32-p8:128:128:128:48-p9:192:256:256:32-i64:64-v16:16-v24:32-v32:32-v48:64-v96:128-v192:256-v256:256-v512:512-v1024:1024-v2048:2048-n32:64-S32-A5-G1-ni:7:8:9\"
target triple = \"amdgcn-amd-amdhsa\"

; Function Attrs: mustprogress nocallback nofree nosync nounwind speculatable willreturn memory(none)
declare noundef range(i32 0, 1024) i32 @llvm.amdgcn.workitem.id.x() #0

; Function Attrs: mustprogress nofree norecurse nosync nounwind willreturn memory(argmem: readwrite)
define amdgpu_kernel void @ifelse_i32(ptr addrspace(1) noalias nofree writeonly captures(none) %out, ptr addrspace(1) noalias readonly captures(none) %a, ptr addrspace(1) noalias readonly captures(none) %b) local_unnamed_addr #1 {
entry:
  %i = tail call i32 @llvm.amdgcn.workitem.id.x()
  %c = icmp samesign ult i32 %i, 16
  %0 = zext nneg i32 %i to i64
  br i1 %c, label %then, label %else

then:                                             ; preds = %entry
  %pa = getelementptr [4 x i8], ptr addrspace(1) %a, i64 %0
  %va = load i32, ptr addrspace(1) %pa, align 4
  %s = xor i32 %va, 7
  br label %end

else:                                             ; preds = %entry
  %pb = getelementptr [4 x i8], ptr addrspace(1) %b, i64 %0
  %vb = load i32, ptr addrspace(1) %pb, align 4
  %sh = shl i32 %vb, 2
  %d = or i32 %sh, %i
  br label %end

end:                                              ; preds = %else, %then
  %storemerge = phi i32 [ %d, %else ], [ %s, %then ]
  %po = getelementptr [4 x i8], ptr addrspace(1) %out, i64 %0
  store i32 %storemerge, ptr addrspace(1) %po, align 4
  ret void
}

attributes #0 = { mustprogress nocallback nofree nosync nounwind speculatable willreturn memory(none) \"target-cpu\"=\"gfx1250\" \"target-features\"=\"+wavefrontsize32\" }
attributes #1 = { mustprogress nofree norecurse nosync nounwind willreturn memory(argmem: readwrite) \"amdgpu-no-cluster-id-x\" \"amdgpu-no-cluster-id-y\" \"amdgpu-no-cluster-id-z\" \"amdgpu-no-completion-action\" \"amdgpu-no-default-queue\" \"amdgpu-no-dispatch-id\" \"amdgpu-no-dispatch-ptr\" \"amdgpu-no-flat-scratch-init\" \"amdgpu-no-heap-ptr\" \"amdgpu-no-hostcall-ptr\" \"amdgpu-no-implicitarg-ptr\" \"amdgpu-no-lds-dma\" \"amdgpu-no-lds-kernel-id\" \"amdgpu-no-multigrid-sync-arg\" \"amdgpu-no-queue-ptr\" \"amdgpu-no-workgroup-id-x\" \"amdgpu-no-workgroup-id-y\" \"amdgpu-no-workgroup-id-z\" \"amdgpu-no-workitem-id-y\" \"amdgpu-no-workitem-id-z\" \"amdgpu-no-wwm\" \"target-cpu\"=\"gfx1250\" \"target-features\"=\"+wavefrontsize32\" }
"
def ifelse_i32_def : Definition := ll_def_of% ifelse_i32_src "ifelse_i32"
def ifelse_i32_dl : DataLayout := ll_dl_of% ifelse_i32_src
def ifelse_i32_spec : CFSpec :=
  { params := [.ptr, .ptr, .ptr], out := 0,
    val := .ite (.cmp .ult .lane (.const 16))
      (.leaf (.ac .xor (.buf 1) (.const 7)))
      (.leaf (.ac .or (.shl (.buf 2) 2) .lane)) }
theorem ifelse_i32_source : CFKernelSource ifelse_i32_def ifelse_i32_dl ifelse_i32_spec :=
  fun _ hB bufs args order hperm => cf_kernel_source (by decide) hB bufs args order hperm

/-! ## `select_i32` (`fixtures/select_i32/input.ll`) -/

def select_i32_src : String := "; ModuleID = 'source.ll'
source_filename = \"source.ll\"
target datalayout = \"e-p:64:64-p1:64:64-p2:32:32-p3:32:32-p4:64:64-p5:32:32-p6:32:32-p7:160:256:256:32-p8:128:128:128:48-p9:192:256:256:32-i64:64-v16:16-v24:32-v32:32-v48:64-v96:128-v192:256-v256:256-v512:512-v1024:1024-v2048:2048-n32:64-S32-A5-G1-ni:7:8:9\"
target triple = \"amdgcn-amd-amdhsa\"

; Function Attrs: mustprogress nocallback nofree nosync nounwind speculatable willreturn memory(none)
declare noundef range(i32 0, 1024) i32 @llvm.amdgcn.workitem.id.x() #0

; Function Attrs: mustprogress nofree norecurse nosync nounwind willreturn memory(argmem: readwrite)
define amdgpu_kernel void @select_i32(ptr addrspace(1) noalias nofree writeonly captures(none) %out, ptr addrspace(1) noalias readonly captures(none) %a, ptr addrspace(1) noalias readonly captures(none) %b) local_unnamed_addr #1 {
entry:
  %i = tail call i32 @llvm.amdgcn.workitem.id.x()
  %0 = zext nneg i32 %i to i64
  %pa = getelementptr [4 x i8], ptr addrspace(1) %a, i64 %0
  %pb = getelementptr [4 x i8], ptr addrspace(1) %b, i64 %0
  %va = load i32, ptr addrspace(1) %pa, align 4
  %vb = load i32, ptr addrspace(1) %pb, align 4
  %c = icmp slt i32 %va, %vb
  %y = select i1 %c, i32 %vb, i32 %i
  %po = getelementptr [4 x i8], ptr addrspace(1) %out, i64 %0
  store i32 %y, ptr addrspace(1) %po, align 4
  ret void
}

attributes #0 = { mustprogress nocallback nofree nosync nounwind speculatable willreturn memory(none) \"target-cpu\"=\"gfx1250\" \"target-features\"=\"+wavefrontsize32\" }
attributes #1 = { mustprogress nofree norecurse nosync nounwind willreturn memory(argmem: readwrite) \"amdgpu-no-cluster-id-x\" \"amdgpu-no-cluster-id-y\" \"amdgpu-no-cluster-id-z\" \"amdgpu-no-completion-action\" \"amdgpu-no-default-queue\" \"amdgpu-no-dispatch-id\" \"amdgpu-no-dispatch-ptr\" \"amdgpu-no-flat-scratch-init\" \"amdgpu-no-heap-ptr\" \"amdgpu-no-hostcall-ptr\" \"amdgpu-no-implicitarg-ptr\" \"amdgpu-no-lds-dma\" \"amdgpu-no-lds-kernel-id\" \"amdgpu-no-multigrid-sync-arg\" \"amdgpu-no-queue-ptr\" \"amdgpu-no-workgroup-id-x\" \"amdgpu-no-workgroup-id-y\" \"amdgpu-no-workgroup-id-z\" \"amdgpu-no-workitem-id-y\" \"amdgpu-no-workitem-id-z\" \"amdgpu-no-wwm\" \"target-cpu\"=\"gfx1250\" \"target-features\"=\"+wavefrontsize32\" }
"
def select_i32_def : Definition := ll_def_of% select_i32_src "select_i32"
def select_i32_dl : DataLayout := ll_dl_of% select_i32_src
def select_i32_spec : CFSpec :=
  { params := [.ptr, .ptr, .ptr], out := 0,
    val := .ite (.cmp .slt (.buf 1) (.buf 2)) (.leaf (.buf 2)) (.leaf .lane) }
theorem select_i32_source : CFKernelSource select_i32_def select_i32_dl select_i32_spec :=
  fun _ hB bufs args order hperm => cf_kernel_source (by decide) hB bufs args order hperm

/-! ## The straight-line kernels -/

example : cfSrcAnalyze Source.Examples.add3_i32_def Source.Examples.add3_i32_dl =
    some ⟨add3Spec.params, add3Spec.out, .leaf add3Spec.expr⟩ := by decide

example : cfSrcAnalyze Source.Examples.fill_i32_def Source.Examples.fill_i32_dl =
    some ⟨fillSpec.params, fillSpec.out, .leaf fillSpec.expr⟩ := by decide

/-! ## Programs outside the class -/

/-- A loop: the block `loop` branches back to itself; every path that stays in the loop runs out
of fuel. -/
def loop_src : String := "target datalayout = \"e-p:64:64-p1:64:64-p2:32:32-p3:32:32-p4:64:64-p5:32:32-p6:32:32-p7:160:256:256:32-p8:128:128:128:48-p9:192:256:256:32-i64:64-v16:16-v24:32-v32:32-v48:64-v96:128-v192:256-v256:256-v512:512-v1024:1024-v2048:2048-n32:64-S32-A5-G1-ni:7:8:9\"
target triple = \"amdgcn-amd-amdhsa\"

declare i32 @llvm.amdgcn.workitem.id.x()

define amdgpu_kernel void @k(ptr addrspace(1) %out) {
entry:
  %i = tail call i32 @llvm.amdgcn.workitem.id.x()
  %0 = zext nneg i32 %i to i64
  br label %loop

loop:
  %c = icmp ult i32 %i, 16
  br i1 %c, label %loop, label %end

end:
  %po = getelementptr [4 x i8], ptr addrspace(1) %out, i64 %0
  store i32 %i, ptr addrspace(1) %po, align 4
  ret void
}
"
example : cfSrcAnalyze (ll_def_of% loop_src "k") (ll_dl_of% loop_src) = none := by decide +kernel

/-- A path without a store: the path `entry → end` returns without storing. -/
def no_store_src : String := "target datalayout = \"e-p:64:64-p1:64:64-p2:32:32-p3:32:32-p4:64:64-p5:32:32-p6:32:32-p7:160:256:256:32-p8:128:128:128:48-p9:192:256:256:32-i64:64-v16:16-v24:32-v32:32-v48:64-v96:128-v192:256-v256:256-v512:512-v1024:1024-v2048:2048-n32:64-S32-A5-G1-ni:7:8:9\"
target triple = \"amdgcn-amd-amdhsa\"

declare i32 @llvm.amdgcn.workitem.id.x()

define amdgpu_kernel void @k(ptr addrspace(1) %out) {
entry:
  %i = tail call i32 @llvm.amdgcn.workitem.id.x()
  %0 = zext nneg i32 %i to i64
  %c = icmp ult i32 %i, 16
  br i1 %c, label %then, label %end

then:
  %po = getelementptr [4 x i8], ptr addrspace(1) %out, i64 %0
  store i32 %i, ptr addrspace(1) %po, align 4
  br label %end

end:
  ret void
}
"
example : cfSrcAnalyze (ll_def_of% no_store_src "k") (ll_dl_of% no_store_src) = none := by
  decide

/-- Two store targets: one arm stores to `out`, the other to `a`. -/
def two_targets_src : String := "target datalayout = \"e-p:64:64-p1:64:64-p2:32:32-p3:32:32-p4:64:64-p5:32:32-p6:32:32-p7:160:256:256:32-p8:128:128:128:48-p9:192:256:256:32-i64:64-v16:16-v24:32-v32:32-v48:64-v96:128-v192:256-v256:256-v512:512-v1024:1024-v2048:2048-n32:64-S32-A5-G1-ni:7:8:9\"
target triple = \"amdgcn-amd-amdhsa\"

declare i32 @llvm.amdgcn.workitem.id.x()

define amdgpu_kernel void @k(ptr addrspace(1) %out, ptr addrspace(1) %a) {
entry:
  %i = tail call i32 @llvm.amdgcn.workitem.id.x()
  %0 = zext nneg i32 %i to i64
  %c = icmp ult i32 %i, 16
  br i1 %c, label %then, label %else

then:
  %po = getelementptr [4 x i8], ptr addrspace(1) %out, i64 %0
  store i32 %i, ptr addrspace(1) %po, align 4
  br label %end

else:
  %pa = getelementptr [4 x i8], ptr addrspace(1) %a, i64 %0
  store i32 %i, ptr addrspace(1) %pa, align 4
  br label %end

end:
  ret void
}
"
example : cfSrcAnalyze (ll_def_of% two_targets_src "k") (ll_dl_of% two_targets_src) = none := by
  decide

/-- `samesign` on loaded values, whose sign is unknown: the compare can be poison. -/
def samesign_src : String := "target datalayout = \"e-p:64:64-p1:64:64-p2:32:32-p3:32:32-p4:64:64-p5:32:32-p6:32:32-p7:160:256:256:32-p8:128:128:128:48-p9:192:256:256:32-i64:64-v16:16-v24:32-v32:32-v48:64-v96:128-v192:256-v256:256-v512:512-v1024:1024-v2048:2048-n32:64-S32-A5-G1-ni:7:8:9\"
target triple = \"amdgcn-amd-amdhsa\"

declare i32 @llvm.amdgcn.workitem.id.x()

define amdgpu_kernel void @k(ptr addrspace(1) %out, ptr addrspace(1) %a, ptr addrspace(1) %b) {
entry:
  %i = tail call i32 @llvm.amdgcn.workitem.id.x()
  %0 = zext nneg i32 %i to i64
  %pa = getelementptr [4 x i8], ptr addrspace(1) %a, i64 %0
  %pb = getelementptr [4 x i8], ptr addrspace(1) %b, i64 %0
  %va = load i32, ptr addrspace(1) %pa, align 4
  %vb = load i32, ptr addrspace(1) %pb, align 4
  %c = icmp samesign ult i32 %va, %vb
  %y = select i1 %c, i32 %vb, i32 %i
  %po = getelementptr [4 x i8], ptr addrspace(1) %out, i64 %0
  store i32 %y, ptr addrspace(1) %po, align 4
  ret void
}
"
example : cfSrcAnalyze (ll_def_of% samesign_src "k") (ll_dl_of% samesign_src) = none := by
  decide

end RjLLVM.Gen.CFG.Examples
