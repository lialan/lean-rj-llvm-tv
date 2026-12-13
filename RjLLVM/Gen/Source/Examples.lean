-- SPDX-License-Identifier: MIT
import RjLLVM.Gen.Source

/-!
# The source side of the generated certificates: the fixtures

For each fixture, the per-kernel part of a certificate's source side, in the one template a
generator writes:

```
def K_src : String := "…"                      -- the text of input.ll, byte for byte
def K_def : Definition := ll_def_of% K_src "K"
def K_dl : DataLayout := ll_dl_of% K_src
def K_spec : EWSpec :=
  …                                             -- what srcAnalyze gives
theorem K_source : KernelSource K_def K_dl K_spec :=
  fun _ hB bufs args order hperm => ew_kernel_source (by decide) hB bufs args order hperm
```

The only per-kernel proof is `by decide` for `srcAnalyze K_def K_dl = some K_spec`; everything
else is `ew_kernel_source`. `fill_i32` and `add3_i32` give the shared `fillSpec` and `add3Spec`.
At the end: programs outside the supported pattern, for which `srcAnalyze` gives `none`.
-/

namespace RjLLVM.Gen.Source.Examples

open LeanNanoLlvm.AST RjLLVM.Gen RjLLVM.Gen.Source

/-! ## `fill_i32` (`fixtures/fill_i32/input.ll`) -/

def fill_i32_src : String := "; ModuleID = 'source.ll'
source_filename = \"source.ll\"
target datalayout = \"e-p:64:64-p1:64:64-p2:32:32-p3:32:32-p4:64:64-p5:32:32-p6:32:32-p7:160:256:256:32-p8:128:128:128:48-p9:192:256:256:32-i64:64-v16:16-v24:32-v32:32-v48:64-v96:128-v192:256-v256:256-v512:512-v1024:1024-v2048:2048-n32:64-S32-A5-G1-ni:7:8:9\"
target triple = \"amdgcn-amd-amdhsa\"

; Function Attrs: mustprogress nocallback nofree nosync nounwind speculatable willreturn memory(none)
declare noundef range(i32 0, 1024) i32 @llvm.amdgcn.workitem.id.x() #0

; Function Attrs: mustprogress nofree norecurse nosync nounwind willreturn memory(argmem: write)
define amdgpu_kernel void @fill_i32(ptr addrspace(1) nofree writeonly captures(none) %out, i32 %value) local_unnamed_addr #1 {
entry:
  %i = tail call i32 @llvm.amdgcn.workitem.id.x()
  %0 = zext nneg i32 %i to i64
  %p = getelementptr [4 x i8], ptr addrspace(1) %out, i64 %0
  store i32 %value, ptr addrspace(1) %p, align 4
  ret void
}

attributes #0 = { mustprogress nocallback nofree nosync nounwind speculatable willreturn memory(none) \"target-cpu\"=\"gfx1250\" \"target-features\"=\"+wavefrontsize32\" }
attributes #1 = { mustprogress nofree norecurse nosync nounwind willreturn memory(argmem: write) \"amdgpu-no-cluster-id-x\" \"amdgpu-no-cluster-id-y\" \"amdgpu-no-cluster-id-z\" \"amdgpu-no-completion-action\" \"amdgpu-no-default-queue\" \"amdgpu-no-dispatch-id\" \"amdgpu-no-dispatch-ptr\" \"amdgpu-no-flat-scratch-init\" \"amdgpu-no-heap-ptr\" \"amdgpu-no-hostcall-ptr\" \"amdgpu-no-implicitarg-ptr\" \"amdgpu-no-lds-dma\" \"amdgpu-no-lds-kernel-id\" \"amdgpu-no-multigrid-sync-arg\" \"amdgpu-no-queue-ptr\" \"amdgpu-no-workgroup-id-x\" \"amdgpu-no-workgroup-id-y\" \"amdgpu-no-workgroup-id-z\" \"amdgpu-no-workitem-id-x\" \"amdgpu-no-workitem-id-y\" \"amdgpu-no-workitem-id-z\" \"amdgpu-no-wwm\" \"target-cpu\"=\"gfx1250\" \"target-features\"=\"+wavefrontsize32\" }
"
def fill_i32_def : Definition := ll_def_of% fill_i32_src "fill_i32"
def fill_i32_dl : DataLayout := ll_dl_of% fill_i32_src
def fill_i32_spec : EWSpec :=
  fillSpec
theorem fill_i32_source : KernelSource fill_i32_def fill_i32_dl fill_i32_spec :=
  fun _ hB bufs args order hperm => ew_kernel_source (by decide) hB bufs args order hperm

/-! ## `add3_i32` (`fixtures/add3_i32/input.ll`) -/

def add3_i32_src : String := "; ModuleID = 'source.ll'
source_filename = \"source.ll\"
target datalayout = \"e-p:64:64-p1:64:64-p2:32:32-p3:32:32-p4:64:64-p5:32:32-p6:32:32-p7:160:256:256:32-p8:128:128:128:48-p9:192:256:256:32-i64:64-v16:16-v24:32-v32:32-v48:64-v96:128-v192:256-v256:256-v512:512-v1024:1024-v2048:2048-n32:64-S32-A5-G1-ni:7:8:9\"
target triple = \"amdgcn-amd-amdhsa\"

; Function Attrs: mustprogress nocallback nofree nosync nounwind speculatable willreturn memory(none)
declare noundef range(i32 0, 1024) i32 @llvm.amdgcn.workitem.id.x() #0

; Function Attrs: mustprogress nofree norecurse nosync nounwind willreturn memory(argmem: readwrite)
define amdgpu_kernel void @add3_i32(ptr addrspace(1) noalias nofree writeonly captures(none) %d, ptr addrspace(1) noalias readonly captures(none) %a, ptr addrspace(1) noalias readonly captures(none) %b, ptr addrspace(1) noalias readonly captures(none) %c) local_unnamed_addr #1 {
entry:
  %i = tail call i32 @llvm.amdgcn.workitem.id.x()
  %0 = zext nneg i32 %i to i64
  %pa = getelementptr [4 x i8], ptr addrspace(1) %a, i64 %0
  %pb = getelementptr [4 x i8], ptr addrspace(1) %b, i64 %0
  %pc = getelementptr [4 x i8], ptr addrspace(1) %c, i64 %0
  %va = load i32, ptr addrspace(1) %pa, align 4
  %vb = load i32, ptr addrspace(1) %pb, align 4
  %vc = load i32, ptr addrspace(1) %pc, align 4
  %x = add i32 %vb, %va
  %y = add i32 %x, %vc
  %pd = getelementptr [4 x i8], ptr addrspace(1) %d, i64 %0
  store i32 %y, ptr addrspace(1) %pd, align 4
  ret void
}

attributes #0 = { mustprogress nocallback nofree nosync nounwind speculatable willreturn memory(none) \"target-cpu\"=\"gfx1250\" \"target-features\"=\"+wavefrontsize32\" }
attributes #1 = { mustprogress nofree norecurse nosync nounwind willreturn memory(argmem: readwrite) \"amdgpu-no-cluster-id-x\" \"amdgpu-no-cluster-id-y\" \"amdgpu-no-cluster-id-z\" \"amdgpu-no-completion-action\" \"amdgpu-no-default-queue\" \"amdgpu-no-dispatch-id\" \"amdgpu-no-dispatch-ptr\" \"amdgpu-no-flat-scratch-init\" \"amdgpu-no-heap-ptr\" \"amdgpu-no-hostcall-ptr\" \"amdgpu-no-implicitarg-ptr\" \"amdgpu-no-lds-dma\" \"amdgpu-no-lds-kernel-id\" \"amdgpu-no-multigrid-sync-arg\" \"amdgpu-no-queue-ptr\" \"amdgpu-no-workgroup-id-x\" \"amdgpu-no-workgroup-id-y\" \"amdgpu-no-workgroup-id-z\" \"amdgpu-no-workitem-id-x\" \"amdgpu-no-workitem-id-y\" \"amdgpu-no-workitem-id-z\" \"amdgpu-no-wwm\" \"target-cpu\"=\"gfx1250\" \"target-features\"=\"+wavefrontsize32\" }
"
def add3_i32_def : Definition := ll_def_of% add3_i32_src "add3_i32"
def add3_i32_dl : DataLayout := ll_dl_of% add3_i32_src
def add3_i32_spec : EWSpec :=
  add3Spec
theorem add3_i32_source : KernelSource add3_i32_def add3_i32_dl add3_i32_spec :=
  fun _ hB bufs args order hperm => ew_kernel_source (by decide) hB bufs args order hperm

/-! ## `xorsub_i32` (`fixtures/xorsub_i32/input.ll`) -/

def xorsub_i32_src : String := "; ModuleID = 'source.ll'
source_filename = \"source.ll\"
target datalayout = \"e-p:64:64-p1:64:64-p2:32:32-p3:32:32-p4:64:64-p5:32:32-p6:32:32-p7:160:256:256:32-p8:128:128:128:48-p9:192:256:256:32-i64:64-v16:16-v24:32-v32:32-v48:64-v96:128-v192:256-v256:256-v512:512-v1024:1024-v2048:2048-n32:64-S32-A5-G1-ni:7:8:9\"
target triple = \"amdgcn-amd-amdhsa\"

; Function Attrs: mustprogress nocallback nofree nosync nounwind speculatable willreturn memory(none)
declare noundef range(i32 0, 1024) i32 @llvm.amdgcn.workitem.id.x() #0

; Function Attrs: mustprogress nofree norecurse nosync nounwind willreturn memory(argmem: readwrite)
define amdgpu_kernel void @xorsub_i32(ptr addrspace(1) noalias nofree writeonly captures(none) %out, ptr addrspace(1) noalias readonly captures(none) %a, ptr addrspace(1) noalias readonly captures(none) %b, i32 %k) local_unnamed_addr #1 {
entry:
  %i = tail call i32 @llvm.amdgcn.workitem.id.x()
  %0 = zext nneg i32 %i to i64
  %pa = getelementptr [4 x i8], ptr addrspace(1) %a, i64 %0
  %pb = getelementptr [4 x i8], ptr addrspace(1) %b, i64 %0
  %va = load i32, ptr addrspace(1) %pa, align 4
  %vb = load i32, ptr addrspace(1) %pb, align 4
  %x = xor i32 %vb, %va
  %y = sub i32 %x, %k
  %po = getelementptr [4 x i8], ptr addrspace(1) %out, i64 %0
  store i32 %y, ptr addrspace(1) %po, align 4
  ret void
}

attributes #0 = { mustprogress nocallback nofree nosync nounwind speculatable willreturn memory(none) \"target-cpu\"=\"gfx1250\" \"target-features\"=\"+wavefrontsize32\" }
attributes #1 = { mustprogress nofree norecurse nosync nounwind willreturn memory(argmem: readwrite) \"amdgpu-no-cluster-id-x\" \"amdgpu-no-cluster-id-y\" \"amdgpu-no-cluster-id-z\" \"amdgpu-no-completion-action\" \"amdgpu-no-default-queue\" \"amdgpu-no-dispatch-id\" \"amdgpu-no-dispatch-ptr\" \"amdgpu-no-flat-scratch-init\" \"amdgpu-no-heap-ptr\" \"amdgpu-no-hostcall-ptr\" \"amdgpu-no-implicitarg-ptr\" \"amdgpu-no-lds-dma\" \"amdgpu-no-lds-kernel-id\" \"amdgpu-no-multigrid-sync-arg\" \"amdgpu-no-queue-ptr\" \"amdgpu-no-workgroup-id-x\" \"amdgpu-no-workgroup-id-y\" \"amdgpu-no-workgroup-id-z\" \"amdgpu-no-workitem-id-x\" \"amdgpu-no-workitem-id-y\" \"amdgpu-no-workitem-id-z\" \"amdgpu-no-wwm\" \"target-cpu\"=\"gfx1250\" \"target-features\"=\"+wavefrontsize32\" }
"
def xorsub_i32_def : Definition := ll_def_of% xorsub_i32_src "xorsub_i32"
def xorsub_i32_dl : DataLayout := ll_dl_of% xorsub_i32_src
def xorsub_i32_spec : EWSpec :=
  { params := [.ptr, .ptr, .ptr, .i32], out := 0,
    expr := .sub (.ac .xor (.buf 2) (.buf 1)) (.arg 3) }
theorem xorsub_i32_source : KernelSource xorsub_i32_def xorsub_i32_dl xorsub_i32_spec :=
  fun _ hB bufs args order hperm => ew_kernel_source (by decide) hB bufs args order hperm

/-! ## `shlor_i32` (`fixtures/shlor_i32/input.ll`) -/

def shlor_i32_src : String := "; ModuleID = 'source.ll'
source_filename = \"source.ll\"
target datalayout = \"e-p:64:64-p1:64:64-p2:32:32-p3:32:32-p4:64:64-p5:32:32-p6:32:32-p7:160:256:256:32-p8:128:128:128:48-p9:192:256:256:32-i64:64-v16:16-v24:32-v32:32-v48:64-v96:128-v192:256-v256:256-v512:512-v1024:1024-v2048:2048-n32:64-S32-A5-G1-ni:7:8:9\"
target triple = \"amdgcn-amd-amdhsa\"

; Function Attrs: mustprogress nocallback nofree nosync nounwind speculatable willreturn memory(none)
declare noundef range(i32 0, 1024) i32 @llvm.amdgcn.workitem.id.x() #0

; Function Attrs: mustprogress nofree norecurse nosync nounwind willreturn memory(argmem: readwrite)
define amdgpu_kernel void @shlor_i32(ptr addrspace(1) noalias nofree writeonly captures(none) %out, ptr addrspace(1) noalias readonly captures(none) %a, i32 %s) local_unnamed_addr #1 {
entry:
  %i = tail call i32 @llvm.amdgcn.workitem.id.x()
  %0 = zext nneg i32 %i to i64
  %pa = getelementptr [4 x i8], ptr addrspace(1) %a, i64 %0
  %va = load i32, ptr addrspace(1) %pa, align 4
  %x = shl i32 %va, 3
  %y = or i32 %x, %s
  %po = getelementptr [4 x i8], ptr addrspace(1) %out, i64 %0
  store i32 %y, ptr addrspace(1) %po, align 4
  ret void
}

attributes #0 = { mustprogress nocallback nofree nosync nounwind speculatable willreturn memory(none) \"target-cpu\"=\"gfx1250\" \"target-features\"=\"+wavefrontsize32\" }
attributes #1 = { mustprogress nofree norecurse nosync nounwind willreturn memory(argmem: readwrite) \"amdgpu-no-cluster-id-x\" \"amdgpu-no-cluster-id-y\" \"amdgpu-no-cluster-id-z\" \"amdgpu-no-completion-action\" \"amdgpu-no-default-queue\" \"amdgpu-no-dispatch-id\" \"amdgpu-no-dispatch-ptr\" \"amdgpu-no-flat-scratch-init\" \"amdgpu-no-heap-ptr\" \"amdgpu-no-hostcall-ptr\" \"amdgpu-no-implicitarg-ptr\" \"amdgpu-no-lds-dma\" \"amdgpu-no-lds-kernel-id\" \"amdgpu-no-multigrid-sync-arg\" \"amdgpu-no-queue-ptr\" \"amdgpu-no-workgroup-id-x\" \"amdgpu-no-workgroup-id-y\" \"amdgpu-no-workgroup-id-z\" \"amdgpu-no-workitem-id-x\" \"amdgpu-no-workitem-id-y\" \"amdgpu-no-workitem-id-z\" \"amdgpu-no-wwm\" \"target-cpu\"=\"gfx1250\" \"target-features\"=\"+wavefrontsize32\" }
"
def shlor_i32_def : Definition := ll_def_of% shlor_i32_src "shlor_i32"
def shlor_i32_dl : DataLayout := ll_dl_of% shlor_i32_src
def shlor_i32_spec : EWSpec :=
  { params := [.ptr, .ptr, .i32], out := 0,
    expr := .ac .or (.shl (.buf 1) 3) (.arg 2) }
theorem shlor_i32_source : KernelSource shlor_i32_def shlor_i32_dl shlor_i32_spec :=
  fun _ hB bufs args order hperm => ew_kernel_source (by decide) hB bufs args order hperm

/-! ## `madd_i32` (`fixtures/madd_i32/input.ll`) -/

def madd_i32_src : String := "; ModuleID = 'source.ll'
source_filename = \"source.ll\"
target datalayout = \"e-p:64:64-p1:64:64-p2:32:32-p3:32:32-p4:64:64-p5:32:32-p6:32:32-p7:160:256:256:32-p8:128:128:128:48-p9:192:256:256:32-i64:64-v16:16-v24:32-v32:32-v48:64-v96:128-v192:256-v256:256-v512:512-v1024:1024-v2048:2048-n32:64-S32-A5-G1-ni:7:8:9\"
target triple = \"amdgcn-amd-amdhsa\"

; Function Attrs: mustprogress nocallback nofree nosync nounwind speculatable willreturn memory(none)
declare noundef range(i32 0, 1024) i32 @llvm.amdgcn.workitem.id.x() #0

; Function Attrs: mustprogress nofree norecurse nosync nounwind willreturn memory(argmem: readwrite)
define amdgpu_kernel void @madd_i32(ptr addrspace(1) noalias nofree writeonly captures(none) %out, ptr addrspace(1) noalias readonly captures(none) %a, ptr addrspace(1) noalias readonly captures(none) %b) local_unnamed_addr #1 {
entry:
  %i = tail call i32 @llvm.amdgcn.workitem.id.x()
  %0 = zext nneg i32 %i to i64
  %pa = getelementptr [4 x i8], ptr addrspace(1) %a, i64 %0
  %pb = getelementptr [4 x i8], ptr addrspace(1) %b, i64 %0
  %va = load i32, ptr addrspace(1) %pa, align 4
  %vb = load i32, ptr addrspace(1) %pb, align 4
  %va1 = add i32 %vb, 1
  %y = mul i32 %va1, %va
  %po = getelementptr [4 x i8], ptr addrspace(1) %out, i64 %0
  store i32 %y, ptr addrspace(1) %po, align 4
  ret void
}

attributes #0 = { mustprogress nocallback nofree nosync nounwind speculatable willreturn memory(none) \"target-cpu\"=\"gfx1250\" \"target-features\"=\"+wavefrontsize32\" }
attributes #1 = { mustprogress nofree norecurse nosync nounwind willreturn memory(argmem: readwrite) \"amdgpu-no-cluster-id-x\" \"amdgpu-no-cluster-id-y\" \"amdgpu-no-cluster-id-z\" \"amdgpu-no-completion-action\" \"amdgpu-no-default-queue\" \"amdgpu-no-dispatch-id\" \"amdgpu-no-dispatch-ptr\" \"amdgpu-no-flat-scratch-init\" \"amdgpu-no-heap-ptr\" \"amdgpu-no-hostcall-ptr\" \"amdgpu-no-implicitarg-ptr\" \"amdgpu-no-lds-dma\" \"amdgpu-no-lds-kernel-id\" \"amdgpu-no-multigrid-sync-arg\" \"amdgpu-no-queue-ptr\" \"amdgpu-no-workgroup-id-x\" \"amdgpu-no-workgroup-id-y\" \"amdgpu-no-workgroup-id-z\" \"amdgpu-no-workitem-id-x\" \"amdgpu-no-workitem-id-y\" \"amdgpu-no-workitem-id-z\" \"amdgpu-no-wwm\" \"target-cpu\"=\"gfx1250\" \"target-features\"=\"+wavefrontsize32\" }
"
def madd_i32_def : Definition := ll_def_of% madd_i32_src "madd_i32"
def madd_i32_dl : DataLayout := ll_dl_of% madd_i32_src
def madd_i32_spec : EWSpec :=
  { params := [.ptr, .ptr, .ptr], out := 0,
    expr := .ac .mul (.ac .add (.buf 2) (.const 1)) (.buf 1) }
theorem madd_i32_source : KernelSource madd_i32_def madd_i32_dl madd_i32_spec :=
  fun _ hB bufs args order hperm => ew_kernel_source (by decide) hB bufs args order hperm

/-! ## The shared specifications -/

example : srcAnalyze fill_i32_def fill_i32_dl = some fillSpec := rfl
example : srcAnalyze add3_i32_def add3_i32_dl = some add3Spec := rfl

/-! ## Other forms

Accepted: `getelementptr i32` with the `i32` index, `call` without `tail`, `sext`, the
parameter attributes of `attrOk`. Not accepted: a flag (`add nsw`), `align 16` (the contract gives only 4),
a shift by a register, a load after the store. -/

def add_nsw_src : String := "target datalayout = \"e-p:64:64-p1:64:64-p2:32:32-p3:32:32-p4:64:64-p5:32:32-p6:32:32-p7:160:256:256:32-p8:128:128:128:48-p9:192:256:256:32-i64:64-v16:16-v24:32-v32:32-v48:64-v96:128-v192:256-v256:256-v512:512-v1024:1024-v2048:2048-n32:64-S32-A5-G1-ni:7:8:9\"
target triple = \"amdgcn-amd-amdhsa\"

declare i32 @llvm.amdgcn.workitem.id.x()

define amdgpu_kernel void @k(ptr addrspace(1) %out, ptr addrspace(1) %a, i32 %s) {
entry:
  %i = tail call i32 @llvm.amdgcn.workitem.id.x()
  %0 = zext nneg i32 %i to i64
  %pa = getelementptr [4 x i8], ptr addrspace(1) %a, i64 %0
  %va = load i32, ptr addrspace(1) %pa, align 4
  %y = add nsw i32 %va, %s
  %po = getelementptr [4 x i8], ptr addrspace(1) %out, i64 %0
  store i32 %y, ptr addrspace(1) %po, align 4
  ret void
}
"
example : srcAnalyze (ll_def_of% add_nsw_src "k") (ll_dl_of% add_nsw_src) = none := by decide

def add_src : String := "target datalayout = \"e-p:64:64-p1:64:64-p2:32:32-p3:32:32-p4:64:64-p5:32:32-p6:32:32-p7:160:256:256:32-p8:128:128:128:48-p9:192:256:256:32-i64:64-v16:16-v24:32-v32:32-v48:64-v96:128-v192:256-v256:256-v512:512-v1024:1024-v2048:2048-n32:64-S32-A5-G1-ni:7:8:9\"
target triple = \"amdgcn-amd-amdhsa\"

declare i32 @llvm.amdgcn.workitem.id.x()

define amdgpu_kernel void @k(ptr addrspace(1) %out, ptr addrspace(1) %a, i32 %s) {
entry:
  %i = tail call i32 @llvm.amdgcn.workitem.id.x()
  %0 = zext nneg i32 %i to i64
  %pa = getelementptr [4 x i8], ptr addrspace(1) %a, i64 %0
  %va = load i32, ptr addrspace(1) %pa, align 4
  %y = add i32 %va, %s
  %po = getelementptr [4 x i8], ptr addrspace(1) %out, i64 %0
  store i32 %y, ptr addrspace(1) %po, align 4
  ret void
}
"
example : srcAnalyze (ll_def_of% add_src "k") (ll_dl_of% add_src) =
    some { params := [.ptr, .ptr, .i32], out := 0, expr := .ac .add (.buf 1) (.arg 2) } := by
  decide

def attrs_src : String := "target datalayout = \"e-p:64:64-p1:64:64-p2:32:32-p3:32:32-p4:64:64-p5:32:32-p6:32:32-p7:160:256:256:32-p8:128:128:128:48-p9:192:256:256:32-i64:64-v16:16-v24:32-v32:32-v48:64-v96:128-v192:256-v256:256-v512:512-v1024:1024-v2048:2048-n32:64-S32-A5-G1-ni:7:8:9\"
target triple = \"amdgcn-amd-amdhsa\"

declare i32 @llvm.amdgcn.workitem.id.x()

define amdgpu_kernel void @k(ptr addrspace(1) noundef nonnull align 4 dereferenceable(128) %out, ptr addrspace(1) noalias readonly align 2 dereferenceable_or_null(64) %a, i32 noundef %s) {
entry:
  %i = tail call i32 @llvm.amdgcn.workitem.id.x()
  %0 = sext i32 %i to i64
  %pa = getelementptr [4 x i8], ptr addrspace(1) %a, i64 %0
  %va = load i32, ptr addrspace(1) %pa, align 4
  %y = add i32 %va, %s
  %po = getelementptr [4 x i8], ptr addrspace(1) %out, i64 %0
  store i32 %y, ptr addrspace(1) %po, align 4
  ret void
}
"
example : srcAnalyze (ll_def_of% attrs_src "k") (ll_dl_of% attrs_src) =
    some { params := [.ptr, .ptr, .i32], out := 0, expr := .ac .add (.buf 1) (.arg 2) } := by
  decide

def align16_src : String := "target datalayout = \"e-p:64:64-p1:64:64-p2:32:32-p3:32:32-p4:64:64-p5:32:32-p6:32:32-p7:160:256:256:32-p8:128:128:128:48-p9:192:256:256:32-i64:64-v16:16-v24:32-v32:32-v48:64-v96:128-v192:256-v256:256-v512:512-v1024:1024-v2048:2048-n32:64-S32-A5-G1-ni:7:8:9\"
target triple = \"amdgcn-amd-amdhsa\"

declare i32 @llvm.amdgcn.workitem.id.x()

define amdgpu_kernel void @k(ptr addrspace(1) %out, ptr addrspace(1) align 16 %a, i32 %s) {
entry:
  %i = tail call i32 @llvm.amdgcn.workitem.id.x()
  %0 = zext nneg i32 %i to i64
  %pa = getelementptr [4 x i8], ptr addrspace(1) %a, i64 %0
  %va = load i32, ptr addrspace(1) %pa, align 4
  %y = add i32 %va, %s
  %po = getelementptr [4 x i8], ptr addrspace(1) %out, i64 %0
  store i32 %y, ptr addrspace(1) %po, align 4
  ret void
}
"
example : srcAnalyze (ll_def_of% align16_src "k") (ll_dl_of% align16_src) = none := by decide

def gep_i32_src : String := "target datalayout = \"e-p:64:64-p1:64:64-p2:32:32-p3:32:32-p4:64:64-p5:32:32-p6:32:32-p7:160:256:256:32-p8:128:128:128:48-p9:192:256:256:32-i64:64-v16:16-v24:32-v32:32-v48:64-v96:128-v192:256-v256:256-v512:512-v1024:1024-v2048:2048-n32:64-S32-A5-G1-ni:7:8:9\"
target triple = \"amdgcn-amd-amdhsa\"

declare i32 @llvm.amdgcn.workitem.id.x()

define amdgpu_kernel void @k(ptr addrspace(1) %out, ptr addrspace(1) %a, i32 %s) {
entry:
  %i = call i32 @llvm.amdgcn.workitem.id.x()
  %pa = getelementptr inbounds i32, ptr addrspace(1) %a, i32 %i
  %va = load i32, ptr addrspace(1) %pa, align 4
  %x = ashr i32 %va, 31
  %y = and i32 %x, -16
  %po = getelementptr inbounds i32, ptr addrspace(1) %out, i32 %i
  store i32 %y, ptr addrspace(1) %po, align 4
  ret void
}
"
example : srcAnalyze (ll_def_of% gep_i32_src "k") (ll_dl_of% gep_i32_src) =
    some { params := [.ptr, .ptr, .i32], out := 0,
           expr := .ac .and (.ashr (.buf 1) 31) (.const 4294967280) } := by
  decide

def shift_reg_src : String := "target datalayout = \"e-p:64:64-p1:64:64-p2:32:32-p3:32:32-p4:64:64-p5:32:32-p6:32:32-p7:160:256:256:32-p8:128:128:128:48-p9:192:256:256:32-i64:64-v16:16-v24:32-v32:32-v48:64-v96:128-v192:256-v256:256-v512:512-v1024:1024-v2048:2048-n32:64-S32-A5-G1-ni:7:8:9\"
target triple = \"amdgcn-amd-amdhsa\"

declare i32 @llvm.amdgcn.workitem.id.x()

define amdgpu_kernel void @k(ptr addrspace(1) %out, ptr addrspace(1) %a, i32 %s) {
entry:
  %i = call i32 @llvm.amdgcn.workitem.id.x()
  %pa = getelementptr inbounds i32, ptr addrspace(1) %a, i32 %i
  %va = load i32, ptr addrspace(1) %pa, align 4
  %x = ashr i32 %va, 31
  %y = and i32 %x, -16
  %z = lshr i32 %y, %s
  %po = getelementptr inbounds i32, ptr addrspace(1) %out, i32 %i
  store i32 %y, ptr addrspace(1) %po, align 4
  ret void
}
"
example : srcAnalyze (ll_def_of% shift_reg_src "k") (ll_dl_of% shift_reg_src) = none := by decide

def store_first_src : String := "target datalayout = \"e-p:64:64-p1:64:64-p2:32:32-p3:32:32-p4:64:64-p5:32:32-p6:32:32-p7:160:256:256:32-p8:128:128:128:48-p9:192:256:256:32-i64:64-v16:16-v24:32-v32:32-v48:64-v96:128-v192:256-v256:256-v512:512-v1024:1024-v2048:2048-n32:64-S32-A5-G1-ni:7:8:9\"
target triple = \"amdgcn-amd-amdhsa\"

declare i32 @llvm.amdgcn.workitem.id.x()

define amdgpu_kernel void @k(ptr addrspace(1) %out, ptr addrspace(1) %a, i32 %s) {
entry:
  %i = tail call i32 @llvm.amdgcn.workitem.id.x()
  %0 = sext i32 %i to i64
  %po = getelementptr [4 x i8], ptr addrspace(1) %out, i64 %0
  store i32 %s, ptr addrspace(1) %po, align 4
  %pa = getelementptr [4 x i8], ptr addrspace(1) %a, i64 %0
  %va = load i32, ptr addrspace(1) %pa, align 4
  ret void
}
"
example : srcAnalyze (ll_def_of% store_first_src "k") (ll_dl_of% store_first_src) = none := by
  decide

end RjLLVM.Gen.Source.Examples
