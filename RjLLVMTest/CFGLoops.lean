-- SPDX-License-Identifier: MIT
import RjLLVM.Gen.CFG.Examples

/-!
# Control flow: a loop to a kernel-argument count is outside the class

`sum_n_i32` (`fixtures/sum_n_i32`): `s = s * 3 + a[i]` repeated `smax(n, 1)` times, `n` a kernel
argument. The exit test `icmp eq %k1, %smax` is not ground, so the source walk joins the two
successors and recurses into the loop until its fuel ends (`none`); on the target side the
backward `s_cbranch_scc1` has an undecided condition, which `runF` does not accept (`none`).
The loop needs an inductive invariant (not implemented).
-/

namespace RjLLVMTest.CFGLoops

open LeanNanoLlvm.AST RjLLVM.Gen RjLLVM.Gen.CFG RjLLVM.Gen.CFG.Target

def sum_n_i32_src : String := "; ModuleID = 'source.ll'
source_filename = \"source.ll\"
target datalayout = \"e-p:64:64-p1:64:64-p2:32:32-p3:32:32-p4:64:64-p5:32:32-p6:32:32-p7:160:256:256:32-p8:128:128:128:48-p9:192:256:256:32-i64:64-v16:16-v24:32-v32:32-v48:64-v96:128-v192:256-v256:256-v512:512-v1024:1024-v2048:2048-n32:64-S32-A5-G1-ni:7:8:9\"
target triple = \"amdgcn-amd-amdhsa\"

; Function Attrs: mustprogress nocallback nofree nosync nounwind speculatable willreturn memory(none)
declare noundef range(i32 0, 1024) i32 @llvm.amdgcn.workitem.id.x() #0

; Function Attrs: nofree norecurse nosync nounwind memory(argmem: readwrite)
define amdgpu_kernel void @sum_n_i32(ptr addrspace(1) noalias nofree writeonly captures(none) %out, ptr addrspace(1) noalias readonly captures(none) %a, i32 %n) local_unnamed_addr #1 {
entry:
  %i = tail call i32 @llvm.amdgcn.workitem.id.x()
  %0 = zext nneg i32 %i to i64
  %pa = getelementptr [4 x i8], ptr addrspace(1) %a, i64 %0
  %va = load i32, ptr addrspace(1) %pa, align 4
  %smax = tail call i32 @llvm.smax.i32(i32 %n, i32 1)
  br label %loop

loop:                                             ; preds = %loop, %entry
  %k = phi i32 [ 0, %entry ], [ %k1, %loop ]
  %s = phi i32 [ 0, %entry ], [ %s1, %loop ]
  %t = mul i32 %s, 3
  %s1 = add i32 %t, %va
  %k1 = add nuw nsw i32 %k, 1
  %exitcond.not = icmp eq i32 %k1, %smax
  br i1 %exitcond.not, label %exit, label %loop, !llvm.loop !0

exit:                                             ; preds = %loop
  %po = getelementptr [4 x i8], ptr addrspace(1) %out, i64 %0
  store i32 %s1, ptr addrspace(1) %po, align 4
  ret void
}

; Function Attrs: nocallback nocreateundeforpoison nofree nosync nounwind speculatable willreturn memory(none)
declare i32 @llvm.smax.i32(i32, i32) #2

attributes #0 = { mustprogress nocallback nofree nosync nounwind speculatable willreturn memory(none) \"target-cpu\"=\"gfx1250\" \"target-features\"=\"+wavefrontsize32\" }
attributes #1 = { nofree norecurse nosync nounwind memory(argmem: readwrite) \"amdgpu-no-cluster-id-x\" \"amdgpu-no-cluster-id-y\" \"amdgpu-no-cluster-id-z\" \"amdgpu-no-completion-action\" \"amdgpu-no-default-queue\" \"amdgpu-no-dispatch-id\" \"amdgpu-no-dispatch-ptr\" \"amdgpu-no-flat-scratch-init\" \"amdgpu-no-heap-ptr\" \"amdgpu-no-hostcall-ptr\" \"amdgpu-no-implicitarg-ptr\" \"amdgpu-no-lds-dma\" \"amdgpu-no-lds-kernel-id\" \"amdgpu-no-multigrid-sync-arg\" \"amdgpu-no-queue-ptr\" \"amdgpu-no-workgroup-id-x\" \"amdgpu-no-workgroup-id-y\" \"amdgpu-no-workgroup-id-z\" \"amdgpu-no-workitem-id-y\" \"amdgpu-no-workitem-id-z\" \"amdgpu-no-wwm\" \"target-cpu\"=\"gfx1250\" \"target-features\"=\"+wavefrontsize32\" }
attributes #2 = { nocallback nocreateundeforpoison nofree nosync nounwind speculatable willreturn memory(none) }

!0 = distinct !{!0, !1}
!1 = !{!\"llvm.loop.unroll.disable\"}
"
def sum_n_i32_def : Definition := ll_def_of% sum_n_i32_src "sum_n_i32"
def sum_n_i32_dl : DataLayout := ll_dl_of% sum_n_i32_src

/-- The body words (`scripts/gen_body.py fixtures/sum_n_i32/kernel.dis`). -/
def body : Array (BitVec 32) :=
  #[0xBF850001#32, 0xF4104100#32, 0xF8000000#32, 0xF4100080#32,
    0xF8000010#32, 0x7E020280#32, 0xBFC70000#32, 0xEE050006#32,
    0x00010002#32, 0x00000000#32, 0x8A008102#32, 0xBFC00000#32,
    0xBF8704A1#32, 0xD6350001#32, 0x04090701#32, 0x8100C100#32,
    0xBF078000#32, 0xBFA2FFF9#32, 0xEE068004#32, 0x00810000#32,
    0x00000000#32]

theorem tgt_none : cfTgtAnalyze [.ptr, .ptr, .i32] body = none := by decide +kernel

/-! ## The source side -/

/-- `s = s * 3 + a[i]`, `smax(n, 1)` times from `0`: the fold, read as `arg xBase`. -/
def sum_n_i32_spec : CFSpec where
  params := [.ptr, .ptr, .i32]
  out := 0
  val := .fold ⟨xBase, .ac .smax (.arg 2) (.const 1), .const 0,
    .ac .add (.ac .mul (.arg accIx) (.const 3)) (.buf 1)⟩ (.leaf (.arg xBase))

theorem src : cfSrcAnalyze sum_n_i32_def sum_n_i32_dl = some sum_n_i32_spec := by decide +kernel

theorem source : CFKernelSource sum_n_i32_def sum_n_i32_dl sum_n_i32_spec := cfKernelSource_of src

/-! ### A second fixture: `prod_n_i32`

`p = p * a[i] ^ b[i]`, `smax(n, 1)` times from `1` (`fixtures/prod_n_i32`). -/

def prod_n_i32_src : String := "; ModuleID = 'source.ll'
source_filename = \"source.ll\"
target datalayout = \"e-p:64:64-p1:64:64-p2:32:32-p3:32:32-p4:64:64-p5:32:32-p6:32:32-p7:160:256:256:32-p8:128:128:128:48-p9:192:256:256:32-i64:64-v16:16-v24:32-v32:32-v48:64-v96:128-v192:256-v256:256-v512:512-v1024:1024-v2048:2048-n32:64-S32-A5-G1-ni:7:8:9\"
target triple = \"amdgcn-amd-amdhsa\"

; Function Attrs: mustprogress nocallback nofree nosync nounwind speculatable willreturn memory(none)
declare noundef range(i32 0, 1024) i32 @llvm.amdgcn.workitem.id.x() #0

; Function Attrs: nofree norecurse nosync nounwind memory(argmem: readwrite)
define amdgpu_kernel void @prod_n_i32(ptr addrspace(1) noalias nofree writeonly captures(none) %out, ptr addrspace(1) noalias readonly captures(none) %a, ptr addrspace(1) noalias readonly captures(none) %b, i32 %n) local_unnamed_addr #1 {
entry:
  %i = tail call i32 @llvm.amdgcn.workitem.id.x()
  %0 = zext nneg i32 %i to i64
  %pa = getelementptr [4 x i8], ptr addrspace(1) %a, i64 %0
  %pb = getelementptr [4 x i8], ptr addrspace(1) %b, i64 %0
  %va = load i32, ptr addrspace(1) %pa, align 4
  %vb = load i32, ptr addrspace(1) %pb, align 4
  %smax = tail call i32 @llvm.smax.i32(i32 %n, i32 1)
  br label %loop

loop:                                             ; preds = %loop, %entry
  %k = phi i32 [ 0, %entry ], [ %k1, %loop ]
  %p = phi i32 [ 1, %entry ], [ %p1, %loop ]
  %t = mul i32 %p, %va
  %p1 = xor i32 %t, %vb
  %k1 = add nuw nsw i32 %k, 1
  %exitcond.not = icmp eq i32 %k1, %smax
  br i1 %exitcond.not, label %exit, label %loop, !llvm.loop !0

exit:                                             ; preds = %loop
  %po = getelementptr [4 x i8], ptr addrspace(1) %out, i64 %0
  store i32 %p1, ptr addrspace(1) %po, align 4
  ret void
}

; Function Attrs: nocallback nocreateundeforpoison nofree nosync nounwind speculatable willreturn memory(none)
declare i32 @llvm.smax.i32(i32, i32) #2

attributes #0 = { mustprogress nocallback nofree nosync nounwind speculatable willreturn memory(none) \"target-cpu\"=\"gfx1250\" \"target-features\"=\"+wavefrontsize32\" }
attributes #1 = { nofree norecurse nosync nounwind memory(argmem: readwrite) \"amdgpu-no-cluster-id-x\" \"amdgpu-no-cluster-id-y\" \"amdgpu-no-cluster-id-z\" \"amdgpu-no-completion-action\" \"amdgpu-no-default-queue\" \"amdgpu-no-dispatch-id\" \"amdgpu-no-dispatch-ptr\" \"amdgpu-no-flat-scratch-init\" \"amdgpu-no-heap-ptr\" \"amdgpu-no-hostcall-ptr\" \"amdgpu-no-implicitarg-ptr\" \"amdgpu-no-lds-dma\" \"amdgpu-no-lds-kernel-id\" \"amdgpu-no-multigrid-sync-arg\" \"amdgpu-no-queue-ptr\" \"amdgpu-no-workgroup-id-x\" \"amdgpu-no-workgroup-id-y\" \"amdgpu-no-workgroup-id-z\" \"amdgpu-no-workitem-id-y\" \"amdgpu-no-workitem-id-z\" \"amdgpu-no-wwm\" \"target-cpu\"=\"gfx1250\" \"target-features\"=\"+wavefrontsize32\" }
attributes #2 = { nocallback nocreateundeforpoison nofree nosync nounwind speculatable willreturn memory(none) }

!0 = distinct !{!0, !1}
!1 = !{!\"llvm.loop.unroll.disable\"}
"
def prod_n_i32_def : Definition := ll_def_of% prod_n_i32_src "prod_n_i32"
def prod_n_i32_dl : DataLayout := ll_dl_of% prod_n_i32_src

def prod_n_i32_spec : CFSpec where
  params := [.ptr, .ptr, .ptr, .i32]
  out := 0
  val := .fold ⟨xBase, .ac .smax (.arg 3) (.const 1), .const 1,
    .ac .xor (.ac .mul (.arg accIx) (.buf 1)) (.buf 2)⟩ (.leaf (.arg xBase))

theorem prod_src : cfSrcAnalyze prod_n_i32_def prod_n_i32_dl = some prod_n_i32_spec := by
  decide +kernel

theorem prod_source : CFKernelSource prod_n_i32_def prod_n_i32_dl prod_n_i32_spec :=
  cfKernelSource_of prod_src

/-! ### Source loops outside the class

Variants of `sum_n_i32` (the text without attributes); each changes one line of the loop. -/


/-- The counter does not change (`%k + 0`): no induction variable, no fold; the walk runs out
of fuel. -/
def ctr0_src : String := "target datalayout = \"e-p:64:64-p1:64:64-p2:32:32-p3:32:32-p4:64:64-p5:32:32-p6:32:32-p7:160:256:256:32-p8:128:128:128:48-p9:192:256:256:32-i64:64-v16:16-v24:32-v32:32-v48:64-v96:128-v192:256-v256:256-v512:512-v1024:1024-v2048:2048-n32:64-S32-A5-G1-ni:7:8:9\"
target triple = \"amdgcn-amd-amdhsa\"

declare i32 @llvm.amdgcn.workitem.id.x()
declare i32 @llvm.smax.i32(i32, i32)

define amdgpu_kernel void @k(ptr addrspace(1) noalias %out, ptr addrspace(1) noalias readonly %a, i32 %n) {
entry:
  %i = tail call i32 @llvm.amdgcn.workitem.id.x()
  %0 = zext nneg i32 %i to i64
  %pa = getelementptr [4 x i8], ptr addrspace(1) %a, i64 %0
  %va = load i32, ptr addrspace(1) %pa, align 4
  %smax = tail call i32 @llvm.smax.i32(i32 %n, i32 1)
  br label %loop

loop:
  %k = phi i32 [ 0, %entry ], [ %k1, %loop ]
  %s = phi i32 [ 0, %entry ], [ %s1, %loop ]
  %t = mul i32 %s, 3
  %s1 = add i32 %t, %va
  %k1 = add nuw nsw i32 %k, 0
  %exitcond.not = icmp eq i32 %k1, %smax
  br i1 %exitcond.not, label %exit, label %loop

exit:
  %po = getelementptr [4 x i8], ptr addrspace(1) %out, i64 %0
  store i32 %s1, ptr addrspace(1) %po, align 4
  ret void
}
"
example : cfSrcAnalyze (ll_def_of% ctr0_src "k") (ll_dl_of% ctr0_src) = none := by decide +kernel

/-- The counter steps by 2: not `e0 + j`. -/
def ctr2_src : String := "target datalayout = \"e-p:64:64-p1:64:64-p2:32:32-p3:32:32-p4:64:64-p5:32:32-p6:32:32-p7:160:256:256:32-p8:128:128:128:48-p9:192:256:256:32-i64:64-v16:16-v24:32-v32:32-v48:64-v96:128-v192:256-v256:256-v512:512-v1024:1024-v2048:2048-n32:64-S32-A5-G1-ni:7:8:9\"
target triple = \"amdgcn-amd-amdhsa\"

declare i32 @llvm.amdgcn.workitem.id.x()
declare i32 @llvm.smax.i32(i32, i32)

define amdgpu_kernel void @k(ptr addrspace(1) noalias %out, ptr addrspace(1) noalias readonly %a, i32 %n) {
entry:
  %i = tail call i32 @llvm.amdgcn.workitem.id.x()
  %0 = zext nneg i32 %i to i64
  %pa = getelementptr [4 x i8], ptr addrspace(1) %a, i64 %0
  %va = load i32, ptr addrspace(1) %pa, align 4
  %smax = tail call i32 @llvm.smax.i32(i32 %n, i32 1)
  br label %loop

loop:
  %k = phi i32 [ 0, %entry ], [ %k1, %loop ]
  %s = phi i32 [ 0, %entry ], [ %s1, %loop ]
  %t = mul i32 %s, 3
  %s1 = add i32 %t, %va
  %k1 = add nuw nsw i32 %k, 2
  %exitcond.not = icmp eq i32 %k1, %smax
  br i1 %exitcond.not, label %exit, label %loop

exit:
  %po = getelementptr [4 x i8], ptr addrspace(1) %out, i64 %0
  store i32 %s1, ptr addrspace(1) %po, align 4
  ret void
}
"
example : cfSrcAnalyze (ll_def_of% ctr2_src "k") (ll_dl_of% ctr2_src) = none := by decide +kernel

/-- The exit test `%k1 >s %smax` (one iteration more than `==`): the continue test
`%k1 <=s %smax` has no count form; outside the class. -/
def sgt_src : String := "target datalayout = \"e-p:64:64-p1:64:64-p2:32:32-p3:32:32-p4:64:64-p5:32:32-p6:32:32-p7:160:256:256:32-p8:128:128:128:48-p9:192:256:256:32-i64:64-v16:16-v24:32-v32:32-v48:64-v96:128-v192:256-v256:256-v512:512-v1024:1024-v2048:2048-n32:64-S32-A5-G1-ni:7:8:9\"
target triple = \"amdgcn-amd-amdhsa\"

declare i32 @llvm.amdgcn.workitem.id.x()
declare i32 @llvm.smax.i32(i32, i32)

define amdgpu_kernel void @k(ptr addrspace(1) noalias %out, ptr addrspace(1) noalias readonly %a, i32 %n) {
entry:
  %i = tail call i32 @llvm.amdgcn.workitem.id.x()
  %0 = zext nneg i32 %i to i64
  %pa = getelementptr [4 x i8], ptr addrspace(1) %a, i64 %0
  %va = load i32, ptr addrspace(1) %pa, align 4
  %smax = tail call i32 @llvm.smax.i32(i32 %n, i32 1)
  br label %loop

loop:
  %k = phi i32 [ 0, %entry ], [ %k1, %loop ]
  %s = phi i32 [ 0, %entry ], [ %s1, %loop ]
  %t = mul i32 %s, 3
  %s1 = add i32 %t, %va
  %k1 = add nuw nsw i32 %k, 1
  %exitcond.not = icmp sgt i32 %k1, %smax
  br i1 %exitcond.not, label %exit, label %loop

exit:
  %po = getelementptr [4 x i8], ptr addrspace(1) %out, i64 %0
  store i32 %s1, ptr addrspace(1) %po, align 4
  ret void
}
"
example : cfSrcAnalyze (ll_def_of% sgt_src "k") (ll_dl_of% sgt_src) = none := by decide +kernel

/-- The exit test `%k1 == %n` without the `smax`: the count is `n` (`2^32` iterations for
`n = 0`); the obligation `nuw nsw` on `%k + 1` does not hold for every iteration then, so the
analysis rejects the loop. -/
def eqn_src : String := "target datalayout = \"e-p:64:64-p1:64:64-p2:32:32-p3:32:32-p4:64:64-p5:32:32-p6:32:32-p7:160:256:256:32-p8:128:128:128:48-p9:192:256:256:32-i64:64-v16:16-v24:32-v32:32-v48:64-v96:128-v192:256-v256:256-v512:512-v1024:1024-v2048:2048-n32:64-S32-A5-G1-ni:7:8:9\"
target triple = \"amdgcn-amd-amdhsa\"

declare i32 @llvm.amdgcn.workitem.id.x()
declare i32 @llvm.smax.i32(i32, i32)

define amdgpu_kernel void @k(ptr addrspace(1) noalias %out, ptr addrspace(1) noalias readonly %a, i32 %n) {
entry:
  %i = tail call i32 @llvm.amdgcn.workitem.id.x()
  %0 = zext nneg i32 %i to i64
  %pa = getelementptr [4 x i8], ptr addrspace(1) %a, i64 %0
  %va = load i32, ptr addrspace(1) %pa, align 4
  %smax = tail call i32 @llvm.smax.i32(i32 %n, i32 1)
  br label %loop

loop:
  %k = phi i32 [ 0, %entry ], [ %k1, %loop ]
  %s = phi i32 [ 0, %entry ], [ %s1, %loop ]
  %t = mul i32 %s, 3
  %s1 = add i32 %t, %va
  %k1 = add nuw nsw i32 %k, 1
  %exitcond.not = icmp eq i32 %k1, %n
  br i1 %exitcond.not, label %exit, label %loop

exit:
  %po = getelementptr [4 x i8], ptr addrspace(1) %out, i64 %0
  store i32 %s1, ptr addrspace(1) %po, align 4
  ret void
}
"
example : cfSrcAnalyze (ll_def_of% eqn_src "k") (ll_dl_of% eqn_src) = none := by decide +kernel

/-- The same exit test with `add i32 %k, 1` (no flags): the count `n` is a fold count. -/
def eqnNF_src : String := "target datalayout = \"e-p:64:64-p1:64:64-p2:32:32-p3:32:32-p4:64:64-p5:32:32-p6:32:32-p7:160:256:256:32-p8:128:128:128:48-p9:192:256:256:32-i64:64-v16:16-v24:32-v32:32-v48:64-v96:128-v192:256-v256:256-v512:512-v1024:1024-v2048:2048-n32:64-S32-A5-G1-ni:7:8:9\"
target triple = \"amdgcn-amd-amdhsa\"

declare i32 @llvm.amdgcn.workitem.id.x()
declare i32 @llvm.smax.i32(i32, i32)

define amdgpu_kernel void @k(ptr addrspace(1) noalias %out, ptr addrspace(1) noalias readonly %a, i32 %n) {
entry:
  %i = tail call i32 @llvm.amdgcn.workitem.id.x()
  %0 = zext nneg i32 %i to i64
  %pa = getelementptr [4 x i8], ptr addrspace(1) %a, i64 %0
  %va = load i32, ptr addrspace(1) %pa, align 4
  %smax = tail call i32 @llvm.smax.i32(i32 %n, i32 1)
  br label %loop

loop:
  %k = phi i32 [ 0, %entry ], [ %k1, %loop ]
  %s = phi i32 [ 0, %entry ], [ %s1, %loop ]
  %t = mul i32 %s, 3
  %s1 = add i32 %t, %va
  %k1 = add i32 %k, 1
  %exitcond.not = icmp eq i32 %k1, %n
  br i1 %exitcond.not, label %exit, label %loop

exit:
  %po = getelementptr [4 x i8], ptr addrspace(1) %out, i64 %0
  store i32 %s1, ptr addrspace(1) %po, align 4
  ret void
}
"
example : (cfSrcAnalyze (ll_def_of% eqnNF_src "k") (ll_dl_of% eqnNF_src)).map (·.val) =
    some (.fold ⟨xBase, .arg 2, .const 0, .ac .add (.ac .mul (.arg accIx) (.const 3)) (.buf 1)⟩
      (.leaf (.arg xBase))) := by decide +kernel

end RjLLVMTest.CFGLoops
