; ModuleID = 'source.ll'
source_filename = "source.ll"
target datalayout = "e-p:64:64-p1:64:64-p2:32:32-p3:32:32-p4:64:64-p5:32:32-p6:32:32-p7:160:256:256:32-p8:128:128:128:48-p9:192:256:256:32-i64:64-v16:16-v24:32-v32:32-v48:64-v96:128-v192:256-v256:256-v512:512-v1024:1024-v2048:2048-n32:64-S32-A5-G1-ni:7:8:9"
target triple = "amdgcn-amd-amdhsa"

; Function Attrs: mustprogress nocallback nofree nosync nounwind speculatable willreturn memory(none)
declare noundef range(i32 0, 1024) i32 @llvm.amdgcn.workitem.id.x() #0

; Function Attrs: mustprogress nocallback nocreateundeforpoison nofree nosync nounwind speculatable willreturn memory(none)
declare i32 @llvm.smax.i32(i32, i32) #1

; Function Attrs: mustprogress nocallback nocreateundeforpoison nofree nosync nounwind speculatable willreturn memory(none)
declare i32 @llvm.smin.i32(i32, i32) #1

; Function Attrs: mustprogress nofree norecurse nosync nounwind willreturn memory(argmem: readwrite)
define amdgpu_kernel void @vopd_i32(ptr addrspace(1) noalias nofree writeonly captures(none) %out, ptr addrspace(1) noalias readonly captures(none) %a, ptr addrspace(1) noalias readonly captures(none) %b) local_unnamed_addr #2 {
entry:
  %i = tail call i32 @llvm.amdgcn.workitem.id.x()
  %0 = zext nneg i32 %i to i64
  %pa = getelementptr [4 x i8], ptr addrspace(1) %a, i64 %0
  %pb = getelementptr [4 x i8], ptr addrspace(1) %b, i64 %0
  %va = load i32, ptr addrspace(1) %pa, align 4
  %vb = load i32, ptr addrspace(1) %pb, align 4
  %x = shl i32 %va, 3
  %m = tail call i32 @llvm.smin.i32(i32 %va, i32 %vb)
  %n = tail call i32 @llvm.smax.i32(i32 %va, i32 %vb)
  %y = sub i32 %x, %m
  %w = lshr i32 %n, 2
  %z = xor i32 %y, %w
  %po = getelementptr [4 x i8], ptr addrspace(1) %out, i64 %0
  store i32 %z, ptr addrspace(1) %po, align 4
  ret void
}

attributes #0 = { mustprogress nocallback nofree nosync nounwind speculatable willreturn memory(none) "target-cpu"="gfx1250" "target-features"="+wavefrontsize32" }
attributes #1 = { mustprogress nocallback nocreateundeforpoison nofree nosync nounwind speculatable willreturn memory(none) "target-cpu"="gfx1250" "target-features"="+wavefrontsize32" }
attributes #2 = { mustprogress nofree norecurse nosync nounwind willreturn memory(argmem: readwrite) "amdgpu-no-cluster-id-x" "amdgpu-no-cluster-id-y" "amdgpu-no-cluster-id-z" "amdgpu-no-completion-action" "amdgpu-no-default-queue" "amdgpu-no-dispatch-id" "amdgpu-no-dispatch-ptr" "amdgpu-no-flat-scratch-init" "amdgpu-no-heap-ptr" "amdgpu-no-hostcall-ptr" "amdgpu-no-implicitarg-ptr" "amdgpu-no-lds-dma" "amdgpu-no-lds-kernel-id" "amdgpu-no-multigrid-sync-arg" "amdgpu-no-queue-ptr" "amdgpu-no-workgroup-id-x" "amdgpu-no-workgroup-id-y" "amdgpu-no-workgroup-id-z" "amdgpu-no-workitem-id-x" "amdgpu-no-workitem-id-y" "amdgpu-no-workitem-id-z" "amdgpu-no-wwm" "target-cpu"="gfx1250" "target-features"="+wavefrontsize32" }
