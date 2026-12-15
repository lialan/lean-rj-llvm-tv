; ModuleID = 'source.ll'
source_filename = "source.ll"
target datalayout = "e-p:64:64-p1:64:64-p2:32:32-p3:32:32-p4:64:64-p5:32:32-p6:32:32-p7:160:256:256:32-p8:128:128:128:48-p9:192:256:256:32-i64:64-v16:16-v24:32-v32:32-v48:64-v96:128-v192:256-v256:256-v512:512-v1024:1024-v2048:2048-n32:64-S32-A5-G1-ni:7:8:9"
target triple = "amdgcn-amd-amdhsa"

; Function Attrs: mustprogress nocallback nofree nosync nounwind speculatable willreturn memory(none)
declare noundef range(i32 0, 1024) i32 @llvm.amdgcn.workitem.id.x() #0

; Function Attrs: mustprogress nofree norecurse nosync nounwind willreturn memory(argmem: readwrite)
define amdgpu_kernel void @t_max_i16_v_test_imax_sge_v3i16(ptr addrspace(1) nofree writeonly captures(none) %out, ptr addrspace(1) nofree readonly captures(none) %aptr, ptr addrspace(1) nofree readonly captures(none) %bptr) local_unnamed_addr #1 {
  %tid = tail call i32 @llvm.amdgcn.workitem.id.x() #3
  %1 = zext nneg i32 %tid to i64
  %gep0 = getelementptr [8 x i8], ptr addrspace(1) %aptr, i64 %1
  %gep1 = getelementptr [8 x i8], ptr addrspace(1) %bptr, i64 %1
  %outgep = getelementptr [8 x i8], ptr addrspace(1) %out, i64 %1
  %a = load <3 x i16>, ptr addrspace(1) %gep0, align 4
  %b = load <3 x i16>, ptr addrspace(1) %gep1, align 4
  %val = tail call <3 x i16> @llvm.smax.v3i16(<3 x i16> %a, <3 x i16> %b)
  store <3 x i16> %val, ptr addrspace(1) %outgep, align 4
  ret void
}

; Function Attrs: nocallback nocreateundeforpoison nofree nosync nounwind speculatable willreturn memory(none)
declare <3 x i16> @llvm.smax.v3i16(<3 x i16>, <3 x i16>) #2

attributes #0 = { mustprogress nocallback nofree nosync nounwind speculatable willreturn memory(none) "target-cpu"="gfx1250" "target-features"="+wavefrontsize32" }
attributes #1 = { mustprogress nofree norecurse nosync nounwind willreturn memory(argmem: readwrite) "amdgpu-no-cluster-id-x" "amdgpu-no-cluster-id-y" "amdgpu-no-cluster-id-z" "amdgpu-no-completion-action" "amdgpu-no-default-queue" "amdgpu-no-dispatch-id" "amdgpu-no-dispatch-ptr" "amdgpu-no-flat-scratch-init" "amdgpu-no-heap-ptr" "amdgpu-no-hostcall-ptr" "amdgpu-no-implicitarg-ptr" "amdgpu-no-lds-dma" "amdgpu-no-lds-kernel-id" "amdgpu-no-multigrid-sync-arg" "amdgpu-no-queue-ptr" "amdgpu-no-workgroup-id-x" "amdgpu-no-workgroup-id-y" "amdgpu-no-workgroup-id-z" "amdgpu-no-workitem-id-x" "amdgpu-no-workitem-id-y" "amdgpu-no-workitem-id-z" "amdgpu-no-wwm" "target-cpu"="gfx1250" "target-features"="+wavefrontsize32" }
attributes #2 = { nocallback nocreateundeforpoison nofree nosync nounwind speculatable willreturn memory(none) }
attributes #3 = { nounwind memory(none) }
