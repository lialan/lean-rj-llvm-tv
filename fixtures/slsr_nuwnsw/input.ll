; ModuleID = 'source.ll'
source_filename = "source.ll"
target datalayout = "e-p:64:64-p1:64:64-p2:32:32-p3:32:32-p4:64:64-p5:32:32-p6:32:32-p7:160:256:256:32-p8:128:128:128:48-p9:192:256:256:32-i64:64-v16:16-v24:32-v32:32-v48:64-v96:128-v192:256-v256:256-v512:512-v1024:1024-v2048:2048-n32:64-S32-A5-G1-ni:7:8:9"
target triple = "amdgcn-amd-amdhsa"

; Function Attrs: mustprogress nofree norecurse nosync nounwind willreturn memory(argmem: readwrite)
define amdgpu_kernel void @slsr_nuwnsw(ptr addrspace(8) nofree readonly captures(none) %rsrc, ptr addrspace(1) nofree writeonly captures(none) %out) local_unnamed_addr #0 {
  %tid = tail call i32 @llvm.amdgcn.workitem.id.x()
  %o = shl nuw nsw i32 %tid, 2
  %a = tail call i32 @llvm.amdgcn.raw.ptr.buffer.load.i32(ptr addrspace(8) %rsrc, i32 %o, i32 0, i32 0)
  %o1 = add nuw nsw i32 %o, 16
  %b = tail call i32 @llvm.amdgcn.raw.ptr.buffer.load.i32(ptr addrspace(8) %rsrc, i32 %o1, i32 0, i32 0)
  %o2 = add nuw nsw i32 %o, 32
  %c = tail call i32 @llvm.amdgcn.raw.ptr.buffer.load.i32(ptr addrspace(8) %rsrc, i32 %o2, i32 0, i32 0)
  %o3 = add nuw nsw i32 %o, 48
  %d = tail call i32 @llvm.amdgcn.raw.ptr.buffer.load.i32(ptr addrspace(8) %rsrc, i32 %o3, i32 0, i32 0)
  %s1 = add i32 %b, %a
  %s2 = add i32 %s1, %c
  %s3 = add i32 %s2, %d
  %tid64 = zext nneg i32 %tid to i64
  %gep = getelementptr inbounds nuw [4 x i8], ptr addrspace(1) %out, i64 %tid64
  store i32 %s3, ptr addrspace(1) %gep, align 4
  ret void
}

; Function Attrs: mustprogress nocallback nofree nosync nounwind speculatable willreturn memory(none)
declare noundef range(i32 0, 1024) i32 @llvm.amdgcn.workitem.id.x() #1

; Function Attrs: mustprogress nocallback nofree nosync nounwind willreturn memory(argmem: read)
declare i32 @llvm.amdgcn.raw.ptr.buffer.load.i32(ptr addrspace(8) readonly captures(none), i32, i32, i32 immarg) #2

attributes #0 = { mustprogress nofree norecurse nosync nounwind willreturn memory(argmem: readwrite) "amdgpu-no-cluster-id-x" "amdgpu-no-cluster-id-y" "amdgpu-no-cluster-id-z" "amdgpu-no-completion-action" "amdgpu-no-default-queue" "amdgpu-no-dispatch-id" "amdgpu-no-dispatch-ptr" "amdgpu-no-flat-scratch-init" "amdgpu-no-heap-ptr" "amdgpu-no-hostcall-ptr" "amdgpu-no-implicitarg-ptr" "amdgpu-no-lds-dma" "amdgpu-no-lds-kernel-id" "amdgpu-no-multigrid-sync-arg" "amdgpu-no-queue-ptr" "amdgpu-no-workgroup-id-x" "amdgpu-no-workgroup-id-y" "amdgpu-no-workgroup-id-z" "amdgpu-no-workitem-id-y" "amdgpu-no-workitem-id-z" "amdgpu-no-wwm" "target-cpu"="gfx1250" "target-features"="+wavefrontsize32" }
attributes #1 = { mustprogress nocallback nofree nosync nounwind speculatable willreturn memory(none) "target-cpu"="gfx1250" "target-features"="+wavefrontsize32" }
attributes #2 = { mustprogress nocallback nofree nosync nounwind willreturn memory(argmem: read) "target-cpu"="gfx1250" "target-features"="+wavefrontsize32" }
