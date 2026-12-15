target datalayout = "e-p:64:64-p1:64:64-p2:32:32-p3:32:32-p4:64:64-p5:32:32-p6:32:32-p7:160:256:256:32-p8:128:128:128:48-p9:192:256:256:32-i64:64-v16:16-v24:32-v32:32-v48:64-v96:128-v192:256-v256:256-v512:512-v1024:1024-v2048:2048-n32:64-S32-A5-G1-ni:7:8:9"
target triple = "amdgcn-amd-amdhsa"

declare i32 @llvm.amdgcn.workitem.id.x()
declare i32 @llvm.amdgcn.raw.ptr.buffer.load.i32(ptr addrspace(8), i32, i32, i32 immarg)
declare void @llvm.amdgcn.raw.ptr.buffer.store.i32(i32, ptr addrspace(8), i32, i32, i32 immarg)

; buffer_store(dst, 4 * i, buffer_load(src, 4 * i) - k): a buffer load and a buffer store.
define amdgpu_kernel void @bufcopy_i32_gisel(ptr addrspace(8) %dst, ptr addrspace(8) %src, i32 %k) {
entry:
  %i = call i32 @llvm.amdgcn.workitem.id.x()
  %off = shl i32 %i, 2
  %v = call i32 @llvm.amdgcn.raw.ptr.buffer.load.i32(ptr addrspace(8) %src, i32 %off, i32 0, i32 0)
  %r = sub i32 %v, %k
  call void @llvm.amdgcn.raw.ptr.buffer.store.i32(i32 %r, ptr addrspace(8) %dst, i32 %off, i32 0, i32 0)
  ret void
}
