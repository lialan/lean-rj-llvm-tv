target datalayout = "e-p:64:64-p1:64:64-p2:32:32-p3:32:32-p4:64:64-p5:32:32-p6:32:32-p7:160:256:256:32-p8:128:128:128:48-p9:192:256:256:32-i64:64-v16:16-v24:32-v32:32-v48:64-v96:128-v192:256-v256:256-v512:512-v1024:1024-v2048:2048-n32:64-S32-A5-G1-ni:7:8:9"
target triple = "amdgcn-amd-amdhsa"

declare i32 @llvm.amdgcn.workitem.id.x()
declare i32 @llvm.amdgcn.raw.ptr.buffer.load.i32(ptr addrspace(8), i32, i32, i32 immarg)

; out[i] = buffer_load(rsrc, 4 * i + 16) ^ k: the voffset add is nuw nsw, so the constant folds into
; the immediate offset (the shape of llvm/test/CodeGen/AMDGPU/buffer-load-imm-offset-slsr.ll). The
; last four work-items read past num_records = 128 and get 0.
define amdgpu_kernel void @bufslsr_i32_gisel(ptr addrspace(1) noalias %out, ptr addrspace(8) %rsrc, i32 %k) {
entry:
  %i = call i32 @llvm.amdgcn.workitem.id.x()
  %off = shl nuw nsw i32 %i, 2
  %off16 = add nuw nsw i32 %off, 16
  %v = call i32 @llvm.amdgcn.raw.ptr.buffer.load.i32(ptr addrspace(8) %rsrc, i32 %off16, i32 0, i32 0)
  %r = xor i32 %v, %k
  %po = getelementptr i32, ptr addrspace(1) %out, i32 %i
  store i32 %r, ptr addrspace(1) %po
  ret void
}
