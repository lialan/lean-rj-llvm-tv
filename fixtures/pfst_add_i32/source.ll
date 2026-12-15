target datalayout = "e-p:64:64-p1:64:64-p2:32:32-p3:32:32-p4:64:64-p5:32:32-p6:32:32-p7:160:256:256:32-p8:128:128:128:48-p9:192:256:256:32-i64:64-v16:16-v24:32-v32:32-v48:64-v96:128-v192:256-v256:256-v512:512-v1024:1024-v2048:2048-n32:64-S32-A5-G1-ni:7:8:9"
target triple = "amdgcn-amd-amdhsa"

declare i32 @llvm.amdgcn.workitem.id.x()
declare void @llvm.amdgcn.global.prefetch(ptr addrspace(1), i32)

; out[i] = a[i] + b[i]; then global.prefetch(out + 4*i + 512): a prefetch next to the store
; (llvm/llvm-project#250822 changes how prefetches are ordered around stores).
define amdgpu_kernel void @pfst_add_i32(ptr addrspace(1) noalias %out, ptr addrspace(1) noalias readonly %a,
                                        ptr addrspace(1) noalias readonly %b) {
entry:
  %i = call i32 @llvm.amdgcn.workitem.id.x()
  %pa = getelementptr i32, ptr addrspace(1) %a, i32 %i
  %pb = getelementptr i32, ptr addrspace(1) %b, i32 %i
  %va = load i32, ptr addrspace(1) %pa, align 4
  %vb = load i32, ptr addrspace(1) %pb, align 4
  %y = add i32 %va, %vb
  %po = getelementptr i32, ptr addrspace(1) %out, i32 %i
  store i32 %y, ptr addrspace(1) %po, align 4
  %pf = getelementptr i8, ptr addrspace(1) %po, i64 512
  call void @llvm.amdgcn.global.prefetch(ptr addrspace(1) %pf, i32 0)
  ret void
}
