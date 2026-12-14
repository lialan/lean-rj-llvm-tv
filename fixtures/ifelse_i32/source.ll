target datalayout = "e-p:64:64-p1:64:64-p2:32:32-p3:32:32-p4:64:64-p5:32:32-p6:32:32-p7:160:256:256:32-p8:128:128:128:48-p9:192:256:256:32-i64:64-v16:16-v24:32-v32:32-v48:64-v96:128-v192:256-v256:256-v512:512-v1024:1024-v2048:2048-n32:64-S32-A5-G1-ni:7:8:9"
target triple = "amdgcn-amd-amdhsa"

declare i32 @llvm.amdgcn.workitem.id.x()
; Divergent if/else on the work-item id, a store in each arm:
;   if (i < 16) out[i] = a[i] ^ 7; else out[i] = (b[i] << 2) | i;
; opt -O3 sinks the two stores into the join block (a phi of the two values); llc -O2 keeps the
; two arms as EXEC-masked blocks (v_cmpx, s_and_not1_saveexec_b32, s_cbranch_execz, s_or_b32).
define amdgpu_kernel void @ifelse_i32(ptr addrspace(1) noalias %out, ptr addrspace(1) noalias readonly %a,
                                      ptr addrspace(1) noalias readonly %b) {
entry:
  %i = call i32 @llvm.amdgcn.workitem.id.x()
  %pa = getelementptr i32, ptr addrspace(1) %a, i32 %i
  %pb = getelementptr i32, ptr addrspace(1) %b, i32 %i
  %po = getelementptr i32, ptr addrspace(1) %out, i32 %i
  %c = icmp ult i32 %i, 16
  br i1 %c, label %then, label %else
then:
  %va = load i32, ptr addrspace(1) %pa, align 4
  %s = xor i32 %va, 7
  store i32 %s, ptr addrspace(1) %po, align 4
  br label %end
else:
  %vb = load i32, ptr addrspace(1) %pb, align 4
  %sh = shl i32 %vb, 2
  %d = or i32 %sh, %i
  store i32 %d, ptr addrspace(1) %po, align 4
  br label %end
end:
  ret void
}
