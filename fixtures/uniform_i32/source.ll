target datalayout = "e-p:64:64-p1:64:64-p2:32:32-p3:32:32-p4:64:64-p5:32:32-p6:32:32-p7:160:256:256:32-p8:128:128:128:48-p9:192:256:256:32-i64:64-v16:16-v24:32-v32:32-v48:64-v96:128-v192:256-v256:256-v512:512-v1024:1024-v2048:2048-n32:64-S32-A5-G1-ni:7:8:9"
target triple = "amdgcn-amd-amdhsa"

declare i32 @llvm.amdgcn.workitem.id.x()
; A uniform branch on a kernel argument:
;   r = (n > 0) ? a[i] + n : (b[i] ^ 5) - n;
;   out[i] = ((((r * i) ^ n) << 3) + r) | i
; The join block is long enough that llc does not tail-duplicate the store into the arms.
; The arms load different buffers (no dereferenceable attribute), so the loads cannot be hoisted:
; llc keeps a uniform branch (s_cmp, s_cbranch_scc).
define amdgpu_kernel void @uniform_i32(ptr addrspace(1) noalias %out, ptr addrspace(1) noalias readonly %a,
                                       ptr addrspace(1) noalias readonly %b, i32 %n) {
entry:
  %i = call i32 @llvm.amdgcn.workitem.id.x()
  %po = getelementptr i32, ptr addrspace(1) %out, i32 %i
  %c = icmp sgt i32 %n, 0
  br i1 %c, label %then, label %else
then:
  %pa = getelementptr i32, ptr addrspace(1) %a, i32 %i
  %va = load i32, ptr addrspace(1) %pa, align 4
  %s = add i32 %va, %n
  br label %end
else:
  %pb = getelementptr i32, ptr addrspace(1) %b, i32 %i
  %vb = load i32, ptr addrspace(1) %pb, align 4
  %x = xor i32 %vb, 5
  %d = sub i32 %x, %n
  br label %end
end:
  %r = phi i32 [ %s, %then ], [ %d, %else ]
  %r1 = mul i32 %r, %i
  %r2 = xor i32 %r1, %n
  %r3 = shl i32 %r2, 3
  %r4 = add i32 %r3, %r
  %r5 = or i32 %r4, %i
  store i32 %r5, ptr addrspace(1) %po, align 4
  ret void
}
