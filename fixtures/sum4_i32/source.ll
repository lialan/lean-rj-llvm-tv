target datalayout = "e-p:64:64-p1:64:64-p2:32:32-p3:32:32-p4:64:64-p5:32:32-p6:32:32-p7:160:256:256:32-p8:128:128:128:48-p9:192:256:256:32-i64:64-v16:16-v24:32-v32:32-v48:64-v96:128-v192:256-v256:256-v512:512-v1024:1024-v2048:2048-n32:64-S32-A5-G1-ni:7:8:9"
target triple = "amdgcn-amd-amdhsa"

declare i32 @llvm.amdgcn.workitem.id.x()
; A loop with a constant trip count of 4 (unrolling disabled by llvm.loop metadata):
;   s = 0; for (k = 0; k < 4; k++) s = s * 3 + a[i]; out[i] = s;
define amdgpu_kernel void @sum4_i32(ptr addrspace(1) noalias %out, ptr addrspace(1) noalias readonly %a) {
entry:
  %i = call i32 @llvm.amdgcn.workitem.id.x()
  %pa = getelementptr i32, ptr addrspace(1) %a, i32 %i
  %po = getelementptr i32, ptr addrspace(1) %out, i32 %i
  %va = load i32, ptr addrspace(1) %pa, align 4
  br label %loop
loop:
  %k = phi i32 [ 0, %entry ], [ %k1, %loop ]
  %s = phi i32 [ 0, %entry ], [ %s1, %loop ]
  %t = mul i32 %s, 3
  %s1 = add i32 %t, %va
  %k1 = add i32 %k, 1
  %c = icmp ult i32 %k1, 4
  br i1 %c, label %loop, label %exit, !llvm.loop !0
exit:
  store i32 %s1, ptr addrspace(1) %po, align 4
  ret void
}
!0 = distinct !{!0, !1}
!1 = !{!"llvm.loop.unroll.disable"}
