target datalayout = "e-p:64:64-p1:64:64-p2:32:32-p3:32:32-p4:64:64-p5:32:32-p6:32:32-p7:160:256:256:32-p8:128:128:128:48-p9:192:256:256:32-i64:64-v16:16-v24:32-v32:32-v48:64-v96:128-v192:256-v256:256-v512:512-v1024:1024-v2048:2048-n32:64-S32-A5-G1-ni:7:8:9"
target triple = "amdgcn-amd-amdhsa"

declare i32 @llvm.amdgcn.workitem.id.x()
declare i32 @llvm.smax.i32(i32, i32)
declare i32 @llvm.smin.i32(i32, i32)

; out[i] = ((a[i] << 3) - smin(a[i], b[i])) ^ (smax(a[i], b[i]) >> 2): at O3 two VOPD pairs
; (v_dual_lshlrev_b32 :: v_dual_min_i32, v_dual_sub_nc_u32 :: v_dual_max_i32); in the second one
; the X half writes a VGPR that the Y half reads (Y reads the value before the pair).
define amdgpu_kernel void @vopd_i32(ptr addrspace(1) noalias %out, ptr addrspace(1) noalias readonly %a, ptr addrspace(1) noalias readonly %b) {
entry:
  %i = call i32 @llvm.amdgcn.workitem.id.x()
  %pa = getelementptr i32, ptr addrspace(1) %a, i32 %i
  %pb = getelementptr i32, ptr addrspace(1) %b, i32 %i
  %va = load i32, ptr addrspace(1) %pa, align 4
  %vb = load i32, ptr addrspace(1) %pb, align 4
  %x = shl i32 %va, 3
  %m = call i32 @llvm.smin.i32(i32 %va, i32 %vb)
  %n = call i32 @llvm.smax.i32(i32 %va, i32 %vb)
  %y = sub i32 %x, %m
  %w = lshr i32 %n, 2
  %z = xor i32 %y, %w
  %po = getelementptr i32, ptr addrspace(1) %out, i32 %i
  store i32 %z, ptr addrspace(1) %po, align 4
  ret void
}
