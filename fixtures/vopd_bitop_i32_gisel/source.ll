target datalayout = "e-p:64:64-p1:64:64-p2:32:32-p3:32:32-p4:64:64-p5:32:32-p6:32:32-p7:160:256:256:32-p8:128:128:128:48-p9:192:256:256:32-i64:64-v16:16-v24:32-v32:32-v48:64-v96:128-v192:256-v256:256-v512:512-v1024:1024-v2048:2048-n32:64-S32-A5-G1-ni:7:8:9"
target triple = "amdgcn-amd-amdhsa"

declare i32 @llvm.amdgcn.workitem.id.x()

; out[i] = ((a[i] - b[i]) & (b[i] >>s 7)) - (a[i] << 4): with -global-isel=1 at O3 two VOPD
; pairs (v_dual_sub_nc_u32 :: v_dual_ashrrev_i32, v_dual_lshlrev_b32 :: v_dual_bitop2_b32
; bitop3:0x40, an AND); in the first one the Y half writes a VGPR that the X half reads.
define amdgpu_kernel void @vopd_bitop_i32_gisel(ptr addrspace(1) noalias %out, ptr addrspace(1) noalias readonly %a, ptr addrspace(1) noalias readonly %b) {
entry:
  %i = call i32 @llvm.amdgcn.workitem.id.x()
  %pa = getelementptr i32, ptr addrspace(1) %a, i32 %i
  %pb = getelementptr i32, ptr addrspace(1) %b, i32 %i
  %va = load i32, ptr addrspace(1) %pa, align 4
  %vb = load i32, ptr addrspace(1) %pb, align 4
  %x = sub i32 %va, %vb
  %y = shl i32 %va, 4
  %w = ashr i32 %vb, 7
  %u = and i32 %x, %w
  %z = sub i32 %u, %y
  %po = getelementptr i32, ptr addrspace(1) %out, i32 %i
  store i32 %z, ptr addrspace(1) %po, align 4
  ret void
}
