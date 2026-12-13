	.amdgcn_target "amdgcn-amd-amdhsa-unknown-gfx1250"
	.amdhsa_code_object_version 6
	.text
	.globl	add3                            ; -- Begin function add3
	.p2align	7
	.type	add3,@function
add3:                                   ; @add3
; %bb.0:                                ; %entry
	s_wait_loadcnt_dscnt 0x0
	s_wait_kmcnt 0x0
	v_add3_u32 v0, v1, v0, v2
	s_set_pc_i64 s[30:31]
.Lfunc_end0:
	.size	add3, .Lfunc_end0-add3
                                        ; -- End function
	.set .Ladd3.num_vgpr, 3
	.set .Ladd3.num_agpr, 0
	.set .Ladd3.numbered_sgpr, 32
	.set .Ladd3.num_named_barrier, 0
	.set .Ladd3.private_seg_size, 0
	.set .Ladd3.uses_vcc, 0
	.set .Ladd3.uses_flat_scratch, 0
	.set .Ladd3.has_dyn_sized_stack, 0
	.set .Ladd3.has_recursion, 0
	.set .Ladd3.has_indirect_call, 0
	.section	.AMDGPU.csdata,"",@progbits
; Function info:
; codeLenInByte = 20
; TotalNumSgprs: 32
; NumVgprs: 3
; ScratchSize: 0
; MemoryBound: 0
	.text
	.p2alignl 7, 3214868480
	.fill 96, 4, 3214868480
	.section	.AMDGPU.gpr_maximums,"",@progbits
	.set amdgpu.max_num_vgpr, 3
	.set amdgpu.max_num_agpr, 0
	.set amdgpu.max_num_sgpr, 32
	.set amdgpu.max_num_named_barrier, 0
	.text
	.section	".note.GNU-stack","",@progbits
	.amdgpu_metadata
---
amdhsa.kernels:  []
amdhsa.target:   amdgcn-amd-amdhsa-unknown-gfx1250
amdhsa.version:
  - 1
  - 2
...

	.end_amdgpu_metadata
