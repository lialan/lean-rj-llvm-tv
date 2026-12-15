	.amdgcn_target "amdgcn-amd-amdhsa-unknown-gfx1250"
	.amdhsa_code_object_version 6
	.text
	.globl	t_cvt_f32_ubyte_load_v7i8_to_v7f32 ; -- Begin function t_cvt_f32_ubyte_load_v7i8_to_v7f32
	.p2align	8
	.type	t_cvt_f32_ubyte_load_v7i8_to_v7f32,@function
t_cvt_f32_ubyte_load_v7i8_to_v7f32:     ; @t_cvt_f32_ubyte_load_v7i8_to_v7f32
; %bb.0:
	s_setreg_imm32_b32 hwreg(HW_REG_WAVE_MODE, 25, 1), 1 ;  msbs: dst=0 src0=0 src1=0 src2=0
	s_mov_b64 s[64:65], 0
	v_nop
	global_prefetch_b8 v0, s[64:65] scope:SCOPE_SE
	s_load_b128 s[0:3], s[0:1], 0x0 nv
	v_dual_lshlrev_b32 v7, 3, v0 :: v_dual_lshlrev_b32 v8, 5, v0
	s_wait_kmcnt 0x0
	s_clause 0x2
	global_load_u16 v1, v7, s[2:3] offset:4
	global_load_u8 v2, v7, s[2:3] offset:6
	global_load_b32 v4, v7, s[2:3]
	s_wait_loadcnt 0x2
	v_cvt_u32_u16_e32 v9, v1.l
	s_wait_loadcnt 0x1
	v_cvt_f32_ubyte0_e32 v6, v2
	s_wait_loadcnt 0x0
	v_cvt_f32_ubyte3_e32 v3, v4
	v_cvt_f32_ubyte2_e32 v2, v4
	v_cvt_f32_ubyte1_e32 v1, v4
	v_cvt_f32_ubyte0_e32 v0, v4
	v_cvt_f32_ubyte1_e32 v5, v9
	v_cvt_f32_ubyte0_e32 v4, v9
	s_clause 0x1
	global_store_b128 v8, v[0:3], s[0:1]
	global_store_b96 v8, v[4:6], s[0:1] offset:16
	s_endpgm
.Lfunc_end0:
	.size	t_cvt_f32_ubyte_load_v7i8_to_v7f32, .Lfunc_end0-t_cvt_f32_ubyte_load_v7i8_to_v7f32
	.section	.rodata,"a",@progbits
	.p2align	6, 0x0
	.amdhsa_kernel t_cvt_f32_ubyte_load_v7i8_to_v7f32
		.amdhsa_group_segment_fixed_size 0
		.amdhsa_private_segment_fixed_size 0
		.amdhsa_kernarg_size 16
		.amdhsa_user_sgpr_count 2
		.amdhsa_user_sgpr_dispatch_ptr 0
		.amdhsa_user_sgpr_queue_ptr 0
		.amdhsa_user_sgpr_kernarg_segment_ptr 1
		.amdhsa_user_sgpr_dispatch_id 0
		.amdhsa_user_sgpr_kernarg_preload_length 0
		.amdhsa_user_sgpr_kernarg_preload_offset 0
		.amdhsa_user_sgpr_private_segment_size 0
		.amdhsa_wavefront_size32 1
		.amdhsa_uses_dynamic_stack 0
		.amdhsa_enable_private_segment 0
		.amdhsa_system_sgpr_workgroup_id_x 1
		.amdhsa_system_sgpr_workgroup_id_y 0
		.amdhsa_system_sgpr_workgroup_id_z 0
		.amdhsa_system_sgpr_workgroup_info 0
		.amdhsa_system_vgpr_workitem_id 0
		.amdhsa_next_free_vgpr 10
		.amdhsa_next_free_sgpr 66
		.amdhsa_named_barrier_count 0
		.amdhsa_reserve_vcc 0
		.amdhsa_float_round_mode_32 0
		.amdhsa_float_round_mode_16_64 0
		.amdhsa_float_denorm_mode_32 3
		.amdhsa_float_denorm_mode_16_64 3
		.amdhsa_fp16_overflow 0
		.amdhsa_memory_ordered 1
		.amdhsa_forward_progress 1
		.amdhsa_inst_pref_size ((instprefsize(.Lfunc_end0-t_cvt_f32_ubyte_load_v7i8_to_v7f32)<<4)&4080)>>4
		.amdhsa_round_robin_scheduling 0
		.amdhsa_exception_fp_ieee_invalid_op 0
		.amdhsa_exception_fp_denorm_src 0
		.amdhsa_exception_fp_ieee_div_zero 0
		.amdhsa_exception_fp_ieee_overflow 0
		.amdhsa_exception_fp_ieee_underflow 0
		.amdhsa_exception_fp_ieee_inexact 0
		.amdhsa_exception_int_div_zero 0
	.end_amdhsa_kernel
	.text
                                        ; -- End function
	.set .Lt_cvt_f32_ubyte_load_v7i8_to_v7f32.num_vgpr, 10
	.set .Lt_cvt_f32_ubyte_load_v7i8_to_v7f32.num_agpr, 0
	.set .Lt_cvt_f32_ubyte_load_v7i8_to_v7f32.numbered_sgpr, 66
	.set .Lt_cvt_f32_ubyte_load_v7i8_to_v7f32.num_named_barrier, 0
	.set .Lt_cvt_f32_ubyte_load_v7i8_to_v7f32.private_seg_size, 0
	.set .Lt_cvt_f32_ubyte_load_v7i8_to_v7f32.uses_vcc, 0
	.set .Lt_cvt_f32_ubyte_load_v7i8_to_v7f32.uses_flat_scratch, 0
	.set .Lt_cvt_f32_ubyte_load_v7i8_to_v7f32.has_dyn_sized_stack, 0
	.set .Lt_cvt_f32_ubyte_load_v7i8_to_v7f32.has_recursion, 0
	.set .Lt_cvt_f32_ubyte_load_v7i8_to_v7f32.has_indirect_call, 0
	.section	.AMDGPU.csdata,"",@progbits
; Kernel info:
; codeLenInByte = 168
; TotalNumSgprs: 66
; NumVgprs: 10
; ScratchSize: 0
; MemoryBound: 1
; FloatMode: 240
; IeeeMode: 1
; LDSByteSize: 0 bytes/workgroup (compile time only)
; SGPRBlocks: 0
; VGPRBlocks: 0
; NumSGPRsForWavesPerEU: 66
; NumVGPRsForWavesPerEU: 10
; NamedBarCnt: 0
; Occupancy: 16
; WaveLimiterHint : 1
; COMPUTE_PGM_RSRC2:SCRATCH_EN: 0
; COMPUTE_PGM_RSRC2:USER_SGPR: 2
; COMPUTE_PGM_RSRC2:TRAP_HANDLER: 0
; COMPUTE_PGM_RSRC2:TGID_X_EN: 1
; COMPUTE_PGM_RSRC2:TGID_Y_EN: 0
; COMPUTE_PGM_RSRC2:TGID_Z_EN: 0
; COMPUTE_PGM_RSRC2:TIDIG_COMP_CNT: 0
	.text
	.p2alignl 7, 3214868480
	.fill 96, 4, 3214868480
	.section	.AMDGPU.gpr_maximums,"",@progbits
	.set amdgpu.max_num_vgpr, 0
	.set amdgpu.max_num_agpr, 0
	.set amdgpu.max_num_sgpr, 0
	.set amdgpu.max_num_named_barrier, 0
	.text
	.section	".note.GNU-stack","",@progbits
	.amdgpu_metadata
---
amdhsa.kernels:
  - .args:
      - .actual_access:  write_only
        .address_space:  global
        .name:           out
        .offset:         0
        .size:           8
        .value_kind:     global_buffer
      - .actual_access:  read_only
        .address_space:  global
        .name:           in
        .offset:         8
        .size:           8
        .value_kind:     global_buffer
    .group_segment_fixed_size: 0
    .kernarg_segment_align: 8
    .kernarg_segment_size: 16
    .max_flat_workgroup_size: 1024
    .name:           t_cvt_f32_ubyte_load_v7i8_to_v7f32
    .private_segment_fixed_size: 0
    .sgpr_count:     66
    .sgpr_spill_count: 0
    .symbol:         t_cvt_f32_ubyte_load_v7i8_to_v7f32.kd
    .uses_dynamic_stack: false
    .vgpr_count:     10
    .vgpr_spill_count: 0
    .wavefront_size: 32
amdhsa.target:   amdgcn-amd-amdhsa-unknown-gfx1250
amdhsa.version:
  - 1
  - 2
...

	.end_amdgpu_metadata
