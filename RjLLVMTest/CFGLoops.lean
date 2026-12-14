-- SPDX-License-Identifier: MIT
import RjLLVM.Gen.CFG.Examples

/-!
# Control flow: loops whose trip count is a kernel argument

`sum_n_i32` (`fixtures/sum_n_i32`): `s = s * 3 + a[i]` repeated `smax(n, 1)` times, `n` a kernel
argument. The source walk summarises the single-block loop as a fold (`loopSum`,
`RjLLVM.Gen.CFG.Source.Loop`): count `smax(arg 2, 1)`, initial value `0`, step
`arg accIx * 3 + buf 1`. The target analysis proposes the loop invariant at the header of the
backward `s_cbranch_scc1` (`loopItem`, `RjLLVM.Gen.CFG.Target.LoopSound`): the counter `s0` is
`smax(n, 1) - j` in iteration `j`, the accumulator `v1` is `arg accIx`; one run of the body must
reproduce the forms of iteration `j + 1`. The two folds join by `joinF` (same count, initial
value and step in the ring normal form), and `cf_tvF` gives the TV statement.

`prod_n_i32` (`fixtures/prod_n_i32`): `p = (p * a[i]) ^ b[i]` from `1`, the same count; its
loop body places `s_cmp_lg_u32` before `v_xor_b32` and two waits, so SCC must stay the compare
across them.

`smax(n, 1)` is at least 1, so a loop with `n ≤ 0` runs once on both sides (the IR after
`opt -O3` is a do-while loop with that count). The negative examples change one word of the body
or one line of the IR; each one fails the analysis or the join (UNKNOWN), never a wrong result.
-/

set_option maxRecDepth 100000

namespace RjLLVMTest.CFGLoops

open LeanNanoLlvm.AST RjLLVM.Gen RjLLVM.Gen.CFG RjLLVM.Gen.CFG.Target

attribute [local instance high] RjLLVM.ISA.fillRegs

def sum_n_i32_src : String := "; ModuleID = 'source.ll'
source_filename = \"source.ll\"
target datalayout = \"e-p:64:64-p1:64:64-p2:32:32-p3:32:32-p4:64:64-p5:32:32-p6:32:32-p7:160:256:256:32-p8:128:128:128:48-p9:192:256:256:32-i64:64-v16:16-v24:32-v32:32-v48:64-v96:128-v192:256-v256:256-v512:512-v1024:1024-v2048:2048-n32:64-S32-A5-G1-ni:7:8:9\"
target triple = \"amdgcn-amd-amdhsa\"

; Function Attrs: mustprogress nocallback nofree nosync nounwind speculatable willreturn memory(none)
declare noundef range(i32 0, 1024) i32 @llvm.amdgcn.workitem.id.x() #0

; Function Attrs: nofree norecurse nosync nounwind memory(argmem: readwrite)
define amdgpu_kernel void @sum_n_i32(ptr addrspace(1) noalias nofree writeonly captures(none) %out, ptr addrspace(1) noalias readonly captures(none) %a, i32 %n) local_unnamed_addr #1 {
entry:
  %i = tail call i32 @llvm.amdgcn.workitem.id.x()
  %0 = zext nneg i32 %i to i64
  %pa = getelementptr [4 x i8], ptr addrspace(1) %a, i64 %0
  %va = load i32, ptr addrspace(1) %pa, align 4
  %smax = tail call i32 @llvm.smax.i32(i32 %n, i32 1)
  br label %loop

loop:                                             ; preds = %loop, %entry
  %k = phi i32 [ 0, %entry ], [ %k1, %loop ]
  %s = phi i32 [ 0, %entry ], [ %s1, %loop ]
  %t = mul i32 %s, 3
  %s1 = add i32 %t, %va
  %k1 = add nuw nsw i32 %k, 1
  %exitcond.not = icmp eq i32 %k1, %smax
  br i1 %exitcond.not, label %exit, label %loop, !llvm.loop !0

exit:                                             ; preds = %loop
  %po = getelementptr [4 x i8], ptr addrspace(1) %out, i64 %0
  store i32 %s1, ptr addrspace(1) %po, align 4
  ret void
}

; Function Attrs: nocallback nocreateundeforpoison nofree nosync nounwind speculatable willreturn memory(none)
declare i32 @llvm.smax.i32(i32, i32) #2

attributes #0 = { mustprogress nocallback nofree nosync nounwind speculatable willreturn memory(none) \"target-cpu\"=\"gfx1250\" \"target-features\"=\"+wavefrontsize32\" }
attributes #1 = { nofree norecurse nosync nounwind memory(argmem: readwrite) \"amdgpu-no-cluster-id-x\" \"amdgpu-no-cluster-id-y\" \"amdgpu-no-cluster-id-z\" \"amdgpu-no-completion-action\" \"amdgpu-no-default-queue\" \"amdgpu-no-dispatch-id\" \"amdgpu-no-dispatch-ptr\" \"amdgpu-no-flat-scratch-init\" \"amdgpu-no-heap-ptr\" \"amdgpu-no-hostcall-ptr\" \"amdgpu-no-implicitarg-ptr\" \"amdgpu-no-lds-dma\" \"amdgpu-no-lds-kernel-id\" \"amdgpu-no-multigrid-sync-arg\" \"amdgpu-no-queue-ptr\" \"amdgpu-no-workgroup-id-x\" \"amdgpu-no-workgroup-id-y\" \"amdgpu-no-workgroup-id-z\" \"amdgpu-no-workitem-id-y\" \"amdgpu-no-workitem-id-z\" \"amdgpu-no-wwm\" \"target-cpu\"=\"gfx1250\" \"target-features\"=\"+wavefrontsize32\" }
attributes #2 = { nocallback nocreateundeforpoison nofree nosync nounwind speculatable willreturn memory(none) }

!0 = distinct !{!0, !1}
!1 = !{!\"llvm.loop.unroll.disable\"}
"
def sum_n_i32_def : Definition := ll_def_of% sum_n_i32_src "sum_n_i32"
def sum_n_i32_dl : DataLayout := ll_dl_of% sum_n_i32_src

/-- The body words (`scripts/gen_body.py fixtures/sum_n_i32/kernel.dis`). -/
def body : Array (BitVec 32) :=
  #[0xBF850001#32, 0xF4104100#32, 0xF8000000#32, 0xF4100080#32,
    0xF8000010#32, 0x7E020280#32, 0xBFC70000#32, 0xEE050006#32,
    0x00010002#32, 0x00000000#32, 0x8A008102#32, 0xBFC00000#32,
    0xBF8704A1#32, 0xD6350001#32, 0x04090701#32, 0x8100C100#32,
    0xBF078000#32, 0xBFA2FFF9#32, 0xEE068004#32, 0x00810000#32,
    0x00000000#32]

/-! ## The source side -/

/-- `s = s * 3 + a[i]`, `smax(n, 1)` times from `0`: the fold, read as `arg xBase`. -/
def sum_n_i32_spec : CFSpec where
  params := [.ptr, .ptr, .i32]
  out := 0
  val := .fold ⟨xBase, .ac .smax (.arg 2) (.const 1), .const 0,
    .ac .add (.ac .mul (.arg accIx) (.const 3)) (.buf 1)⟩ (.leaf (.arg xBase))

theorem src : cfSrcAnalyze sum_n_i32_def sum_n_i32_dl = some sum_n_i32_spec := by decide +kernel

theorem source : CFKernelSource sum_n_i32_def sum_n_i32_dl sum_n_i32_spec := cfKernelSource_of src

/-! ## The target side and the join -/

def params : List Param := [.ptr, .ptr, .i32]

def result : CTgtResult :=
  { out := 0,
    val := RjLLVM.Gen.CFG.CExpr.fold
             { x := 1002,
               cnt := RjLLVM.Gen.LExpr.ac
                        (RjLLVM.Gen.ACOp.add)
                        (RjLLVM.Gen.LExpr.sub
                          (RjLLVM.Gen.LExpr.ac
                            (RjLLVM.Gen.ACOp.add)
                            (RjLLVM.Gen.LExpr.sub
                              (RjLLVM.Gen.LExpr.ac
                                (RjLLVM.Gen.ACOp.smax)
                                (RjLLVM.Gen.LExpr.arg 2)
                                (RjLLVM.Gen.LExpr.const 1))
                              (RjLLVM.Gen.LExpr.const 0))
                            (RjLLVM.Gen.LExpr.const 4294967295))
                          (RjLLVM.Gen.LExpr.const 0))
                        (RjLLVM.Gen.LExpr.const 1),
               init := RjLLVM.Gen.LExpr.const 0,
               step := RjLLVM.Gen.LExpr.ac
                         (RjLLVM.Gen.ACOp.add)
                         (RjLLVM.Gen.LExpr.ac
                           (RjLLVM.Gen.ACOp.mul)
                           (RjLLVM.Gen.LExpr.arg 1000)
                           (RjLLVM.Gen.LExpr.const 3))
                         (RjLLVM.Gen.LExpr.buf 1) }
             (RjLLVM.Gen.CFG.CExpr.leaf (RjLLVM.Gen.LExpr.arg 1002)),
    kargRead := 20,
    loads := [1],
    prog := [RjLLVM.Gen.CFG.Target.CI.ti (RjLLVM.Gen.Target.TI.nop 141 1),
             RjLLVM.Gen.CFG.Target.CI.ti (RjLLVM.Gen.Target.TI.sload 265 2 4 4 0 0),
             RjLLVM.Gen.CFG.Target.CI.ti (RjLLVM.Gen.Target.TI.sload 263 2 2 1 0 16),
             RjLLVM.Gen.CFG.Target.CI.ti
               (RjLLVM.Gen.Target.TI.vmov 1 1 (RjIsa.Logic.Cdna5.Auto.SrcK.const 0x00000000#32)),
             RjLLVM.Gen.CFG.Target.CI.ti (RjLLVM.Gen.Target.TI.wait 175 1 0),
             RjLLVM.Gen.CFG.Target.CI.ti (RjLLVM.Gen.Target.TI.lload 3 2 6 0),
             RjLLVM.Gen.CFG.Target.CI.sarith
               (RjLLVM.Gen.CFG.Target.SAOp.maxI)
               1
               0
               (RjIsa.Logic.Cdna5.Auto.SrcK.sgpr 2)
               (RjIsa.Logic.Cdna5.Auto.SrcK.const 0x00000001#32),
             RjLLVM.Gen.CFG.Target.CI.ti (RjLLVM.Gen.Target.TI.wait 171 1 0),
             RjLLVM.Gen.CFG.Target.CI.ti (RjLLVM.Gen.Target.TI.nop 143 1),
             RjLLVM.Gen.CFG.Target.CI.ti
               (RjLLVM.Gen.Target.TI.vtern
                 (RjLLVM.Gen.Target.VTern.mad)
                 2
                 1
                 (RjIsa.Logic.Cdna5.Auto.SrcK.vgpr 1)
                 (RjIsa.Logic.Cdna5.Auto.SrcK.const 0x00000003#32)
                 (RjIsa.Logic.Cdna5.Auto.SrcK.vgpr 2)),
             RjLLVM.Gen.CFG.Target.CI.sarith
               (RjLLVM.Gen.CFG.Target.SAOp.addI)
               1
               0
               (RjIsa.Logic.Cdna5.Auto.SrcK.sgpr 0)
               (RjIsa.Logic.Cdna5.Auto.SrcK.const 0xffffffff#32),
             RjLLVM.Gen.CFG.Target.CI.scmp
               (RjLLVM.Gen.CFG.CmpP.ne)
               false
               1
               (RjIsa.Logic.Cdna5.Auto.SrcK.sgpr 0)
               (RjIsa.Logic.Cdna5.Auto.SrcK.const 0x00000000#32),
             RjLLVM.Gen.CFG.Target.CI.brc 154 1 65529 11,
             RjLLVM.Gen.CFG.Target.CI.ti (RjLLVM.Gen.Target.TI.lstore 3 4 0 1)] }
theorem tgt : cfTgtAnalyze params body = some result := by decide +kernel

theorem facts : ∀ b, CFacts b body 0 result.prog := by cfg_facts

theorem kernel : CFKernel params body result := cf_kernel tgt facts

theorem join : joinF sum_n_i32_spec.val result.val = true := by decide +kernel

/-- **The TV statement of `sum_n_i32`** at the instruction-sequence level. -/
theorem tv : CFTV sum_n_i32_def sum_n_i32_dl sum_n_i32_spec body result :=
  cf_tvF source kernel join rfl

/-! ### Target loops outside the class

Each changes one word of `body`; the result is `none` or a fold that does not join. -/

/-- The analysis and the join of a changed body. -/
def joinsWith (b : Array (BitVec 32)) : Bool :=
  match cfTgtAnalyze params b with
  | some r => joinF sum_n_i32_spec.val r.val
  | none => false

/-- The counter does not change (`s_add_co_i32 s0, s0, 0`). -/
theorem neg_counter_const : cfTgtAnalyze params (body.set! 15 0x81008000#32) = none := by
  decide +kernel

/-- The counter steps by 2 (`s_add_co_i32 s0, s0, -2`): not `e0 - j`. -/
theorem neg_counter_two : cfTgtAnalyze params (body.set! 15 0x8100C200#32) = none := by
  decide +kernel

/-- The step differs from the source (`v_mad_u32 v1, v1, 5, v2`): a fold with the step
`arg accIx * 5 + buf 1`, which does not join. -/
theorem neg_step : joinsWith (body.set! 14 0x04090B01#32) = false := by decide +kernel

/-- The exit test `s_cmp_eq_u32` in place of `s_cmp_lg_u32` (the loop continues one
iteration only when the counter is 0). -/
theorem neg_exit_eq : joinsWith (body.set! 16 0xBF068000#32) = false := by decide +kernel

/-- The exit branch inverted (`s_cbranch_scc0`). -/
theorem neg_exit_scc0 : joinsWith (body.set! 17 0xBFA1FFF9#32) = false := by decide +kernel

/-- The back edge to the wrong word (`s_cbranch_scc1 -8`, to `s_max_i32`): the count is set
again in every iteration. -/
theorem neg_back_edge : joinsWith (body.set! 17 0xBFA2FFF8#32) = false := by decide +kernel

/-! ## The source side, other loops -/

/-! ### A second fixture: `prod_n_i32`

`p = p * a[i] ^ b[i]`, `smax(n, 1)` times from `1` (`fixtures/prod_n_i32`). -/

def prod_n_i32_src : String := "; ModuleID = 'source.ll'
source_filename = \"source.ll\"
target datalayout = \"e-p:64:64-p1:64:64-p2:32:32-p3:32:32-p4:64:64-p5:32:32-p6:32:32-p7:160:256:256:32-p8:128:128:128:48-p9:192:256:256:32-i64:64-v16:16-v24:32-v32:32-v48:64-v96:128-v192:256-v256:256-v512:512-v1024:1024-v2048:2048-n32:64-S32-A5-G1-ni:7:8:9\"
target triple = \"amdgcn-amd-amdhsa\"

; Function Attrs: mustprogress nocallback nofree nosync nounwind speculatable willreturn memory(none)
declare noundef range(i32 0, 1024) i32 @llvm.amdgcn.workitem.id.x() #0

; Function Attrs: nofree norecurse nosync nounwind memory(argmem: readwrite)
define amdgpu_kernel void @prod_n_i32(ptr addrspace(1) noalias nofree writeonly captures(none) %out, ptr addrspace(1) noalias readonly captures(none) %a, ptr addrspace(1) noalias readonly captures(none) %b, i32 %n) local_unnamed_addr #1 {
entry:
  %i = tail call i32 @llvm.amdgcn.workitem.id.x()
  %0 = zext nneg i32 %i to i64
  %pa = getelementptr [4 x i8], ptr addrspace(1) %a, i64 %0
  %pb = getelementptr [4 x i8], ptr addrspace(1) %b, i64 %0
  %va = load i32, ptr addrspace(1) %pa, align 4
  %vb = load i32, ptr addrspace(1) %pb, align 4
  %smax = tail call i32 @llvm.smax.i32(i32 %n, i32 1)
  br label %loop

loop:                                             ; preds = %loop, %entry
  %k = phi i32 [ 0, %entry ], [ %k1, %loop ]
  %p = phi i32 [ 1, %entry ], [ %p1, %loop ]
  %t = mul i32 %p, %va
  %p1 = xor i32 %t, %vb
  %k1 = add nuw nsw i32 %k, 1
  %exitcond.not = icmp eq i32 %k1, %smax
  br i1 %exitcond.not, label %exit, label %loop, !llvm.loop !0

exit:                                             ; preds = %loop
  %po = getelementptr [4 x i8], ptr addrspace(1) %out, i64 %0
  store i32 %p1, ptr addrspace(1) %po, align 4
  ret void
}

; Function Attrs: nocallback nocreateundeforpoison nofree nosync nounwind speculatable willreturn memory(none)
declare i32 @llvm.smax.i32(i32, i32) #2

attributes #0 = { mustprogress nocallback nofree nosync nounwind speculatable willreturn memory(none) \"target-cpu\"=\"gfx1250\" \"target-features\"=\"+wavefrontsize32\" }
attributes #1 = { nofree norecurse nosync nounwind memory(argmem: readwrite) \"amdgpu-no-cluster-id-x\" \"amdgpu-no-cluster-id-y\" \"amdgpu-no-cluster-id-z\" \"amdgpu-no-completion-action\" \"amdgpu-no-default-queue\" \"amdgpu-no-dispatch-id\" \"amdgpu-no-dispatch-ptr\" \"amdgpu-no-flat-scratch-init\" \"amdgpu-no-heap-ptr\" \"amdgpu-no-hostcall-ptr\" \"amdgpu-no-implicitarg-ptr\" \"amdgpu-no-lds-dma\" \"amdgpu-no-lds-kernel-id\" \"amdgpu-no-multigrid-sync-arg\" \"amdgpu-no-queue-ptr\" \"amdgpu-no-workgroup-id-x\" \"amdgpu-no-workgroup-id-y\" \"amdgpu-no-workgroup-id-z\" \"amdgpu-no-workitem-id-y\" \"amdgpu-no-workitem-id-z\" \"amdgpu-no-wwm\" \"target-cpu\"=\"gfx1250\" \"target-features\"=\"+wavefrontsize32\" }
attributes #2 = { nocallback nocreateundeforpoison nofree nosync nounwind speculatable willreturn memory(none) }

!0 = distinct !{!0, !1}
!1 = !{!\"llvm.loop.unroll.disable\"}
"
def prod_n_i32_def : Definition := ll_def_of% prod_n_i32_src "prod_n_i32"
def prod_n_i32_dl : DataLayout := ll_dl_of% prod_n_i32_src

def prod_n_i32_spec : CFSpec where
  params := [.ptr, .ptr, .ptr, .i32]
  out := 0
  val := .fold ⟨xBase, .ac .smax (.arg 3) (.const 1), .const 1,
    .ac .xor (.ac .mul (.arg accIx) (.buf 1)) (.buf 2)⟩ (.leaf (.arg xBase))

theorem prod_src : cfSrcAnalyze prod_n_i32_def prod_n_i32_dl = some prod_n_i32_spec := by
  decide +kernel

theorem prod_source : CFKernelSource prod_n_i32_def prod_n_i32_dl prod_n_i32_spec :=
  cfKernelSource_of prod_src

/-- The body words (`scripts/gen_body.py fixtures/prod_n_i32/kernel.dis`). The loop runs
`v_mul_lo_u32`, the counter step and `s_cmp_lg_u32`, then waits and `v_xor_b32`: SCC stays the
compare across the VALU operations (`CI.keepsScc`). -/
def prod_body : Array (BitVec 32) :=
  #[0xBF850001#32, 0xF4104100#32, 0xF8000000#32, 0xF410A200#32,
    0xF8000010#32, 0x7E020281#32, 0xBFC70000#32, 0xBF850001#32,
    0xEE050006#32, 0x00010002#32, 0x00000000#32, 0xEE050008#32,
    0x00010003#32, 0x00000000#32, 0x8A00810A#32, 0xBFC00001#32,
    0xBF8704A1#32, 0xD72C0001#32, 0x02020501#32, 0x8100C100#32,
    0xBF078000#32, 0xBFC00000#32, 0xBF870001#32, 0x3A020701#32,
    0xBFA2FFF6#32, 0xEE068004#32, 0x00810000#32, 0x00000000#32]

def prod_params : List Param := [.ptr, .ptr, .ptr, .i32]

def prod_result : CTgtResult :=
  { out := 0,
    val := RjLLVM.Gen.CFG.CExpr.fold
             { x := 1002,
               cnt := RjLLVM.Gen.LExpr.ac
                        (RjLLVM.Gen.ACOp.add)
                        (RjLLVM.Gen.LExpr.sub
                          (RjLLVM.Gen.LExpr.ac
                            (RjLLVM.Gen.ACOp.add)
                            (RjLLVM.Gen.LExpr.sub
                              (RjLLVM.Gen.LExpr.ac
                                (RjLLVM.Gen.ACOp.smax)
                                (RjLLVM.Gen.LExpr.arg 3)
                                (RjLLVM.Gen.LExpr.const 1))
                              (RjLLVM.Gen.LExpr.const 0))
                            (RjLLVM.Gen.LExpr.const 4294967295))
                          (RjLLVM.Gen.LExpr.const 0))
                        (RjLLVM.Gen.LExpr.const 1),
               init := RjLLVM.Gen.LExpr.const 1,
               step := RjLLVM.Gen.LExpr.ac
                         (RjLLVM.Gen.ACOp.xor)
                         (RjLLVM.Gen.LExpr.ac (RjLLVM.Gen.ACOp.mul) (RjLLVM.Gen.LExpr.arg 1000) (RjLLVM.Gen.LExpr.buf 1))
                         (RjLLVM.Gen.LExpr.buf 2) }
             (RjLLVM.Gen.CFG.CExpr.leaf (RjLLVM.Gen.LExpr.arg 1002)),
    kargRead := 28,
    loads := [2, 1],
    prog := [RjLLVM.Gen.CFG.Target.CI.ti (RjLLVM.Gen.Target.TI.nop 141 1),
             RjLLVM.Gen.CFG.Target.CI.ti (RjLLVM.Gen.Target.TI.sload 265 2 4 4 0 0),
             RjLLVM.Gen.CFG.Target.CI.ti (RjLLVM.Gen.Target.TI.sload 268 2 8 3 0 16),
             RjLLVM.Gen.CFG.Target.CI.ti
               (RjLLVM.Gen.Target.TI.vmov 1 1 (RjIsa.Logic.Cdna5.Auto.SrcK.const 0x00000001#32)),
             RjLLVM.Gen.CFG.Target.CI.ti (RjLLVM.Gen.Target.TI.wait 175 1 0),
             RjLLVM.Gen.CFG.Target.CI.ti (RjLLVM.Gen.Target.TI.nop 141 1),
             RjLLVM.Gen.CFG.Target.CI.ti (RjLLVM.Gen.Target.TI.lload 3 2 6 0),
             RjLLVM.Gen.CFG.Target.CI.ti (RjLLVM.Gen.Target.TI.lload 3 3 8 0),
             RjLLVM.Gen.CFG.Target.CI.sarith
               (RjLLVM.Gen.CFG.Target.SAOp.maxI)
               1
               0
               (RjIsa.Logic.Cdna5.Auto.SrcK.sgpr 10)
               (RjIsa.Logic.Cdna5.Auto.SrcK.const 0x00000001#32),
             RjLLVM.Gen.CFG.Target.CI.ti (RjLLVM.Gen.Target.TI.wait 171 1 1),
             RjLLVM.Gen.CFG.Target.CI.ti (RjLLVM.Gen.Target.TI.nop 143 1),
             RjLLVM.Gen.CFG.Target.CI.ti
               (RjLLVM.Gen.Target.TI.vbin
                 (RjLLVM.Gen.Target.VOp.bin { op := RjLLVM.Gen.Target.BOp.mulLo, v3 := true })
                 2
                 1
                 (RjIsa.Logic.Cdna5.Auto.SrcK.vgpr 1)
                 (RjIsa.Logic.Cdna5.Auto.SrcK.vgpr 2)),
             RjLLVM.Gen.CFG.Target.CI.sarith
               (RjLLVM.Gen.CFG.Target.SAOp.addI)
               1
               0
               (RjIsa.Logic.Cdna5.Auto.SrcK.sgpr 0)
               (RjIsa.Logic.Cdna5.Auto.SrcK.const 0xffffffff#32),
             RjLLVM.Gen.CFG.Target.CI.scmp
               (RjLLVM.Gen.CFG.CmpP.ne)
               false
               1
               (RjIsa.Logic.Cdna5.Auto.SrcK.sgpr 0)
               (RjIsa.Logic.Cdna5.Auto.SrcK.const 0x00000000#32),
             RjLLVM.Gen.CFG.Target.CI.ti (RjLLVM.Gen.Target.TI.wait 171 1 0),
             RjLLVM.Gen.CFG.Target.CI.ti (RjLLVM.Gen.Target.TI.nop 143 1),
             RjLLVM.Gen.CFG.Target.CI.ti
               (RjLLVM.Gen.Target.TI.vbin
                 (RjLLVM.Gen.Target.VOp.bin { op := RjLLVM.Gen.Target.BOp.xor, v3 := false })
                 1
                 1
                 (RjIsa.Logic.Cdna5.Auto.SrcK.vgpr 1)
                 (RjIsa.Logic.Cdna5.Auto.SrcK.vgpr 3)),
             RjLLVM.Gen.CFG.Target.CI.brc 154 1 65526 15,
             RjLLVM.Gen.CFG.Target.CI.ti (RjLLVM.Gen.Target.TI.lstore 3 4 0 1)] }

theorem prod_tgt : cfTgtAnalyze prod_params prod_body = some prod_result := by decide +kernel

theorem prod_facts : ∀ b, CFacts b prod_body 0 prod_result.prog := by cfg_facts

theorem prod_kernel : CFKernel prod_params prod_body prod_result := cf_kernel prod_tgt prod_facts

theorem prod_join : joinF prod_n_i32_spec.val prod_result.val = true := by decide +kernel

/-- **The TV statement of `prod_n_i32`** at the instruction-sequence level. -/
theorem prod_tv : CFTV prod_n_i32_def prod_n_i32_dl prod_n_i32_spec prod_body prod_result :=
  cf_tvF prod_source prod_kernel prod_join rfl


/-! ### Source loops outside the class

Variants of `sum_n_i32` (the text without attributes); each changes one line of the loop. -/


/-- The counter does not change (`%k + 0`): no induction variable, no fold; the walk runs out
of fuel. -/
def ctr0_src : String := "target datalayout = \"e-p:64:64-p1:64:64-p2:32:32-p3:32:32-p4:64:64-p5:32:32-p6:32:32-p7:160:256:256:32-p8:128:128:128:48-p9:192:256:256:32-i64:64-v16:16-v24:32-v32:32-v48:64-v96:128-v192:256-v256:256-v512:512-v1024:1024-v2048:2048-n32:64-S32-A5-G1-ni:7:8:9\"
target triple = \"amdgcn-amd-amdhsa\"

declare i32 @llvm.amdgcn.workitem.id.x()
declare i32 @llvm.smax.i32(i32, i32)

define amdgpu_kernel void @k(ptr addrspace(1) noalias %out, ptr addrspace(1) noalias readonly %a, i32 %n) {
entry:
  %i = tail call i32 @llvm.amdgcn.workitem.id.x()
  %0 = zext nneg i32 %i to i64
  %pa = getelementptr [4 x i8], ptr addrspace(1) %a, i64 %0
  %va = load i32, ptr addrspace(1) %pa, align 4
  %smax = tail call i32 @llvm.smax.i32(i32 %n, i32 1)
  br label %loop

loop:
  %k = phi i32 [ 0, %entry ], [ %k1, %loop ]
  %s = phi i32 [ 0, %entry ], [ %s1, %loop ]
  %t = mul i32 %s, 3
  %s1 = add i32 %t, %va
  %k1 = add nuw nsw i32 %k, 0
  %exitcond.not = icmp eq i32 %k1, %smax
  br i1 %exitcond.not, label %exit, label %loop

exit:
  %po = getelementptr [4 x i8], ptr addrspace(1) %out, i64 %0
  store i32 %s1, ptr addrspace(1) %po, align 4
  ret void
}
"
example : cfSrcAnalyze (ll_def_of% ctr0_src "k") (ll_dl_of% ctr0_src) = none := by decide +kernel

/-- The counter steps by 2: not `e0 + j`. -/
def ctr2_src : String := "target datalayout = \"e-p:64:64-p1:64:64-p2:32:32-p3:32:32-p4:64:64-p5:32:32-p6:32:32-p7:160:256:256:32-p8:128:128:128:48-p9:192:256:256:32-i64:64-v16:16-v24:32-v32:32-v48:64-v96:128-v192:256-v256:256-v512:512-v1024:1024-v2048:2048-n32:64-S32-A5-G1-ni:7:8:9\"
target triple = \"amdgcn-amd-amdhsa\"

declare i32 @llvm.amdgcn.workitem.id.x()
declare i32 @llvm.smax.i32(i32, i32)

define amdgpu_kernel void @k(ptr addrspace(1) noalias %out, ptr addrspace(1) noalias readonly %a, i32 %n) {
entry:
  %i = tail call i32 @llvm.amdgcn.workitem.id.x()
  %0 = zext nneg i32 %i to i64
  %pa = getelementptr [4 x i8], ptr addrspace(1) %a, i64 %0
  %va = load i32, ptr addrspace(1) %pa, align 4
  %smax = tail call i32 @llvm.smax.i32(i32 %n, i32 1)
  br label %loop

loop:
  %k = phi i32 [ 0, %entry ], [ %k1, %loop ]
  %s = phi i32 [ 0, %entry ], [ %s1, %loop ]
  %t = mul i32 %s, 3
  %s1 = add i32 %t, %va
  %k1 = add nuw nsw i32 %k, 2
  %exitcond.not = icmp eq i32 %k1, %smax
  br i1 %exitcond.not, label %exit, label %loop

exit:
  %po = getelementptr [4 x i8], ptr addrspace(1) %out, i64 %0
  store i32 %s1, ptr addrspace(1) %po, align 4
  ret void
}
"
example : cfSrcAnalyze (ll_def_of% ctr2_src "k") (ll_dl_of% ctr2_src) = none := by decide +kernel

/-- The exit test `%k1 >s %smax` (one iteration more than `==`): the continue test
`%k1 <=s %smax` has no count form; outside the class. -/
def sgt_src : String := "target datalayout = \"e-p:64:64-p1:64:64-p2:32:32-p3:32:32-p4:64:64-p5:32:32-p6:32:32-p7:160:256:256:32-p8:128:128:128:48-p9:192:256:256:32-i64:64-v16:16-v24:32-v32:32-v48:64-v96:128-v192:256-v256:256-v512:512-v1024:1024-v2048:2048-n32:64-S32-A5-G1-ni:7:8:9\"
target triple = \"amdgcn-amd-amdhsa\"

declare i32 @llvm.amdgcn.workitem.id.x()
declare i32 @llvm.smax.i32(i32, i32)

define amdgpu_kernel void @k(ptr addrspace(1) noalias %out, ptr addrspace(1) noalias readonly %a, i32 %n) {
entry:
  %i = tail call i32 @llvm.amdgcn.workitem.id.x()
  %0 = zext nneg i32 %i to i64
  %pa = getelementptr [4 x i8], ptr addrspace(1) %a, i64 %0
  %va = load i32, ptr addrspace(1) %pa, align 4
  %smax = tail call i32 @llvm.smax.i32(i32 %n, i32 1)
  br label %loop

loop:
  %k = phi i32 [ 0, %entry ], [ %k1, %loop ]
  %s = phi i32 [ 0, %entry ], [ %s1, %loop ]
  %t = mul i32 %s, 3
  %s1 = add i32 %t, %va
  %k1 = add nuw nsw i32 %k, 1
  %exitcond.not = icmp sgt i32 %k1, %smax
  br i1 %exitcond.not, label %exit, label %loop

exit:
  %po = getelementptr [4 x i8], ptr addrspace(1) %out, i64 %0
  store i32 %s1, ptr addrspace(1) %po, align 4
  ret void
}
"
example : cfSrcAnalyze (ll_def_of% sgt_src "k") (ll_dl_of% sgt_src) = none := by decide +kernel

/-- The exit test `%k1 == %n` without the `smax`: the count is `n` (`2^32` iterations for
`n = 0`); the obligation `nuw nsw` on `%k + 1` does not hold for every iteration then, so the
analysis rejects the loop. -/
def eqn_src : String := "target datalayout = \"e-p:64:64-p1:64:64-p2:32:32-p3:32:32-p4:64:64-p5:32:32-p6:32:32-p7:160:256:256:32-p8:128:128:128:48-p9:192:256:256:32-i64:64-v16:16-v24:32-v32:32-v48:64-v96:128-v192:256-v256:256-v512:512-v1024:1024-v2048:2048-n32:64-S32-A5-G1-ni:7:8:9\"
target triple = \"amdgcn-amd-amdhsa\"

declare i32 @llvm.amdgcn.workitem.id.x()
declare i32 @llvm.smax.i32(i32, i32)

define amdgpu_kernel void @k(ptr addrspace(1) noalias %out, ptr addrspace(1) noalias readonly %a, i32 %n) {
entry:
  %i = tail call i32 @llvm.amdgcn.workitem.id.x()
  %0 = zext nneg i32 %i to i64
  %pa = getelementptr [4 x i8], ptr addrspace(1) %a, i64 %0
  %va = load i32, ptr addrspace(1) %pa, align 4
  %smax = tail call i32 @llvm.smax.i32(i32 %n, i32 1)
  br label %loop

loop:
  %k = phi i32 [ 0, %entry ], [ %k1, %loop ]
  %s = phi i32 [ 0, %entry ], [ %s1, %loop ]
  %t = mul i32 %s, 3
  %s1 = add i32 %t, %va
  %k1 = add nuw nsw i32 %k, 1
  %exitcond.not = icmp eq i32 %k1, %n
  br i1 %exitcond.not, label %exit, label %loop

exit:
  %po = getelementptr [4 x i8], ptr addrspace(1) %out, i64 %0
  store i32 %s1, ptr addrspace(1) %po, align 4
  ret void
}
"
example : cfSrcAnalyze (ll_def_of% eqn_src "k") (ll_dl_of% eqn_src) = none := by decide +kernel

/-- The same exit test with `add i32 %k, 1` (no flags): the count `n` is a fold count. -/
def eqnNF_src : String := "target datalayout = \"e-p:64:64-p1:64:64-p2:32:32-p3:32:32-p4:64:64-p5:32:32-p6:32:32-p7:160:256:256:32-p8:128:128:128:48-p9:192:256:256:32-i64:64-v16:16-v24:32-v32:32-v48:64-v96:128-v192:256-v256:256-v512:512-v1024:1024-v2048:2048-n32:64-S32-A5-G1-ni:7:8:9\"
target triple = \"amdgcn-amd-amdhsa\"

declare i32 @llvm.amdgcn.workitem.id.x()
declare i32 @llvm.smax.i32(i32, i32)

define amdgpu_kernel void @k(ptr addrspace(1) noalias %out, ptr addrspace(1) noalias readonly %a, i32 %n) {
entry:
  %i = tail call i32 @llvm.amdgcn.workitem.id.x()
  %0 = zext nneg i32 %i to i64
  %pa = getelementptr [4 x i8], ptr addrspace(1) %a, i64 %0
  %va = load i32, ptr addrspace(1) %pa, align 4
  %smax = tail call i32 @llvm.smax.i32(i32 %n, i32 1)
  br label %loop

loop:
  %k = phi i32 [ 0, %entry ], [ %k1, %loop ]
  %s = phi i32 [ 0, %entry ], [ %s1, %loop ]
  %t = mul i32 %s, 3
  %s1 = add i32 %t, %va
  %k1 = add i32 %k, 1
  %exitcond.not = icmp eq i32 %k1, %n
  br i1 %exitcond.not, label %exit, label %loop

exit:
  %po = getelementptr [4 x i8], ptr addrspace(1) %out, i64 %0
  store i32 %s1, ptr addrspace(1) %po, align 4
  ret void
}
"
example : (cfSrcAnalyze (ll_def_of% eqnNF_src "k") (ll_dl_of% eqnNF_src)).map (·.val) =
    some (.fold ⟨xBase, .arg 2, .const 0, .ac .add (.ac .mul (.arg accIx) (.const 3)) (.buf 1)⟩
      (.leaf (.arg xBase))) := by decide +kernel

end RjLLVMTest.CFGLoops
