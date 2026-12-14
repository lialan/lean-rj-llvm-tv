-- SPDX-License-Identifier: MIT
import RjLLVM.Gen.CFG.Examples

/-!
# Control flow: uniform branches and loops with a constant trip count (fixtures)

`uniform_i32` (`fixtures/uniform_i32`, `llc -O2` for gfx1250): `if n > 0 then a[i] + n else
(b[i] ^ 5) - n`, then a tail on the joined value. `%n` is a kernel argument, so the branch is
uniform: the machine compares it once (`s_cmp_lt_i32 s10, 1`), branches on SCC
(`s_cbranch_scc1`), and the `then` arm jumps over the `else` arm with `s_branch`
(`CI.scmp`, `CI.brc`). The target analysis (`runF`) gives the branch target the state with the
path condition `pc ∧ c` and the fall-through `pc ∧ ¬c`, and joins them at the target
(`CState.merge`).

`sum4_i32` (`fixtures/sum4_i32`): a loop of 4 iterations (`s = s * 3 + a[i]`) with
`llvm.loop.unroll.disable`. The machine counts `s2` from 4 down to 0 (`s_add_co_i32`,
`s_cmp_lg_u32`, a backward `s_cbranch_scc1`). The counter is a ground value in the analysis,
so each branch condition is decided (`BExpr.decide?`) and the analysis follows the loop
iteration by iteration; the source walk does the same with the `icmp eq %k1, 4` exit test.

The template is that of `RjLLVM.Gen.CFG.Examples`. The negative examples change one word of a
body; each fails the analysis or the join.

`sum_n_i32` (`fixtures/sum_n_i32`, a loop to the kernel argument `%n`) is outside the class: the
exit test is not decided, and a backward branch on an undecided condition fails the analysis.
-/

namespace RjLLVM.Gen.CFG.Examples

open LeanNanoLlvm.AST RjLLVM.Gen RjLLVM.Gen.CFG RjLLVM.Gen.CFG.Target

attribute [local instance high] RjLLVM.ISA.fillRegs

/-! ## `uniform_i32` (`fixtures/uniform_i32/input.ll`) -/

def uniform_i32_src : String := "; ModuleID = 'source.ll'
source_filename = \"source.ll\"
target datalayout = \"e-p:64:64-p1:64:64-p2:32:32-p3:32:32-p4:64:64-p5:32:32-p6:32:32-p7:160:256:256:32-p8:128:128:128:48-p9:192:256:256:32-i64:64-v16:16-v24:32-v32:32-v48:64-v96:128-v192:256-v256:256-v512:512-v1024:1024-v2048:2048-n32:64-S32-A5-G1-ni:7:8:9\"
target triple = \"amdgcn-amd-amdhsa\"

; Function Attrs: mustprogress nocallback nofree nosync nounwind speculatable willreturn memory(none)
declare noundef range(i32 0, 1024) i32 @llvm.amdgcn.workitem.id.x() #0

; Function Attrs: mustprogress nofree norecurse nosync nounwind willreturn memory(argmem: readwrite)
define amdgpu_kernel void @uniform_i32(ptr addrspace(1) noalias nofree writeonly captures(none) %out, ptr addrspace(1) noalias readonly captures(none) %a, ptr addrspace(1) noalias readonly captures(none) %b, i32 %n) local_unnamed_addr #1 {
entry:
  %i = tail call i32 @llvm.amdgcn.workitem.id.x()
  %c = icmp sgt i32 %n, 0
  %0 = zext nneg i32 %i to i64
  br i1 %c, label %then, label %else

then:                                             ; preds = %entry
  %pa = getelementptr [4 x i8], ptr addrspace(1) %a, i64 %0
  %va = load i32, ptr addrspace(1) %pa, align 4
  %s = add i32 %va, %n
  br label %end

else:                                             ; preds = %entry
  %pb = getelementptr [4 x i8], ptr addrspace(1) %b, i64 %0
  %vb = load i32, ptr addrspace(1) %pb, align 4
  %x = xor i32 %vb, 5
  %d = sub i32 %x, %n
  br label %end

end:                                              ; preds = %else, %then
  %r = phi i32 [ %d, %else ], [ %s, %then ]
  %po = getelementptr [4 x i8], ptr addrspace(1) %out, i64 %0
  %r1 = mul i32 %r, %i
  %r2 = xor i32 %r1, %n
  %r3 = shl i32 %r2, 3
  %r4 = add i32 %r3, %r
  %r5 = or i32 %r4, %i
  store i32 %r5, ptr addrspace(1) %po, align 4
  ret void
}

attributes #0 = { mustprogress nocallback nofree nosync nounwind speculatable willreturn memory(none) \"target-cpu\"=\"gfx1250\" \"target-features\"=\"+wavefrontsize32\" }
attributes #1 = { mustprogress nofree norecurse nosync nounwind willreturn memory(argmem: readwrite) \"amdgpu-no-cluster-id-x\" \"amdgpu-no-cluster-id-y\" \"amdgpu-no-cluster-id-z\" \"amdgpu-no-completion-action\" \"amdgpu-no-default-queue\" \"amdgpu-no-dispatch-id\" \"amdgpu-no-dispatch-ptr\" \"amdgpu-no-flat-scratch-init\" \"amdgpu-no-heap-ptr\" \"amdgpu-no-hostcall-ptr\" \"amdgpu-no-implicitarg-ptr\" \"amdgpu-no-lds-dma\" \"amdgpu-no-lds-kernel-id\" \"amdgpu-no-multigrid-sync-arg\" \"amdgpu-no-queue-ptr\" \"amdgpu-no-workgroup-id-x\" \"amdgpu-no-workgroup-id-y\" \"amdgpu-no-workgroup-id-z\" \"amdgpu-no-workitem-id-y\" \"amdgpu-no-workitem-id-z\" \"amdgpu-no-wwm\" \"target-cpu\"=\"gfx1250\" \"target-features\"=\"+wavefrontsize32\" }
"
def uniform_i32_def : Definition := ll_def_of% uniform_i32_src "uniform_i32"
def uniform_i32_dl : DataLayout := ll_dl_of% uniform_i32_src
def uniform_i32_spec : CFSpec :=
  { params := [RjLLVM.Gen.Param.ptr,
               RjLLVM.Gen.Param.ptr,
               RjLLVM.Gen.Param.ptr,
               RjLLVM.Gen.Param.i32],
    out := 0,
    val := RjLLVM.Gen.CFG.CExpr.ite
             (RjLLVM.Gen.CFG.BExpr.cmp
               (RjLLVM.Gen.CFG.CmpP.sgt)
               (RjLLVM.Gen.LExpr.arg 3)
               (RjLLVM.Gen.LExpr.const 0))
             (RjLLVM.Gen.CFG.CExpr.leaf
               (RjLLVM.Gen.LExpr.ac
                 (RjLLVM.Gen.ACOp.or)
                 (RjLLVM.Gen.LExpr.ac
                   (RjLLVM.Gen.ACOp.add)
                   (RjLLVM.Gen.LExpr.shl
                     (RjLLVM.Gen.LExpr.ac
                       (RjLLVM.Gen.ACOp.xor)
                       (RjLLVM.Gen.LExpr.ac
                         (RjLLVM.Gen.ACOp.mul)
                         (RjLLVM.Gen.LExpr.ac
                           (RjLLVM.Gen.ACOp.add)
                           (RjLLVM.Gen.LExpr.buf 1)
                           (RjLLVM.Gen.LExpr.arg 3))
                         (RjLLVM.Gen.LExpr.lane))
                       (RjLLVM.Gen.LExpr.arg 3))
                     3)
                   (RjLLVM.Gen.LExpr.ac
                     (RjLLVM.Gen.ACOp.add)
                     (RjLLVM.Gen.LExpr.buf 1)
                     (RjLLVM.Gen.LExpr.arg 3)))
                 (RjLLVM.Gen.LExpr.lane)))
             (RjLLVM.Gen.CFG.CExpr.leaf
               (RjLLVM.Gen.LExpr.ac
                 (RjLLVM.Gen.ACOp.or)
                 (RjLLVM.Gen.LExpr.ac
                   (RjLLVM.Gen.ACOp.add)
                   (RjLLVM.Gen.LExpr.shl
                     (RjLLVM.Gen.LExpr.ac
                       (RjLLVM.Gen.ACOp.xor)
                       (RjLLVM.Gen.LExpr.ac
                         (RjLLVM.Gen.ACOp.mul)
                         (RjLLVM.Gen.LExpr.sub
                           (RjLLVM.Gen.LExpr.ac
                             (RjLLVM.Gen.ACOp.xor)
                             (RjLLVM.Gen.LExpr.buf 2)
                             (RjLLVM.Gen.LExpr.const 5))
                           (RjLLVM.Gen.LExpr.arg 3))
                         (RjLLVM.Gen.LExpr.lane))
                       (RjLLVM.Gen.LExpr.arg 3))
                     3)
                   (RjLLVM.Gen.LExpr.sub
                     (RjLLVM.Gen.LExpr.ac
                       (RjLLVM.Gen.ACOp.xor)
                       (RjLLVM.Gen.LExpr.buf 2)
                       (RjLLVM.Gen.LExpr.const 5))
                     (RjLLVM.Gen.LExpr.arg 3)))
                 (RjLLVM.Gen.LExpr.lane))) }
theorem uniform_i32_source : CFKernelSource uniform_i32_def uniform_i32_dl uniform_i32_spec :=
  fun _ hB bufs args order hperm => cf_kernel_source (by decide +kernel) hB bufs args order hperm

namespace UniformI32

/-- The parameters. -/
def params : List Param := [.ptr, .ptr, .ptr, .i32]

/-- The body words (`scripts/gen_body.py fixtures/uniform_i32/kernel.dis`). -/
def body : Array (BitVec 32) :=
  #[0xBF850001#32, 0xF410A200#32, 0xF8000010#32, 0xF4104100#32,
    0xF8000000#32, 0xBFC70000#32, 0xBF04810A#32, 0xBFA20006#32,
    0xEE050006#32, 0x00010001#32, 0x00000000#32, 0xBFC00000#32,
    0x4A02020A#32, 0xBFA00007#32, 0xEE050008#32, 0x00010001#32,
    0x00000000#32, 0xBFC00000#32, 0x3A020285#32, 0xBF870001#32,
    0x4E02020A#32, 0xBF870091#32, 0xD72C0002#32, 0x02020101#32,
    0x3A04040A#32, 0xBF870091#32, 0xD6460001#32, 0x04050702#32,
    0x38020101#32, 0xEE068004#32, 0x00810000#32, 0x00000000#32]

/-- The result of the analysis. -/
def result : CTgtResult :=
  { out := 0,
    val := RjLLVM.Gen.CFG.CExpr.ite
             (RjLLVM.Gen.CFG.BExpr.cmp
               (RjLLVM.Gen.CFG.CmpP.slt)
               (RjLLVM.Gen.LExpr.arg 3)
               (RjLLVM.Gen.LExpr.const 1))
             (RjLLVM.Gen.CFG.CExpr.ite
               (RjLLVM.Gen.CFG.BExpr.cmp
                 (RjLLVM.Gen.CFG.CmpP.slt)
                 (RjLLVM.Gen.LExpr.arg 3)
                 (RjLLVM.Gen.LExpr.const 1))
               (RjLLVM.Gen.CFG.CExpr.leaf
                 (RjLLVM.Gen.LExpr.ac
                   (RjLLVM.Gen.ACOp.or)
                   (RjLLVM.Gen.LExpr.ac
                     (RjLLVM.Gen.ACOp.add)
                     (RjLLVM.Gen.LExpr.shl
                       (RjLLVM.Gen.LExpr.ac
                         (RjLLVM.Gen.ACOp.xor)
                         (RjLLVM.Gen.LExpr.arg 3)
                         (RjLLVM.Gen.LExpr.ac
                           (RjLLVM.Gen.ACOp.mul)
                           (RjLLVM.Gen.LExpr.sub
                             (RjLLVM.Gen.LExpr.ac
                               (RjLLVM.Gen.ACOp.xor)
                               (RjLLVM.Gen.LExpr.const 5)
                               (RjLLVM.Gen.LExpr.buf 2))
                             (RjLLVM.Gen.LExpr.arg 3))
                           (RjLLVM.Gen.LExpr.lane)))
                       3)
                     (RjLLVM.Gen.LExpr.sub
                       (RjLLVM.Gen.LExpr.ac
                         (RjLLVM.Gen.ACOp.xor)
                         (RjLLVM.Gen.LExpr.const 5)
                         (RjLLVM.Gen.LExpr.buf 2))
                       (RjLLVM.Gen.LExpr.arg 3)))
                   (RjLLVM.Gen.LExpr.lane)))
               (RjLLVM.Gen.CFG.CExpr.leaf
                 (RjLLVM.Gen.LExpr.ac
                   (RjLLVM.Gen.ACOp.or)
                   (RjLLVM.Gen.LExpr.ac
                     (RjLLVM.Gen.ACOp.add)
                     (RjLLVM.Gen.LExpr.shl
                       (RjLLVM.Gen.LExpr.ac
                         (RjLLVM.Gen.ACOp.xor)
                         (RjLLVM.Gen.LExpr.arg 3)
                         (RjLLVM.Gen.LExpr.ac
                           (RjLLVM.Gen.ACOp.mul)
                           (RjLLVM.Gen.LExpr.sub
                             (RjLLVM.Gen.LExpr.ac
                               (RjLLVM.Gen.ACOp.xor)
                               (RjLLVM.Gen.LExpr.const 5)
                               (RjLLVM.Gen.LExpr.buf 2))
                             (RjLLVM.Gen.LExpr.arg 3))
                           (RjLLVM.Gen.LExpr.lane)))
                       3)
                     (RjLLVM.Gen.LExpr.ac
                       (RjLLVM.Gen.ACOp.add)
                       (RjLLVM.Gen.LExpr.arg 3)
                       (RjLLVM.Gen.LExpr.buf 1)))
                   (RjLLVM.Gen.LExpr.lane))))
             (RjLLVM.Gen.CFG.CExpr.ite
               (RjLLVM.Gen.CFG.BExpr.cmp
                 (RjLLVM.Gen.CFG.CmpP.slt)
                 (RjLLVM.Gen.LExpr.arg 3)
                 (RjLLVM.Gen.LExpr.const 1))
               (RjLLVM.Gen.CFG.CExpr.leaf
                 (RjLLVM.Gen.LExpr.ac
                   (RjLLVM.Gen.ACOp.or)
                   (RjLLVM.Gen.LExpr.ac
                     (RjLLVM.Gen.ACOp.add)
                     (RjLLVM.Gen.LExpr.shl
                       (RjLLVM.Gen.LExpr.ac
                         (RjLLVM.Gen.ACOp.xor)
                         (RjLLVM.Gen.LExpr.arg 3)
                         (RjLLVM.Gen.LExpr.ac
                           (RjLLVM.Gen.ACOp.mul)
                           (RjLLVM.Gen.LExpr.ac
                             (RjLLVM.Gen.ACOp.add)
                             (RjLLVM.Gen.LExpr.arg 3)
                             (RjLLVM.Gen.LExpr.buf 1))
                           (RjLLVM.Gen.LExpr.lane)))
                       3)
                     (RjLLVM.Gen.LExpr.sub
                       (RjLLVM.Gen.LExpr.ac
                         (RjLLVM.Gen.ACOp.xor)
                         (RjLLVM.Gen.LExpr.const 5)
                         (RjLLVM.Gen.LExpr.buf 2))
                       (RjLLVM.Gen.LExpr.arg 3)))
                   (RjLLVM.Gen.LExpr.lane)))
               (RjLLVM.Gen.CFG.CExpr.leaf
                 (RjLLVM.Gen.LExpr.ac
                   (RjLLVM.Gen.ACOp.or)
                   (RjLLVM.Gen.LExpr.ac
                     (RjLLVM.Gen.ACOp.add)
                     (RjLLVM.Gen.LExpr.shl
                       (RjLLVM.Gen.LExpr.ac
                         (RjLLVM.Gen.ACOp.xor)
                         (RjLLVM.Gen.LExpr.arg 3)
                         (RjLLVM.Gen.LExpr.ac
                           (RjLLVM.Gen.ACOp.mul)
                           (RjLLVM.Gen.LExpr.ac
                             (RjLLVM.Gen.ACOp.add)
                             (RjLLVM.Gen.LExpr.arg 3)
                             (RjLLVM.Gen.LExpr.buf 1))
                           (RjLLVM.Gen.LExpr.lane)))
                       3)
                     (RjLLVM.Gen.LExpr.ac
                       (RjLLVM.Gen.ACOp.add)
                       (RjLLVM.Gen.LExpr.arg 3)
                       (RjLLVM.Gen.LExpr.buf 1)))
                   (RjLLVM.Gen.LExpr.lane)))),
    kargRead := 28,
    loads := [2, 1],
    prog := [RjLLVM.Gen.CFG.Target.CI.ti (RjLLVM.Gen.Target.TI.nop 141 1),
             RjLLVM.Gen.CFG.Target.CI.ti (RjLLVM.Gen.Target.TI.sload 268 2 8 3 0 16),
             RjLLVM.Gen.CFG.Target.CI.ti (RjLLVM.Gen.Target.TI.sload 265 2 4 4 0 0),
             RjLLVM.Gen.CFG.Target.CI.ti (RjLLVM.Gen.Target.TI.wait 175 1 0),
             RjLLVM.Gen.CFG.Target.CI.scmp
               (RjLLVM.Gen.CFG.CmpP.slt)
               true
               1
               (RjIsa.Logic.Cdna5.Auto.SrcK.sgpr 10)
               (RjIsa.Logic.Cdna5.Auto.SrcK.const 0x00000001#32),
             RjLLVM.Gen.CFG.Target.CI.brc 154 1 6 14,
             RjLLVM.Gen.CFG.Target.CI.ti (RjLLVM.Gen.Target.TI.lload 3 1 6 0),
             RjLLVM.Gen.CFG.Target.CI.ti (RjLLVM.Gen.Target.TI.wait 171 1 0),
             RjLLVM.Gen.CFG.Target.CI.ti
               (RjLLVM.Gen.Target.TI.vbin
                 (RjLLVM.Gen.Target.VOp.bin { op := RjLLVM.Gen.Target.BOp.add, v3 := false })
                 1
                 1
                 (RjIsa.Logic.Cdna5.Auto.SrcK.sgpr 10)
                 (RjIsa.Logic.Cdna5.Auto.SrcK.vgpr 1)),
             RjLLVM.Gen.CFG.Target.CI.brc 152 1 7 21,
             RjLLVM.Gen.CFG.Target.CI.ti (RjLLVM.Gen.Target.TI.lload 3 1 8 0),
             RjLLVM.Gen.CFG.Target.CI.ti (RjLLVM.Gen.Target.TI.wait 171 1 0),
             RjLLVM.Gen.CFG.Target.CI.ti
               (RjLLVM.Gen.Target.TI.vbin
                 (RjLLVM.Gen.Target.VOp.bin { op := RjLLVM.Gen.Target.BOp.xor, v3 := false })
                 1
                 1
                 (RjIsa.Logic.Cdna5.Auto.SrcK.const 0x00000005#32)
                 (RjIsa.Logic.Cdna5.Auto.SrcK.vgpr 1)),
             RjLLVM.Gen.CFG.Target.CI.ti (RjLLVM.Gen.Target.TI.nop 143 1),
             RjLLVM.Gen.CFG.Target.CI.ti
               (RjLLVM.Gen.Target.TI.vbin
                 (RjLLVM.Gen.Target.VOp.bin { op := RjLLVM.Gen.Target.BOp.subrev, v3 := false })
                 1
                 1
                 (RjIsa.Logic.Cdna5.Auto.SrcK.sgpr 10)
                 (RjIsa.Logic.Cdna5.Auto.SrcK.vgpr 1)),
             RjLLVM.Gen.CFG.Target.CI.ti (RjLLVM.Gen.Target.TI.nop 143 1),
             RjLLVM.Gen.CFG.Target.CI.ti
               (RjLLVM.Gen.Target.TI.vbin
                 (RjLLVM.Gen.Target.VOp.bin { op := RjLLVM.Gen.Target.BOp.mulLo, v3 := true })
                 2
                 2
                 (RjIsa.Logic.Cdna5.Auto.SrcK.vgpr 1)
                 (RjIsa.Logic.Cdna5.Auto.SrcK.vgpr 0)),
             RjLLVM.Gen.CFG.Target.CI.ti
               (RjLLVM.Gen.Target.TI.vbin
                 (RjLLVM.Gen.Target.VOp.bin { op := RjLLVM.Gen.Target.BOp.xor, v3 := false })
                 1
                 2
                 (RjIsa.Logic.Cdna5.Auto.SrcK.sgpr 10)
                 (RjIsa.Logic.Cdna5.Auto.SrcK.vgpr 2)),
             RjLLVM.Gen.CFG.Target.CI.ti (RjLLVM.Gen.Target.TI.nop 143 1),
             RjLLVM.Gen.CFG.Target.CI.ti
               (RjLLVM.Gen.Target.TI.vtern
                 (RjLLVM.Gen.Target.VTern.lshlAdd)
                 2
                 1
                 (RjIsa.Logic.Cdna5.Auto.SrcK.vgpr 2)
                 (RjIsa.Logic.Cdna5.Auto.SrcK.const 0x00000003#32)
                 (RjIsa.Logic.Cdna5.Auto.SrcK.vgpr 1)),
             RjLLVM.Gen.CFG.Target.CI.ti
               (RjLLVM.Gen.Target.TI.vbin
                 (RjLLVM.Gen.Target.VOp.bin { op := RjLLVM.Gen.Target.BOp.or, v3 := false })
                 1
                 1
                 (RjIsa.Logic.Cdna5.Auto.SrcK.vgpr 1)
                 (RjIsa.Logic.Cdna5.Auto.SrcK.vgpr 0)),
             RjLLVM.Gen.CFG.Target.CI.ti (RjLLVM.Gen.Target.TI.lstore 3 4 0 1)] }

theorem tgt : cfTgtAnalyze params body = some result := by decide +kernel

theorem facts : ∀ b, CFacts b body 0 result.prog := by cfg_facts

theorem kernel : CFKernel params body result := cf_kernel tgt facts

theorem join : joinOk uniform_i32_spec.val result.val = true := by decide +kernel

/-- **The TV statement of `uniform_i32`** at the instruction-sequence level. -/
theorem tv : CFTV uniform_i32_def uniform_i32_dl uniform_i32_spec body result :=
  cf_tv uniform_i32_source kernel join rfl

/-! ## Negative examples -/

/-- The compare `s_cmp_gt_i32 s10, 1` in place of `s_cmp_lt_i32 s10, 1`: the analysis
accepts the body, but the arms are selected on the wrong condition (`n = 1` takes the other
arm). -/
theorem neg_cmp_gt :
    (match cfTgtAnalyze params (body.set! 6 0xBF02810A#32) with
      | some r => joinOk uniform_i32_spec.val r.val
      | none => false) = false := by
  decide +kernel

/-- The branch on SCC inverted (`s_cbranch_scc0`): the arms are swapped. -/
theorem neg_branch_scc0 :
    (match cfTgtAnalyze params (body.set! 7 0xBFA10006#32) with
      | some r => joinOk uniform_i32_spec.val r.val
      | none => false) = false := by
  decide +kernel

/-- The jump over the `else` arm two words further (`s_branch 9`): its target is the second
word of a VOP3 instruction, not the start of an item. -/
theorem neg_exit_target : cfTgtAnalyze params (body.set! 13 0xBFA00009#32) = none := by
  decide +kernel

/-- The jump over the `else` arm one word shorter (`s_branch 6`): the `then` arm runs the
last instruction of the `else` arm. -/
theorem neg_exit_short :
    (match cfTgtAnalyze params (body.set! 13 0xBFA00006#32) with
      | some r => joinOk uniform_i32_spec.val r.val
      | none => false) = false := by
  decide +kernel

end UniformI32

/-! ## `sum4_i32` (`fixtures/sum4_i32/input.ll`) -/

def sum4_i32_src : String := "; ModuleID = 'source.ll'
source_filename = \"source.ll\"
target datalayout = \"e-p:64:64-p1:64:64-p2:32:32-p3:32:32-p4:64:64-p5:32:32-p6:32:32-p7:160:256:256:32-p8:128:128:128:48-p9:192:256:256:32-i64:64-v16:16-v24:32-v32:32-v48:64-v96:128-v192:256-v256:256-v512:512-v1024:1024-v2048:2048-n32:64-S32-A5-G1-ni:7:8:9\"
target triple = \"amdgcn-amd-amdhsa\"

; Function Attrs: mustprogress nocallback nofree nosync nounwind speculatable willreturn memory(none)
declare noundef range(i32 0, 1024) i32 @llvm.amdgcn.workitem.id.x() #0

; Function Attrs: nofree norecurse nosync nounwind memory(argmem: readwrite)
define amdgpu_kernel void @sum4_i32(ptr addrspace(1) noalias nofree writeonly captures(none) %out, ptr addrspace(1) noalias readonly captures(none) %a) local_unnamed_addr #1 {
entry:
  %i = tail call i32 @llvm.amdgcn.workitem.id.x()
  %0 = zext nneg i32 %i to i64
  %pa = getelementptr [4 x i8], ptr addrspace(1) %a, i64 %0
  %va = load i32, ptr addrspace(1) %pa, align 4
  br label %loop

loop:                                             ; preds = %loop, %entry
  %k = phi i32 [ 0, %entry ], [ %k1, %loop ]
  %s = phi i32 [ 0, %entry ], [ %s1, %loop ]
  %t = mul i32 %s, 3
  %s1 = add i32 %t, %va
  %k1 = add nuw nsw i32 %k, 1
  %exitcond.not = icmp eq i32 %k1, 4
  br i1 %exitcond.not, label %exit, label %loop, !llvm.loop !0

exit:                                             ; preds = %loop
  %po = getelementptr [4 x i8], ptr addrspace(1) %out, i64 %0
  store i32 %s1, ptr addrspace(1) %po, align 4
  ret void
}

attributes #0 = { mustprogress nocallback nofree nosync nounwind speculatable willreturn memory(none) \"target-cpu\"=\"gfx1250\" \"target-features\"=\"+wavefrontsize32\" }
attributes #1 = { nofree norecurse nosync nounwind memory(argmem: readwrite) \"amdgpu-no-cluster-id-x\" \"amdgpu-no-cluster-id-y\" \"amdgpu-no-cluster-id-z\" \"amdgpu-no-completion-action\" \"amdgpu-no-default-queue\" \"amdgpu-no-dispatch-id\" \"amdgpu-no-dispatch-ptr\" \"amdgpu-no-flat-scratch-init\" \"amdgpu-no-heap-ptr\" \"amdgpu-no-hostcall-ptr\" \"amdgpu-no-implicitarg-ptr\" \"amdgpu-no-lds-dma\" \"amdgpu-no-lds-kernel-id\" \"amdgpu-no-multigrid-sync-arg\" \"amdgpu-no-queue-ptr\" \"amdgpu-no-workgroup-id-x\" \"amdgpu-no-workgroup-id-y\" \"amdgpu-no-workgroup-id-z\" \"amdgpu-no-workitem-id-y\" \"amdgpu-no-workitem-id-z\" \"amdgpu-no-wwm\" \"target-cpu\"=\"gfx1250\" \"target-features\"=\"+wavefrontsize32\" }

!0 = distinct !{!0, !1}
!1 = !{!\"llvm.loop.unroll.disable\"}
"
def sum4_i32_def : Definition := ll_def_of% sum4_i32_src "sum4_i32"
def sum4_i32_dl : DataLayout := ll_dl_of% sum4_i32_src
def sum4_i32_spec : CFSpec :=
  { params := [RjLLVM.Gen.Param.ptr, RjLLVM.Gen.Param.ptr],
    out := 0,
    val := RjLLVM.Gen.CFG.CExpr.leaf
             (RjLLVM.Gen.LExpr.ac
               (RjLLVM.Gen.ACOp.add)
               (RjLLVM.Gen.LExpr.ac
                 (RjLLVM.Gen.ACOp.mul)
                 (RjLLVM.Gen.LExpr.ac
                   (RjLLVM.Gen.ACOp.add)
                   (RjLLVM.Gen.LExpr.ac
                     (RjLLVM.Gen.ACOp.mul)
                     (RjLLVM.Gen.LExpr.ac
                       (RjLLVM.Gen.ACOp.add)
                       (RjLLVM.Gen.LExpr.ac
                         (RjLLVM.Gen.ACOp.mul)
                         (RjLLVM.Gen.LExpr.ac
                           (RjLLVM.Gen.ACOp.add)
                           (RjLLVM.Gen.LExpr.ac
                             (RjLLVM.Gen.ACOp.mul)
                             (RjLLVM.Gen.LExpr.const 0)
                             (RjLLVM.Gen.LExpr.const 3))
                           (RjLLVM.Gen.LExpr.buf 1))
                         (RjLLVM.Gen.LExpr.const 3))
                       (RjLLVM.Gen.LExpr.buf 1))
                     (RjLLVM.Gen.LExpr.const 3))
                   (RjLLVM.Gen.LExpr.buf 1))
                 (RjLLVM.Gen.LExpr.const 3))
               (RjLLVM.Gen.LExpr.buf 1)) }
theorem sum4_i32_source : CFKernelSource sum4_i32_def sum4_i32_dl sum4_i32_spec :=
  fun _ hB bufs args order hperm => cf_kernel_source (by decide +kernel) hB bufs args order hperm

namespace Sum4I32

/-- The parameters. -/
def params : List Param := [.ptr, .ptr]

/-- The body words (`scripts/gen_body.py fixtures/sum4_i32/kernel.dis`). -/
def body : Array (BitVec 32) :=
  #[0xF4104000#32, 0xF8000000#32, 0x7E020280#32, 0xBFC70000#32,
    0xEE050002#32, 0x00010002#32, 0x00000000#32, 0xBFC50000#32,
    0xBE820084#32, 0xBFC00000#32, 0xBF8704A1#32, 0xD6350001#32,
    0x04090701#32, 0x8102C102#32, 0xBF078002#32, 0xBFA2FFF9#32,
    0xEE068000#32, 0x00810000#32, 0x00000000#32]

/-- The result of the analysis. -/
def result : CTgtResult :=
  { out := 0,
    val := RjLLVM.Gen.CFG.CExpr.leaf
             (RjLLVM.Gen.LExpr.ac
               (RjLLVM.Gen.ACOp.add)
               (RjLLVM.Gen.LExpr.ac
                 (RjLLVM.Gen.ACOp.mul)
                 (RjLLVM.Gen.LExpr.ac
                   (RjLLVM.Gen.ACOp.add)
                   (RjLLVM.Gen.LExpr.ac
                     (RjLLVM.Gen.ACOp.mul)
                     (RjLLVM.Gen.LExpr.ac
                       (RjLLVM.Gen.ACOp.add)
                       (RjLLVM.Gen.LExpr.ac
                         (RjLLVM.Gen.ACOp.mul)
                         (RjLLVM.Gen.LExpr.ac
                           (RjLLVM.Gen.ACOp.add)
                           (RjLLVM.Gen.LExpr.ac
                             (RjLLVM.Gen.ACOp.mul)
                             (RjLLVM.Gen.LExpr.const 0)
                             (RjLLVM.Gen.LExpr.const 3))
                           (RjLLVM.Gen.LExpr.buf 1))
                         (RjLLVM.Gen.LExpr.const 3))
                       (RjLLVM.Gen.LExpr.buf 1))
                     (RjLLVM.Gen.LExpr.const 3))
                   (RjLLVM.Gen.LExpr.buf 1))
                 (RjLLVM.Gen.LExpr.const 3))
               (RjLLVM.Gen.LExpr.buf 1)),
    kargRead := 16,
    loads := [1],
    prog := [RjLLVM.Gen.CFG.Target.CI.ti (RjLLVM.Gen.Target.TI.sload 265 2 0 4 0 0),
             RjLLVM.Gen.CFG.Target.CI.ti
               (RjLLVM.Gen.Target.TI.vmov 1 1 (RjIsa.Logic.Cdna5.Auto.SrcK.const 0x00000000#32)),
             RjLLVM.Gen.CFG.Target.CI.ti (RjLLVM.Gen.Target.TI.wait 175 1 0),
             RjLLVM.Gen.CFG.Target.CI.ti (RjLLVM.Gen.Target.TI.lload 3 2 2 0),
             RjLLVM.Gen.CFG.Target.CI.ti (RjLLVM.Gen.Target.TI.nop 173 1),
             RjLLVM.Gen.CFG.Target.CI.smask
               (RjLLVM.Gen.CFG.Target.SOp.mov)
               1
               2
               (RjIsa.Logic.Cdna5.Auto.SrcK.const 0x00000004#32)
               (RjIsa.Logic.Cdna5.Auto.SrcK.const 0x00000004#32),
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
               2
               (RjIsa.Logic.Cdna5.Auto.SrcK.sgpr 2)
               (RjIsa.Logic.Cdna5.Auto.SrcK.const 0xffffffff#32),
             RjLLVM.Gen.CFG.Target.CI.scmp
               (RjLLVM.Gen.CFG.CmpP.ne)
               false
               1
               (RjIsa.Logic.Cdna5.Auto.SrcK.sgpr 2)
               (RjIsa.Logic.Cdna5.Auto.SrcK.const 0x00000000#32),
             RjLLVM.Gen.CFG.Target.CI.brc 154 1 65529 9,
             RjLLVM.Gen.CFG.Target.CI.ti (RjLLVM.Gen.Target.TI.lstore 3 0 0 1)] }

theorem tgt : cfTgtAnalyze params body = some result := by decide +kernel

theorem facts : ∀ b, CFacts b body 0 result.prog := by cfg_facts

theorem kernel : CFKernel params body result := cf_kernel tgt facts

theorem join : joinOk sum4_i32_spec.val result.val = true := by decide +kernel

/-- **The TV statement of `sum4_i32`** at the instruction-sequence level. -/
theorem tv : CFTV sum4_i32_def sum4_i32_dl sum4_i32_spec body result :=
  cf_tv sum4_i32_source kernel join rfl

/-! ## Negative examples -/

/-- The counter step `s_add_co_i32 s2, s2, 1` in place of `-1`: the counter does not decrease
to 0, the loop does not end within the analysis' steps. -/
theorem neg_counter_up : cfTgtAnalyze params (body.set! 13 0x81028102#32) = none := by
  decide +kernel

/-- The loop branch back one word further (`s_cbranch_scc1 -8`): its target is
`s_mov_b32 s2, 4`, so the counter is set again on every iteration and the loop does not end. -/
theorem neg_loop_target : cfTgtAnalyze params (body.set! 15 0xBFA2FFF8#32) = none := by
  decide +kernel

/-- The exit test inverted (`s_cbranch_scc0`): the loop body runs once. -/
theorem neg_exit_scc0 :
    (match cfTgtAnalyze params (body.set! 15 0xBFA1FFF9#32) with
      | some r => joinOk sum4_i32_spec.val r.val
      | none => false) = false := by
  decide +kernel

end Sum4I32

end RjLLVM.Gen.CFG.Examples
