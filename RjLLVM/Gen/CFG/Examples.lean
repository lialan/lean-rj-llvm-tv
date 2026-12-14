-- SPDX-License-Identifier: MIT
import RjLLVM.Gen.CFG.TV
import RjLLVM.Gen.CFG.Target.Facts
import RjLLVM.Gen.CFG.Source.Examples

/-!
# Control flow: the fixtures

`ifelse_i32` (`fixtures/ifelse_i32`, `llc -O2` for gfx1250): a divergent if/else on the
work-item id. The source branches on `icmp samesign ult %i, 16` and joins the two arms with a
`phi`; the machine body saves EXEC (`s_mov_b32 s0, exec_lo`), masks it with
`v_cmpx_lt_u32 15, v0`, skips the arm when EXEC is empty (`s_cbranch_execz`), flips to the other
arm with `s_and_not1_saveexec_b32 s0, s0`, and restores EXEC with `s_or_b32 exec_lo, exec_lo, s0`
before the store. The template is that of `RjLLVM.Gen.Target.Examples`:

* `tgt : cfTgtAnalyze params body = some result` by `decide +kernel`;
* `facts : ∀ b, CFacts b body 0 result.prog` by `cfg_facts`;
* `kernel : CFKernel params body result` by `cf_kernel tgt facts`;
* `join : joinOk ifelse_i32_spec.val result.val = true` by `decide +kernel`;
* `tv : CFTV …` by `cf_tv`.

`select_i32` (`fixtures/select_i32`): `select (icmp slt %va, %vb), %vb, %i` if-converted to
`v_cmp_lt_i32_e32 vcc_lo, v1, v2` and `v_cndmask_b32_e32 v1, v0, v2, vcc_lo` (`CI.vcmp`,
`CI.cnd`), with the same template.

The negative examples change one instruction of the body; each fails the analysis or the join.
-/

namespace RjLLVM.Gen.CFG.Examples

open RjLLVM.Gen RjLLVM.Gen.CFG RjLLVM.Gen.CFG.Target
open RjLLVM.Gen.Target (TI VBin VTern)
open RjIsa.Logic.Cdna5.Auto (SrcK)

-- The launch's register counts, as in `RjLLVM.Gen.CFG.Target.Isa`: the fact tactics elaborate
-- their lemmas at this instance.
attribute [local instance high] RjLLVM.ISA.fillRegs

namespace IfElseI32

/-- The parameters. -/
def params : List Param := [.ptr, .ptr, .ptr]

/-- The body words (`scripts/gen_body.py fixtures/ifelse_i32/kernel.dis`). -/
def body : Array (BitVec 32) :=
  #[0xBF850001#32, 0xF4104100#32, 0xF8000000#32, 0xF4102080#32,
    0xF8000010#32, 0xBFC50000#32, 0xBE80007E#32, 0x7D92008F#32,
    0x8D00007E#32, 0xBFA50007#32, 0xBFC70000#32, 0xEE050002#32,
    0x00010001#32, 0x00000000#32, 0xBFC00000#32, 0xD6560001#32,
    0x04010501#32, 0xBE803000#32, 0xBFA50006#32, 0xBFC70000#32,
    0xEE050006#32, 0x00010001#32, 0x00000000#32, 0xBFC00000#32,
    0x3A020287#32, 0x8C7E007E#32, 0xBFC70000#32, 0xEE068004#32,
    0x00810000#32, 0x00000000#32]

/-- The lanes of the first arm: `15 <u v0`. -/
abbrev hi : BExpr := .cmp .ult (.const 15) .lane

/-- The result of the analysis. -/
def result : CTgtResult where
  out := 0
  val := .ite (.and (.xor hi .tt) (.not hi)) (.leaf (.ac .xor (.const 7) (.buf 1)))
    (.leaf (.ac .or (.shl (.buf 2) 2) .lane))
  kargRead := 24
  loads := [1, 2]
  prog := [.ti (.nop 141 1), .ti (.sload 265 2 4 4 0 0), .ti (.sload 264 2 2 2 0 16),
    .ti (.nop 173 1), .smask .mov 1 0 .execLo .execLo, .xe 1 (.cmpx .ult (.const 15) (.vgpr 0)),
    .smask .xor 1 0 .execLo (.sgpr 0), .brz 1 7 17, .ti (.wait 175 1 0), .ti (.lload 3 1 2 0),
    .ti (.wait 171 1 0), .ti (.vtern .lshlOr 2 1 (.vgpr 1) (.const 2) (.vgpr 0)),
    .xe 1 (.saven1 0 (.sgpr 0)), .brz 1 6 25, .ti (.wait 175 1 0), .ti (.lload 3 1 6 0),
    .ti (.wait 171 1 0), .ti (.vbin .xor 1 1 (.const 7) (.vgpr 1)),
    .xe 1 (.sexec .or .execLo (.sgpr 0)), .ti (.wait 175 1 0), .ti (.lstore 3 4 0 1)]

theorem tgt : cfTgtAnalyze params body = some result := by decide +kernel

theorem facts : ∀ b, CFacts b body 0 result.prog := by cfg_facts

theorem kernel : CFKernel params body result := cf_kernel tgt facts

theorem join : joinOk ifelse_i32_spec.val result.val = true := by decide +kernel

/-- **The TV statement of `ifelse_i32`** at the instruction-sequence level. -/
theorem tv : CFTV ifelse_i32_def ifelse_i32_dl ifelse_i32_spec body result :=
  cf_tv ifelse_i32_source kernel join rfl

/-! ## Negative examples -/

/-- The EXEC restore `s_or_b32 exec_lo, exec_lo, s0` replaced by `s_and_b32 exec_lo, exec_lo, s0`:
the store runs with EXEC not all lanes (`taut` fails). -/
theorem neg_restore_and : cfTgtAnalyze params (body.set! 25 0x8B7E007E#32) = none := by
  decide +kernel

/-- The EXEC restore from `s1` (not a saved mask). -/
theorem neg_restore_s1 : cfTgtAnalyze params (body.set! 25 0x8C7E017E#32) = none := by
  decide +kernel

/-- The EXEC restore `s_or_b32 exec_lo, exec_lo, s0` replaced by `s_nop 0`: the store runs on
the lanes of the second arm only (`taut` fails). -/
theorem neg_no_restore : cfTgtAnalyze params (body.set! 25 0xBF800000#32) = none := by
  decide +kernel

/-- The first branch's target moved past `s_and_not1_saveexec_b32` (`s_cbranch_execz 8`): the
skipped items are not inert. -/
theorem neg_target_first : cfTgtAnalyze params (body.set! 9 0xBFA50008#32) = none := by
  decide +kernel

/-- The second branch's target moved past the EXEC restore (`s_cbranch_execz 7`): when the
second arm has no lane, EXEC stays empty for the store. -/
theorem neg_target_second : cfTgtAnalyze params (body.set! 18 0xBFA50007#32) = none := by
  decide +kernel

/-- The mask `v_cmpx_gt_u32 15, v0` in place of `v_cmpx_lt_u32 15, v0`: the analysis accepts the
body, but its stored value is not the source's (lane 15 takes the other arm). -/
theorem neg_cmpx_gt :
    (match cfTgtAnalyze params (body.set! 7 0x7D98008F#32) with
      | some r => joinOk ifelse_i32_spec.val r.val
      | none => false) = false := by
  decide +kernel

end IfElseI32

namespace SelectI32

/-- The parameters. -/
def params : List Param := [.ptr, .ptr, .ptr]

/-- The body words (`scripts/gen_body.py fixtures/select_i32/kernel.dis`):
`v_cmp_lt_i32_e32 vcc_lo, v1, v2` and `v_cndmask_b32_e32 v1, v0, v2, vcc_lo` (word 15). -/
def body : Array (BitVec 32) :=
  #[0xBF850001#32, 0xF4104100#32, 0xF8000000#32, 0xF4102080#32,
    0xF8000010#32, 0xBFC70000#32, 0xBF850001#32, 0xEE050006#32,
    0x00010001#32, 0x00000000#32, 0xEE050002#32, 0x00010002#32,
    0x00000000#32, 0xBFC00000#32, 0x7C820501#32, 0x02020500#32,
    0xEE068004#32, 0x00810000#32, 0x00000000#32]

/-- The result of the analysis. -/
def result : CTgtResult where
  out := 0
  val := .ite (.cmp .slt (.buf 1) (.buf 2)) (.leaf (.buf 2)) (.leaf .lane)
  kargRead := 24
  loads := [2, 1]
  prog := [.ti (.nop 141 1), .ti (.sload 265 2 4 4 0 0), .ti (.sload 264 2 2 2 0 16),
    .ti (.wait 175 1 0), .ti (.nop 141 1), .ti (.lload 3 1 6 0), .ti (.lload 3 2 2 0),
    .ti (.wait 171 1 0), .vcmp .slt 1 none (.vgpr 1) (.vgpr 2),
    .cnd 1 1 (.vgpr 0) (.vgpr 2) none, .ti (.lstore 3 4 0 1)]

theorem tgt : cfTgtAnalyze params body = some result := by decide +kernel

theorem facts : ∀ b, CFacts b body 0 result.prog := by cfg_facts

theorem kernel : CFKernel params body result := cf_kernel tgt facts

theorem join : joinOk select_i32_spec.val result.val = true := by decide +kernel

/-- **The TV statement of `select_i32`** at the instruction-sequence level. -/
theorem tv : CFTV select_i32_def select_i32_dl select_i32_spec body result :=
  cf_tv select_i32_source kernel join rfl

/-! ## Negative examples -/

/-- The sources of `v_cndmask_b32` swapped (`v_cndmask_b32 v1, v2, v0, vcc_lo`): the analysis
accepts the body, but its stored value is not the source's. -/
theorem neg_cnd_swap :
    (match cfTgtAnalyze params (body.set! 15 0x02020102#32) with
      | some r => joinOk select_i32_spec.val r.val
      | none => false) = false := by
  decide +kernel

/-- The compare `v_cmp_gt_i32` in place of `v_cmp_lt_i32`. -/
theorem neg_cmp_gt :
    (match cfTgtAnalyze params (body.set! 14 0x7C880501#32) with
      | some r => joinOk select_i32_spec.val r.val
      | none => false) = false := by
  decide +kernel

/-- `v_cndmask_b32` reads VCC before any compare wrote it (the compare replaced by `s_nop 0`):
the analysis has no lane mask for VCC. -/
theorem neg_no_cmp : cfTgtAnalyze params (body.set! 14 0xBF800000#32) = none := by
  decide +kernel

end SelectI32

end RjLLVM.Gen.CFG.Examples
