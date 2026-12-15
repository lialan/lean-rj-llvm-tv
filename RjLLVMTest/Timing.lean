-- SPDX-License-Identifier: MIT
import RjLLVM.Timing.Check
import RjLLVM.Timing.VecCheck

/-!
# The timing checker on the fixtures and the wait mutants (plan §4 C4)

Each text is the kernel text (entry to the end of `s_endpgm`) of a fixture's code object, or of a
mutant that `scripts/mutate.py` makes (the words are what `scripts/text_words.py` prints;
`scripts/test_timing.sh` checks that the words here are the words of its mutants). Each theorem
states the checker's whole verdict, by `kernel_rfl`: the word offset of the rejected instruction
and every violation there (`against`: the word offset of the request it conflicts with). Word
offsets are from the kernel entry (address = entry + 4 * offset; the entry is in each comment).

The fixtures and the positive controls also get `ScoreboardSafe` of their effects
(`timing_sound`). This upgrades no certificate (plan §4 C3).
-/

set_option maxRecDepth 100000

namespace RjLLVMTest.Timing

open RjLLVM.Timing

/-- The fixture `fill_i32`. Entry 0x1500. -/
def fx_fill_i32Text : Array (BitVec 32) :=
  #[0xB9800641#32, 0x00000001#32, 0xBEC00180#32, 0x7E000000#32, 0xEE174040#32, 0x00040000#32, 0x00000000#32, 0xF410A000#32, 0xF8000000#32, 0xBFC70000#32, 0x7E020202#32, 0xEE068000#32, 0x00810000#32, 0x00000000#32, 0xBFB00000#32]

theorem fx_fill_i32 : timing fx_fill_i32Text = Verdict.ok := by kernel_rfl

theorem fx_fill_i32_safe : ∃ ds P, decodeText fx_fill_i32Text = .ok ds ∧ effects ds = .ok P ∧
    checkOk P = true ∧ ScoreboardSafe P :=
  timing_sound (by simp [timingOk, fx_fill_i32])

/-- The fixture `add3_i32`. Entry 0x1600. -/
def fx_add3_i32Text : Array (BitVec 32) :=
  #[0xB9800641#32, 0x00000001#32, 0xBEC00180#32, 0x7E000000#32, 0xEE174040#32, 0x00040000#32, 0x00000000#32, 0xF4106100#32, 0xF8000000#32, 0xBFC70000#32, 0xBF850002#32, 0xEE050006#32, 0x00010001#32, 0x00000000#32, 0xEE050008#32, 0x00010002#32, 0x00000000#32, 0xEE05000A#32, 0x00010003#32, 0x00000000#32, 0xBFC00000#32, 0xD6550001#32, 0x040E0302#32, 0xEE068004#32, 0x00810000#32, 0x00000000#32, 0xBFB00000#32]

theorem fx_add3_i32 : timing fx_add3_i32Text = Verdict.ok := by kernel_rfl

theorem fx_add3_i32_safe : ∃ ds P, decodeText fx_add3_i32Text = .ok ds ∧ effects ds = .ok P ∧
    checkOk P = true ∧ ScoreboardSafe P :=
  timing_sound (by simp [timingOk, fx_add3_i32])

/-- The fixture `add3_i32_O0`. Entry 0x1600. -/
def fx_add3_i32_O0Text : Array (BitVec 32) :=
  #[0xB9800641#32, 0x00000001#32, 0xBEC00180#32, 0x7E000000#32, 0xEE174040#32, 0x00040000#32, 0x00000000#32, 0xBE820100#32, 0xF4102001#32, 0xF8000000#32, 0xBFC70000#32, 0xF4102001#32, 0xF8000008#32, 0xBFC70000#32, 0xF4102001#32, 0xF8000010#32, 0xBFC70000#32, 0xF4102001#32, 0xF8000018#32, 0xBFC70000#32, 0xF4102001#32, 0xF8000000#32, 0xF4102181#32, 0xF8000008#32, 0xF4102101#32, 0xF8000010#32, 0xBFC50000#32, 0xF4102081#32, 0xF8000018#32, 0xBFC70000#32, 0xEE050006#32, 0x00010002#32, 0x00000000#32, 0xEE050004#32, 0x00010001#32, 0x00000000#32, 0xEE050002#32, 0x00010003#32, 0x00000000#32, 0xBFC00000#32, 0xD6550001#32, 0x040E0501#32, 0xEE068000#32, 0x00810000#32, 0x00000000#32, 0xBFB00000#32]

theorem fx_add3_i32_O0 : timing fx_add3_i32_O0Text = Verdict.ok := by kernel_rfl

theorem fx_add3_i32_O0_safe : ∃ ds P, decodeText fx_add3_i32_O0Text = .ok ds ∧ effects ds = .ok P ∧
    checkOk P = true ∧ ScoreboardSafe P :=
  timing_sound (by simp [timingOk, fx_add3_i32_O0])

/-- The fixture `xorsub_i32`. Entry 0x1600. -/
def fx_xorsub_i32Text : Array (BitVec 32) :=
  #[0xB9800641#32, 0x00000001#32, 0xBEC00180#32, 0x7E000000#32, 0xEE174040#32, 0x00040000#32, 0x00000000#32, 0xBF850001#32, 0xF4104100#32, 0xF8000000#32, 0xF410A200#32, 0xF8000010#32, 0xBFC70000#32, 0xBF850001#32, 0xEE050006#32, 0x00010001#32, 0x00000000#32, 0xEE050008#32, 0x00010002#32, 0x00000000#32, 0xBFC00000#32, 0x3A020302#32, 0xBF870001#32, 0x4E02020A#32, 0xEE068004#32, 0x00810000#32, 0x00000000#32, 0xBFB00000#32]

theorem fx_xorsub_i32 : timing fx_xorsub_i32Text = Verdict.ok := by kernel_rfl

theorem fx_xorsub_i32_safe : ∃ ds P, decodeText fx_xorsub_i32Text = .ok ds ∧ effects ds = .ok P ∧
    checkOk P = true ∧ ScoreboardSafe P :=
  timing_sound (by simp [timingOk, fx_xorsub_i32])

/-- The fixture `shlor_i32`. Entry 0x1600. -/
def fx_shlor_i32Text : Array (BitVec 32) :=
  #[0xB9800641#32, 0x00000001#32, 0xBEC00180#32, 0x7E000000#32, 0xEE174040#32, 0x00040000#32, 0x00000000#32, 0xBF850001#32, 0xF4104100#32, 0xF8000000#32, 0xF4100080#32, 0xF8000010#32, 0xBFC70000#32, 0xEE050006#32, 0x00010001#32, 0x00000000#32, 0xBFC00000#32, 0xD6560001#32, 0x00090701#32, 0xEE068004#32, 0x00810000#32, 0x00000000#32, 0xBFB00000#32]

theorem fx_shlor_i32 : timing fx_shlor_i32Text = Verdict.ok := by kernel_rfl

theorem fx_shlor_i32_safe : ∃ ds P, decodeText fx_shlor_i32Text = .ok ds ∧ effects ds = .ok P ∧
    checkOk P = true ∧ ScoreboardSafe P :=
  timing_sound (by simp [timingOk, fx_shlor_i32])

/-- The fixture `madd_i32`. Entry 0x1600. -/
def fx_madd_i32Text : Array (BitVec 32) :=
  #[0xB9800641#32, 0x00000001#32, 0xBEC00180#32, 0x7E000000#32, 0xEE174040#32, 0x00040000#32, 0x00000000#32, 0xBF850001#32, 0xF4104100#32, 0xF8000000#32, 0xF4102080#32, 0xF8000010#32, 0xBFC70000#32, 0xBF850001#32, 0xEE050006#32, 0x00010001#32, 0x00000000#32, 0xEE050002#32, 0x00010002#32, 0x00000000#32, 0xBFC00000#32, 0xD6350001#32, 0x04060501#32, 0xEE068004#32, 0x00810000#32, 0x00000000#32, 0xBFB00000#32]

theorem fx_madd_i32 : timing fx_madd_i32Text = Verdict.ok := by kernel_rfl

theorem fx_madd_i32_safe : ∃ ds P, decodeText fx_madd_i32Text = .ok ds ∧ effects ds = .ok P ∧
    checkOk P = true ∧ ScoreboardSafe P :=
  timing_sound (by simp [timingOk, fx_madd_i32])

/-- `s_wait_kmcnt 0` at 0x1624 replaced by `s_nop 0` (same width): the first `global_load_b32` reads `s[6:7]` while the `s_load_b256 s[4:11]` is outstanding. Entry 0x1600. -/
def t_no_kmwaitText : Array (BitVec 32) :=
  #[0xB9800641#32, 0x00000001#32, 0xBEC00180#32, 0x7E000000#32, 0xEE174040#32, 0x00040000#32, 0x00000000#32, 0xF4106100#32, 0xF8000000#32, 0xBF800000#32, 0xBF850002#32, 0xEE050006#32, 0x00010001#32, 0x00000000#32, 0xEE050008#32, 0x00010002#32, 0x00000000#32, 0xEE05000A#32, 0x00010003#32, 0x00000000#32, 0xBFC00000#32, 0xD6550001#32, 0x040E0302#32, 0xEE068004#32, 0x00810000#32, 0x00000000#32, 0xBFB00000#32]

theorem t_no_kmwait : timing t_no_kmwaitText = Verdict.reject 11 [{ rule := Rule.readPending, reg := some (Reg.s 6), against := some 7 }, { rule := Rule.readPending, reg := some (Reg.s 7), against := some 7 }] := by kernel_rfl

/-- `s_wait_kmcnt 0` replaced by `s_wait_loadcnt 0` (the wrong counter). Entry 0x1600. -/
def t_kmwait_loadText : Array (BitVec 32) :=
  #[0xB9800641#32, 0x00000001#32, 0xBEC00180#32, 0x7E000000#32, 0xEE174040#32, 0x00040000#32, 0x00000000#32, 0xF4106100#32, 0xF8000000#32, 0xBFC00000#32, 0xBF850002#32, 0xEE050006#32, 0x00010001#32, 0x00000000#32, 0xEE050008#32, 0x00010002#32, 0x00000000#32, 0xEE05000A#32, 0x00010003#32, 0x00000000#32, 0xBFC00000#32, 0xD6550001#32, 0x040E0302#32, 0xEE068004#32, 0x00810000#32, 0x00000000#32, 0xBFB00000#32]

theorem t_kmwait_load : timing t_kmwait_loadText = Verdict.reject 11 [{ rule := Rule.readPending, reg := some (Reg.s 6), against := some 7 }, { rule := Rule.readPending, reg := some (Reg.s 7), against := some 7 }] := by kernel_rfl

/-- `s_wait_kmcnt 0` replaced by `s_wait_kmcnt 1`: a non-zero threshold with a KMcnt request outstanding. Entry 0x1600. -/
def t_kmwait1Text : Array (BitVec 32) :=
  #[0xB9800641#32, 0x00000001#32, 0xBEC00180#32, 0x7E000000#32, 0xEE174040#32, 0x00040000#32, 0x00000000#32, 0xF4106100#32, 0xF8000000#32, 0xBFC70001#32, 0xBF850002#32, 0xEE050006#32, 0x00010001#32, 0x00000000#32, 0xEE050008#32, 0x00010002#32, 0x00000000#32, 0xEE05000A#32, 0x00010003#32, 0x00000000#32, 0xBFC00000#32, 0xD6550001#32, 0x040E0302#32, 0xEE068004#32, 0x00810000#32, 0x00000000#32, 0xBFB00000#32]

theorem t_kmwait1 : timing t_kmwait1Text = Verdict.reject 9 [{ rule := Rule.waitNonZero, reg := none, against := some 7 }] := by kernel_rfl

/-- `s_wait_loadcnt 0` moved from 0x1650 to after the `v_add3_u32` (now at 0x1650; the wait at 0x1658). Entry 0x1600. -/
def t_late_loadwaitText : Array (BitVec 32) :=
  #[0xB9800641#32, 0x00000001#32, 0xBEC00180#32, 0x7E000000#32, 0xEE174040#32, 0x00040000#32, 0x00000000#32, 0xF4106100#32, 0xF8000000#32, 0xBFC70000#32, 0xBF850002#32, 0xEE050006#32, 0x00010001#32, 0x00000000#32, 0xEE050008#32, 0x00010002#32, 0x00000000#32, 0xEE05000A#32, 0x00010003#32, 0x00000000#32, 0xD6550001#32, 0x040E0302#32, 0xBFC00000#32, 0xEE068004#32, 0x00810000#32, 0x00000000#32, 0xBFB00000#32]

theorem t_late_loadwait : timing t_late_loadwaitText = Verdict.reject 20 [{ rule := Rule.readPending, reg := some (Reg.v 1), against := some 11 }, { rule := Rule.writePending, reg := some (Reg.v 1), against := some 11 }, { rule := Rule.readPending, reg := some (Reg.v 2), against := some 14 }, { rule := Rule.readPending, reg := some (Reg.v 3), against := some 17 }] := by kernel_rfl

/-- `s_wait_loadcnt 0` replaced by `s_wait_loadcnt 1`. Entry 0x1600. -/
def t_loadwait1Text : Array (BitVec 32) :=
  #[0xB9800641#32, 0x00000001#32, 0xBEC00180#32, 0x7E000000#32, 0xEE174040#32, 0x00040000#32, 0x00000000#32, 0xF4106100#32, 0xF8000000#32, 0xBFC70000#32, 0xBF850002#32, 0xEE050006#32, 0x00010001#32, 0x00000000#32, 0xEE050008#32, 0x00010002#32, 0x00000000#32, 0xEE05000A#32, 0x00010003#32, 0x00000000#32, 0xBFC00001#32, 0xD6550001#32, 0x040E0302#32, 0xEE068004#32, 0x00810000#32, 0x00000000#32, 0xBFB00000#32]

theorem t_loadwait1 : timing t_loadwait1Text = Verdict.reject 20 [{ rule := Rule.waitNonZero, reg := none, against := some 11 }, { rule := Rule.waitNonZero, reg := none, against := some 14 }, { rule := Rule.waitNonZero, reg := none, against := some 17 }] := by kernel_rfl

/-- `s_wait_loadcnt 0` replaced by `s_wait_kmcnt 0` (the wrong counter). Entry 0x1600. -/
def t_loadwait_kmText : Array (BitVec 32) :=
  #[0xB9800641#32, 0x00000001#32, 0xBEC00180#32, 0x7E000000#32, 0xEE174040#32, 0x00040000#32, 0x00000000#32, 0xF4106100#32, 0xF8000000#32, 0xBFC70000#32, 0xBF850002#32, 0xEE050006#32, 0x00010001#32, 0x00000000#32, 0xEE050008#32, 0x00010002#32, 0x00000000#32, 0xEE05000A#32, 0x00010003#32, 0x00000000#32, 0xBFC70000#32, 0xD6550001#32, 0x040E0302#32, 0xEE068004#32, 0x00810000#32, 0x00000000#32, 0xBFB00000#32]

theorem t_loadwait_km : timing t_loadwait_kmText = Verdict.reject 21 [{ rule := Rule.readPending, reg := some (Reg.v 1), against := some 11 }, { rule := Rule.writePending, reg := some (Reg.v 1), against := some 11 }, { rule := Rule.readPending, reg := some (Reg.v 2), against := some 14 }, { rule := Rule.readPending, reg := some (Reg.v 3), against := some 17 }] := by kernel_rfl

/-- `s_wait_loadcnt 0` replaced by `s_wait_dscnt 0`, a wait the table does not cover. Entry 0x1600. -/
def t_unknown_waitText : Array (BitVec 32) :=
  #[0xB9800641#32, 0x00000001#32, 0xBEC00180#32, 0x7E000000#32, 0xEE174040#32, 0x00040000#32, 0x00000000#32, 0xF4106100#32, 0xF8000000#32, 0xBFC70000#32, 0xBF850002#32, 0xEE050006#32, 0x00010001#32, 0x00000000#32, 0xEE050008#32, 0x00010002#32, 0x00000000#32, 0xEE05000A#32, 0x00010003#32, 0x00000000#32, 0xBFC60000#32, 0xD6550001#32, 0x040E0302#32, 0xEE068004#32, 0x00810000#32, 0x00000000#32, 0xBFB00000#32]

theorem t_unknown_wait : timing t_unknown_waitText = Verdict.reject 20 [{ rule := Rule.unknownWait, reg := none, against := none }] := by kernel_rfl

/-- The store moved before the `v_add3_u32`, which then writes the store's data register `v1`. Entry 0x1600. -/
def t_store_srcText : Array (BitVec 32) :=
  #[0xB9800641#32, 0x00000001#32, 0xBEC00180#32, 0x7E000000#32, 0xEE174040#32, 0x00040000#32, 0x00000000#32, 0xF4106100#32, 0xF8000000#32, 0xBFC70000#32, 0xBF850002#32, 0xEE050006#32, 0x00010001#32, 0x00000000#32, 0xEE050008#32, 0x00010002#32, 0x00000000#32, 0xEE05000A#32, 0x00010003#32, 0x00000000#32, 0xBFC00000#32, 0xEE068004#32, 0x00810000#32, 0x00000000#32, 0xD6550001#32, 0x040E0302#32, 0xBFB00000#32]

theorem t_store_src : timing t_store_srcText = Verdict.reject 24 [{ rule := Rule.overwriteUncaptured, reg := some (Reg.v 1), against := some 21 }] := by kernel_rfl

/-- The third load replaced by `global_store_b32 v0, v0, s[4:5]` while two loads are outstanding. Entry 0x1600. -/
def t_mem_conflictText : Array (BitVec 32) :=
  #[0xB9800641#32, 0x00000001#32, 0xBEC00180#32, 0x7E000000#32, 0xEE174040#32, 0x00040000#32, 0x00000000#32, 0xF4106100#32, 0xF8000000#32, 0xBFC70000#32, 0xBF850002#32, 0xEE050006#32, 0x00010001#32, 0x00000000#32, 0xEE050008#32, 0x00010002#32, 0x00000000#32, 0xEE068004#32, 0x00010000#32, 0x00000000#32, 0xBFC00000#32, 0xD6550001#32, 0x040E0302#32, 0xEE068004#32, 0x00810000#32, 0x00000000#32, 0xBFB00000#32]

theorem t_mem_conflict : timing t_mem_conflictText = Verdict.reject 17 [{ rule := Rule.memConflict, reg := none, against := some 11 }, { rule := Rule.memConflict, reg := none, against := some 14 }] := by kernel_rfl

/-- Positive control: `v_mov_b32 v4, 0` in place of `s_clause 0x2`, the waits kept. Entry 0x1600. -/
def t_indep_aluText : Array (BitVec 32) :=
  #[0xB9800641#32, 0x00000001#32, 0xBEC00180#32, 0x7E000000#32, 0xEE174040#32, 0x00040000#32, 0x00000000#32, 0xF4106100#32, 0xF8000000#32, 0xBFC70000#32, 0x7E080280#32, 0xEE050006#32, 0x00010001#32, 0x00000000#32, 0xEE050008#32, 0x00010002#32, 0x00000000#32, 0xEE05000A#32, 0x00010003#32, 0x00000000#32, 0xBFC00000#32, 0xD6550001#32, 0x040E0302#32, 0xEE068004#32, 0x00810000#32, 0x00000000#32, 0xBFB00000#32]

theorem t_indep_alu : timing t_indep_aluText = Verdict.ok := by kernel_rfl

theorem t_indep_alu_safe : ∃ ds P, decodeText t_indep_aluText = .ok ds ∧ effects ds = .ok P ∧
    checkOk P = true ∧ ScoreboardSafe P :=
  timing_sound (by simp [timingOk, t_indep_alu])

/-- Positive control: `v_mov_b32 v4, v0` in place of `s_clause 0x2`, the waits kept. Entry 0x1600. -/
def t_indep_alu_v0Text : Array (BitVec 32) :=
  #[0xB9800641#32, 0x00000001#32, 0xBEC00180#32, 0x7E000000#32, 0xEE174040#32, 0x00040000#32, 0x00000000#32, 0xF4106100#32, 0xF8000000#32, 0xBFC70000#32, 0x7E080300#32, 0xEE050006#32, 0x00010001#32, 0x00000000#32, 0xEE050008#32, 0x00010002#32, 0x00000000#32, 0xEE05000A#32, 0x00010003#32, 0x00000000#32, 0xBFC00000#32, 0xD6550001#32, 0x040E0302#32, 0xEE068004#32, 0x00810000#32, 0x00000000#32, 0xBFB00000#32]

theorem t_indep_alu_v0 : timing t_indep_alu_v0Text = Verdict.ok := by kernel_rfl

theorem t_indep_alu_v0_safe : ∃ ds P, decodeText t_indep_alu_v0Text = .ok ds ∧ effects ds = .ok P ∧
    checkOk P = true ∧ ScoreboardSafe P :=
  timing_sound (by simp [timingOk, t_indep_alu_v0])

/-- O0: `s_wait_xcnt 0` at 0x1668 replaced by `s_nop 0`: `s_load_b64 s[2:3], s[2:3]` overwrites the address of three loads that may not have captured it. Entry 0x1600. -/
def t_no_xcntText : Array (BitVec 32) :=
  #[0xB9800641#32, 0x00000001#32, 0xBEC00180#32, 0x7E000000#32, 0xEE174040#32, 0x00040000#32, 0x00000000#32, 0xBE820100#32, 0xF4102001#32, 0xF8000000#32, 0xBFC70000#32, 0xF4102001#32, 0xF8000008#32, 0xBFC70000#32, 0xF4102001#32, 0xF8000010#32, 0xBFC70000#32, 0xF4102001#32, 0xF8000018#32, 0xBFC70000#32, 0xF4102001#32, 0xF8000000#32, 0xF4102181#32, 0xF8000008#32, 0xF4102101#32, 0xF8000010#32, 0xBF800000#32, 0xF4102081#32, 0xF8000018#32, 0xBFC70000#32, 0xEE050006#32, 0x00010002#32, 0x00000000#32, 0xEE050004#32, 0x00010001#32, 0x00000000#32, 0xEE050002#32, 0x00010003#32, 0x00000000#32, 0xBFC00000#32, 0xD6550001#32, 0x040E0501#32, 0xEE068000#32, 0x00810000#32, 0x00000000#32, 0xBFB00000#32]

theorem t_no_xcnt : timing t_no_xcntText = Verdict.reject 27 [{ rule := Rule.overwriteUncaptured, reg := some (Reg.s 2), against := some 20 }, { rule := Rule.overwriteUncaptured, reg := some (Reg.s 3), against := some 20 }, { rule := Rule.overwriteUncaptured, reg := some (Reg.s 2), against := some 22 }, { rule := Rule.overwriteUncaptured, reg := some (Reg.s 3), against := some 22 }, { rule := Rule.overwriteUncaptured, reg := some (Reg.s 2), against := some 24 }, { rule := Rule.overwriteUncaptured, reg := some (Reg.s 3), against := some 24 }] := by kernel_rfl

/-- O0: `s_wait_xcnt 0` replaced by `s_wait_xcnt 1`. Entry 0x1600. -/
def t_xcnt1Text : Array (BitVec 32) :=
  #[0xB9800641#32, 0x00000001#32, 0xBEC00180#32, 0x7E000000#32, 0xEE174040#32, 0x00040000#32, 0x00000000#32, 0xBE820100#32, 0xF4102001#32, 0xF8000000#32, 0xBFC70000#32, 0xF4102001#32, 0xF8000008#32, 0xBFC70000#32, 0xF4102001#32, 0xF8000010#32, 0xBFC70000#32, 0xF4102001#32, 0xF8000018#32, 0xBFC70000#32, 0xF4102001#32, 0xF8000000#32, 0xF4102181#32, 0xF8000008#32, 0xF4102101#32, 0xF8000010#32, 0xBFC50001#32, 0xF4102081#32, 0xF8000018#32, 0xBFC70000#32, 0xEE050006#32, 0x00010002#32, 0x00000000#32, 0xEE050004#32, 0x00010001#32, 0x00000000#32, 0xEE050002#32, 0x00010003#32, 0x00000000#32, 0xBFC00000#32, 0xD6550001#32, 0x040E0501#32, 0xEE068000#32, 0x00810000#32, 0x00000000#32, 0xBFB00000#32]

theorem t_xcnt1 : timing t_xcnt1Text = Verdict.reject 26 [{ rule := Rule.waitNonZero, reg := none, against := some 20 }, { rule := Rule.waitNonZero, reg := none, against := some 22 }, { rule := Rule.waitNonZero, reg := none, against := some 24 }] := by kernel_rfl

/-- O0: the `s_wait_kmcnt 0` at 0x1628 replaced by `s_nop 0`: the second `s_load_b64 s[0:1]` overwrites the destination of the first. Entry 0x1600. -/
def t_dup_loadText : Array (BitVec 32) :=
  #[0xB9800641#32, 0x00000001#32, 0xBEC00180#32, 0x7E000000#32, 0xEE174040#32, 0x00040000#32, 0x00000000#32, 0xBE820100#32, 0xF4102001#32, 0xF8000000#32, 0xBF800000#32, 0xF4102001#32, 0xF8000008#32, 0xBFC70000#32, 0xF4102001#32, 0xF8000010#32, 0xBFC70000#32, 0xF4102001#32, 0xF8000018#32, 0xBFC70000#32, 0xF4102001#32, 0xF8000000#32, 0xF4102181#32, 0xF8000008#32, 0xF4102101#32, 0xF8000010#32, 0xBFC50000#32, 0xF4102081#32, 0xF8000018#32, 0xBFC70000#32, 0xEE050006#32, 0x00010002#32, 0x00000000#32, 0xEE050004#32, 0x00010001#32, 0x00000000#32, 0xEE050002#32, 0x00010003#32, 0x00000000#32, 0xBFC00000#32, 0xD6550001#32, 0x040E0501#32, 0xEE068000#32, 0x00810000#32, 0x00000000#32, 0xBFB00000#32]

theorem t_dup_load : timing t_dup_loadText = Verdict.reject 11 [{ rule := Rule.writePending, reg := some (Reg.s 0), against := some 8 }, { rule := Rule.writePending, reg := some (Reg.s 1), against := some 8 }] := by kernel_rfl

/-- O0: the `s_wait_kmcnt 0` after `s_load_b64 s[2:3], s[2:3]` replaced by `s_nop 0`. Entry 0x1600. -/
def t_overlap_nowaitText : Array (BitVec 32) :=
  #[0xB9800641#32, 0x00000001#32, 0xBEC00180#32, 0x7E000000#32, 0xEE174040#32, 0x00040000#32, 0x00000000#32, 0xBE820100#32, 0xF4102001#32, 0xF8000000#32, 0xBFC70000#32, 0xF4102001#32, 0xF8000008#32, 0xBFC70000#32, 0xF4102001#32, 0xF8000010#32, 0xBFC70000#32, 0xF4102001#32, 0xF8000018#32, 0xBFC70000#32, 0xF4102001#32, 0xF8000000#32, 0xF4102181#32, 0xF8000008#32, 0xF4102101#32, 0xF8000010#32, 0xBFC50000#32, 0xF4102081#32, 0xF8000018#32, 0xBF800000#32, 0xEE050006#32, 0x00010002#32, 0x00000000#32, 0xEE050004#32, 0x00010001#32, 0x00000000#32, 0xEE050002#32, 0x00010003#32, 0x00000000#32, 0xBFC00000#32, 0xD6550001#32, 0x040E0501#32, 0xEE068000#32, 0x00810000#32, 0x00000000#32, 0xBFB00000#32]

theorem t_overlap_nowait : timing t_overlap_nowaitText = Verdict.reject 30 [{ rule := Rule.readPending, reg := some (Reg.s 6), against := some 22 }, { rule := Rule.readPending, reg := some (Reg.s 7), against := some 22 }] := by kernel_rfl


/-! ## Prefetches in the body (`pf_add_i32`, `spf_add_i32`) -/

/-- The fixture `pf_add_i32`: `global_prefetch_b8 v1, s[6:7] offset:256` in the body, after `s_wait_kmcnt 0`. Entry 0x1600. -/
def fx_pf_add_i32Text : Array (BitVec 32) :=
  #[0xB9800641#32, 0x00000001#32, 0xBEC00180#32, 0x7E000000#32, 0xEE174040#32, 0x00040000#32, 0x00000000#32, 0xBF850001#32, 0xF4104100#32, 0xF8000000#32, 0xF4102080#32, 0xF8000010#32, 0x30020082#32, 0xBFC70000#32, 0xEE174006#32, 0x00040000#32, 0x00010001#32, 0xBF850001#32, 0xEE050006#32, 0x00010002#32, 0x00000000#32, 0xEE050002#32, 0x00010003#32, 0x00000000#32, 0xBFC00000#32, 0x4A040503#32, 0xEE068004#32, 0x01010000#32, 0x00000000#32, 0xBFB00000#32]

theorem fx_pf_add_i32 : timing fx_pf_add_i32Text = Verdict.ok := by kernel_rfl

theorem fx_pf_add_i32_safe : ∃ ds P, decodeText fx_pf_add_i32Text = .ok ds ∧ effects ds = .ok P ∧
    checkOk P = true ∧ ScoreboardSafe P :=
  timing_sound (by simp [timingOk, fx_pf_add_i32])

/-- The fixture `spf_add_i32`: `s_prefetch_data s[2:3]` in the body, after `s_wait_kmcnt 0`. Entry 0x1600. -/
def fx_spf_add_i32Text : Array (BitVec 32) :=
  #[0xB9800641#32, 0x00000001#32, 0xBEC00180#32, 0x7E000000#32, 0xEE174040#32, 0x00040000#32, 0x00000000#32, 0xBF850001#32, 0xF4102080#32, 0xF8000010#32, 0xF4104100#32, 0xF8000000#32, 0xBFC70000#32, 0xF404C001#32, 0xF8000000#32, 0xBF850001#32, 0xEE050006#32, 0x00010001#32, 0x00000000#32, 0xEE050002#32, 0x00010002#32, 0x00000000#32, 0xBFC00000#32, 0x4A020302#32, 0xEE068004#32, 0x00810000#32, 0x00000000#32, 0xBFB00000#32]

theorem fx_spf_add_i32 : timing fx_spf_add_i32Text = Verdict.ok := by kernel_rfl

theorem fx_spf_add_i32_safe : ∃ ds P, decodeText fx_spf_add_i32Text = .ok ds ∧ effects ds = .ok P ∧
    checkOk P = true ∧ ScoreboardSafe P :=
  timing_sound (by simp [timingOk, fx_spf_add_i32])

/-- Positive control (`pf_add_i32`): `s_wait_kmcnt 0` moved after the body prefetch (`s_nop 0` at 0x1634, the wait in place of `s_clause` at 0x1644). Only the prefetch reads `s[6:7]` before the wait; it is `TI.nop` (A-PREFETCH). Entry 0x1600. -/
def t_pf_kmwait_afterText : Array (BitVec 32) :=
  #[0xB9800641#32, 0x00000001#32, 0xBEC00180#32, 0x7E000000#32, 0xEE174040#32, 0x00040000#32, 0x00000000#32, 0xBF850001#32, 0xF4104100#32, 0xF8000000#32, 0xF4102080#32, 0xF8000010#32, 0x30020082#32, 0xBF800000#32, 0xEE174006#32, 0x00040000#32, 0x00010001#32, 0xBFC70000#32, 0xEE050006#32, 0x00010002#32, 0x00000000#32, 0xEE050002#32, 0x00010003#32, 0x00000000#32, 0xBFC00000#32, 0x4A040503#32, 0xEE068004#32, 0x01010000#32, 0x00000000#32, 0xBFB00000#32]

theorem t_pf_kmwait_after : timing t_pf_kmwait_afterText = Verdict.ok := by kernel_rfl

theorem t_pf_kmwait_after_safe : ∃ ds P, decodeText t_pf_kmwait_afterText = .ok ds ∧ effects ds = .ok P ∧
    checkOk P = true ∧ ScoreboardSafe P :=
  timing_sound (by simp [timingOk, t_pf_kmwait_after])

/-- `pf_add_i32`: `s_wait_kmcnt 0` at 0x1634 replaced by `s_nop 0`. The prefetch reads `s[6:7]` early (accepted, A-PREFETCH); the first `global_load_b32` reads them early: rejected there. Entry 0x1600. -/
def t_pf_no_kmwaitText : Array (BitVec 32) :=
  #[0xB9800641#32, 0x00000001#32, 0xBEC00180#32, 0x7E000000#32, 0xEE174040#32, 0x00040000#32, 0x00000000#32, 0xBF850001#32, 0xF4104100#32, 0xF8000000#32, 0xF4102080#32, 0xF8000010#32, 0x30020082#32, 0xBF800000#32, 0xEE174006#32, 0x00040000#32, 0x00010001#32, 0xBF850001#32, 0xEE050006#32, 0x00010002#32, 0x00000000#32, 0xEE050002#32, 0x00010003#32, 0x00000000#32, 0xBFC00000#32, 0x4A040503#32, 0xEE068004#32, 0x01010000#32, 0x00000000#32, 0xBFB00000#32]

theorem t_pf_no_kmwait : timing t_pf_no_kmwaitText = Verdict.reject 18 [{ rule := Rule.readPending, reg := some (Reg.s 6), against := some 8 }, { rule := Rule.readPending, reg := some (Reg.s 7), against := some 8 }] := by kernel_rfl

/-- `pf_add_i32`: `s_wait_loadcnt 0` at 0x1660 replaced by `s_nop 0`: `v_add_nc_u32` reads the load results early. Entry 0x1600. -/
def t_pf_no_loadwaitText : Array (BitVec 32) :=
  #[0xB9800641#32, 0x00000001#32, 0xBEC00180#32, 0x7E000000#32, 0xEE174040#32, 0x00040000#32, 0x00000000#32, 0xBF850001#32, 0xF4104100#32, 0xF8000000#32, 0xF4102080#32, 0xF8000010#32, 0x30020082#32, 0xBFC70000#32, 0xEE174006#32, 0x00040000#32, 0x00010001#32, 0xBF850001#32, 0xEE050006#32, 0x00010002#32, 0x00000000#32, 0xEE050002#32, 0x00010003#32, 0x00000000#32, 0xBF800000#32, 0x4A040503#32, 0xEE068004#32, 0x01010000#32, 0x00000000#32, 0xBFB00000#32]

theorem t_pf_no_loadwait : timing t_pf_no_loadwaitText = Verdict.reject 25 [{ rule := Rule.readPending, reg := some (Reg.v 2), against := some 18 }, { rule := Rule.writePending, reg := some (Reg.v 2), against := some 18 }, { rule := Rule.readPending, reg := some (Reg.v 3), against := some 21 }] := by kernel_rfl

/-- `pf_add_i32`: `s_wait_loadcnt 0` moved after `v_add_nc_u32`. Entry 0x1600. -/
def t_pf_late_loadwaitText : Array (BitVec 32) :=
  #[0xB9800641#32, 0x00000001#32, 0xBEC00180#32, 0x7E000000#32, 0xEE174040#32, 0x00040000#32, 0x00000000#32, 0xBF850001#32, 0xF4104100#32, 0xF8000000#32, 0xF4102080#32, 0xF8000010#32, 0x30020082#32, 0xBFC70000#32, 0xEE174006#32, 0x00040000#32, 0x00010001#32, 0xBF850001#32, 0xEE050006#32, 0x00010002#32, 0x00000000#32, 0xEE050002#32, 0x00010003#32, 0x00000000#32, 0x4A040503#32, 0xBFC00000#32, 0xEE068004#32, 0x01010000#32, 0x00000000#32, 0xBFB00000#32]

theorem t_pf_late_loadwait : timing t_pf_late_loadwaitText = Verdict.reject 24 [{ rule := Rule.readPending, reg := some (Reg.v 2), against := some 18 }, { rule := Rule.writePending, reg := some (Reg.v 2), against := some 18 }, { rule := Rule.readPending, reg := some (Reg.v 3), against := some 21 }] := by kernel_rfl

/-- `spf_add_i32`: `s_wait_kmcnt 0` at 0x1630 replaced by `s_nop 0`. `s_prefetch_data` reads `s[2:3]` early (accepted, A-PREFETCH); the first `global_load_b32` reads `s[6:7]` early: rejected there. Entry 0x1600. -/
def t_spf_no_kmwaitText : Array (BitVec 32) :=
  #[0xB9800641#32, 0x00000001#32, 0xBEC00180#32, 0x7E000000#32, 0xEE174040#32, 0x00040000#32, 0x00000000#32, 0xBF850001#32, 0xF4102080#32, 0xF8000010#32, 0xF4104100#32, 0xF8000000#32, 0xBF800000#32, 0xF404C001#32, 0xF8000000#32, 0xBF850001#32, 0xEE050006#32, 0x00010001#32, 0x00000000#32, 0xEE050002#32, 0x00010002#32, 0x00000000#32, 0xBFC00000#32, 0x4A020302#32, 0xEE068004#32, 0x00810000#32, 0x00000000#32, 0xBFB00000#32]

theorem t_spf_no_kmwait : timing t_spf_no_kmwaitText = Verdict.reject 16 [{ rule := Rule.readPending, reg := some (Reg.s 6), against := some 10 }, { rule := Rule.readPending, reg := some (Reg.s 7), against := some 10 }] := by kernel_rfl

/-- `spf_add_i32`: `s_wait_loadcnt 0` at 0x1658 replaced by `s_nop 0`. Entry 0x1600. -/
def t_spf_no_loadwaitText : Array (BitVec 32) :=
  #[0xB9800641#32, 0x00000001#32, 0xBEC00180#32, 0x7E000000#32, 0xEE174040#32, 0x00040000#32, 0x00000000#32, 0xBF850001#32, 0xF4102080#32, 0xF8000010#32, 0xF4104100#32, 0xF8000000#32, 0xBFC70000#32, 0xF404C001#32, 0xF8000000#32, 0xBF850001#32, 0xEE050006#32, 0x00010001#32, 0x00000000#32, 0xEE050002#32, 0x00010002#32, 0x00000000#32, 0xBF800000#32, 0x4A020302#32, 0xEE068004#32, 0x00810000#32, 0x00000000#32, 0xBFB00000#32]

theorem t_spf_no_loadwait : timing t_spf_no_loadwaitText = Verdict.reject 23 [{ rule := Rule.readPending, reg := some (Reg.v 1), against := some 16 }, { rule := Rule.writePending, reg := some (Reg.v 1), against := some 16 }, { rule := Rule.readPending, reg := some (Reg.v 2), against := some 19 }] := by kernel_rfl

/-! ## VOPD pairs in the body (`v_dual_*`, timing table row 0) -/

/-- The fixture `vopd_i32`: two VOPD pairs (`v_dual_lshlrev_b32 :: v_dual_min_i32`, `v_dual_sub_nc_u32 :: v_dual_max_i32`) after `s_wait_loadcnt 0`. Entry 0x1600. -/
def fx_vopd_i32Text : Array (BitVec 32) :=
  #[0xB9800641#32, 0x00000001#32, 0xBEC00180#32, 0x7E000000#32, 0xEE174040#32, 0x00040000#32, 0x00000000#32, 0xBF850001#32, 0xF4104100#32, 0xF8000000#32, 0xF4102080#32, 0xF8000010#32, 0xBFC70000#32, 0xBF850001#32, 0xEE050006#32, 0x00010001#32, 0x00000000#32, 0xEE050002#32, 0x00010002#32, 0x00000000#32, 0xBFC00000#32, 0xCF458083#32, 0x00010101#32, 0x04000203#32, 0xBF870091#32, 0xCF517103#32, 0x00040101#32, 0x01000202#32, 0x32020282#32, 0xBF870001#32, 0x3A020302#32, 0xEE068004#32, 0x00810000#32, 0x00000000#32, 0xBFB00000#32]

theorem fx_vopd_i32 : timing fx_vopd_i32Text = Verdict.ok := by kernel_rfl

theorem fx_vopd_i32_safe : ∃ ds P, decodeText fx_vopd_i32Text = .ok ds ∧ effects ds = .ok P ∧
    checkOk P = true ∧ ScoreboardSafe P :=
  timing_sound (by simp [timingOk, fx_vopd_i32])

/-- The fixture `vopd_bitop_i32_gisel` (GlobalISel): two VOPD pairs, one with `v_dual_bitop2_b32`. Entry 0x1600. -/
def fx_vopd_bitop_i32_giselText : Array (BitVec 32) :=
  #[0xB9800641#32, 0x00000001#32, 0xBEC00180#32, 0x7E000000#32, 0xEE174040#32, 0x00040000#32, 0x00000000#32, 0xBF850001#32, 0xF4104100#32, 0xF8000000#32, 0xF4102080#32, 0xF8000010#32, 0xBFC70000#32, 0xBF850001#32, 0xEE050006#32, 0x00010001#32, 0x00000000#32, 0xEE050002#32, 0x00010002#32, 0x00000000#32, 0xBFC00000#32, 0xCF516101#32, 0x00020087#32, 0x02000203#32, 0xBF870091#32, 0xCF452084#32, 0x00010103#32, 0x02400201#32, 0x4C020302#32, 0xEE068004#32, 0x00810000#32, 0x00000000#32, 0xBFB00000#32]

theorem fx_vopd_bitop_i32_gisel : timing fx_vopd_bitop_i32_giselText = Verdict.ok := by kernel_rfl

theorem fx_vopd_bitop_i32_gisel_safe : ∃ ds P, decodeText fx_vopd_bitop_i32_giselText = .ok ds ∧ effects ds = .ok P ∧
    checkOk P = true ∧ ScoreboardSafe P :=
  timing_sound (by simp [timingOk, fx_vopd_bitop_i32_gisel])

/-- The fixture `vopd_lit_i32`: one VOPD pair with an SGPR source in both halves. Entry 0x1600. -/
def fx_vopd_lit_i32Text : Array (BitVec 32) :=
  #[0xB9800641#32, 0x00000001#32, 0xBEC00180#32, 0x7E000000#32, 0xEE174040#32, 0x00040000#32, 0x00000000#32, 0xBF850001#32, 0xF4104100#32, 0xF8000000#32, 0xF4102080#32, 0xF8000010#32, 0xBFC70000#32, 0xBF850001#32, 0xEE050006#32, 0x00010001#32, 0x00000000#32, 0xEE050002#32, 0x00010002#32, 0x00000000#32, 0xBE8000FF#32, 0x00012345#32, 0xBFC00000#32, 0xCF410000#32, 0x00010000#32, 0x02000201#32, 0xBF870001#32, 0x3A020302#32, 0xEE068004#32, 0x00810000#32, 0x00000000#32, 0xBFB00000#32]

theorem fx_vopd_lit_i32 : timing fx_vopd_lit_i32Text = Verdict.ok := by kernel_rfl

theorem fx_vopd_lit_i32_safe : ∃ ds P, decodeText fx_vopd_lit_i32Text = .ok ds ∧ effects ds = .ok P ∧
    checkOk P = true ∧ ScoreboardSafe P :=
  timing_sound (by simp [timingOk, fx_vopd_lit_i32])

/-- The fixture `pfst_add_i32`: a VOPD pair (`v_dual_add_nc_u32 :: v_dual_lshlrev_b32`) and a `global_prefetch_b8` next to the store. Entry 0x1600. -/
def fx_pfst_add_i32Text : Array (BitVec 32) :=
  #[0xB9800641#32, 0x00000001#32, 0xBEC00180#32, 0x7E000000#32, 0xEE174040#32, 0x00040000#32, 0x00000000#32, 0xBF850001#32, 0xF4104100#32, 0xF8000000#32, 0xF4102080#32, 0xF8000010#32, 0xBFC70000#32, 0xBF850001#32, 0xEE050006#32, 0x00010001#32, 0x00000000#32, 0xEE050002#32, 0x00010002#32, 0x00000000#32, 0xBFC00000#32, 0xCF411102#32, 0x00010082#32, 0x02000001#32, 0xEE068004#32, 0x00810000#32, 0x00000000#32, 0xEE174004#32, 0x00000000#32, 0x00020002#32, 0xBFB00000#32]

theorem fx_pfst_add_i32 : timing fx_pfst_add_i32Text = Verdict.ok := by kernel_rfl

theorem fx_pfst_add_i32_safe : ∃ ds P, decodeText fx_pfst_add_i32Text = .ok ds ∧ effects ds = .ok P ∧
    checkOk P = true ∧ ScoreboardSafe P :=
  timing_sound (by simp [timingOk, fx_pfst_add_i32])

/-- `vopd_i32`: `s_wait_loadcnt 0` at 0x1650 replaced by `s_nop 0`: the first VOPD pair reads the loads' results early, `v1` in both halves and `v2` in the Y half. Entry 0x1600. -/
def t_vopd_no_loadwaitText : Array (BitVec 32) :=
  #[0xB9800641#32, 0x00000001#32, 0xBEC00180#32, 0x7E000000#32, 0xEE174040#32, 0x00040000#32, 0x00000000#32, 0xBF850001#32, 0xF4104100#32, 0xF8000000#32, 0xF4102080#32, 0xF8000010#32, 0xBFC70000#32, 0xBF850001#32, 0xEE050006#32, 0x00010001#32, 0x00000000#32, 0xEE050002#32, 0x00010002#32, 0x00000000#32, 0xBF800000#32, 0xCF458083#32, 0x00010101#32, 0x04000203#32, 0xBF870091#32, 0xCF517103#32, 0x00040101#32, 0x01000202#32, 0x32020282#32, 0xBF870001#32, 0x3A020302#32, 0xEE068004#32, 0x00810000#32, 0x00000000#32, 0xBFB00000#32]

theorem t_vopd_no_loadwait : timing t_vopd_no_loadwaitText = Verdict.reject 21 [{ rule := Rule.readPending, reg := some (Reg.v 1), against := some 14 }, { rule := Rule.readPending, reg := some (Reg.v 1), against := some 14 }, { rule := Rule.readPending, reg := some (Reg.v 2), against := some 17 }] := by kernel_rfl

/-! ## The vector classes: the ordered checker `vtiming` (`RjLLVM.Timing.VecCheck`)

The kernel bodies of `scripts/test_timing.sh` (`vbody`), assembled with the pinned `llvm-mc` and
read from the function's offset 0: word offsets are from the kernel entry (address = 4 * offset).
Sub-dword loads, `s_wait_loadcnt` with a non-zero threshold (in-order LOADcnt completion) and two
stores of one in-order class are accepted; the mutants are rejected where the scoreboard fails.
-/

/-- `t_max_i16_v_test_imax_sge_v3i16` (llvm/llvm-project#252830, O3-sdag, base): two `global_load_u16`, two `global_load_b32`, `s_wait_loadcnt 0x3`/`0x2`/`0x0`, `v_cvt_u32_u16_e32 vD, vS.l`, `v_pk_max_i16`, `global_store_b32` then `global_store_b16`. -/
def v_max_baseText : Array (BitVec 32) :=
  #[0xB9800641#32, 0x00000001#32, 0xBEC00180#32, 0x7E000000#32, 0xEE174040#32, 0x00040000#32, 0x00000000#32, 0xBF850001#32, 0xF4104100#32, 0xF8000000#32, 0xF4102080#32, 0xF8000010#32, 0x30000083#32, 0xBFC70000#32, 0xBF850003#32, 0xEE048006#32, 0x00000001#32, 0x00000400#32, 0xEE048002#32, 0x00000002#32, 0x00000400#32, 0xEE050006#32, 0x00000003#32, 0x00000000#32, 0xEE050002#32, 0x00000004#32, 0x00000000#32, 0xBFC00003#32, 0x7E02D701#32, 0xBFC00002#32, 0x7E04D702#32, 0xBFC00000#32, 0xCC074003#32, 0x1A020903#32, 0xBF870002#32, 0xCC074001#32, 0x1A020501#32, 0xBF850001#32, 0xEE068004#32, 0x01800000#32, 0x00000000#32, 0xEE064004#32, 0x00800000#32, 0x00000400#32, 0xBFB00000#32]

theorem v_max_base : vtiming v_max_baseText = Verdict.ok := by kernel_rfl

theorem v_max_base_safe : ∃ ks, vDecodeText v_max_baseText = .ok ks ∧ vCheckOk (ks.map (·.2)) = true ∧
    VScoreboardSafe (ks.map (·.2)) :=
  vtiming_sound (by simp [vtimingOk, v_max_base])

/-- `t_max_i16_v_test_imax_sge_v3i16` (head): `s_wait_loadcnt 0x2` before the first `v_pk_max_i16`, `global_store_b16` then `global_store_b32`. -/
def v_max_headText : Array (BitVec 32) :=
  #[0xB9800641#32, 0x00000001#32, 0xBEC00180#32, 0x7E000000#32, 0xEE174040#32, 0x00040000#32, 0x00000000#32, 0xBF850001#32, 0xF4104100#32, 0xF8000000#32, 0xF4102080#32, 0xF8000010#32, 0x30000083#32, 0xBFC70000#32, 0xBF850003#32, 0xEE048006#32, 0x00000001#32, 0x00000400#32, 0xEE048002#32, 0x00000002#32, 0x00000400#32, 0xEE050002#32, 0x00000003#32, 0x00000000#32, 0xEE050006#32, 0x00000004#32, 0x00000000#32, 0xBFC00002#32, 0xCC074001#32, 0x1A020501#32, 0xBFC00000#32, 0xCC074002#32, 0x1A020704#32, 0xBF850001#32, 0xEE064004#32, 0x00800000#32, 0x00000400#32, 0xEE068004#32, 0x01000000#32, 0x00000000#32, 0xBFB00000#32]

theorem v_max_head : vtiming v_max_headText = Verdict.ok := by kernel_rfl

theorem v_max_head_safe : ∃ ks, vDecodeText v_max_headText = .ok ks ∧ vCheckOk (ks.map (·.2)) = true ∧
    VScoreboardSafe (ks.map (·.2)) :=
  vtiming_sound (by simp [vtimingOk, v_max_head])

/-- `t_cvt_f32_ubyte_load_v7i8_to_v7f32` (O3-sdag, base): `global_load_u16`, `global_load_u8`, `global_load_b32`, `s_wait_loadcnt 0x2`/`0x1`/`0x0`, `v_cvt_f32_ubyte0..3`, `global_store_b128` then `global_store_b96`. -/
def v_cvt_baseText : Array (BitVec 32) :=
  #[0xB9800641#32, 0x00000001#32, 0xBEC00180#32, 0x7E000000#32, 0xEE174040#32, 0x00040000#32, 0x00000000#32, 0xF4104000#32, 0xF8000000#32, 0xCA220080#32, 0x08060083#32, 0xBFC70000#32, 0xBF850002#32, 0xEE048002#32, 0x00000000#32, 0x00000407#32, 0xEE040002#32, 0x00000001#32, 0x00000607#32, 0xEE050002#32, 0x00000004#32, 0x00000007#32, 0xBFC00002#32, 0x7E12D700#32, 0xBFC00001#32, 0x7E0C2301#32, 0xBFC00000#32, 0x7E062904#32, 0x7E042704#32, 0x7E022504#32, 0x7E002304#32, 0x7E0A2509#32, 0x7E082309#32, 0xBF850001#32, 0xEE074000#32, 0x00000000#32, 0x00000008#32, 0xEE070000#32, 0x02000000#32, 0x00001008#32, 0xBFB00000#32]

theorem v_cvt_base : vtiming v_cvt_baseText = Verdict.ok := by kernel_rfl

theorem v_cvt_base_safe : ∃ ks, vDecodeText v_cvt_baseText = .ok ks ∧ vCheckOk (ks.map (·.2)) = true ∧
    VScoreboardSafe (ks.map (·.2)) :=
  vtiming_sound (by simp [vtimingOk, v_cvt_base])

/-- `t_cvt_f32_ubyte_load_v7i8_to_v7f32` (head): the loads in another order, `global_store_b96` then `global_store_b128`. -/
def v_cvt_headText : Array (BitVec 32) :=
  #[0xB9800641#32, 0x00000001#32, 0xBEC00180#32, 0x7E000000#32, 0xEE174040#32, 0x00040000#32, 0x00000000#32, 0xF4104000#32, 0xF8000000#32, 0xCF448083#32, 0x00000080#32, 0x09000007#32, 0xBFC70000#32, 0xBF850002#32, 0xEE040002#32, 0x00000000#32, 0x00000607#32, 0xEE050002#32, 0x00000008#32, 0x00000007#32, 0xEE048002#32, 0x00000004#32, 0x00000407#32, 0xBFC00002#32, 0x7E0C2300#32, 0xBFC00001#32, 0x7E062908#32, 0xBFC00000#32, 0x7E0A2504#32, 0x7E082304#32, 0x7E042708#32, 0x7E022508#32, 0x7E002308#32, 0xBF850001#32, 0xEE070000#32, 0x02000000#32, 0x00001009#32, 0xEE074000#32, 0x00000000#32, 0x00000009#32, 0xBFB00000#32]

theorem v_cvt_head : vtiming v_cvt_headText = Verdict.ok := by kernel_rfl

theorem v_cvt_head_safe : ∃ ks, vDecodeText v_cvt_headText = .ok ks ∧ vCheckOk (ks.map (·.2)) = true ∧
    VScoreboardSafe (ks.map (·.2)) :=
  vtiming_sound (by simp [vtimingOk, v_cvt_head])

/-- The adapted cvt kernel (base): the store address `v8 = v0 << 5`. -/
def v_cvta_baseText : Array (BitVec 32) :=
  #[0xB9800641#32, 0x00000001#32, 0xBEC00180#32, 0x7E000000#32, 0xEE174040#32, 0x00040000#32, 0x00000000#32, 0xF4104000#32, 0xF8000000#32, 0xCF451083#32, 0x00000085#32, 0x08000007#32, 0xBFC70000#32, 0xBF850002#32, 0xEE048002#32, 0x00000001#32, 0x00000407#32, 0xEE040002#32, 0x00000002#32, 0x00000607#32, 0xEE050002#32, 0x00000004#32, 0x00000007#32, 0xBFC00002#32, 0x7E12D701#32, 0xBFC00001#32, 0x7E0C2302#32, 0xBFC00000#32, 0x7E062904#32, 0x7E042704#32, 0x7E022504#32, 0x7E002304#32, 0x7E0A2509#32, 0x7E082309#32, 0xBF850001#32, 0xEE074000#32, 0x00000000#32, 0x00000008#32, 0xEE070000#32, 0x02000000#32, 0x00001008#32, 0xBFB00000#32]

theorem v_cvta_base : vtiming v_cvta_baseText = Verdict.ok := by kernel_rfl

theorem v_cvta_base_safe : ∃ ks, vDecodeText v_cvta_baseText = .ok ks ∧ vCheckOk (ks.map (·.2)) = true ∧
    VScoreboardSafe (ks.map (·.2)) :=
  vtiming_sound (by simp [vtimingOk, v_cvta_base])

/-- The adapted cvt kernel (head). -/
def v_cvta_headText : Array (BitVec 32) :=
  #[0xB9800641#32, 0x00000001#32, 0xBEC00180#32, 0x7E000000#32, 0xEE174040#32, 0x00040000#32, 0x00000000#32, 0xF4104000#32, 0xF8000000#32, 0xCF451083#32, 0x00000085#32, 0x0A000007#32, 0xBFC70000#32, 0xBF850002#32, 0xEE040002#32, 0x00000004#32, 0x00000607#32, 0xEE050002#32, 0x00000008#32, 0x00000007#32, 0xEE048002#32, 0x00000009#32, 0x00000407#32, 0xBFC00002#32, 0x7E0C2304#32, 0xBFC00001#32, 0x7E062908#32, 0xBFC00000#32, 0x7E0A2509#32, 0x7E082309#32, 0x7E042708#32, 0x7E022508#32, 0x7E002308#32, 0xBF850001#32, 0xEE070000#32, 0x02000000#32, 0x0000100A#32, 0xEE074000#32, 0x00000000#32, 0x0000000A#32, 0xBFB00000#32]

theorem v_cvta_head : vtiming v_cvta_headText = Verdict.ok := by kernel_rfl

theorem v_cvta_head_safe : ∃ ks, vDecodeText v_cvta_headText = .ok ks ∧ vCheckOk (ks.map (·.2)) = true ∧
    VScoreboardSafe (ks.map (·.2)) :=
  vtiming_sound (by simp [vtimingOk, v_cvta_head])

/-- `v_max_base` with `s_wait_loadcnt 0x3` replaced by `s_nop 0`: `v_cvt_u32_u16_e32 v1, v1.l` (0x70) reads and writes `v1` of the first `global_load_u16` (0x3c). -/
def t_vmax_nowaitText : Array (BitVec 32) :=
  #[0xB9800641#32, 0x00000001#32, 0xBEC00180#32, 0x7E000000#32, 0xEE174040#32, 0x00040000#32, 0x00000000#32, 0xBF850001#32, 0xF4104100#32, 0xF8000000#32, 0xF4102080#32, 0xF8000010#32, 0x30000083#32, 0xBFC70000#32, 0xBF850003#32, 0xEE048006#32, 0x00000001#32, 0x00000400#32, 0xEE048002#32, 0x00000002#32, 0x00000400#32, 0xEE050006#32, 0x00000003#32, 0x00000000#32, 0xEE050002#32, 0x00000004#32, 0x00000000#32, 0xBF800000#32, 0x7E02D701#32, 0xBFC00002#32, 0x7E04D702#32, 0xBFC00000#32, 0xCC074003#32, 0x1A020903#32, 0xBF870002#32, 0xCC074001#32, 0x1A020501#32, 0xBF850001#32, 0xEE068004#32, 0x01800000#32, 0x00000000#32, 0xEE064004#32, 0x00800000#32, 0x00000400#32, 0xBFB00000#32]

theorem t_vmax_nowait : vtiming t_vmax_nowaitText = Verdict.reject 28 [{ rule := Rule.readPending, reg := some (Reg.v 1), against := some 15 }, { rule := Rule.writePending, reg := some (Reg.v 1), against := some 15 }] := by kernel_rfl

/-- `v_max_base` with `s_wait_loadcnt 0x2` replaced by `s_wait_loadcnt 0x3`: three loads may be outstanding, so `v_cvt_u32_u16_e32 v2, v2.l` (0x78) reads `v2` of the second `global_load_u16` (0x48). -/
def t_vmax_wait_highText : Array (BitVec 32) :=
  #[0xB9800641#32, 0x00000001#32, 0xBEC00180#32, 0x7E000000#32, 0xEE174040#32, 0x00040000#32, 0x00000000#32, 0xBF850001#32, 0xF4104100#32, 0xF8000000#32, 0xF4102080#32, 0xF8000010#32, 0x30000083#32, 0xBFC70000#32, 0xBF850003#32, 0xEE048006#32, 0x00000001#32, 0x00000400#32, 0xEE048002#32, 0x00000002#32, 0x00000400#32, 0xEE050006#32, 0x00000003#32, 0x00000000#32, 0xEE050002#32, 0x00000004#32, 0x00000000#32, 0xBFC00003#32, 0x7E02D701#32, 0xBFC00003#32, 0x7E04D702#32, 0xBFC00000#32, 0xCC074003#32, 0x1A020903#32, 0xBF870002#32, 0xCC074001#32, 0x1A020501#32, 0xBF850001#32, 0xEE068004#32, 0x01800000#32, 0x00000000#32, 0xEE064004#32, 0x00800000#32, 0x00000400#32, 0xBFB00000#32]

theorem t_vmax_wait_high : vtiming t_vmax_wait_highText = Verdict.reject 30 [{ rule := Rule.readPending, reg := some (Reg.v 2), against := some 18 }, { rule := Rule.writePending, reg := some (Reg.v 2), against := some 18 }] := by kernel_rfl

/-- `v_cvt_base` with `s_wait_loadcnt 0x2` replaced by `s_nop 0`: `v_cvt_u32_u16_e32 v9, v0.l` (0x5c) reads `v0` of `global_load_u16` (0x34). -/
def t_vcvt_nowaitText : Array (BitVec 32) :=
  #[0xB9800641#32, 0x00000001#32, 0xBEC00180#32, 0x7E000000#32, 0xEE174040#32, 0x00040000#32, 0x00000000#32, 0xF4104000#32, 0xF8000000#32, 0xCA220080#32, 0x08060083#32, 0xBFC70000#32, 0xBF850002#32, 0xEE048002#32, 0x00000000#32, 0x00000407#32, 0xEE040002#32, 0x00000001#32, 0x00000607#32, 0xEE050002#32, 0x00000004#32, 0x00000007#32, 0xBF800000#32, 0x7E12D700#32, 0xBFC00001#32, 0x7E0C2301#32, 0xBFC00000#32, 0x7E062904#32, 0x7E042704#32, 0x7E022504#32, 0x7E002304#32, 0x7E0A2509#32, 0x7E082309#32, 0xBF850001#32, 0xEE074000#32, 0x00000000#32, 0x00000008#32, 0xEE070000#32, 0x02000000#32, 0x00001008#32, 0xBFB00000#32]

theorem t_vcvt_nowait : vtiming t_vcvt_nowaitText = Verdict.reject 23 [{ rule := Rule.readPending, reg := some (Reg.v 0), against := some 13 }] := by kernel_rfl

/-- `v_cvt_base` with `s_wait_loadcnt 0x1` replaced by `s_wait_loadcnt 0x2`: `v_cvt_f32_ubyte0_e32 v6, v1` (0x64) reads `v1` of `global_load_u8` (0x40). -/
def t_vcvt_wait_highText : Array (BitVec 32) :=
  #[0xB9800641#32, 0x00000001#32, 0xBEC00180#32, 0x7E000000#32, 0xEE174040#32, 0x00040000#32, 0x00000000#32, 0xF4104000#32, 0xF8000000#32, 0xCA220080#32, 0x08060083#32, 0xBFC70000#32, 0xBF850002#32, 0xEE048002#32, 0x00000000#32, 0x00000407#32, 0xEE040002#32, 0x00000001#32, 0x00000607#32, 0xEE050002#32, 0x00000004#32, 0x00000007#32, 0xBFC00002#32, 0x7E12D700#32, 0xBFC00002#32, 0x7E0C2301#32, 0xBFC00000#32, 0x7E062904#32, 0x7E042704#32, 0x7E022504#32, 0x7E002304#32, 0x7E0A2509#32, 0x7E082309#32, 0xBF850001#32, 0xEE074000#32, 0x00000000#32, 0x00000008#32, 0xEE070000#32, 0x02000000#32, 0x00001008#32, 0xBFB00000#32]

theorem t_vcvt_wait_high : vtiming t_vcvt_wait_highText = Verdict.reject 25 [{ rule := Rule.readPending, reg := some (Reg.v 1), against := some 16 }] := by kernel_rfl

/-- `v_cvt_base` with `v_cvt_f32_ubyte0_e32 v0, v4` moved after `global_store_b128 v8, v[0:3], s[0:1]` (0x84): it writes `v0` (0x90), a data VGPR the store may not have captured. -/
def t_vcvt_store_srcText : Array (BitVec 32) :=
  #[0xB9800641#32, 0x00000001#32, 0xBEC00180#32, 0x7E000000#32, 0xEE174040#32, 0x00040000#32, 0x00000000#32, 0xF4104000#32, 0xF8000000#32, 0xCA220080#32, 0x08060083#32, 0xBFC70000#32, 0xBF850002#32, 0xEE048002#32, 0x00000000#32, 0x00000407#32, 0xEE040002#32, 0x00000001#32, 0x00000607#32, 0xEE050002#32, 0x00000004#32, 0x00000007#32, 0xBFC00002#32, 0x7E12D700#32, 0xBFC00001#32, 0x7E0C2301#32, 0xBFC00000#32, 0x7E062904#32, 0x7E042704#32, 0x7E022504#32, 0x7E0A2509#32, 0x7E082309#32, 0xBF850001#32, 0xEE074000#32, 0x00000000#32, 0x00000008#32, 0x7E002304#32, 0xEE070000#32, 0x02000000#32, 0x00001008#32, 0xBFB00000#32]

theorem t_vcvt_store_src : vtiming t_vcvt_store_srcText = Verdict.reject 36 [{ rule := Rule.overwriteUncaptured, reg := some (Reg.v 0), against := some 33 }] := by kernel_rfl

end RjLLVMTest.Timing
