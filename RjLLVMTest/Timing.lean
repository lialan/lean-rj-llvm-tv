-- SPDX-License-Identifier: MIT
import RjLLVM.Timing.Check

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

end RjLLVMTest.Timing
