-- SPDX-License-Identifier: MIT
import RjLLVM.Fill.Code
import RjIsa.Logic.Cdna5.Lift.MachineSteps
import RjIsa.Logic.Cdna5.Lift.Compose
import RjLLVM.Tactic
import RjIsa.Logic.Cdna5.Auto.Family
import RjLLVM.ISA.FillRegs

/-!
# `fill_i32`: the prologue, the end of program and the kernel run

The ISA side of the `fill_i32` kernel outside its body, on the gfx1250 single-wave machine
`mmachine cfg Table.forms5 inp` for inputs that release no wait counter (`hrel`), as `mrun_reach`.

**G1, the prologue** (`prologueCode`, 7 words at any `b`):

* `s_setreg_imm32_b32 hwreg(HW_REG_WAVE_MODE, 25, 1), 1` has a full-state kernel
  (`issue_full`): MODE becomes `setregMode m = (m ||| 0x02000000) &&& 0xFFF00FFF`
  (`setregMode_eq`: bit 25 set; the gfx1250 VGPR-MSB fixup takes MODE[19:12] from the unshifted
  source 1, so those bits clear) and the VGPR-MSB hazard latch is armed (`setregPost_latch`);
* `s_mov_b64 s[64:65], 0` is in `misalignedClasses`, but its encoding (even SGPR pair) sets no
  static diagnostic (`staticUb = []`), so `step_body` issues it: SGPRs 64 and 65 become 0; its
  issue consumes the hazard latch;
* `v_nop` and `global_prefetch_b8 v0, s[64:65] scope:SCOPE_SE` are `PlainAlu` with empty bodies
  (`Auto.instOk_empty`). `global_prefetch_b8` is not a memory class on gfx1250
  (`prefetch_not_mem`): it makes no memory access and changes no wait counter.

`prologue_reach`: from `MInv` (the run invariant of `mrun_reach`) with the PC at `b`, the region
reaches its exit `u` with the wave `prologueWave s` (`prologueWave_eq`: the entry wave with
exactly the PC, MODE, `s[64:65]`, the execution error, the pending ALU causes and the latch
changed), the bytes, layout and script kept, and `MInv` at `u` for any code loaded at the entry
(so for `bodyCode` at `bodyBase b`).

**G2, the end** (`endCode` at any `b`): `end_reach`: from `EndPre` (idle, code loaded, the wave
can issue, the ten wait counters zero) with the PC at `b`, the region halts in `u`
(`.halt u`), whose wave is `endPost` (halted, end reason `normal`) and whose bytes are the
entry's. `end_unique`: the halt is the only finished outcome.

**G3, the kernel**: `fill_kernel_reach` composes the prologue, a body run given as a hypothesis,
and the end into the run with no exit test (`Reach (mstep ..) noExit st (.halt v)`), and proves
that outcome unique. The body region starts at the prologue's exit PC (`bodyBase b`) and the end
region at the body's (`endBase b`); at the ELF placement these are `bodyVaddr` and `endVaddr`
(`bases_vaddr`).
-/

set_option maxRecDepth 100000

namespace RjLLVM.Fill

open RjIsa RjIsa.Exec RjIsa.Logic RjIsa.Logic.Cdna5 RjIsa.Machine
open RjIsa.Logic.Examples.Cdna5 (Ready region execOf)
open RjIsa.Logic.Cdna5.Auto (BodyOk bodyRun writesOf PlainW InstOk)
open RjIsa.Operand (Write readLoc)
open RjLLVM.ISA
open RjIsa.Logic.Cdna5.Lift

-- The launch's register counts (`fillRegs`: 128 SGPRs, 16 VGPRs).
attribute [local instance high] RjLLVM.ISA.fillRegs
set_option hygiene false in
local notation "cfg" => @WaveConfig.gfx1250R RjLLVM.ISA.fillRegs


/-! ## Decoded instructions -/

abbrev dSetreg : Decode.Cdna5.DecodedInst := { cls := 187, words := #[0xB9800641#32, 0x00000001#32] }
abbrev dMovB64 : Decode.Cdna5.DecodedInst := { cls := 2, words := #[0xBEC00180#32] }
abbrev dNop : Decode.Cdna5.DecodedInst := { cls := 291, words := #[0x7E000000#32] }
abbrev dPrefetch : Decode.Cdna5.DecodedInst :=
  { cls := 1602, words := #[0xEE174040#32, 0x00040000#32, 0x00000000#32] }
abbrev dEnd : Decode.Cdna5.DecodedInst := { cls := 159, words := #[0xBFB00000#32] }

theorem dec_setreg : Decode.Cdna5.decodeWindow Decode.Cdna5.gfx1250Features
    (prologueCode.extract 0 prologueCode.size) = .ok (dSetreg, 2) := by kernel_rfl
theorem dec_mov : Decode.Cdna5.decodeWindow Decode.Cdna5.gfx1250Features
    (prologueCode.extract 2 prologueCode.size) = .ok (dMovB64, 1) := by kernel_rfl
theorem dec_nop : Decode.Cdna5.decodeWindow Decode.Cdna5.gfx1250Features
    (prologueCode.extract 3 prologueCode.size) = .ok (dNop, 1) := by kernel_rfl
theorem dec_prefetch : Decode.Cdna5.decodeWindow Decode.Cdna5.gfx1250Features
    (prologueCode.extract 4 prologueCode.size) = .ok (dPrefetch, 3) := by kernel_rfl
theorem dec_end : Decode.Cdna5.decodeWindow Decode.Cdna5.gfx1250Features
    (endCode.extract 0 endCode.size) = .ok (dEnd, 1) := by kernel_rfl

/-! ## `s_setreg_imm32_b32 hwreg(HW_REG_WAVE_MODE, 25, 1), 1` -/

/-- The cdna5 form of class 187. -/
def setregForm : Cdna5.Form :=
  Families.Cdna5.Sctrl.fullForm "s_setreg_imm32_b32" fun c i s =>
    Hand.Cdna5.sSetreg .setregImm32 c (Cdna5.opnd i.dsts 0).ev (Cdna5.opnd i.srcs 0) s

theorem forms5_setreg : Table.forms5 dSetreg.cls = some setregForm := by kernel_rfl

/-- MODE after the instruction, as `write_hwreg_field` computes it: the field `[25]` set to the
source 1, then the gfx1250 fixup takes MODE[19:12] from the unshifted source 1 (all zero). -/
def setregMode (m : BitVec 32) : BitVec 32 :=
  Hwreg.modeVgprMsbFixup (Hwreg.insertField m 1#32 (Hwreg.decode (BitVec.ofNat 16 1601))) 1#32

/-- The state the kernel leaves: MODE written, the VGPR-MSB hazard latch armed. -/
def setregT (s : WaveState cfg) : WaveState cfg :=
  (s.setModeRaw (setregMode s.mode)).armSetregVgprMsbHazard

theorem setreg_kernel (s : WaveState cfg) :
    Hand.Cdna5.sSetreg .setregImm32 cfg
        (Cdna5.opnd (Step.Cdna5.instOfDecoded dSetreg).dsts 0).ev
        (Cdna5.opnd (Step.Cdna5.instOfDecoded dSetreg).srcs 0) s =
      .ok (setregT s, { writes := [] }) := by
  kernel_rfl

theorem setreg_pres (s : WaveState cfg) :
    (Operand.Cdna5.preserveSccP setregForm.isSalu (Step.Cdna5.instOfDecoded dSetreg).dsts).run
      (readLoc s) = false :=
  Auto.preserveSccP_noTtmp (by kernel_rfl) _ _

/-! ### MODE after the instruction -/

theorem setregMode_bit_key : ∀ i < 32, ∀ x : Bool,
    ((((x && !((1#32 <<< 25).getLsbD i)) || ((1#32 &&& 1#32) <<< 25).getLsbD i) &&
        !(WaveState.vgprMsbModeMask.getLsbD i)) ||
      ((1#32).getLsbD i && WaveState.vgprMsbModeMask.getLsbD i)) =
    (if i = 25 then true else if 12 ≤ i ∧ i < 20 then false else x) := by
  decide

/-- Bit `i` of MODE after the instruction: bit 25 set, bits 19-12 (the VGPR-MSB selectors)
cleared, every other bit kept. -/
theorem setregMode_getLsbD (m : BitVec 32) {i : Nat} (hi : i < 32) :
    (setregMode m).getLsbD i =
      (if i = 25 then true else if 12 ≤ i ∧ i < 20 then false else m.getLsbD i) := by
  have hd : Hwreg.decode (BitVec.ofNat 16 1601) =
      { id := 1, offset := 25, size := 1, mask := 1#32 } := by decide
  simp only [setregMode, Hwreg.modeVgprMsbFixup, Hwreg.insertField, hd, BitVec.getLsbD_or,
    BitVec.getLsbD_and, BitVec.getLsbD_not, hi, decide_true, Bool.true_and]
  exact setregMode_bit_key i hi (m.getLsbD i)

theorem setregMode_closed_key : ∀ i < 32, ∀ x : Bool,
    (if i = 25 then true else if 12 ≤ i ∧ i < 20 then false else x) =
      ((x || (0x02000000#32).getLsbD i) && (0xFFF00FFF#32).getLsbD i) := by
  decide

/-- **MODE after `s_setreg_imm32_b32 hwreg(HW_REG_WAVE_MODE, 25, 1), 1`** as a function of the
MODE before: bit 25 set and MODE[19:12] cleared (the gfx1250 `SetregVGPRMSBFixup` takes those
bits from the unshifted source `1`). -/
theorem setregMode_eq (m : BitVec 32) : setregMode m = (m ||| 0x02000000#32) &&& 0xFFF00FFF#32 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [setregMode_getLsbD m hi, setregMode_closed_key i hi, BitVec.getLsbD_and, BitVec.getLsbD_or]

theorem vgprMsbMode_of_setregMode {m : BitVec 32} {s : WaveState cfg} (h : s.mode = setregMode m) :
    s.vgprMsbMode = 0 := by
  have h0 : ((s.mode >>> WaveState.vgprMsbModeShift).setWidth 8) = 0#8 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have hi' : 12 + i < 32 := by omega
    simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, WaveState.vgprMsbModeShift,
      h, BitVec.getLsbD_zero]
    rw [setregMode_getLsbD m hi']
    simp [show ¬ 12 + i = 25 by omega, show 12 ≤ 12 + i ∧ 12 + i < 20 by omega]
  simp only [WaveState.vgprMsbMode, h0]
  decide

/-! ### The issue -/

/-- The wave after `s_setreg_imm32_b32`: `fullPost` of the kernel's state on `issuePre s`. -/
def setregPost (s : WaveState cfg) : WaveState cfg := fullPost s (setregT (issuePre s)) 2

theorem setreg_issue (s : WaveState cfg) (hh : (setregT (issuePre s)).isHalted = false) :
    Step.Cdna5.issueWords cfg (prologueCode.extract 0 prologueCode.size) s Table.forms5 =
      .done (setregPost s) { step := Step.runnable (setregPost s) }
        ({ writes := [] } : Result).allow :=
  issue_full (k := fun c i s =>
      Hand.Cdna5.sSetreg .setregImm32 c (Cdna5.opnd i.dsts 0).ev (Cdna5.opnd i.srcs 0) s)
    rfl dec_setreg forms5_setreg rfl rfl rfl rfl rfl (by kernel_rfl) rfl (setreg_pres s)
    (setreg_kernel (issuePre s)) rfl rfl rfl hh rfl rfl rfl

theorem setregPost_mode (s : WaveState cfg) : (setregPost s).mode = setregMode s.mode := by
  kernel_rfl

theorem execOf_setregPost (s : WaveState cfg) : execOf (setregPost s) = execOf s := by
  have he : (setregPost s).exec = s.exec := by kernel_rfl
  rw [Examples.Cdna5.execOf_eq, Examples.Cdna5.execOf_eq]
  simp only [WaveState.readCell, he]

theorem issuable_setregT (s : WaveState cfg) :
    Step.issuable (setregT (issuePre s)) = Step.issuable s :=
  WavePilot.issuable_congr rfl rfl rfl rfl rfl rfl rfl rfl

theorem issuable_setregPost (s : WaveState cfg) :
    Step.issuable (setregPost s) = Step.issuable s :=
  WavePilot.issuable_congr (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)

theorem pend_setregPost (s : WaveState cfg) :
    (setregPost s).trap.pendingMemoryTrap = s.trap.pendingMemoryTrap := by kernel_rfl

theorem wm_setregPost (s : WaveState cfg) :
    (setregPost s).vgprWriteMaskView = s.vgprWriteMaskView := by
  have he : (setregPost s).vgprWriteMask = s.vgprWriteMask := by kernel_rfl
  simp only [WaveState.vgprWriteMaskView, he]

theorem ready_setregPost {s : WaveState cfg} (hr : Ready s) : Ready (setregPost s) :=
  ⟨by rw [issuable_setregPost]; exact hr.iss, vgprMsbMode_of_setregMode (setregPost_mode s),
    fun l hl => by rw [wm_setregPost]; exact hr.wm l (by rw [execOf_setregPost] at hl; exact hl),
    by rw [pend_setregPost]; exact hr.pend⟩

theorem setreg_step {b : BitVec 64} {s : WaveState cfg} (hr : Ready s)
    (hpc : s.pc = b + BitVec.ofNat 64 (4 * 0)) :
    (aluMachine cfg).step b prologueCode s = .next (setregPost s) := by
  have hf : Wave.fetch b prologueCode s.pc = some (prologueCode.extract 0 prologueCode.size) := by
    rw [hpc]; exact Examples.V5.fetch_at b prologueCode 0 (by decide) (by decide)
  rw [Wave.machine_step hf]
  have hh : (setregT (issuePre s)).isHalted = false :=
    WavePilot.isHalted_of_issuable (by rw [issuable_setregT]; exact hr.iss)
  exact aluStep_of_done dec_setreg (by decide) (by decide) (setreg_issue s hh) rfl rfl rfl rfl
    (by rw [issuable_setregPost]; exact hr.iss) rfl rfl rfl (by rw [pend_setregPost]; exact hr.pend)

/-! ## `s_mov_b64 s[64:65], 0` -/

/-- The cdna5 form of class 2 and its body. -/
def movForm : Cdna5.Form :=
  (Table.forms5 2).getD
    { name := "", isValu := false, isSalu := false, kernel := .body fun _ _ => pure { writes := [] } }
def movBody : WaveConfig → Cdna5.Inst → Body :=
  match movForm.kernel with
  | .body b => b
  | .full _ => fun _ _ => pure { writes := [] }

theorem forms5_mov : Table.forms5 dMovB64.cls = some movForm := by kernel_rfl
theorem movForm_kernel : movForm.kernel = .body movBody := by kernel_rfl

/-- The writes: SGPRs 64 and 65 set to 0. -/
def movW : List Write :=
  [.bits (.sgpr 64) (BitVec.allOnes 32) 0#32, .bits (.sgpr 65) (BitVec.allOnes 32) 0#32]

theorem mov_raw (s : WaveState cfg) :
    (ExceptT.run (movBody cfg (Step.Cdna5.instOfDecoded dMovB64))).run (readLoc s) =
      .ok { writes := movW } := by
  kernel_rfl

theorem mov_bodyRun (s : WaveState cfg) : bodyRun dMovB64 s = .ok { writes := movW } :=
  Auto.bodyRun_of_noTtmp forms5_mov movForm_kernel (by kernel_rfl) (mov_raw s)

theorem plainW_movW : PlainW movW :=
  Auto.plainW_cons (by decide) (Auto.plainW_cons (by decide) Auto.plainW_nil)

theorem mov_step {b : BitVec 64} {s : WaveState cfg} (hr : Ready s)
    (hpc : s.pc = b + BitVec.ofNat 64 (4 * 2)) :
    (aluMachine cfg).step b prologueCode s = .next (issuePost s movW 1) := by
  have h := step_body (b := b) (code := prologueCode) (by decide) (by decide) forms5_mov rfl rfl rfl
    rfl movForm_kernel (by kernel_rfl) hr
    (by rw [hpc]; exact Examples.V5.fetch_at b prologueCode 2 (by decide) (by decide)) dec_mov rfl
    (BodyOk.of_run (mov_bodyRun s) rfl rfl plainW_movW)
  rwa [Auto.writesOf_of_run (mov_bodyRun s)] at h

/-! ## `v_nop`, `global_prefetch_b8 v0, s[64:65] scope:SCOPE_SE` -/

theorem nop_ok (b : BitVec 64) : InstOk b prologueCode 3 1 Auto.wNone :=
  Auto.instOk_empty (d := dNop) (by decide) (by decide) (by decide) dec_nop rfl (fun _ => rfl)

/-- `global_prefetch_b8` is not a memory class on gfx1250 (`isMemClass 1602 = false`) and its
body is empty: no access, no wait counter, no write. -/
theorem prefetch_ok (b : BitVec 64) : InstOk b prologueCode 4 3 Auto.wNone :=
  Auto.instOk_empty (d := dPrefetch) (by decide) (by decide) (by decide) dec_prefetch rfl
    (fun _ => rfl)

theorem prefetch_not_mem : Machine.Cdna5.isMemClass dPrefetch.cls = false := by decide

/-! ## The prologue on the issue machine -/

/-- The wave at the end of the prologue, issue by issue. -/
def prologueWave (s : WaveState cfg) : WaveState cfg :=
  issuePost (issuePost (issuePost (setregPost s) movW 1) [] 1) [] 3

theorem prologue_ready {s : WaveState cfg} (hr : Ready s) : Ready (prologueWave s) :=
  Auto.ready_post' 3 (Auto.ready_post' 1 (Auto.ready_post' 1 (ready_setregPost hr) plainW_movW)
    Auto.plainW_nil) Auto.plainW_nil

/-- **The prologue on the issue machine**: from a `Ready` wave at `b`, the region of
`prologueCode` runs to its exit in `prologueWave s`. -/
theorem prologue_issue_reach {b : BitVec 64} {s : WaveState cfg} (hr : Ready s)
    (hpc : s.pc = b + BitVec.ofNat 64 (4 * 0)) :
    Reach ((region b prologueCode).sys (aluMachine cfg))
      ((region b prologueCode).exitTest (aluMachine cfg)) s (.exit (prologueWave s)) := by
  have hs : prologueCode.size < 2 ^ 32 := by decide
  have h1 := setreg_step hr hpc
  have hr1 := ready_setregPost hr
  have hpc1 : (setregPost s).pc = b + BitVec.ofNat 64 (4 * 2) := by
    show s.pc + _ = _; rw [hpc, Examples.V5.pc_add]
  have h2 := mov_step hr1 hpc1
  have hr2 := Auto.ready_post' 1 hr1 plainW_movW
  have hpc2 := Examples.Cdna5.post_pc b movW 1 hpc1
  obtain ⟨-, h3⟩ := (nop_ok b).2 _ hr2 hpc2
  have hr3 := Auto.ready_post' 1 hr2 Auto.plainW_nil
  have hpc3 := Examples.Cdna5.post_pc b [] 1 hpc2
  obtain ⟨-, h4⟩ := (prefetch_ok b).2 _ hr3 hpc3
  have hpc4 := Examples.Cdna5.post_pc b [] 3 hpc3
  exact Examples.Cdna5.reach_next 0 hpc (by decide) hs h1
    (Examples.Cdna5.reach_next 2 hpc1 (by decide) hs h2
    (Examples.Cdna5.reach_next 3 hpc2 (by decide) hs h3
    (Examples.Cdna5.reach_next 4 hpc3 (by decide) hs h4
    (Examples.Cdna5.reach_end hpc4 hs))))

/-! ### The wave at the exit, in closed form -/

/-- The value `s_mov_b64` writes into an SGPR word through the full-word mask. -/
def movVal (x : BitVec 32) : BitVec 32 := (x &&& ~~~BitVec.allOnes 32) ||| (0#32 &&& BitVec.allOnes 32)

theorem movVal_eq (x : BitVec 32) : movVal x = 0#32 := by
  simp [movVal]

/-- The exit wave with the issues unfolded. -/
theorem prologueWave_raw (s : WaveState cfg) :
    prologueWave s =
      { s with
        pc := s.pc + BitVec.ofNat 64 (4 * 2) + BitVec.ofNat 64 (4 * 1) + BitVec.ofNat 64 (4 * 1) +
          BitVec.ofNat 64 (4 * 3)
        mode := setregMode s.mode
        sgpr := (s.sgpr.setIfInBounds 64 (movVal (vget s.sgpr 64 0))).setIfInBounds 65
          (movVal (vget (s.sgpr.setIfInBounds 64 (movVal (vget s.sgpr 64 0))) 65 0))
        execError := none
        trap := { s.trap with pendingAluCauses := 0 }
        ext := { s.ext with setregVgprMsbHazard := false } } := by
  kernel_rfl

theorem pc_add28 (p : BitVec 64) :
    p + BitVec.ofNat 64 (4 * 2) + BitVec.ofNat 64 (4 * 1) + BitVec.ofNat 64 (4 * 1) +
      BitVec.ofNat 64 (4 * 3) = p + BitVec.ofNat 64 (4 * 7) := by
  simp only [BitVec.add_assoc]
  rfl

/-- **The prologue's exit wave.** The entry wave with exactly these changes: the PC advanced by
the region's 28 bytes, MODE bit 25 set and MODE[19:12] (the VGPR-MSB selectors) cleared,
`s[64:65] = 0`, no execution error, no pending ALU cause, and the setreg VGPR-MSB hazard latch
clear (`s_setreg_imm32_b32` arms it; the next issue, `s_mov_b64`, consumes it). -/
theorem prologueWave_eq (s : WaveState cfg) :
    prologueWave s =
      { s with
        pc := s.pc + BitVec.ofNat 64 (4 * 7)
        mode := (s.mode ||| 0x02000000#32) &&& 0xFFF00FFF#32
        sgpr := (s.sgpr.setIfInBounds 64 0#32).setIfInBounds 65 0#32
        execError := none
        trap := { s.trap with pendingAluCauses := 0 }
        ext := { s.ext with setregVgprMsbHazard := false } } := by
  rw [prologueWave_raw, movVal_eq, movVal_eq, pc_add28, setregMode_eq]

theorem prologueWave_wait (s : WaveState cfg) : (prologueWave s).wait = s.wait := by
  rw [prologueWave_eq]

theorem prologueWave_pc (s : WaveState cfg) :
    (prologueWave s).pc = s.pc + BitVec.ofNat 64 (4 * prologueCode.size) := by
  rw [prologueWave_eq]; rfl

/-- The setreg latch is armed right after `s_setreg_imm32_b32` (and clear at the prologue's exit,
`prologueWave_eq`). -/
theorem setregPost_latch (s : WaveState cfg) : (setregPost s).ext.setregVgprMsbHazard = true := by
  kernel_rfl

theorem rot_eq_zero : ∀ v : BitVec 8, WaveState.modeLayoutToSetVgprMsb v = 0#8 → v = 0#8 := by
  decide

theorem mode_closed_ready_key : ∀ i < 32, ∀ x : Bool, (12 ≤ i ∧ i < 20 → x = false) →
    ((x || (0x02000000#32).getLsbD i) && (0xFFF00FFF#32).getLsbD i) =
      (x || (0x02000000#32).getLsbD i) := by
  decide

/-- Under `Ready` MODE[19:12] is already zero, so the prologue only sets MODE bit 25 (the
launch MODE `0xF0` becomes `0x20000F0`). -/
theorem prologueWave_mode_of_ready {s : WaveState cfg} (hr : Ready s) :
    (prologueWave s).mode = s.mode ||| 0x02000000#32 := by
  have hv : ((s.mode >>> WaveState.vgprMsbModeShift).setWidth 8) = 0#8 :=
    rot_eq_zero _ hr.bank
  have hz : ∀ i, 12 ≤ i ∧ i < 20 → s.mode.getLsbD i = false := by
    intro i hi
    have := congrArg (fun v : BitVec 8 => v.getLsbD (i - 12)) hv
    simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, WaveState.vgprMsbModeShift,
      BitVec.getLsbD_zero] at this
    rw [show 12 + (i - 12) = i by omega] at this
    simpa [show i - 12 < 8 by omega] using this
  rw [prologueWave_eq]
  show (s.mode ||| 0x02000000#32) &&& 0xFFF00FFF#32 = _
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_and, BitVec.getLsbD_or]
  exact mode_closed_ready_key i hi _ (hz i)

/-! ## The prologue on the gfx1250 machine (G1) -/

variable {inp : Inputs}

/-- **The prologue region.** From a state that meets the run invariant `MInv` of the prologue
code at `b`, with the PC at `b`, the machine region of `prologueCode` reaches its exit `u`, where

* the wave (with the inputs' clocks) is `prologueWave s` (`prologueWave_eq`: the entry wave with
  the PC, MODE, `s[64:65]`, the execution error, the pending ALU causes and the setreg latch
  changed);
* the bytes, the layout and the script of the address space are the entry state's (none of the
  four instructions is a memory class; `global_prefetch_b8` makes no access and counts nothing);
* for any code loaded at the entry, `u` meets the run invariant of that code, with the same
  counters `w0`, layout `L` and bytes `M`, and the wave `prologueWave s`. -/
theorem prologue_reach (hrel : ∀ k, inp.releases k = []) {b : BitVec 64} {w0 : WaitCounters}
    {L : Mem.Layout} {st : Isa.cdna5.State cfg} {s : WaveState cfg} {M : MemLift.Bytes}
    (Pr : Isa.cdna5.State cfg → Prop) (hJ : MemLift.MInv inp b prologueCode w0 L st s M)
    (hpc : s.pc = b) :
    ∃ u, Reach ((mregion b prologueCode.size Pr).sys (mmachine cfg Table.forms5 inp))
        ((mregion b prologueCode.size Pr).exitTest (mmachine cfg Table.forms5 inp)) st (.exit u) ∧
      withClocks inp u.cu.cursor u.slot.wave = prologueWave s ∧
      u.cu.mem.vm.mem = st.cu.mem.vm.mem ∧ u.cu.mem.vm.layout = st.cu.mem.vm.layout ∧
      u.cu.mem.vm.script = st.cu.mem.vm.script ∧
      ∀ (b' : BitVec 64) (code' : Array (BitVec 32)), Loaded b' code' st →
        MemLift.MInv inp b' code' w0 L u (prologueWave s) M := by
  have hpc0 : s.pc = b + BitVec.ofNat 64 (4 * 0) := by rw [hpc]; simp
  obtain ⟨n, hn⟩ := prologue_issue_reach hJ.ready hpc0
  obtain ⟨u, hu, hw, hi, hm, hl, hsc⟩ := lift_run_mem (P := Pr) hrel n hn hJ.wave hJ.ready.iss
    hJ.idle hJ.loaded
  refine ⟨u, hu, hw, hm, hl, hsc, fun b' code' hl' => ⟨hw, by rw [hm]; exact hJ.mem,
    prologue_ready hJ.ready, by rw [prologueWave_wait]; exact hJ.wait, hi,
    hl'.of_vm hl hm, fun j => by rw [hsc]; exact hJ.script j, by rw [hl]; exact hJ.layout⟩⟩

/-! ## `s_endpgm` (G2) -/

/-- The cdna5 form of class 159 and its body. -/
def endForm : Cdna5.Form :=
  (Table.forms5 159).getD
    { name := "", isValu := false, isSalu := false, kernel := .body fun _ _ => pure { writes := [] } }
def endBody : WaveConfig → Cdna5.Inst → Body :=
  match endForm.kernel with
  | .body b => b
  | .full _ => fun _ _ => pure { writes := [] }

theorem forms5_end : Table.forms5 dEnd.cls = some endForm := by kernel_rfl
theorem endForm_kernel : endForm.kernel = .body endBody := by kernel_rfl

/-- The body: no writes, no causes, the one event `end_ normal`. -/
theorem end_body (s : WaveState cfg) :
    (ExceptT.run (Step.Cdna5.lockedBody endForm (Step.Cdna5.instOfDecoded dEnd)
      (endBody cfg (Step.Cdna5.instOfDecoded dEnd)))).run (readLoc s) =
        .ok { writes := [], events := [.end_ .normal] } := by
  kernel_rfl

/-- The state at the entry of the end region: nothing pending, the code loaded, the wave can
issue, and its ten wait counters are zero. `s_endpgm` halts only when `WaitCounters.empty`
holds (`Event.apply (.end_ r)`); otherwise it puts the wave in `ENDING`. -/
structure EndPre (b : BitVec 64) (st : Isa.cdna5.State cfg) : Prop where
  idle : Idle st
  loaded : Loaded b endCode st
  iss : Step.issuable st.slot.wave = true
  empty : st.slot.wave.wait.empty = true

/-- `EndPre` from the run invariant of a region ending at `b` (the body's): the counters `w0`
of the invariant must be empty, and the end code must be loaded at `b`. -/
theorem endPre_of_minv {inp : Inputs} {b' b : BitVec 64} {code : Array (BitVec 32)}
    {w0 : WaitCounters} {L : Mem.Layout} {st : Isa.cdna5.State cfg} {s : WaveState cfg}
    {M : MemLift.Bytes} (hJ : MemLift.MInv inp b' code w0 L st s M) (hw : w0.empty = true)
    (hl : Loaded b endCode st) : EndPre b st := by
  refine ⟨hJ.idle, hl, ?_, ?_⟩
  · rw [← MachineLift.issuable_withClocks (inp := inp) st.cu.cursor, hJ.wave]
    exact hJ.ready.iss
  · have : st.slot.wave.wait = s.wait := by rw [← hJ.wave]; rfl
    rw [this, hJ.wait]; exact hw

theorem ne_add_four (b : BitVec 64) : (b = b + BitVec.ofNat 64 (4 * 1)) = False := by
  apply propext
  constructor
  · intro h
    have h' := congrArg BitVec.toNat h
    rw [BitVec.toNat_add, BitVec.toNat_ofNat] at h'
    have hb := b.isLt
    by_cases hc : b.toNat + 4 < 2 ^ 64
    · rw [Nat.mod_eq_of_lt (by omega : 4 * 1 < 2 ^ 64), Nat.mod_eq_of_lt hc] at h'; omega
    · rw [Nat.mod_eq_of_lt (by omega : 4 * 1 < 2 ^ 64)] at h'
      have : (b.toNat + 4) % 2 ^ 64 = b.toNat + 4 - 2 ^ 64 := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      omega
  · intro h; exact h.elim

/-- **The end region.** From a state that meets `EndPre` with the PC at `b`, the machine region of
`endCode` halts in `u`: the wave of `u` is `endPost` of the issuing wave (halted, end reason
`normal`), and the bytes, the layout and the script of the address space are the entry
state's. -/
theorem end_reach (hrel : ∀ k, inp.releases k = []) {b : BitVec 64} {st : Isa.cdna5.State cfg}
    (Pe : Isa.cdna5.State cfg → Prop) (h : EndPre b st) (hpc : st.slot.wave.pc = b) :
    ∃ u, Reach ((mregion b endCode.size Pe).sys (mmachine cfg Table.forms5 inp))
        ((mregion b endCode.size Pe).exitTest (mmachine cfg Table.forms5 inp)) st (.halt u) ∧
      u.slot.wave = endPost (withClocks inp st.cu.cursor st.slot.wave) .normal ∧
      u.cu.mem.vm.mem = st.cu.mem.vm.mem ∧ u.cu.mem.vm.layout = st.cu.mem.vm.layout ∧
      u.cu.mem.vm.script = st.cu.mem.vm.script := by
  obtain ⟨u, hst, hw, hm, hl, hsc⟩ := machine_step_end (table := Table.forms5) (inp := inp) b
    (j := 0) rfl (hrel _) h.idle h.loaded h.iss (by decide) (by rw [hpc]; simp) dec_end
    (by decide) (by decide) forms5_end rfl rfl rfl rfl endForm_kernel (by kernel_rfl) end_body rfl
    rfl rfl h.empty
  refine ⟨u, ⟨1, ?_⟩, hw, hm, hl, hsc⟩
  have hex : (mregion b endCode.size Pe).exitTest (mmachine cfg Table.forms5 inp) st = false := by
    rw [mregion_exitTest, hpc]
    simp only [show endCode.size = 1 from rfl, ne_add_four, decide_false]
  simp only [Logic.run, hex, Bool.false_eq_true, ↓reduceIte]
  rw [show (mregion b endCode.size Pe).sys (mmachine cfg Table.forms5 inp) st =
    (mmachine cfg Table.forms5 inp).step b () st from rfl, hst]
  rfl

/-- The halt is the end region's only finished outcome. -/
theorem end_unique {b : BitVec 64} {st u : Isa.cdna5.State cfg} {Pe : Isa.cdna5.State cfg → Prop}
    (h : Reach ((mregion b endCode.size Pe).sys (mmachine cfg Table.forms5 inp))
      ((mregion b endCode.size Pe).exitTest (mmachine cfg Table.forms5 inp)) st (.halt u))
    {o : Outcome (Isa.cdna5.State cfg)}
    (ho : Reach ((mregion b endCode.size Pe).sys (mmachine cfg Table.forms5 inp))
      ((mregion b endCode.size Pe).exitTest (mmachine cfg Table.forms5 inp)) st o)
    (hd : o.Done) : o = .halt u :=
  Reach.det ho h hd trivial

/-! ## The kernel run (G3) -/

/-- The body region starts at the prologue's exit PC. -/
abbrev bodyBase (b : BitVec 64) : BitVec 64 := b + BitVec.ofNat 64 (4 * prologueCode.size)

/-- The end region starts at the body's exit PC. -/
abbrev endBase (b : BitVec 64) : BitVec 64 := bodyBase b + BitVec.ofNat 64 (4 * bodyCode.size)

/-- At the ELF placement the region bases are the addresses of `Code.lean`. -/
theorem bases_vaddr :
    bodyBase (BitVec.ofNat 64 entryVaddr) = BitVec.ofNat 64 bodyVaddr ∧
      endBase (BitVec.ofNat 64 entryVaddr) = BitVec.ofNat 64 endVaddr := by
  decide

/-- **The `fill_i32` kernel run, launch state to completion.** From a state `st` at the kernel
entry `b` that meets the prologue's run invariant (and has the body code loaded), if every state
that meets the body's run invariant after the prologue runs the body region to an exit that meets
`EndPre`, then the machine run with no exit test from `st` halts in `v`:

* `t` is the prologue's exit (its wave is `prologueWave s`), `u` the body's exit;
* the halted wave is `endPost` of `u`'s wave, and the bytes of `v` are the bytes of `u`;
* the halt is the only finished outcome of the run from `st`.

The composition goes through `reach_noexit_seq`: each region run stops at the first state whose
PC is its exit, and the no-exit run passes through that state. -/
theorem fill_kernel_reach (hrel : ∀ k, inp.releases k = []) {b : BitVec 64} {w0 : WaitCounters}
    {L : Mem.Layout} {st : Isa.cdna5.State cfg} {s : WaveState cfg} {M : MemLift.Bytes}
    (Pr Pb Pe : Isa.cdna5.State cfg → Prop)
    (hJ : MemLift.MInv inp b prologueCode w0 L st s M) (hpc : s.pc = b)
    (hlb : Loaded (bodyBase b) bodyCode st)
    (hbody : ∀ t, MemLift.MInv inp (bodyBase b) bodyCode w0 L t (prologueWave s) M →
      ∃ u, Reach ((mregion (bodyBase b) bodyCode.size Pb).sys (mmachine cfg Table.forms5 inp))
          ((mregion (bodyBase b) bodyCode.size Pb).exitTest (mmachine cfg Table.forms5 inp)) t
          (.exit u) ∧ EndPre (endBase b) u) :
    ∃ t u v,
      Reach ((mregion b prologueCode.size Pr).sys (mmachine cfg Table.forms5 inp))
        ((mregion b prologueCode.size Pr).exitTest (mmachine cfg Table.forms5 inp)) st (.exit t) ∧
      MemLift.MInv inp (bodyBase b) bodyCode w0 L t (prologueWave s) M ∧
      Reach ((mregion (bodyBase b) bodyCode.size Pb).sys (mmachine cfg Table.forms5 inp))
        ((mregion (bodyBase b) bodyCode.size Pb).exitTest (mmachine cfg Table.forms5 inp)) t
        (.exit u) ∧
      EndPre (endBase b) u ∧
      Reach (mstep cfg Table.forms5 inp) noExit st (.halt v) ∧
      v.slot.wave = endPost (withClocks inp u.cu.cursor u.slot.wave) .normal ∧
      v.cu.mem.vm.mem = u.cu.mem.vm.mem ∧
      ∀ o, Reach (mstep cfg Table.forms5 inp) noExit st o → o.Done → o = .halt v := by
  obtain ⟨t, ht, -, -, -, -, hJt⟩ := prologue_reach hrel Pr hJ hpc
  have hJ' := hJt _ _ hlb
  obtain ⟨u, hu, hE⟩ := hbody t hJ'
  have hpcu : u.slot.wave.pc = endBase b := mregion_exit_pc hu
  obtain ⟨v, hv, hvw, hvm, -, -⟩ := end_reach hrel Pe hE hpcu
  rw [mregion_sys] at ht hu hv
  have hvn : Reach (mstep cfg Table.forms5 inp) noExit u (.halt v) :=
    reach_noexit_of_not_exit hv (fun _ h => by cases h)
  have hrun : Reach (mstep cfg Table.forms5 inp) noExit st (.halt v) :=
    reach_noexit_seq ht (reach_noexit_seq hu hvn)
  rw [← mregion_sys b prologueCode.size Pr] at ht
  rw [← mregion_sys (bodyBase b) bodyCode.size Pb] at hu
  exact ⟨t, u, v, ht, hJ', hu, hE, hrun, hvw, hvm,
    fun o ho hd => noexit_unique ho hrun hd trivial⟩

end RjLLVM.Fill
