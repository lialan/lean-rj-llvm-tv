-- SPDX-License-Identifier: MIT
import RjLLVM.TV1
import RjLLVM.LLVM.Add3
import RjIsa.Logic.Export.Cdna5.Auto.Corpus_add3_fold

/-!
# M1: `add3` at TV1

One LLVM function, three real regions:

* `newCode` of the ADD3 corpus case: `v_add3_u32 v0, v0, v1, v2`;
* `oldCode` of the corpus case: two `v_add_nc_u32` with an `s_delay_alu` between. Its lanes come
  through the corpus equivalence `equivAt` (`tv1_transfer`), its frame from its own run;
* `llcCode`: bytes `[0, 16)` of `fixtures/add3_fn/kernel.o`, the real `llc -O3` output for
  gfx1250 (`s_wait_loadcnt_dscnt 0; s_wait_kmcnt 0; v_add3_u32 v0, v1, v0, v2`). The return
  `s_set_pc_i64 s[30:31]` belongs to the call ABI, outside TV1.

Register contract of every result: on entry lane `l` of v0, v1, v2 holds `a`, `b`, `c` of
work-item `l`; on exit lane `l` of v0 holds its result; the region writes only v0 (and the PC).

Mutations (plan §4, §9):

* swapped operands (`llcCode` is `v1, v0, v2` for the source `(a + b) + c`) still validate;
* `mutCode` reads v1 twice (`v_add3_u32 v0, v0, v1, v1`): no TV1 result exists, refuted on the
  wave with `a = 0`, `b = 1`, `c = 2` in lane 0 (`mut_not_tv1`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace RjLLVMTest.Add3

open RjIsa RjIsa.Logic RjIsa.Logic.Cdna5 RjIsa.Logic.Examples.Cdna5 RjIsa.Logic.Cdna5.Auto
open LeanNanoLlvm.Semantics RjLLVM RjIsa.Logic.Cdna5.Lift RjLLVM.LLVM RjLLVM.LLVM.Add3
open RjIsa.Logic.Export.Cdna5.Auto.Corpus_add3_fold
open RjIsa.Logic.Export.Cdna5.Auto.Gen.Corpus_add3_fold (oldCode newCode)

/-! ## Corpus `newCode` -/

theorem new_lane (b : BitVec 64) (s : WaveState cfg) (l : Nat) (hl : l < 32) :
    (runW newProg (entry b newCode s)).readCell (.vgpr 0 l) =
      if (execOf s).getLsbD l then
        s.readCell (.vgpr 0 l) + s.readCell (.vgpr 1 l) + s.readCell (.vgpr 2 l)
      else s.readCell (.vgpr 0 l) := by
  simp only [newProg, entry]
  lane_simp

theorem new_frame (b : BitVec 64) (s : WaveState cfg) (x : Cell) (hx : ¬ writesVgpr 0 x) :
    (runW newProg (entry b newCode s)).readCell x = s.readCell x := by
  cases x <;> simp only [writesVgpr, not_true_eq_false] at hx <;> simp only [newProg, entry] <;>
    lane_simp
  exact fun h => absurd h.symm hx

theorem new_tv1 (b : BitVec 64) :
    TV1Ternary planCall [] b newCode 0 1 2 0 (writesVgpr 0) :=
  tv1_of_alu (by decide) (newProg_ok b) (fun s l hl => new_lane b s l hl) (new_frame b)
    (fun a b c _ hm => plan_summary a b c hm)

/-! ## Corpus `oldCode`, through `equivAt` -/

theorem old_frame (b : BitVec 64) (s : WaveState cfg) (x : Cell) (hx : ¬ writesVgpr 0 x) :
    (runW oldProg (entry b oldCode s)).readCell x = s.readCell x := by
  cases x <;> simp only [writesVgpr, not_true_eq_false] at hx <;> simp only [oldProg, entry] <;>
    lane_simp
  all_goals exact fun h => absurd h.symm hx

theorem old_tv1 (b : BitVec 64) :
    TV1Ternary planCall [] b oldCode 0 1 2 0 (writesVgpr 0) :=
  tv1_transfer (new_tv1 b) (equivAt b b) fun s t hr ht x hx => by
    have hu := Reach.det ht (region_reach (by decide) (oldProg_ok b) hr) trivial trivial
    injection hu with hu
    subst hu
    exact old_frame b s x hx

/-! ## The real `llc` output -/

/-- Bytes `[0, 16)` of `fixtures/add3_fn/kernel.o`. -/
def llcCode : Array (BitVec 32) := #[0xbfc80000#32, 0xbfc70000#32, 0xd6550000#32, 0x040a0101#32]

/-- `s_wait_loadcnt_dscnt 0x0` (class 176) -/
theorem llc0 (b : BitVec 64) :
    InstOkW b llcCode 0 1 wNone (some (Glue.Cdna5.ScalarCtrl.waitTarget 176 0)) :=
  instOkW_wait (d := { cls := 176, words := #[0xbfc80000#32] }) (by decide) (by decide)
    (by decide) (by rfl) rfl (fun _ => rfl)

/-- `s_wait_kmcnt 0x0` (class 175) -/
theorem llc1 (b : BitVec 64) :
    InstOkW b llcCode 1 1 wNone (some (Glue.Cdna5.ScalarCtrl.waitTarget 175 0)) :=
  instOkW_wait (d := { cls := 175, words := #[0xbfc70000#32] }) (by decide) (by decide)
    (by decide) (by rfl) rfl (fun _ => rfl)

/-- `v_add3_u32 v0, v1, v0, v2` (class 836) -/
theorem llc2 (b : BitVec 64) :
    InstOk b llcCode 2 2 (wTernary 0 lane_add3_u32 (.vgpr 1) (.vgpr 0) (.vgpr 2)) :=
  instOk_ternary (d := { cls := 836, words := #[0xd6550000#32, 0x040a0101#32] }) (by decide)
    (by decide) (by decide) (by rfl) rfl rfl rfl rfl mirrorT_add3_u32 (by body_rfl) rfl
    (srcIs_reg (by decide)) (srcIs_reg (by decide)) (srcIs_reg (by decide))

def llcProg : Prog := [(1, wNone), (1, wNone),
  (2, wTernary 0 lane_add3_u32 (.vgpr 1) (.vgpr 0) (.vgpr 2))]

def llcWaits : List (Option WaitTarget) :=
  [some (Glue.Cdna5.ScalarCtrl.waitTarget 176 0), some (Glue.Cdna5.ScalarCtrl.waitTarget 175 0),
    none]

theorem llcProg_ok (b : BitVec 64) : ProgOkW b llcCode 0 llcProg llcWaits :=
  ⟨llc0 b, llc1 b, (llc2 b).w, rfl⟩

theorem llcProg_tf : ProgTF llcProg :=
  progTF_cons (fun _ _ => rfl) (progTF_cons (fun _ _ => rfl)
    (progTF_cons (fun _ _ => rfl) progTF_nil))

theorem llc_lane (b : BitVec 64) (s : WaveState cfg) (l : Nat) (hl : l < 32) :
    (runW llcProg (entry b llcCode s)).readCell (.vgpr 0 l) =
      if (execOf s).getLsbD l then
        s.readCell (.vgpr 1 l) + s.readCell (.vgpr 0 l) + s.readCell (.vgpr 2 l)
      else s.readCell (.vgpr 0 l) := by
  simp only [llcProg, entry]
  lane_simp

theorem llc_frame (b : BitVec 64) (s : WaveState cfg) (x : Cell) (hx : ¬ writesVgpr 0 x) :
    (runW llcProg (entry b llcCode s)).readCell x = s.readCell x := by
  cases x <;> simp only [writesVgpr, not_true_eq_false] at hx <;> simp only [llcProg, entry] <;>
    lane_simp
  exact fun h => absurd h.symm hx

/-- The real compile: the `opt -O3` IR (`(b + a) + c`) against the `llc -O3` bytes. -/
theorem llc_tv1_fixture (b : BitVec 64) :
    TV1Ternary fixtureCall (targets llcWaits) b llcCode 0 1 2 0 (writesVgpr 0) :=
  tv1_of (F := fun a b c => b + a + c) (by decide) (llcProg_ok b) llcProg_tf (fun _ h => h)
    (fun s l hl => llc_lane b s l hl) (llc_frame b) (fun a b c _ hm => fixture_summary a b c hm)

/-- The corpus source `(a + b) + c` against the same bytes: the swapped operands validate. -/
theorem llc_tv1_plan (b : BitVec 64) :
    TV1Ternary planCall (targets llcWaits) b llcCode 0 1 2 0 (writesVgpr 0) :=
  tv1_of (F := fun a b c => b + a + c) (by decide) (llcProg_ok b) llcProg_tf (fun _ h => h)
    (fun s l hl => llc_lane b s l hl) (llc_frame b) fun a b c _ hm => by
      rw [BitVec.add_comm b a]
      exact plan_summary a b c hm

/-! ## Mutation: the third source register reads v1 -/

/-- `v_add3_u32 v0, v0, v1, v1`. -/
def mutCode : Array (BitVec 32) := #[0xd6550000#32, 0x04060300#32]

theorem mut0 (b : BitVec 64) :
    InstOk b mutCode 0 2 (wTernary 0 lane_add3_u32 (.vgpr 0) (.vgpr 1) (.vgpr 1)) :=
  instOk_ternary (d := { cls := 836, words := #[0xd6550000#32, 0x04060300#32] }) (by decide)
    (by decide) (by decide) (by rfl) rfl rfl rfl rfl mirrorT_add3_u32 (by body_rfl) rfl
    (srcIs_reg (by decide)) (srcIs_reg (by decide)) (srcIs_reg (by decide))

def mutProg : Prog := [(2, wTernary 0 lane_add3_u32 (.vgpr 0) (.vgpr 1) (.vgpr 1))]

theorem mut_lane (b : BitVec 64) (s : WaveState cfg) (l : Nat) (hl : l < 32) :
    (runW mutProg (entry b mutCode s)).readCell (.vgpr 0 l) =
      if (execOf s).getLsbD l then
        s.readCell (.vgpr 0 l) + s.readCell (.vgpr 1 l) + s.readCell (.vgpr 1 l)
      else s.readCell (.vgpr 0 l) := by
  simp only [mutProg, entry]
  lane_simp

/-- The counterexample wave: default dispatch (EXEC all ones), counters zero, lane 0 of v0, v1,
v2 holding 0, 1, 2. -/
def cexWave : WaveState cfg :=
  ((({ WaveState.dispatchRaw cfg default 0 with wait := {} } : WaveState cfg).writeCell
    (.vgpr 0 0) 0).writeCell (.vgpr 1 0) 1).writeCell (.vgpr 2 0) 2

theorem cexWave_ready : ReadyW [] cexWave := by
  obtain ⟨s, hs⟩ := readyW_sat []
  refine ⟨⟨by rfl, by rfl, fun l hl => ?_, rfl⟩, rfl⟩
  have h1 : cexWave.vgprWriteMaskView = cfg.laneMask := by
    simp [cexWave, WaveState.writeCell, WaveState.vgprWriteMaskView, WaveState.dispatchRaw]
  rw [h1]
  have hl' : ((RjIsa.Operand.execRawP).run (RjIsa.Operand.readLoc cexWave) &&& cfg.laneMask).getLsbD l = true :=
    hl
  rw [BitVec.getLsbD_and, Bool.and_eq_true] at hl'
  exact hl'.2

/-- **No TV1 result for the mutant.** On `cexWave` lane 0 the region gives `0 + 1 + 1 = 2`; the
source returns `0 + 1 + 2 = 3`, its only behaviour. -/
theorem mut_not_tv1 (b : BitVec 64) :
    ¬ TV1Ternary planCall [] b mutCode 0 1 2 0 (writesVgpr 0) := by
  intro h
  obtain ⟨t, ht, -, hact, -, -⟩ := h cexWave {} ⟨cexWave_ready, MemoryState.empty_wf⟩
  have hreach : (regionW [] b mutCode).Reach (aluMachine cfg) cexWave
      (.exit (runW mutProg (entry b mutCode cexWave))) :=
    region_reach (P := mutProg) (by decide) ⟨mut0 b, rfl⟩ cexWave_ready.ready
  have hu := Reach.det ht hreach trivial trivial
  injection hu with hu
  subst hu
  have he : (execOf cexWave).getLsbD 0 = true := by decide +kernel
  have h1 := hact 0 (by decide) he
  rw [mut_lane b cexWave 0 (by decide), ite_eq_left_iff.2 (fun h => absurd he h)] at h1
  have h2 := plan_summary (cexWave.readCell (.vgpr 0 0)) (cexWave.readCell (.vgpr 1 0))
    (cexWave.readCell (.vgpr 2 0)) MemoryState.empty_wf
  obtain ⟨-, hv, -⟩ := h1.terminates_unique h2.terminates
  have : cexWave.readCell (.vgpr 0 0) + cexWave.readCell (.vgpr 1 0) +
      cexWave.readCell (.vgpr 2 0) = cexWave.readCell (.vgpr 0 0) + cexWave.readCell (.vgpr 1 0) +
      cexWave.readCell (.vgpr 1 0) := by
    injection hv with _ hv
    exact Option.some.inj (congrArg PoisonOr.toOption hv)
  revert this
  decide +kernel

end RjLLVMTest.Add3
