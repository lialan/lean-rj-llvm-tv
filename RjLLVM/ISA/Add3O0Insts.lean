-- SPDX-License-Identifier: MIT
import RjLLVM.ISA.Add3Insts
import RjLLVM.ISA.FillEdges
import RjLLVM.Add3KernelO0.Code

/-!
# `add3_i32` at `-O0`: the instructions of the body region

Each instruction of `RjLLVM.Add3KernelO0.bodyCode` (at any placement `b`) in the form the
run-invariant steps of `RjIsa.Logic.Cdna5.Lift.LaneLoad` take, closed by evaluation of the decoder and the
bodies:

| Word | Instruction | Lemma |
|---|---|---|
| 0 | `s_mov_b64 s[2:3], s[0:1]` | `movOk` (`movW`: `s2 := s0`, `s3 := s1`) |
| 1, 4, 7, 10, 13 | `s_load_b64 s[0:1], s[2:3], off nv` | `load01` .. `load13` (`LoadOk`, `sA 2 off`) |
| 3, 6, 9, 12, 22 | `s_wait_kmcnt 0` | `waitK` |
| 15 | `s_load_b64 s[6:7], s[2:3], 0x8 nv` | `load15` |
| 17 | `s_load_b64 s[4:5], s[2:3], 0x10 nv` | `load17` |
| 19 | `s_wait_xcnt 0` | `waitX` (no write, no wait) |
| 20 | `s_load_b64 s[2:3], s[2:3], 0x18 nv` | `load20` |
| 23 | `global_load_b32 v2, v0, s[6:7] scale_offset` | `gloadA` (`LLoadAt`) |
| 26 | `global_load_b32 v1, v0, s[4:5] scale_offset` | `gloadB` |
| 29 | `global_load_b32 v3, v0, s[2:3] scale_offset` | `gloadC` |
| 32 | `s_wait_loadcnt 0` | `waitL` |
| 33 | `v_add3_u32 v1, v1, v2, v3` | `add3Ok` (`wTernary`, sources `v1`, `v2`, `v3`) |
| 35 | `global_store_b32 v0, v1, s[0:1] scale_offset` | `storeOk` (`LStoreAt`) |

## `s_mov_b64 s[2:3], s[0:1]`

Class 2 (`s_mov_b64`) is in `Step.Cdna5.misalignedClasses`, so it is not `Auto.PlainAlu`; its
encoding (even SGPR pairs) sets no static diagnostic, and `RjIsa.Logic.Cdna5.Lift.step_body` issues it (as
`s_mov_b64 s[64:65], 0` of the prologue, `RjLLVM.Fill.mov_step`). Its body is the generated SALU
body `sMovB64Sop1` (`rj_arith_s_mov_b64`): it reads the pair `s[0:1]` as `pack s1 s0`
(`mov_reads`), the entry returns that word (`mov_mirror`), and the 64-bit write puts its low half
into `s2` and its high half into `s3` (`mov_writes`); `mov_raw` is the run of the body.

## `s_wait_xcnt 0`

Class 173 (`s_wait_xcnt`) is a `PlainAlu` class whose generated body is empty
(`RjIsa.Exec.Gen.Cdna5.Sctrl.sWaitXcntSopp`: `done []`, upstream `(void)wf`): the model issues it
as a no-op and installs no wait target. In this model every memory instruction completes at its
issue (`RjIsa.Logic.Cdna5.Lift.LaneLoad`, `RjIsa.Logic.Cdna5.MemLift.machine_step_sload`), so no transfer is
in flight at the wait.
-/

set_option maxRecDepth 100000

namespace RjLLVM.Add3KernelO0

open RjIsa RjIsa.Machine RjIsa.Exec RjIsa.Mem RjIsa.Logic RjIsa.Logic.Cdna5 RjIsa.Logic.Examples.Cdna5
  RjIsa.Logic.Cdna5.Auto
open RjIsa.Logic.Cdna5.MemLift hiding cfg
open RjLLVM.ISA
open RjIsa.Logic.Cdna5.Lift

-- The launch's register counts: the `-O0` descriptor gives those of `fill_i32` (`fillRegs`:
-- 128 SGPRs, 16 VGPRs).
attribute [local instance high] RjLLVM.ISA.fillRegs
set_option hygiene false in
local notation "cfg" => @WaveConfig.gfx1250R RjLLVM.ISA.fillRegs

/-! ## `s_mov_b64 s[2:3], s[0:1]` -/

abbrev dMov : Decode.Cdna5.DecodedInst := { cls := 2, words := #[0xBE820100#32] }
abbrev iMov : Cdna5.Inst := Step.Cdna5.instOfDecoded dMov
abbrev opsMov : List Operand.Cdna5.Opnd := [Cdna5.opnd iMov.srcs 0, Cdna5.opnd iMov.dsts 0]

theorem dec_mov : Decode.Cdna5.decodeWindow Decode.Cdna5.gfx1250Features
    (bodyCode.extract 0 bodyCode.size) = .ok (dMov, 1) := by kernel_rfl

theorem mov_body : RjLLVM.Fill.movBody cfg iMov =
    Glue.Cdna5.Scalar.runForm cfg RjIsa.Exec.Gen.Cdna5.Salu.sMovB64Sop1 opsMov := by
  kernel_rfl

theorem mov_noCross :
    (opsMov.any fun o => RjIsa.Operand.scalarPairCrossesRegion cfg o.ev) = false := by
  kernel_rfl

theorem mov_reads (g : Operand.Loc → BitVec 64) :
    (Glue.Cdna5.Scalar.readIns cfg opsMov RjIsa.Exec.Gen.Cdna5.Salu.sMovB64Sop1.ins).run g =
      ([pack (cellOf g (.sgpr 1)) (cellOf g (.sgpr 0)), 0], []) := by
  rfl

theorem mov_writes (g : Operand.Loc → BitVec 64) (v : String → BitVec 64) :
    (Glue.Cdna5.Scalar.writeOuts cfg opsMov v RjIsa.Exec.Gen.Cdna5.Salu.sMovB64Sop1.outs).run g =
      [.word (.sgpr 2) ((v "d").setWidth 32), .word (.sgpr 3) ((v "d" >>> 32).setWidth 32)] := by
  rfl

theorem mov_frame (a : BitVec 64) :
    Glue.Cdna5.Scalar.frameOf (cfg).arithmeticFlags RjIsa.Exec.Gen.Cdna5.Salu.sMovB64Sop1 [a, 0] =
      .complete (cfg).arithmeticFlags (some 0) none
        [("d", .ofWord (0 : BitVec 64)), ("a", .ofWord a)] := by
  have h : a.toNat % 18446744073709551616 = a.toNat := Nat.mod_eq_of_lt a.isLt
  simp [h, Glue.Cdna5.Scalar.frameOf, RjIsa.Exec.Gen.Cdna5.Salu.sMovB64Sop1,
    RjIsa.Exec.Cdna5.Salu.argNat, RjIsa.Exec.Cdna5.Salu.val, RjArith.Operand.ofWord]

theorem mov_mirror (a : BitVec 64) :
    RjIsa.Exec.Gen.Cdna5.Salu.sMovB64Sop1.mirror
      (Glue.Cdna5.Scalar.frameOf (cfg).arithmeticFlags RjIsa.Exec.Gen.Cdna5.Salu.sMovB64Sop1
        [a, 0]) =
      .ok (RjArith.Scalar.out [.mask "d" a]) := by
  rw [mov_frame]
  show RjArith.Api.rj_arith_s_mov_b64 _ = _
  rw [RjArith.Api.rj_arith_s_mov_b64_eq]
  rfl

theorem mov_out (a : BitVec 64) :
    RjIsa.Exec.Cdna5.Salu.outVal (RjArith.Scalar.out [.mask "d" a])
      RjIsa.Exec.Gen.Cdna5.Salu.sMovB64Sop1 [a, 0] "d" = a := by
  show BitVec.ofNat 64 a.toNat = a
  simp

theorem pack_setWidth_lo (h l : BitVec 32) : (pack h l).setWidth 32 = l := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [pack, hi]

theorem pack_shift_hi (h l : BitVec 32) : (pack h l >>> 32).setWidth 32 = h := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have e1 : 32 + i < 64 := by omega
  have e2 : ¬ 32 + i < 32 := by omega
  have e3 : i < 64 := by omega
  simp [pack, hi, e1, e2, e3]

/-- The writes of `s_mov_b64 s[2:3], s[0:1]`: `s2 := s0`, `s3 := s1`. -/
def movW (s : WaveState cfg) : List Operand.Write :=
  [.word (.sgpr 2) (s.readCell (.sgpr 0)), .word (.sgpr 3) (s.readCell (.sgpr 1))]

theorem mov_raw (s : WaveState cfg) :
    (ExceptT.run (RjLLVM.Fill.movBody cfg iMov)).run (Operand.readLoc s) =
      .ok { writes := movW s } := by
  rw [mov_body]
  unfold Glue.Cdna5.Scalar.runForm
  rw [mov_noCross]
  simp only [Bool.cond_false]
  rw [run_salu rfl rfl (mov_reads _) (mov_mirror _), mov_writes, mov_out]
  simp only [cellOf_readLoc, pack_setWidth_lo, pack_shift_hi, movW]

theorem forms5_mov : Table.forms5 dMov.cls = some RjLLVM.Fill.movForm := by kernel_rfl

theorem mov_noTtmp : noTtmp iMov.dsts = true := by kernel_rfl

theorem mov_bodyRun (s : WaveState cfg) : bodyRun dMov s = .ok { writes := movW s } :=
  Auto.bodyRun_of_noTtmp (d := dMov) forms5_mov RjLLVM.Fill.movForm_kernel mov_noTtmp
    (mov_raw s)

theorem plainW_movW (s : WaveState cfg) : PlainW (movW s) :=
  plainW_cons (Auto.okWrite_sgpr (by decide) _)
    (plainW_cons (Auto.okWrite_sgpr (by decide) _) plainW_nil)

set_option maxHeartbeats 4000000 in
theorem movOk (b : BitVec 64) : InstOk b bodyCode 0 1 movW := by
  refine ⟨by decide, fun s hr hpc => ⟨plainW_movW s, ?_⟩⟩
  have h := step_body (b := b) (code := bodyCode) (d := dMov) (by decide) (by decide)
    forms5_mov rfl rfl rfl rfl RjLLVM.Fill.movForm_kernel (by kernel_rfl) hr
    (by rw [hpc]; exact Examples.V5.fetch_at b bodyCode 0 (by decide) (by decide)) dec_mov rfl
    (BodyOk.of_run (mov_bodyRun s) rfl rfl (plainW_movW s))
  rwa [Auto.writesOf_of_run (mov_bodyRun s)] at h

/-! ## The scalar loads -/

set_option maxHeartbeats 4000000 in
theorem load01 (b : BitVec 64) : LoadOk b bodyCode 1 2 0 2 (sA 2 0) :=
  ⟨by decide, ⟨{ cls := 264, words := #[0xF4102001#32, 0xF8000000#32] }, _, _, _, by rfl, rfl, rfl,
    rfl, rfl, rfl, fun _ => rfl⟩, by decide, by decide, by decide, RjLLVM.Fill.sA_cells' 2 0⟩

set_option maxHeartbeats 4000000 in
theorem load04 (b : BitVec 64) : LoadOk b bodyCode 4 2 0 2 (sA 2 8) :=
  ⟨by decide, ⟨{ cls := 264, words := #[0xF4102001#32, 0xF8000008#32] }, _, _, _, by rfl, rfl, rfl,
    rfl, rfl, rfl, fun _ => rfl⟩, by decide, by decide, by decide, RjLLVM.Fill.sA_cells' 2 8⟩

set_option maxHeartbeats 4000000 in
theorem load07 (b : BitVec 64) : LoadOk b bodyCode 7 2 0 2 (sA 2 16) :=
  ⟨by decide, ⟨{ cls := 264, words := #[0xF4102001#32, 0xF8000010#32] }, _, _, _, by rfl, rfl, rfl,
    rfl, rfl, rfl, fun _ => rfl⟩, by decide, by decide, by decide, RjLLVM.Fill.sA_cells' 2 16⟩

set_option maxHeartbeats 4000000 in
theorem load10 (b : BitVec 64) : LoadOk b bodyCode 10 2 0 2 (sA 2 24) :=
  ⟨by decide, ⟨{ cls := 264, words := #[0xF4102001#32, 0xF8000018#32] }, _, _, _, by rfl, rfl, rfl,
    rfl, rfl, rfl, fun _ => rfl⟩, by decide, by decide, by decide, RjLLVM.Fill.sA_cells' 2 24⟩

set_option maxHeartbeats 4000000 in
theorem load13 (b : BitVec 64) : LoadOk b bodyCode 13 2 0 2 (sA 2 0) :=
  ⟨by decide, ⟨{ cls := 264, words := #[0xF4102001#32, 0xF8000000#32] }, _, _, _, by rfl, rfl, rfl,
    rfl, rfl, rfl, fun _ => rfl⟩, by decide, by decide, by decide, RjLLVM.Fill.sA_cells' 2 0⟩

set_option maxHeartbeats 4000000 in
theorem load15 (b : BitVec 64) : LoadOk b bodyCode 15 2 6 2 (sA 2 8) :=
  ⟨by decide, ⟨{ cls := 264, words := #[0xF4102181#32, 0xF8000008#32] }, _, _, _, by rfl, rfl, rfl,
    rfl, rfl, rfl, fun _ => rfl⟩, by decide, by decide, by decide, RjLLVM.Fill.sA_cells' 2 8⟩

set_option maxHeartbeats 4000000 in
theorem load17 (b : BitVec 64) : LoadOk b bodyCode 17 2 4 2 (sA 2 16) :=
  ⟨by decide, ⟨{ cls := 264, words := #[0xF4102101#32, 0xF8000010#32] }, _, _, _, by rfl, rfl, rfl,
    rfl, rfl, rfl, fun _ => rfl⟩, by decide, by decide, by decide, RjLLVM.Fill.sA_cells' 2 16⟩

set_option maxHeartbeats 4000000 in
/-- `s_load_b64 s[2:3], s[2:3], 0x18`: the address is read from `s[2:3]` before the load writes
it (`sA 2 24` of the reads at the issue). -/
theorem load20 (b : BitVec 64) : LoadOk b bodyCode 20 2 2 2 (sA 2 24) :=
  ⟨by decide, ⟨{ cls := 264, words := #[0xF4102081#32, 0xF8000018#32] }, _, _, _, by rfl, rfl, rfl,
    rfl, rfl, rfl, fun _ => rfl⟩, by decide, by decide, by decide, RjLLVM.Fill.sA_cells' 2 24⟩

/-! ## The waits -/

/-- The wait target of `s_wait_kmcnt 0`. -/
abbrev kmWait : WaitTarget := Glue.Cdna5.ScalarCtrl.waitTarget 175 0
/-- The wait target of `s_wait_loadcnt 0`. -/
abbrev lcWait : WaitTarget := Glue.Cdna5.ScalarCtrl.waitTarget 171 0

set_option maxHeartbeats 4000000 in
/-- `s_wait_kmcnt 0` at word `k` (`k` = 3, 6, 9, 12, 22). -/
theorem waitK (b : BitVec 64) {k : Nat} (hk : k = 3 ∨ k = 6 ∨ k = 9 ∨ k = 12 ∨ k = 22) :
    InstOkW b bodyCode k 1 wNone (some kmWait) := by
  rcases hk with rfl | rfl | rfl | rfl | rfl <;>
  exact instOkW_wait (d := { cls := 175, words := #[0xbfc70000#32] }) (by decide) (by decide)
    (by decide) (by rfl) rfl (fun _ => rfl)

set_option maxHeartbeats 4000000 in
/-- `s_wait_xcnt 0`: an empty body (module docstring). -/
theorem waitX (b : BitVec 64) : InstOk b bodyCode 19 1 wNone :=
  instOk_empty (d := { cls := 173, words := #[0xBFC50000#32] }) (by decide) (by decide) (by decide)
    (by rfl) rfl (fun _ => rfl)

set_option maxHeartbeats 4000000 in
theorem waitL (b : BitVec 64) : InstOkW b bodyCode 32 1 wNone (some lcWait) :=
  instOkW_wait (d := { cls := 171, words := #[0xbfc00000#32] }) (by decide) (by decide) (by decide)
    (by rfl) rfl (fun _ => rfl)

/-! ## The vector instructions -/

set_option maxHeartbeats 4000000 in
theorem gloadA (b : BitVec 64) : LLoadAt b bodyCode 23 3 2 6 0 4 0 :=
  lloadAt_of (d := { cls := 1539, words := #[0xEE050006#32, 0x00010002#32, 0x0#32] }) (by decide)
    (by rfl) rfl rfl rfl rfl ⟨by decide, by decide, rfl, by decide⟩ (by decide) (by decide) rfl
    (by decide) rfl rfl rfl rfl

set_option maxHeartbeats 4000000 in
theorem gloadB (b : BitVec 64) : LLoadAt b bodyCode 26 3 1 4 0 4 0 :=
  lloadAt_of (d := { cls := 1539, words := #[0xEE050004#32, 0x00010001#32, 0x0#32] }) (by decide)
    (by rfl) rfl rfl rfl rfl ⟨by decide, by decide, rfl, by decide⟩ (by decide) (by decide) rfl
    (by decide) rfl rfl rfl rfl

set_option maxHeartbeats 4000000 in
theorem gloadC (b : BitVec 64) : LLoadAt b bodyCode 29 3 3 2 0 4 0 :=
  lloadAt_of (d := { cls := 1539, words := #[0xEE050002#32, 0x00010003#32, 0x0#32] }) (by decide)
    (by rfl) rfl rfl rfl rfl ⟨by decide, by decide, rfl, by decide⟩ (by decide) (by decide) rfl
    (by decide) rfl rfl rfl rfl

set_option maxHeartbeats 4000000 in
/-- `v_add3_u32 v1, v1, v2, v3`: the sources in the order `v1`, `v2`, `v3`. -/
theorem add3Ok (b : BitVec 64) :
    InstOk b bodyCode 33 2 (wTernary 1 lane_add3_u32 (.vgpr 1) (.vgpr 2) (.vgpr 3)) :=
  instOk_ternary (d := { cls := 836, words := #[0xD6550001#32, 0x040E0501#32] }) (by decide)
    (by decide) (by decide) (by rfl) rfl rfl rfl rfl mirrorT_add3_u32 (by body_rfl) rfl
    (srcIs_reg (by decide)) (srcIs_reg (by decide)) (srcIs_reg (by decide))

set_option maxHeartbeats 4000000 in
theorem storeOk (b : BitVec 64) : LStoreAt b bodyCode 35 3 1 0 0 1 4 0 :=
  lstoreAt_of (d := { cls := 1545, words := #[0xEE068000#32, 0x00810000#32, 0x0#32] }) (by decide)
    (by rfl) rfl rfl rfl rfl (.inl rfl) ⟨by decide, by decide, rfl, by decide⟩ (by decide)
    (by decide) rfl rfl rfl (by decide) rfl

end RjLLVM.Add3KernelO0
