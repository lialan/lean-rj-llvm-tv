-- SPDX-License-Identifier: MIT
import RjIsa.Logic.Cdna5.Lift.LaneProg
import RjLLVM.Fill.Code
import RjIsa.Logic.Cdna5.Auto.Vint
import RjIsa.Logic.Cdna5.Auto.Tactic
import RjLLVM.ISA.FillRegs

/-!
# `fill_i32`: the machine run of the body region

`bodyCode` placed at any `b`: `s_load_b96 s[0:2], s[0:1], 0x0 nv`; `s_wait_kmcnt 0`;
`v_mov_b32_e32 v1, s2`; `global_store_b32 v0, v1, s[0:1] scale_offset`.

`bodyProg` is its program (`RjIsa.Logic.Cdna5.Lift.LProg`); `bodyProg_ok` covers the code. `body_reach`: from
the run invariant `MInv` at `b`, with the counters `w0` satisfying the wait (`s_wait_kmcnt 0`)
and the accesses completing, the machine region reaches its exit `u`, where

* the run invariant holds with the wave `bodyExit s M` and the bytes `fillMem M s`: each EXEC lane
  `l` writes the four little-endian bytes of `fillValue M s` (the kernarg dword at byte 8) at
  `fillLaneAddr M s l = outPtr M s + sext(v0[l]) * 4`, lanes in ascending order;
* the exit wave is at `b + 4 * bodyCode.size`, has the entry EXEC, `s[0:1]` = `outPtr M s`,
  `s2` = `fillValue M s`, `v1[l]` = `fillValue M s` on every EXEC lane, `v0` unchanged.

`kernAddr s` is the scalar load's address: `s[0:1]` with the low two bits cleared
(`kernAddr_eq`). `outPtr M s` is the 64-bit little-endian pointer at `kernAddr s`, `fillValue M s`
the dword at `kernAddr s + 8`, whose byte `j` is the backing byte `kernAddr s + 8 + j`
(`dwordByte_fillValue`).

`fillMem_lane`, `fillMem_out`: byte `j < 4` of lane `l`'s range is byte `j` of the value; a byte
outside every EXEC lane's range keeps its value. `body_reach_ids`: the corollary for `v0[l] = l`
and all 32 lanes in EXEC.

The per-lane store needs its EXEC lanes to ascend (`LaneAsc`, `hasc` of `body_reach`); for
`v0[l] = l` it holds (`laneAsc_ids`). Lanes out of order or overlapping take paths of the
coalescer (`Lanes.reorderedRuns`) that `RjIsa.Logic.Cdna5.Lift.LaneStore` does not cover.
-/

set_option maxRecDepth 100000

namespace RjLLVM.Fill

open RjIsa RjIsa.Machine RjIsa.Exec RjIsa.Mem RjIsa.Logic RjIsa.Logic.Cdna5 RjIsa.Logic.Examples.Cdna5
  RjIsa.Logic.Cdna5.Auto
open RjIsa.Logic.Cdna5.MemLift hiding cfg
open RjIsa.Verify.MachineMem (DataOk)
open RjLLVM.ISA
open RjIsa.Logic.Cdna5.Lift

-- The launch's register counts (`fillRegs`: 128 SGPRs, 16 VGPRs).
attribute [local instance high] RjLLVM.ISA.fillRegs
set_option hygiene false in
local notation "cfg" => @WaveConfig.gfx1250R RjLLVM.ISA.fillRegs


variable {inp : Inputs}

/-! ## The program -/

theorem sA_cells' (B : Nat) (off : Int) (g g' : Operand.Loc → BitVec 64)
    (h : ∀ x, g (.cell x) = g' (.cell x)) : sA B off g = sA B off g' := by
  simp only [sA, cellOf, h]

set_option maxHeartbeats 4000000 in
theorem bodyLoad (b : BitVec 64) : LoadOk b bodyCode 0 2 0 3 (sA 0 0) :=
  ⟨by decide, ⟨{ cls := 268, words := #[0xF410A000#32, 0xF8000000#32] }, _, _, _, by rfl, rfl, rfl,
    rfl, rfl, rfl, fun _ => rfl⟩, by decide, by decide, by decide, sA_cells' 0 0⟩

set_option maxHeartbeats 4000000 in
theorem bodyWait (b : BitVec 64) :
    InstOkW b bodyCode 2 1 wNone (some (Glue.Cdna5.ScalarCtrl.waitTarget 175 0)) :=
  instOkW_wait (d := { cls := 175, words := #[0xbfc70000#32] }) (by decide) (by decide) (by decide)
    (by rfl) rfl (fun _ => rfl)

set_option maxHeartbeats 4000000 in
theorem bodyMov (b : BitVec 64) : InstOk b bodyCode 3 1 (wUnary 1 id (.sgpr 2)) :=
  instOk_unary (d := { cls := 292, words := #[0x7E020202#32] }) (by decide) (by decide) (by decide)
    (by rfl) rfl rfl rfl rfl mirrorU_mov (by body_rfl) rfl (srcIs_reg (by decide))

set_option maxHeartbeats 4000000 in
theorem bodyStore (b : BitVec 64) : LStoreAt b bodyCode 4 3 1 0 0 1 4 0 :=
  lstoreAt_of (d := { cls := 1545, words := #[0xEE068000#32, 0x00810000#32, 0x0#32] }) (by decide)
    (by rfl) rfl rfl rfl rfl (.inl rfl) ⟨by decide, by decide, rfl, by decide⟩ (by decide)
    (by decide) rfl rfl rfl (by decide) rfl

/-- The wait target of `s_wait_kmcnt 0`. -/
abbrev kmWait : WaitTarget := Glue.Cdna5.ScalarCtrl.waitTarget 175 0

/-- The program of the body: the scalar load of `s[0:2]`, the wait, the move of `s2` to `v1` and
the per-lane store of `v1` at `s[0:1] + sext(v0) * 4`. -/
def bodyProg : LProg :=
  [.mi (.load 2 0 3 (sA 0 0)), .mi (.alu 1 wNone (some kmWait)),
    .mi (.alu 1 (wUnary 1 id (.sgpr 2)) none), .lstore 3 1 0 0 1 4 0]

/-- The program covers the body's code. -/
theorem bodyProg_ok (b : BitVec 64) : LOk b bodyCode 0 bodyProg :=
  ⟨bodyLoad b, bodyWait b, (bodyMov b).w, bodyStore b, rfl⟩

/-! ## The values -/

/-- The scalar load's address (`kernAddr_eq`: `s[0:1]` with the low two bits cleared). -/
def kernAddr (s : WaveState cfg) : BitVec 64 := sA 0 0 (Operand.readLoc s)

theorem kernAddr_eq (s : WaveState cfg) :
    kernAddr s = smemAddr (s.readCell (.sgpr 0)) (s.readCell (.sgpr 1)) 0 := by
  simp [kernAddr, sA]

/-- The output pointer: the 64-bit little-endian value of the bytes at `kernAddr s`. -/
def outPtr (M : Bytes) (s : WaveState cfg) : BitVec 64 :=
  pack (wordOf M ((kernAddr s).toNat + 4)) (wordOf M (kernAddr s).toNat)

/-- The stored value: the dword at `kernAddr s + 8`. -/
def fillValue (M : Bytes) (s : WaveState cfg) : BitVec 32 := wordOf M ((kernAddr s).toNat + 8)

/-- The address of lane `l`'s store: `outPtr M s + sext(v0[l]) * 4` (64-bit). -/
def fillLaneAddr (M : Bytes) (s : WaveState cfg) (l : Nat) : BitVec 64 :=
  outPtr M s + (s.readCell (.vgpr 0 l)).signExtend 64 * BitVec.ofNat 64 4

/-- The lane addresses as numbers. -/
def fillAddrs (M : Bytes) (s : WaveState cfg) : Nat → Nat := fun l => (fillLaneAddr M s l).toNat

/-- Byte `j` (little-endian) of a dword. -/
def dwordByte (v : BitVec 32) (j : Nat) : BitVec 8 := BitVec.ofNat 8 (v.toNat >>> (8 * j))

/-- The bytes after the body: each EXEC lane in ascending order writes the value's four bytes at
its lane address. -/
def fillMem (M : Bytes) (s : WaveState cfg) : Bytes :=
  lstoreMem M (execOf s) (fillAddrs M s) 4 fun _ j => dwordByte (fillValue M s) j

theorem dwordByte_wordOf (f : Bytes) (a : Nat) {j : Nat} (hj : j < 4) :
    dwordByte (wordOf f a) j = f (a + j) := by
  have h0 := (f a).isLt
  have h1 := (f (a + 1)).isLt
  have h2 := (f (a + 2)).isLt
  have h3 := (f (a + 3)).isLt
  have hv : Mem.leValue #[f a, f (a + 1), f (a + 2), f (a + 3)] =
      (((0 * 256 + (f (a + 3)).toNat) * 256 + (f (a + 2)).toNat) * 256 + (f (a + 1)).toNat) * 256 +
        (f a).toNat := rfl
  apply BitVec.eq_of_toNat_eq
  simp only [dwordByte, wordOf, hv, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  obtain rfl | rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
  · simp only [Nat.add_zero]; omega
  all_goals omega

/-- Byte `j` of the value is the backing byte `kernAddr s + 8 + j`. -/
theorem dwordByte_fillValue (M : Bytes) (s : WaveState cfg) {j : Nat} (hj : j < 4) :
    dwordByte (fillValue M s) j = M ((kernAddr s).toNat + 8 + j) :=
  dwordByte_wordOf M _ hj

/-! ## The intermediate states -/

/-- After the scalar load. -/
def st1 (s : WaveState cfg) (M : Bytes) : WaveState cfg := issuePost s (loadW M 0 3 (kernAddr s)) 2
/-- After the wait. -/
def st2 (s : WaveState cfg) (M : Bytes) : WaveState cfg := postW (st1 s M) [] 1 (some kmWait)
/-- After the move. -/
def st3 (s : WaveState cfg) (M : Bytes) : WaveState cfg :=
  issuePost (st2 s M) (wUnary 1 id (.sgpr 2) (st2 s M)) 1
/-- The exit wave: after the store. -/
def bodyExit (s : WaveState cfg) (M : Bytes) : WaveState cfg := issuePost (st3 s M) [] 3

theorem readCell_postW_eq' (s : WaveState cfg) (ws : List Operand.Write) (n : Nat)
    (g : Option WaitTarget) {x : Cell} (h1 : x ≠ .pcLo) (h2 : x ≠ .pcHi) :
    (postW s ws n g).readCell x = cellAfter x ws (s.readCell x) := by
  cases g with
  | none => exact readCell_issuePost_eq s ws n h1 h2
  | some t =>
    show ({ issuePost s ws n with waitTarget := t } : WaveState cfg).readCell x = _
    rw [readCell_waitTarget]
    exact readCell_issuePost_eq s ws n h1 h2

theorem execOf_postW' (s : WaveState cfg) {ws : List Operand.Write} (n : Nat)
    (g : Option WaitTarget) (hv : PlainW ws) : execOf (postW s ws n g) = execOf s := by
  cases g with
  | none => exact execOf_post' n hv
  | some t =>
    show execOf ({ issuePost s ws n with waitTarget := t } : WaveState cfg) = _
    rw [execOf_waitTarget]
    exact execOf_post' n hv

theorem cellAfter_word' (x y : Cell) (w : BitVec 32) (ws : List Operand.Write) (v : BitVec 32) :
    cellAfter x (Operand.Write.word y w :: ws) v =
      cellAfter x ws (if y = x ∧ x.InBounds cfg then w else v) := by
  simp only [Operand.Write.word, cellAfter_cons_bits, BitVec.not_allOnes, BitVec.and_zero,
    BitVec.zero_or, BitVec.and_allOnes]

theorem loadW_three' (f : Bytes) (D : Nat) (A : BitVec 64) :
    loadW f D 3 A = [Operand.Write.word (.sgpr D) (wordOf f A.toNat),
      Operand.Write.word (.sgpr (D + 1)) (wordOf f (A.toNat + 4)),
      Operand.Write.word (.sgpr (D + 2)) (wordOf f (A.toNat + 8))] := by
  simp [loadW, List.range_succ]

theorem execOf_st2 (s : WaveState cfg) (M : Bytes) : execOf (st2 s M) = execOf s := by
  unfold st2 st1
  rw [execOf_postW' _ _ _ (fun _ h => by cases h), execOf_post' _ (plainW_loadW M _ (by decide))]

theorem execOf_st3 (s : WaveState cfg) (M : Bytes) : execOf (st3 s M) = execOf s := by
  unfold st3
  rw [execOf_post' _ (plain_wUnary (by decide) _ _ _), execOf_st2]

theorem st2_sgpr (s : WaveState cfg) (M : Bytes) {i : Nat} (hi : i < 3) :
    (st2 s M).readCell (.sgpr i) = wordOf M ((kernAddr s).toNat + 4 * i) := by
  unfold st2 st1
  rw [readCell_postW_eq' _ _ _ _ (by simp) (by simp),
    readCell_issuePost_eq _ _ _ (by simp) (by simp), loadW_three']
  obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  · simp [show Cell.InBounds cfg (.sgpr 0) by decide]
  · simp [show Cell.InBounds cfg (.sgpr 1) by decide]
  · simp [show Cell.InBounds cfg (.sgpr 2) by decide]

theorem st3_sgpr (s : WaveState cfg) (M : Bytes) {i : Nat} (hi : i < 3) :
    (st3 s M).readCell (.sgpr i) = wordOf M ((kernAddr s).toNat + 4 * i) := by
  unfold st3
  rw [readCell_issuePost_eq _ _ _ (by simp) (by simp)]
  simp only [wUnary]
  rw [cellAfter_vWrites_other _ _ _ (by simp), st2_sgpr s M hi]

theorem st3_vgpr0 (s : WaveState cfg) (M : Bytes) (l : Nat) :
    (st3 s M).readCell (.vgpr 0 l) = s.readCell (.vgpr 0 l) := by
  unfold st3 st2 st1
  rw [readCell_issuePost_eq _ _ _ (by simp) (by simp),
    readCell_postW_eq' _ _ _ _ (by simp) (by simp),
    readCell_issuePost_eq _ _ _ (by simp) (by simp), loadW_three']
  simp [wUnary]

theorem st3_vgpr1 (s : WaveState cfg) (M : Bytes) {l : Nat} (hl : l < 32)
    (he : (execOf s).getLsbD l = true) :
    (st3 s M).readCell (.vgpr 1 l) = fillValue M s := by
  unfold st3
  rw [readCell_issuePost_eq _ _ _ (by simp) (by simp)]
  simp only [wUnary, execOf_st2]
  rw [cellAfter_vWrites_range _ _ _ _ _ (by decide)]
  simp only [hl, he, and_self, ↓reduceIte, id, srcV_sgpr]
  rw [st2_sgpr s M (by decide)]
  rfl

theorem bodyExit_cell (s : WaveState cfg) (M : Bytes) {x : Cell} (h1 : x ≠ .pcLo)
    (h2 : x ≠ .pcHi) : (bodyExit s M).readCell x = (st3 s M).readCell x := by
  unfold bodyExit
  rw [readCell_issuePost_eq _ _ _ h1 h2]
  rfl

theorem execOf_bodyExit (s : WaveState cfg) (M : Bytes) : execOf (bodyExit s M) = execOf s := by
  unfold bodyExit
  rw [execOf_post' _ (fun _ h => by cases h), execOf_st3]

theorem pc_bodyExit (b : BitVec 64) (s : WaveState cfg) (M : Bytes) (hpc : s.pc = b) :
    (bodyExit s M).pc = b + BitVec.ofNat 64 (4 * bodyCode.size) := by
  have h0 : s.pc = b + BitVec.ofNat 64 (4 * 0) := by rw [hpc]; exact (BitVec.add_zero b).symm
  have h1 := post_pc b (loadW M 0 3 (kernAddr s)) 2 h0
  have h2 := pc_postW b ([] : List Operand.Write) 1 (some kmWait) h1
  have h3 := post_pc b (wUnary 1 id (.sgpr 2) (st2 s M)) 1 h2
  exact post_pc b ([] : List Operand.Write) 3 h3

/-- The lane addresses of the store, read at the store, are `fillAddrs`. -/
theorem laneAddrs_st3 (s : WaveState cfg) (M : Bytes) :
    laneAddrs (st3 s M) 0 0 4 0 = fillAddrs M s := by
  funext l
  simp only [laneAddrs, laneAddr, fillAddrs, fillLaneAddr, outPtr, st3_vgpr0]
  rw [show (0 : Nat) + 1 = 1 from rfl, st3_sgpr s M (i := 1) (by decide),
    st3_sgpr s M (i := 0) (by decide), Nat.mul_one, Nat.mul_zero, Nat.add_zero]
  exact congrArg BitVec.toNat (BitVec.add_zero _)

/-- The run of the body's program. -/
theorem lrun_body (s : WaveState cfg) (M : Bytes) :
    lrun bodyProg (s, M) = (bodyExit s M, lstoreMem M (execOf (st3 s M))
      (laneAddrs (st3 s M) 0 0 4 0) (4 * 1) (laneByte (st3 s M) 1)) := rfl

theorem lrun_body_mem (s : WaveState cfg) (M : Bytes) :
    (lrun bodyProg (s, M)).2 = fillMem M s := by
  rw [lrun_body]
  show lstoreMem M (execOf (st3 s M)) (laneAddrs (st3 s M) 0 0 4 0) 4 (laneByte (st3 s M) 1) = _
  rw [execOf_st3, laneAddrs_st3]
  refine lstoreMem_congr fun l hl he j hj => ?_
  have e1 : 1 + j / 4 = 1 := by omega
  have e2 : j % 4 = j := Nat.mod_eq_of_lt hj
  simp only [laneByte, e1, e2, st3_vgpr1 s M hl he, dwordByte]

/-! ## The run -/

/-- **The machine run of the body region** (`bodyCode` at any `b`). From the run invariant at `b`
(wave `s`, bytes `M`), with the entry counters `w0` satisfying `s_wait_kmcnt 0` and leaving room
for one load and one store, the 12-byte kernarg read and every EXEC lane's 4-byte write
completing, and the EXEC lanes' addresses ascending, the region reaches its exit `u`: the run
invariant holds there with the wave `bodyExit s M` (counters `w0` again: no store pending) and
the bytes `fillMem M s`; the exit wave is at the region's end with the entry EXEC, the pointer in
`s[0:1]`, the value in `s2` and in `v1` on every EXEC lane, and `v0` unchanged. -/
theorem body_reach (hrel : ∀ k, inp.releases k = []) {b : BitVec 64} {w0 : WaitCounters}
    {L : Layout} (Pr : Isa.cdna5.State cfg → Prop) {st : Isa.cdna5.State cfg} {s : WaveState cfg}
    {M : Bytes} (hJ : MInv inp b bodyCode w0 L st s M) (hpc : s.pc = b)
    (hroom : w0.kmcnt.toNat < 30 ∧ w0.lgkmcnt.toNat < 62 ∧ w0.vscnt.toNat < 63)
    (hwait : kmWait.satisfied w0 = true)
    (hload : AccessOk L ⟨.read, kernAddr s, 12⟩)
    (hstore : ∀ l < 32, (execOf s).getLsbD l = true → AccessOk L ⟨.write, fillLaneAddr M s l, 4⟩)
    (hasc : LaneAsc (execOf s) (fillAddrs M s) 4) :
    ∃ u, Reach ((mregion b bodyCode.size Pr).sys (mmachine cfg Table.forms5 inp))
        ((mregion b bodyCode.size Pr).exitTest (mmachine cfg Table.forms5 inp)) st (.exit u) ∧
      MInv inp b bodyCode w0 L u (bodyExit s M) (fillMem M s) ∧
      (bodyExit s M).pc = b + BitVec.ofNat 64 (4 * bodyCode.size) ∧
      execOf (bodyExit s M) = execOf s ∧
      (bodyExit s M).readCell (.sgpr 0) = wordOf M (kernAddr s).toNat ∧
      (bodyExit s M).readCell (.sgpr 1) = wordOf M ((kernAddr s).toNat + 4) ∧
      (bodyExit s M).readCell (.sgpr 2) = fillValue M s ∧
      (∀ l < 32, (execOf s).getLsbD l = true → (bodyExit s M).readCell (.vgpr 1 l) = fillValue M s) ∧
      (∀ l, (bodyExit s M).readCell (.vgpr 0 l) = s.readCell (.vgpr 0 l)) := by
  have hpc0 : s.pc = b + BitVec.ofNat 64 (4 * 0) := by rw [hpc]; exact (BitVec.add_zero b).symm
  have hcond : LCond bodyProg (s, M) := by
    refine ⟨trivial, trivial, trivial, ?_, trivial⟩
    show LaneAsc (execOf (st3 s M)) (laneAddrs (st3 s M) 0 0 4 0) (4 * 1)
    rw [execOf_st3, laneAddrs_st3]
    exact hasc
  have hacc : ∀ a ∈ lacc bodyProg (s, M), AccessOk L a := by
    intro a ha
    change a ∈ [⟨.read, kernAddr s, 4 * 3⟩] ++ ([] ++ ([] ++
      ((Lanes.lanesOf (execOf (st3 s M)).toNat 32).map
        (fun l => ⟨.write, laneAddr (st3 s M) 0 0 4 0 l, 4 * 1⟩) ++ []))) at ha
    simp only [List.nil_append, List.append_nil, List.mem_append, List.mem_singleton,
      List.mem_map] at ha
    rcases ha with rfl | ⟨l, hl, rfl⟩
    · exact hload
    · obtain ⟨h1, h2⟩ := RjIsa.Verify.MachineMem.mem_lanesOf.1 hl
      rw [execOf_st3, BitVec.testBit_toNat] at h2
      have e : laneAddr (st3 s M) 0 0 4 0 l = fillLaneAddr M s l := by
        apply BitVec.eq_of_toNat_eq
        exact congrFun (laneAddrs_st3 s M) l
      rw [e]
      exact hstore l h1 h2
  obtain ⟨u, hu, hJ'⟩ := lrun_reach hrel (by decide) hroom Pr bodyProg 0 st s M (bodyProg_ok b)
    ⟨rfl, hwait, rfl, rfl, trivial⟩ hJ hpc0 hcond hacc
  rw [lrun_body_mem] at hJ'
  refine ⟨u, hu, hJ', pc_bodyExit b s M hpc, execOf_bodyExit s M, ?_, ?_, ?_, fun l hl he => ?_,
    fun l => ?_⟩
  · rw [bodyExit_cell _ _ (by simp) (by simp), st3_sgpr s M (i := 0) (by decide)]
    rfl
  · rw [bodyExit_cell _ _ (by simp) (by simp), st3_sgpr s M (i := 1) (by decide)]
  · rw [bodyExit_cell _ _ (by simp) (by simp), st3_sgpr s M (i := 2) (by decide)]
    rfl
  · rw [bodyExit_cell _ _ (by simp) (by simp), st3_vgpr1 s M hl he]
  · rw [bodyExit_cell _ _ (by simp) (by simp), st3_vgpr0]

/-! ## The bytes -/

/-- **Byte `j` of lane `l`'s range** is byte `j` of the value (the lanes ascend, so no other lane
writes it). -/
theorem fillMem_lane {M : Bytes} {s : WaveState cfg} (hasc : LaneAsc (execOf s) (fillAddrs M s) 4)
    {l j : Nat} (hl : l < 32) (he : (execOf s).getLsbD l = true) (hj : j < 4) :
    fillMem M s ((fillLaneAddr M s l).toNat + j) = dwordByte (fillValue M s) j :=
  lstoreMem_asc hasc hl he hj

/-- **Frame**: a byte outside the range of every EXEC lane keeps its value. -/
theorem fillMem_out {M : Bytes} {s : WaveState cfg} {x : Nat}
    (h : ∀ l < 32, (execOf s).getLsbD l = true →
      ¬ ((fillLaneAddr M s l).toNat ≤ x ∧ x < (fillLaneAddr M s l).toNat + 4)) :
    fillMem M s x = M x :=
  lstoreMem_out h

/-- **The bytes of the body in general**: byte `x` is byte `x - addr` of the value written by the
highest EXEC lane whose 4-byte range at `addr` holds `x`, else the old byte (the executable
semantics writes the lanes in ascending order). -/
theorem fillMem_apply (M : Bytes) (s : WaveState cfg) (x : Nat) :
    fillMem M s x =
      match lastCover (Lanes.lanesOf (execOf s).toNat 32) (fillAddrs M s) 4 x with
      | some l => dwordByte (fillValue M s) (x - fillAddrs M s l)
      | none => M x :=
  lstoreMem_apply M _ _ 4 _ x

/-! ## Lane ids in `v0` -/

theorem signExtend_ofNat_lt {l : Nat} (hl : l < 32) :
    (BitVec.ofNat 32 l).signExtend 64 = BitVec.ofNat 64 l := by
  rw [BitVec.signExtend_eq_setWidth_of_msb_false]
  · apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    omega
  · rw [BitVec.msb_eq_decide]
    simp only [BitVec.toNat_ofNat, decide_eq_false_iff_not, Nat.not_le]
    omega

/-- With `v0[l] = l`, lane `l`'s address is `outPtr + 4 l` (no wrap below `2^64`). -/
theorem fillAddrs_ids {M : Bytes} {s : WaveState cfg}
    (hv : ∀ l < 32, s.readCell (.vgpr 0 l) = BitVec.ofNat 32 l)
    (hA : (outPtr M s).toNat + 128 ≤ 2 ^ 64) {l : Nat} (hl : l < 32) :
    fillAddrs M s l = (outPtr M s).toNat + 4 * l := by
  simp only [fillAddrs, fillLaneAddr, hv l hl, signExtend_ofNat_lt hl, BitVec.toNat_add,
    BitVec.toNat_mul, BitVec.toNat_ofNat]
  have e1 : l % 2 ^ 64 = l := Nat.mod_eq_of_lt (by omega)
  have e2 : 4 % 2 ^ 64 = 4 := rfl
  rw [e1, e2, Nat.mod_eq_of_lt (show l * 4 < 2 ^ 64 by omega), Nat.mod_eq_of_lt (by omega)]
  omega

theorem laneAsc_ids {M : Bytes} {s : WaveState cfg}
    (hv : ∀ l < 32, s.readCell (.vgpr 0 l) = BitVec.ofNat 32 l)
    (hA : (outPtr M s).toNat + 128 ≤ 2 ^ 64) : LaneAsc (execOf s) (fillAddrs M s) 4 := by
  intro p l hpl hl _ _
  rw [fillAddrs_ids hv hA (by omega), fillAddrs_ids hv hA hl]
  omega

/-- **The body with lane ids in `v0` and a full EXEC.** With `v0[l] = l`, the 32 lanes in EXEC,
the 128 bytes at the output pointer below `2^64` and writable data, the region reaches its exit
`u` (run invariant as in `body_reach`), where byte `j` of each slot `l < 32` at
`outPtr + 4 l` is byte `j` of the value (the kernarg byte `kernAddr s + 8 + j`), and every byte
outside `[outPtr, outPtr + 128)` keeps its value. -/
theorem body_reach_ids (hrel : ∀ k, inp.releases k = []) {b : BitVec 64} {w0 : WaitCounters}
    {L : Layout} (Pr : Isa.cdna5.State cfg → Prop) {st : Isa.cdna5.State cfg} {s : WaveState cfg}
    {M : Bytes} (hJ : MInv inp b bodyCode w0 L st s M) (hpc : s.pc = b)
    (hroom : w0.kmcnt.toNat < 30 ∧ w0.lgkmcnt.toNat < 62 ∧ w0.vscnt.toNat < 63)
    (hwait : kmWait.satisfied w0 = true)
    (hload : AccessOk L ⟨.read, kernAddr s, 12⟩)
    (hv : ∀ l < 32, s.readCell (.vgpr 0 l) = BitVec.ofNat 32 l)
    (hex : ∀ l < 32, (execOf s).getLsbD l = true)
    (hA : (outPtr M s).toNat + 128 ≤ 2 ^ 64)
    (hout : ∀ i < 128, DataOk L .write ((outPtr M s).toNat + i)) :
    ∃ u, Reach ((mregion b bodyCode.size Pr).sys (mmachine cfg Table.forms5 inp))
        ((mregion b bodyCode.size Pr).exitTest (mmachine cfg Table.forms5 inp)) st (.exit u) ∧
      MInv inp b bodyCode w0 L u (bodyExit s M) (fillMem M s) ∧
      (∀ l < 32, ∀ j < 4,
        u.cu.mem.vm.mem.get ((outPtr M s).toNat + 4 * l + j) = dwordByte (fillValue M s) j ∧
        dwordByte (fillValue M s) j = M ((kernAddr s).toNat + 8 + j)) ∧
      (∀ x, x < (outPtr M s).toNat ∨ (outPtr M s).toNat + 128 ≤ x →
        u.cu.mem.vm.mem.get x = M x) := by
  have hasc := laneAsc_ids hv hA
  obtain ⟨u, hu, hJ', -⟩ := body_reach hrel Pr hJ hpc hroom hwait hload
    (fun l hl _ => ⟨by
        show (fillLaneAddr M s l).toNat + 4 ≤ 2 ^ 64
        rw [show (fillLaneAddr M s l).toNat = fillAddrs M s l from rfl, fillAddrs_ids hv hA hl]
        omega,
      fun i (hi : i < 4) => by
        show DataOk L .write ((fillLaneAddr M s l).toNat + i)
        rw [show (fillLaneAddr M s l).toNat = fillAddrs M s l from rfl, fillAddrs_ids hv hA hl,
          Nat.add_assoc]
        exact hout _ (by omega)⟩)
    hasc
  refine ⟨u, hu, hJ', fun l hl j hj => ⟨?_, dwordByte_fillValue M s hj⟩, fun x hx => ?_⟩
  · rw [hJ'.mem]
    have := fillMem_lane hasc hl (hex l hl) hj
    rw [show (fillLaneAddr M s l).toNat = fillAddrs M s l from rfl, fillAddrs_ids hv hA hl] at this
    exact this
  · rw [hJ'.mem]
    refine fillMem_out fun l hl _ hc => ?_
    rw [show (fillLaneAddr M s l).toNat = fillAddrs M s l from rfl, fillAddrs_ids hv hA hl] at hc
    omega

end RjLLVM.Fill
