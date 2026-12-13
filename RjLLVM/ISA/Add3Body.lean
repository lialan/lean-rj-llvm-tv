-- SPDX-License-Identifier: MIT
import RjLLVM.ISA.Add3Insts

/-!
# `add3_i32`: the machine run of the body region

`bodyCode` placed at any `b`: `s_load_b256 s[4:11], s[0:1], 0x0 nv`; `s_wait_kmcnt 0`;
`s_clause 2`; three `global_load_b32 v1/v2/v3, v0, s[6:7]/s[8:9]/s[10:11] scale_offset`;
`s_wait_loadcnt 0`; `v_add3_u32 v1, v2, v1, v3`; `global_store_b32 v0, v1, s[4:5] scale_offset`.

`st1` .. `st8`, `bodyExit` are the waves after each instruction. `body_reach` chains the
run-invariant steps of `RjIsa.Logic.Cdna5.Lift.LaneLoad` (`minv_sload`, `minv_alu`, `minv_lload`,
`minv_lstore`) over the nine instructions: the region reaches its exit with the wave
`bodyExit s M` and the bytes `add3Mem M s` (each EXEC lane writes the four bytes of `sumHw M s l`
at `bufPtr M s 0 l`). The loads read the entry bytes `M`: no store comes before them.

* `argPtr M s i`: the kernarg pointer `i` (`d`, `a`, `b`, `c`), the 64-bit word at
  `kernAddr s + 8 i`; `bufPtr M s i l = argPtr M s i + sext(v0[l]) * 4`.
* `sumHw M s l`: the value of `v_add3_u32 v1, v2, v1, v3` on lane `l`, in the hardware's operand
  order `b + a + c` (`sumHw_eq`); `sumHw_eq_abc`: the same in the order `a + b + c`.
* `body_reach_ids`: the corollary for `v0[l] = l` and all 32 lanes in EXEC.
-/

set_option maxRecDepth 100000

namespace RjLLVM.Add3Kernel

open RjIsa RjIsa.Machine RjIsa.Exec RjIsa.Mem RjIsa.Logic RjIsa.Logic.Cdna5 RjIsa.Logic.Examples.Cdna5
  RjIsa.Logic.Cdna5.Auto
open RjIsa.Logic.Cdna5.MemLift hiding cfg
open RjIsa.Verify.MachineMem (DataOk)
open RjLLVM.ISA
open RjIsa.Logic.Cdna5.Lift

attribute [local instance high] RjLLVM.ISA.fillRegs
set_option hygiene false in
local notation "cfg" => @WaveConfig.gfx1250R RjLLVM.ISA.fillRegs

variable {inp : Inputs}

/-! ## The program -/

/-- The wait target of `s_wait_kmcnt 0`. -/
abbrev kmWait : WaitTarget := Glue.Cdna5.ScalarCtrl.waitTarget 175 0
/-- The wait target of `s_wait_loadcnt 0`. -/
abbrev lcWait : WaitTarget := Glue.Cdna5.ScalarCtrl.waitTarget 171 0

/-! ## The values -/

/-- The scalar load's address: `s[0:1]` with the low two bits cleared (`Fill.kernAddr_eq`). -/
abbrev kernAddr (s : WaveState cfg) : BitVec 64 := RjLLVM.Fill.kernAddr s

/-- Kernel argument `i`: the 64-bit little-endian pointer at `kernAddr s + 8 i` (`d`, `a`, `b`,
`c` for `i = 0, 1, 2, 3`). -/
def argPtr (M : Bytes) (s : WaveState cfg) (i : Nat) : BitVec 64 :=
  pack (wordOf M ((kernAddr s).toNat + 8 * i + 4)) (wordOf M ((kernAddr s).toNat + 8 * i))

/-- The address of lane `l` in buffer `i`: `argPtr M s i + sext(v0[l]) * 4` (64-bit). -/
def bufPtr (M : Bytes) (s : WaveState cfg) (i : Nat) (l : Nat) : BitVec 64 :=
  argPtr M s i + (s.readCell (.vgpr 0 l)).signExtend 64 * BitVec.ofNat 64 4

/-- `bufPtr` as a number. -/
def bufAddr (M : Bytes) (s : WaveState cfg) (i : Nat) (l : Nat) : Nat := (bufPtr M s i l).toNat

/-- The dword of lane `l` of input buffer `i`. -/
def inWord (M : Bytes) (s : WaveState cfg) (i l : Nat) : BitVec 32 := wordOf M (bufAddr M s i l)

/-- The value lane `l` stores, in the operand order of `v_add3_u32 v1, v2, v1, v3`: the `b` dword
plus the `a` dword plus the `c` dword. -/
def sumHw (M : Bytes) (s : WaveState cfg) (l : Nat) : BitVec 32 :=
  lane_add3_u32 (inWord M s 2 l) (inWord M s 1 l) (inWord M s 3 l)

/-- **The hardware's order of the sum**: `v_add3_u32 v1, v2, v1, v3` adds `b + a + c`. -/
theorem sumHw_eq (M : Bytes) (s : WaveState cfg) (l : Nat) :
    sumHw M s l = inWord M s 2 l + inWord M s 1 l + inWord M s 3 l :=
  lane_add3_u32_eq _ _ _

/-- The same sum in the order of the source, `a + b + c` (32-bit addition commutes). -/
theorem sumHw_eq_abc (M : Bytes) (s : WaveState cfg) (l : Nat) :
    sumHw M s l = inWord M s 1 l + inWord M s 2 l + inWord M s 3 l := by
  rw [sumHw_eq, BitVec.add_comm (inWord M s 2 l) (inWord M s 1 l)]

/-- The bytes after the body: each EXEC lane in ascending order writes the four bytes of its sum
at its output address. -/
def add3Mem (M : Bytes) (s : WaveState cfg) : Bytes :=
  lstoreMem M (execOf s) (bufAddr M s 0) 4 fun l j => RjLLVM.Fill.dwordByte (sumHw M s l) j

/-! ## The intermediate states -/

/-- After `s_load_b256 s[4:11]`. -/
def st1 (s : WaveState cfg) (M : Bytes) : WaveState cfg := issuePost s (loadW M 4 8 (kernAddr s)) 2
/-- After `s_wait_kmcnt 0`. -/
def st2 (s : WaveState cfg) (M : Bytes) : WaveState cfg := postW (st1 s M) [] 1 (some kmWait)
/-- After `s_clause 2`. -/
def st3 (s : WaveState cfg) (M : Bytes) : WaveState cfg := postW (st2 s M) [] 1 none
/-- After the load of `v1` (buffer `a`). -/
def st4 (s : WaveState cfg) (M : Bytes) : WaveState cfg :=
  issuePost (st3 s M) (lloadW M (execOf (st3 s M)) (laneAddrs (st3 s M) 6 0 4 0) 1) 3
/-- After the load of `v2` (buffer `b`). -/
def st5 (s : WaveState cfg) (M : Bytes) : WaveState cfg :=
  issuePost (st4 s M) (lloadW M (execOf (st4 s M)) (laneAddrs (st4 s M) 8 0 4 0) 2) 3
/-- After the load of `v3` (buffer `c`). -/
def st6 (s : WaveState cfg) (M : Bytes) : WaveState cfg :=
  issuePost (st5 s M) (lloadW M (execOf (st5 s M)) (laneAddrs (st5 s M) 10 0 4 0) 3) 3
/-- After `s_wait_loadcnt 0`. -/
def st7 (s : WaveState cfg) (M : Bytes) : WaveState cfg := postW (st6 s M) [] 1 (some lcWait)
/-- After `v_add3_u32 v1, v2, v1, v3`. -/
def st8 (s : WaveState cfg) (M : Bytes) : WaveState cfg :=
  postW (st7 s M) (wTernary 1 lane_add3_u32 (.vgpr 2) (.vgpr 1) (.vgpr 3) (st7 s M)) 2 none
/-- The exit wave: after the store. -/
def bodyExit (s : WaveState cfg) (M : Bytes) : WaveState cfg := issuePost (st8 s M) [] 3

/-! ## Cells -/

theorem cellAfter_loadW_sgpr (f : Bytes) (D : Nat) (A : BitVec 64) (j : Nat) (v : BitVec 32) :
    ∀ cnt, cellAfter (.sgpr j) (loadW f D cnt A) v =
      if D ≤ j ∧ j < D + cnt ∧ (Cell.sgpr j).InBounds cfg then wordOf f (A.toNat + 4 * (j - D))
      else v
  | 0 => by
    simp only [loadW, List.range_zero, List.map_nil, cellAfter_nil]
    rw [ite_eq_right (by omega)]
  | cnt + 1 => by
    have e : loadW f D (cnt + 1) A = loadW f D cnt A ++
        [Operand.Write.word (.sgpr (D + cnt)) (wordOf f (A.toNat + 4 * cnt))] := by
      simp [loadW, List.range_succ]
    rw [e, cellAfter_append, cellAfter_loadW_sgpr f D A j v cnt, cellAfter_cons_word,
      cellAfter_nil]
    by_cases hj : j = D + cnt
    · subst hj
      by_cases hb : (Cell.sgpr (D + cnt)).InBounds cfg
      · rw [ite_eq_left ⟨rfl, hb⟩, ite_eq_left ⟨by omega, by omega, hb⟩]
        congr 2
        omega
      · rw [ite_eq_right (fun h => hb h.2), ite_eq_right (fun h => hb h.2.2),
          ite_eq_right (fun h => hb h.2.2)]
    · have hne : ¬ (Cell.sgpr (D + cnt) = Cell.sgpr j ∧ (Cell.sgpr j).InBounds cfg) := by
        rintro ⟨h, -⟩
        exact hj (Cell.sgpr.inj h).symm
      rw [ite_eq_right hne]
      by_cases h : D ≤ j ∧ j < D + cnt ∧ (Cell.sgpr j).InBounds cfg
      · rw [ite_eq_left h, ite_eq_left ⟨h.1, by omega, h.2.2⟩]
      · rw [ite_eq_right h, ite_eq_right (fun h' => h ⟨h'.1, by omega, h'.2.2⟩)]

theorem sgpr_inb {i : Nat} (hi : i < 128) : (Cell.sgpr i).InBounds cfg := by
  show i < 128
  exact hi

theorem st2_sgpr (s : WaveState cfg) (M : Bytes) {i : Nat} (hi : 4 ≤ i ∧ i < 12) :
    (st2 s M).readCell (.sgpr i) = wordOf M ((kernAddr s).toNat + 4 * (i - 4)) := by
  unfold st2 st1
  rw [RjLLVM.Fill.readCell_postW_eq' _ _ _ _ (by simp) (by simp),
    readCell_issuePost_eq _ _ _ (by simp) (by simp), cellAfter_nil, cellAfter_loadW_sgpr,
    ite_eq_left ⟨hi.1, by omega, sgpr_inb (by omega)⟩]

/-! ### EXEC -/

theorem plainW_lloadW {g : Bytes} {E : BitVec 64} {a : Nat → Nat} {D : Nat} (hD : D < 1024) :
    PlainW (lloadW g E a D) :=
  plainW_vWrites_range hD _ _

theorem execOf_st3 (s : WaveState cfg) (M : Bytes) : execOf (st3 s M) = execOf s := by
  unfold st3 st2 st1
  rw [RjLLVM.Fill.execOf_postW' _ _ _ (fun _ h => by cases h),
    RjLLVM.Fill.execOf_postW' _ _ _ (fun _ h => by cases h),
    execOf_post' _ (plainW_loadW M _ (fun i hi => sgpr_inb (by omega)))]

theorem execOf_st4 (s : WaveState cfg) (M : Bytes) : execOf (st4 s M) = execOf s := by
  unfold st4
  rw [execOf_post' _ (plainW_lloadW (by decide)), execOf_st3]

theorem execOf_st5 (s : WaveState cfg) (M : Bytes) : execOf (st5 s M) = execOf s := by
  unfold st5
  rw [execOf_post' _ (plainW_lloadW (by decide)), execOf_st4]

theorem execOf_st6 (s : WaveState cfg) (M : Bytes) : execOf (st6 s M) = execOf s := by
  unfold st6
  rw [execOf_post' _ (plainW_lloadW (by decide)), execOf_st5]

theorem execOf_st7 (s : WaveState cfg) (M : Bytes) : execOf (st7 s M) = execOf s := by
  unfold st7
  rw [RjLLVM.Fill.execOf_postW' _ _ _ (fun _ h => by cases h), execOf_st6]

theorem execOf_st8 (s : WaveState cfg) (M : Bytes) : execOf (st8 s M) = execOf s := by
  unfold st8
  rw [RjLLVM.Fill.execOf_postW' _ _ _ (plain_wTernary (by decide) _ _ _ _ _), execOf_st7]

theorem execOf_bodyExit (s : WaveState cfg) (M : Bytes) : execOf (bodyExit s M) = execOf s := by
  unfold bodyExit
  rw [execOf_post' _ (fun _ h => by cases h), execOf_st8]

/-! ### SGPRs -/

theorem cell_postW (t : WaveState cfg) (ws : List Operand.Write) (n : Nat) (g : Option WaitTarget)
    {x : Cell} (h1 : x ≠ .pcLo) (h2 : x ≠ .pcHi) :
    (postW t ws n g).readCell x = cellAfter x ws (t.readCell x) :=
  RjLLVM.Fill.readCell_postW_eq' t ws n g h1 h2

theorem st3_sgpr (s : WaveState cfg) (M : Bytes) {i : Nat} (hi : 4 ≤ i ∧ i < 12) :
    (st3 s M).readCell (.sgpr i) = wordOf M ((kernAddr s).toNat + 4 * (i - 4)) := by
  unfold st3
  rw [cell_postW _ _ _ _ (by simp) (by simp), cellAfter_nil, st2_sgpr s M hi]

theorem st4_sgpr (s : WaveState cfg) (M : Bytes) {i : Nat} (hi : 4 ≤ i ∧ i < 12) :
    (st4 s M).readCell (.sgpr i) = wordOf M ((kernAddr s).toNat + 4 * (i - 4)) := by
  unfold st4
  rw [readCell_issuePost_eq _ _ _ (by simp) (by simp), lloadW,
    cellAfter_vWrites_other _ _ _ (by simp), st3_sgpr s M hi]

theorem st5_sgpr (s : WaveState cfg) (M : Bytes) {i : Nat} (hi : 4 ≤ i ∧ i < 12) :
    (st5 s M).readCell (.sgpr i) = wordOf M ((kernAddr s).toNat + 4 * (i - 4)) := by
  unfold st5
  rw [readCell_issuePost_eq _ _ _ (by simp) (by simp), lloadW,
    cellAfter_vWrites_other _ _ _ (by simp), st4_sgpr s M hi]

theorem st6_sgpr (s : WaveState cfg) (M : Bytes) {i : Nat} (hi : 4 ≤ i ∧ i < 12) :
    (st6 s M).readCell (.sgpr i) = wordOf M ((kernAddr s).toNat + 4 * (i - 4)) := by
  unfold st6
  rw [readCell_issuePost_eq _ _ _ (by simp) (by simp), lloadW,
    cellAfter_vWrites_other _ _ _ (by simp), st5_sgpr s M hi]

theorem st8_sgpr (s : WaveState cfg) (M : Bytes) {i : Nat} (hi : 4 ≤ i ∧ i < 12) :
    (st8 s M).readCell (.sgpr i) = wordOf M ((kernAddr s).toNat + 4 * (i - 4)) := by
  unfold st8 st7
  rw [cell_postW _ _ _ _ (by simp) (by simp), wTernary, cellAfter_vWrites_other _ _ _ (by simp),
    cell_postW _ _ _ _ (by simp) (by simp), cellAfter_nil, st6_sgpr s M hi]

/-! ### VGPRs -/

theorem st3_vgpr (s : WaveState cfg) (M : Bytes) (r l : Nat) :
    (st3 s M).readCell (.vgpr r l) = s.readCell (.vgpr r l) := by
  unfold st3 st2 st1
  rw [cell_postW _ _ _ _ (by simp) (by simp), cellAfter_nil,
    cell_postW _ _ _ _ (by simp) (by simp), cellAfter_nil,
    readCell_issuePost_eq _ _ _ (by simp) (by simp)]
  generalize 8 = cnt
  induction cnt with
  | zero => rfl
  | succ n ih =>
    have e : loadW M 4 (n + 1) (kernAddr s) = loadW M 4 n (kernAddr s) ++
        [Operand.Write.word (.sgpr (4 + n)) (wordOf M ((kernAddr s).toNat + 4 * n))] := by
      simp [loadW, List.range_succ]
    rw [e, cellAfter_append, ih]
    simp

theorem st4_vgpr (s : WaveState cfg) (M : Bytes) (r l : Nat) :
    (st4 s M).readCell (.vgpr r l) =
      if r = 1 ∧ l < 32 ∧ (execOf s).getLsbD l = true then
        wordOf M (laneAddrs (st3 s M) 6 0 4 0 l)
      else s.readCell (.vgpr r l) := by
  unfold st4
  rw [readCell_issuePost_eq _ _ _ (by simp) (by simp), lloadW,
    cellAfter_vWrites_range _ _ _ _ _ (by decide), execOf_st3, st3_vgpr]
  by_cases h : r = 1 ∧ l < 32 ∧ (execOf s).getLsbD l = true
  · rw [ite_eq_left ⟨h.1.symm, h.2⟩, ite_eq_left h]
  · rw [ite_eq_right (fun h' => h ⟨h'.1.symm, h'.2⟩), ite_eq_right h]

theorem st5_vgpr (s : WaveState cfg) (M : Bytes) (r l : Nat) :
    (st5 s M).readCell (.vgpr r l) =
      if r = 2 ∧ l < 32 ∧ (execOf s).getLsbD l = true then
        wordOf M (laneAddrs (st4 s M) 8 0 4 0 l)
      else (st4 s M).readCell (.vgpr r l) := by
  unfold st5
  rw [readCell_issuePost_eq _ _ _ (by simp) (by simp), lloadW,
    cellAfter_vWrites_range _ _ _ _ _ (by decide), execOf_st4]
  by_cases h : r = 2 ∧ l < 32 ∧ (execOf s).getLsbD l = true
  · rw [ite_eq_left ⟨h.1.symm, h.2⟩, ite_eq_left h]
  · rw [ite_eq_right (fun h' => h ⟨h'.1.symm, h'.2⟩), ite_eq_right h]

theorem st6_vgpr (s : WaveState cfg) (M : Bytes) (r l : Nat) :
    (st6 s M).readCell (.vgpr r l) =
      if r = 3 ∧ l < 32 ∧ (execOf s).getLsbD l = true then
        wordOf M (laneAddrs (st5 s M) 10 0 4 0 l)
      else (st5 s M).readCell (.vgpr r l) := by
  unfold st6
  rw [readCell_issuePost_eq _ _ _ (by simp) (by simp), lloadW,
    cellAfter_vWrites_range _ _ _ _ _ (by decide), execOf_st5]
  by_cases h : r = 3 ∧ l < 32 ∧ (execOf s).getLsbD l = true
  · rw [ite_eq_left ⟨h.1.symm, h.2⟩, ite_eq_left h]
  · rw [ite_eq_right (fun h' => h ⟨h'.1.symm, h'.2⟩), ite_eq_right h]

theorem st7_vgpr (s : WaveState cfg) (M : Bytes) (r l : Nat) :
    (st7 s M).readCell (.vgpr r l) = (st6 s M).readCell (.vgpr r l) := by
  unfold st7
  rw [cell_postW _ _ _ _ (by simp) (by simp), cellAfter_nil]

theorem st8_vgpr (s : WaveState cfg) (M : Bytes) (r l : Nat) :
    (st8 s M).readCell (.vgpr r l) =
      if r = 1 ∧ l < 32 ∧ (execOf s).getLsbD l = true then
        lane_add3_u32 ((st7 s M).readCell (.vgpr 2 l)) ((st7 s M).readCell (.vgpr 1 l))
          ((st7 s M).readCell (.vgpr 3 l))
      else (st7 s M).readCell (.vgpr r l) := by
  unfold st8
  rw [cell_postW _ _ _ _ (by simp) (by simp), wTernary,
    cellAfter_vWrites_range _ _ _ _ _ (by decide), execOf_st7]
  by_cases h : r = 1 ∧ l < 32 ∧ (execOf s).getLsbD l = true
  · rw [ite_eq_left ⟨h.1.symm, h.2⟩, ite_eq_left h]
    rfl
  · rw [ite_eq_right (fun h' => h ⟨h'.1.symm, h'.2⟩), ite_eq_right h]

theorem v0_st (s : WaveState cfg) (M : Bytes) (l : Nat) :
    (st3 s M).readCell (.vgpr 0 l) = s.readCell (.vgpr 0 l) ∧
    (st4 s M).readCell (.vgpr 0 l) = s.readCell (.vgpr 0 l) ∧
    (st5 s M).readCell (.vgpr 0 l) = s.readCell (.vgpr 0 l) ∧
    (st8 s M).readCell (.vgpr 0 l) = s.readCell (.vgpr 0 l) := by
  have h3 := st3_vgpr s M 0 l
  have h4 : (st4 s M).readCell (.vgpr 0 l) = s.readCell (.vgpr 0 l) := by
    rw [st4_vgpr]; simp
  have h5 : (st5 s M).readCell (.vgpr 0 l) = s.readCell (.vgpr 0 l) := by
    rw [st5_vgpr, h4]; simp
  refine ⟨h3, h4, h5, ?_⟩
  simp [st8_vgpr, st7_vgpr, st6_vgpr, h5]

/-! ### Lane addresses -/

theorem laneAddrs_eq {t s : WaveState cfg} {M : Bytes} (i : Nat) (hi : i < 4)
    (hsg : ∀ j, 4 ≤ j ∧ j < 12 → t.readCell (.sgpr j) = wordOf M ((kernAddr s).toNat + 4 * (j - 4)))
    (hv : ∀ l, t.readCell (.vgpr 0 l) = s.readCell (.vgpr 0 l)) :
    laneAddrs t (4 + 2 * i) 0 4 0 = bufAddr M s i := by
  funext l
  simp only [laneAddrs, laneAddr, bufAddr, bufPtr, argPtr, hv]
  rw [hsg (4 + 2 * i + 1) (by omega), hsg (4 + 2 * i) (by omega)]
  have e1 : (kernAddr s).toNat + 4 * (4 + 2 * i + 1 - 4) = (kernAddr s).toNat + 8 * i + 4 := by
    omega
  have e2 : (kernAddr s).toNat + 4 * (4 + 2 * i - 4) = (kernAddr s).toNat + 8 * i := by omega
  rw [e1, e2]; exact congrArg BitVec.toNat (BitVec.add_zero _)

theorem laneAddrs_st3 (s : WaveState cfg) (M : Bytes) :
    laneAddrs (st3 s M) 6 0 4 0 = bufAddr M s 1 :=
  laneAddrs_eq 1 (by decide) (fun _ hj => st3_sgpr s M hj) (fun l => (v0_st s M l).1)

theorem laneAddrs_st4 (s : WaveState cfg) (M : Bytes) :
    laneAddrs (st4 s M) 8 0 4 0 = bufAddr M s 2 :=
  laneAddrs_eq 2 (by decide) (fun _ hj => st4_sgpr s M hj) (fun l => (v0_st s M l).2.1)

theorem laneAddrs_st5 (s : WaveState cfg) (M : Bytes) :
    laneAddrs (st5 s M) 10 0 4 0 = bufAddr M s 3 :=
  laneAddrs_eq 3 (by decide) (fun _ hj => st5_sgpr s M hj) (fun l => (v0_st s M l).2.2.1)

theorem laneAddrs_st8 (s : WaveState cfg) (M : Bytes) :
    laneAddrs (st8 s M) 4 0 4 0 = bufAddr M s 0 :=
  laneAddrs_eq 0 (by decide) (fun _ hj => st8_sgpr s M hj) (fun l => (v0_st s M l).2.2.2)

theorem laneAddr_toNat (t : WaveState cfg) (S V sc : Nat) (ioff : BitVec 64) (l : Nat) :
    (laneAddr t S V sc ioff l).toNat = laneAddrs t S V sc ioff l := rfl

/-! ### The sum -/

/-- `v1` after `v_add3_u32`, on an EXEC lane: the sum `sumHw`. -/
theorem st8_v1 (s : WaveState cfg) (M : Bytes) {l : Nat} (hl : l < 32)
    (he : (execOf s).getLsbD l = true) :
    (st8 s M).readCell (.vgpr 1 l) = sumHw M s l := by
  rw [st8_vgpr, ite_eq_left ⟨rfl, hl, he⟩, st7_vgpr, st7_vgpr, st7_vgpr]
  simp only [st6_vgpr, st5_vgpr, st4_vgpr, hl, he, and_self, and_true,
    show (1 : Nat) ≠ 3 from by decide, show (2 : Nat) ≠ 3 from by decide,
    show (1 : Nat) ≠ 2 from by decide, ↓reduceIte]
  rw [laneAddrs_st3, laneAddrs_st4, laneAddrs_st5]
  rfl

theorem laneAddr_eq_bufPtr {t s : WaveState cfg} {M : Bytes} {S i : Nat}
    (h : laneAddrs t S 0 4 0 = bufAddr M s i) (l : Nat) :
    laneAddr t S 0 4 0 l = bufPtr M s i l :=
  BitVec.eq_of_toNat_eq (congrFun h l)

/-! ## The bytes of the store -/

theorem lstore_mem (s : WaveState cfg) (M : Bytes) :
    lstoreMem M (execOf (st8 s M)) (laneAddrs (st8 s M) 4 0 4 0) (4 * 1) (laneByte (st8 s M) 1) =
      add3Mem M s := by
  rw [execOf_st8, laneAddrs_st8]
  refine lstoreMem_congr fun l hl he j hj => ?_
  have e1 : 1 + j / 4 = 1 := by omega
  have e2 : j % 4 = j := Nat.mod_eq_of_lt hj
  simp only [laneByte, e1, e2, st8_v1 s M hl he, RjLLVM.Fill.dwordByte]

/-! ## The run -/

/-- **The machine run of the body region** (`bodyCode` at any `b`). From the run invariant at `b`
(wave `s`, bytes `M`), with the entry counters `w0` satisfying both waits and leaving room for
one scalar load, three vector loads and one store, the 32 kernarg bytes readable, every EXEC
lane's 4-byte reads at `bufPtr M s i l` (`i = 1, 2, 3`) and 4-byte write at `bufPtr M s 0 l`
completing, and the EXEC lanes' addresses ascending in each buffer, the region reaches its exit
`u`, where the run invariant holds with the wave `bodyExit s M` and the bytes `add3Mem M s`.

The three loads read the entry bytes `M`: the store is the last memory instruction. -/
theorem body_reach (hrel : ∀ k, inp.releases k = []) {b : BitVec 64} {w0 : WaitCounters}
    {L : Layout} (Pr : Isa.cdna5.State cfg → Prop) {st : Isa.cdna5.State cfg} {s : WaveState cfg}
    {M : Bytes} (hJ : MInv inp b bodyCode w0 L st s M) (hpc : s.pc = b)
    (hroom : w0.kmcnt.toNat < 30 ∧ w0.lgkmcnt.toNat < 62 ∧ w0.vmcnt.toNat < 63 ∧
      w0.vscnt.toNat < 63)
    (hwk : kmWait.satisfied w0 = true) (hwl : lcWait.satisfied w0 = true)
    (hload : AccessOk L ⟨.read, kernAddr s, 32⟩)
    (hin : ∀ i, 1 ≤ i → i < 4 → ∀ l < 32, (execOf s).getLsbD l = true →
      AccessOk L ⟨.read, bufPtr M s i l, 4⟩)
    (hout : ∀ l < 32, (execOf s).getLsbD l = true → AccessOk L ⟨.write, bufPtr M s 0 l, 4⟩)
    (hasc : ∀ i < 4, LaneAsc (execOf s) (bufAddr M s i) 4) :
    ∃ u, Reach ((mregion b bodyCode.size Pr).sys (mmachine cfg Table.forms5 inp))
        ((mregion b bodyCode.size Pr).exitTest (mmachine cfg Table.forms5 inp)) st (.exit u) ∧
      MInv inp b bodyCode w0 L u (bodyExit s M) (add3Mem M s) := by
  have hs : bodyCode.size < 2 ^ 32 := by decide
  have p0 : s.pc = b + BitVec.ofNat 64 (4 * 0) := by rw [hpc]; exact (BitVec.add_zero b).symm
  obtain ⟨u1, e1, J1⟩ := minv_sload hrel ⟨hroom.1, hroom.2.1⟩ (bodyLoadK b) hload hJ p0
  have J1 : MInv inp b bodyCode w0 L u1 (st1 s M) M := J1
  have p1 : (st1 s M).pc = b + BitVec.ofNat 64 (4 * 2) := post_pc b _ 2 p0
  obtain ⟨u2, e2, J2⟩ := minv_alu hrel (bodyWaitK b) (by simp [hwk]) J1 p1
  have J2 : MInv inp b bodyCode w0 L u2 (st2 s M) M := J2
  have p2 : (st2 s M).pc = b + BitVec.ofNat 64 (4 * 3) := pc_postW b _ 1 _ p1
  obtain ⟨u3, e3, J3⟩ := minv_alu hrel (bodyClause b).w rfl J2 p2
  have J3 : MInv inp b bodyCode w0 L u3 (st3 s M) M := J3
  have p3 : (st3 s M).pc = b + BitVec.ofNat 64 (4 * 4) := pc_postW b _ 1 _ p2
  obtain ⟨u4, e4, J4⟩ := minv_lload hrel hroom.2.2.1 (bodyLoadA b)
    (by rw [execOf_st3, laneAddrs_st3]; exact hasc 1 (by decide))
    (fun l hl he => by
      rw [laneAddr_eq_bufPtr (laneAddrs_st3 s M)]
      exact hin 1 (by decide) (by decide) l hl (by rw [← execOf_st3 s M]; exact he)) J3 p3
  have J4 : MInv inp b bodyCode w0 L u4 (st4 s M) M := J4
  have p4 : (st4 s M).pc = b + BitVec.ofNat 64 (4 * 7) := post_pc b _ 3 p3
  obtain ⟨u5, e5, J5⟩ := minv_lload hrel hroom.2.2.1 (bodyLoadB b)
    (by rw [execOf_st4, laneAddrs_st4]; exact hasc 2 (by decide))
    (fun l hl he => by
      rw [laneAddr_eq_bufPtr (laneAddrs_st4 s M)]
      exact hin 2 (by decide) (by decide) l hl (by rw [← execOf_st4 s M]; exact he)) J4 p4
  have J5 : MInv inp b bodyCode w0 L u5 (st5 s M) M := J5
  have p5 : (st5 s M).pc = b + BitVec.ofNat 64 (4 * 10) := post_pc b _ 3 p4
  obtain ⟨u6, e6, J6⟩ := minv_lload hrel hroom.2.2.1 (bodyLoadC b)
    (by rw [execOf_st5, laneAddrs_st5]; exact hasc 3 (by decide))
    (fun l hl he => by
      rw [laneAddr_eq_bufPtr (laneAddrs_st5 s M)]
      exact hin 3 (by decide) (by decide) l hl (by rw [← execOf_st5 s M]; exact he)) J5 p5
  have J6 : MInv inp b bodyCode w0 L u6 (st6 s M) M := J6
  have p6 : (st6 s M).pc = b + BitVec.ofNat 64 (4 * 13) := post_pc b _ 3 p5
  obtain ⟨u7, e7, J7⟩ := minv_alu hrel (bodyWaitL b) (by simp [hwl]) J6 p6
  have J7 : MInv inp b bodyCode w0 L u7 (st7 s M) M := J7
  have p7 : (st7 s M).pc = b + BitVec.ofNat 64 (4 * 14) := pc_postW b _ 1 _ p6
  obtain ⟨u8, e8, J8⟩ := minv_alu hrel (bodyAdd3 b).w rfl J7 p7
  have J8 : MInv inp b bodyCode w0 L u8 (st8 s M) M := J8
  have p8 : (st8 s M).pc = b + BitVec.ofNat 64 (4 * 16) := pc_postW b _ 2 _ p7
  obtain ⟨u9, e9, J9⟩ := minv_lstore hrel hroom.2.2.2 (bodyStore b)
    (by rw [execOf_st8, laneAddrs_st8]; exact hasc 0 (by decide))
    (fun l hl he => by
      rw [laneAddr_eq_bufPtr (laneAddrs_st8 s M)]
      exact hout l hl (by rw [← execOf_st8 s M]; exact he)) J8 p8
  rw [lstore_mem] at J9
  have J9 : MInv inp b bodyCode w0 L u9 (bodyExit s M) (add3Mem M s) := J9
  have p9 : (bodyExit s M).pc = b + BitVec.ofNat 64 (4 * bodyCode.size) := post_pc b _ 3 p8
  refine ⟨u9, ?_, J9⟩
  exact reach_step hJ p0 (by decide) hs e1 <| reach_step J1 p1 (by decide) hs e2 <|
    reach_step J2 p2 (by decide) hs e3 <| reach_step J3 p3 (by decide) hs e4 <|
    reach_step J4 p4 (by decide) hs e5 <| reach_step J5 p5 (by decide) hs e6 <|
    reach_step J6 p6 (by decide) hs e7 <| reach_step J7 p7 (by decide) hs e8 <|
    reach_step J8 p8 (by decide) hs e9 <| reach_end J9 p9 hs

/-! ## Lane ids in `v0` -/

/-- With `v0[l] = l`, lane `l`'s address in buffer `i` is `argPtr M s i + 4 l` (no wrap below
`2^64`). -/
theorem bufAddr_ids {M : Bytes} {s : WaveState cfg}
    (hv : ∀ l < 32, s.readCell (.vgpr 0 l) = BitVec.ofNat 32 l) {i : Nat}
    (hA : (argPtr M s i).toNat + 128 ≤ 2 ^ 64) {l : Nat} (hl : l < 32) :
    bufAddr M s i l = (argPtr M s i).toNat + 4 * l := by
  simp only [bufAddr, bufPtr, hv l hl, RjLLVM.Fill.signExtend_ofNat_lt hl, BitVec.toNat_add,
    BitVec.toNat_mul, BitVec.toNat_ofNat]
  have e1 : l % 2 ^ 64 = l := Nat.mod_eq_of_lt (by omega)
  have e2 : 4 % 2 ^ 64 = 4 := rfl
  rw [e1, e2, Nat.mod_eq_of_lt (show l * 4 < 2 ^ 64 by omega), Nat.mod_eq_of_lt (by omega)]
  omega

theorem laneAsc_ids {M : Bytes} {s : WaveState cfg}
    (hv : ∀ l < 32, s.readCell (.vgpr 0 l) = BitVec.ofNat 32 l) {i : Nat}
    (hA : (argPtr M s i).toNat + 128 ≤ 2 ^ 64) : LaneAsc (execOf s) (bufAddr M s i) 4 := by
  intro p l hpl hl _ _
  rw [bufAddr_ids hv hA (by omega), bufAddr_ids hv hA hl]
  omega

/-- With `v0[l] = l`, lane `l`'s dword of input buffer `i` is the dword at `argPtr M s i + 4 l`. -/
theorem inWord_ids {M : Bytes} {s : WaveState cfg}
    (hv : ∀ l < 32, s.readCell (.vgpr 0 l) = BitVec.ofNat 32 l) {i : Nat}
    (hA : (argPtr M s i).toNat + 128 ≤ 2 ^ 64) {l : Nat} (hl : l < 32) :
    inWord M s i l = wordOf M ((argPtr M s i).toNat + 4 * l) := by
  rw [inWord, bufAddr_ids hv hA hl]

theorem accessOk_ids {M : Bytes} {s : WaveState cfg} {L : Layout} {k : AccessKind}
    (hv : ∀ l < 32, s.readCell (.vgpr 0 l) = BitVec.ofNat 32 l) {i : Nat}
    (hA : (argPtr M s i).toNat + 128 ≤ 2 ^ 64)
    (hd : ∀ x < 128, DataOk L k ((argPtr M s i).toNat + x)) {l : Nat} (hl : l < 32) :
    AccessOk L ⟨k, bufPtr M s i l, 4⟩ := by
  have e : (bufPtr M s i l).toNat = (argPtr M s i).toNat + 4 * l := bufAddr_ids hv hA hl
  refine ⟨?_, fun x (hx : x < 4) => ?_⟩
  · show (bufPtr M s i l).toNat + 4 ≤ 2 ^ 64
    omega
  · show DataOk L k ((bufPtr M s i l).toNat + x)
    rw [e, Nat.add_assoc]
    exact hd _ (by omega)

/-- **The body with lane ids in `v0` and a full EXEC.** With `v0[l] = l`, the 32 lanes in EXEC,
the 128 bytes at each of the four pointers below `2^64`, readable data at the inputs
(`i = 1, 2, 3`) and writable data at the output (`i = 0`), the region reaches its exit `u` (run
invariant as in `body_reach`), where byte `j` of each slot `l < 32` at `argPtr M s 0 + 4 l` is
byte `j` of `sumHw M s l`, the hardware's sum of the three input dwords at
`argPtr M s i + 4 l`, and every byte outside `[argPtr M s 0, argPtr M s 0 + 128)` keeps its
value. -/
theorem body_reach_ids (hrel : ∀ k, inp.releases k = []) {b : BitVec 64} {w0 : WaitCounters}
    {L : Layout} (Pr : Isa.cdna5.State cfg → Prop) {st : Isa.cdna5.State cfg} {s : WaveState cfg}
    {M : Bytes} (hJ : MInv inp b bodyCode w0 L st s M) (hpc : s.pc = b)
    (hroom : w0.kmcnt.toNat < 30 ∧ w0.lgkmcnt.toNat < 62 ∧ w0.vmcnt.toNat < 63 ∧
      w0.vscnt.toNat < 63)
    (hwk : kmWait.satisfied w0 = true) (hwl : lcWait.satisfied w0 = true)
    (hload : AccessOk L ⟨.read, kernAddr s, 32⟩)
    (hv : ∀ l < 32, s.readCell (.vgpr 0 l) = BitVec.ofNat 32 l)
    (hex : ∀ l < 32, (execOf s).getLsbD l = true)
    (hA : ∀ i < 4, (argPtr M s i).toNat + 128 ≤ 2 ^ 64)
    (hin : ∀ i, 1 ≤ i → i < 4 → ∀ x < 128, DataOk L .read ((argPtr M s i).toNat + x))
    (hout : ∀ x < 128, DataOk L .write ((argPtr M s 0).toNat + x)) :
    ∃ u, Reach ((mregion b bodyCode.size Pr).sys (mmachine cfg Table.forms5 inp))
        ((mregion b bodyCode.size Pr).exitTest (mmachine cfg Table.forms5 inp)) st (.exit u) ∧
      MInv inp b bodyCode w0 L u (bodyExit s M) (add3Mem M s) ∧
      (∀ l < 32, ∀ j < 4,
        u.cu.mem.vm.mem.get ((argPtr M s 0).toNat + 4 * l + j) =
          RjLLVM.Fill.dwordByte (sumHw M s l) j) ∧
      (∀ x, x < (argPtr M s 0).toNat ∨ (argPtr M s 0).toNat + 128 ≤ x →
        u.cu.mem.vm.mem.get x = M x) := by
  obtain ⟨u, hu, hJ'⟩ := body_reach hrel Pr hJ hpc hroom hwk hwl hload
    (fun i h1 h2 l hl _ => accessOk_ids hv (hA i h2) (hin i h1 h2) hl)
    (fun l hl _ => accessOk_ids hv (hA 0 (by decide)) hout hl)
    (fun i hi => laneAsc_ids hv (hA i hi))
  refine ⟨u, hu, hJ', fun l hl j hj => ?_, fun x hx => ?_⟩
  · rw [hJ'.mem]
    have := lstoreMem_asc (laneAsc_ids hv (hA 0 (by decide))) hl (hex l hl) hj
      (byte := fun l j => RjLLVM.Fill.dwordByte (sumHw M s l) j) (M := M)
    rw [bufAddr_ids hv (hA 0 (by decide)) hl] at this
    exact this
  · rw [hJ'.mem]
    refine lstoreMem_out fun l hl _ hc => ?_
    rw [bufAddr_ids hv (hA 0 (by decide)) hl] at hc
    omega

end RjLLVM.Add3Kernel
