-- SPDX-License-Identifier: MIT
import RjLLVM.ISA.Add3Insts

set_option maxRecDepth 100000

namespace RjLLVM.Add3Kernel

open RjIsa RjIsa.Machine RjIsa.Exec RjIsa.Mem RjIsa.Logic RjIsa.Logic.Cdna5 RjIsa.Logic.Examples.Cdna5
  RjIsa.Logic.Cdna5.Auto
open RjIsa.Logic.Cdna5.MemLift hiding cfg
open RjIsa.Verify.MachineMem (DataOk)
open RjLLVM.ISA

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

/-- The address of lane `l` in buffer `i`: `argPtr M s i + sext(v0[l]) * 4` (64-bit), as a
number. -/
def bufAddr (M : Bytes) (s : WaveState cfg) (i : Nat) (l : Nat) : Nat :=
  (argPtr M s i + (s.readCell (.vgpr 0 l)).signExtend 64 * BitVec.ofNat 64 4).toNat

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
  simp only [laneAddrs, laneAddr, bufAddr, argPtr, hv]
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

end RjLLVM.Add3Kernel
