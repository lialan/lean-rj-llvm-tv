-- SPDX-License-Identifier: MIT
import RjLLVM.ISA.Add3O0Insts
import RjLLVM.ISA.Add3Body

/-!
# `add3_i32` at `-O0`: the machine run of the body region

`bodyCode` (the `-O0` body, `RjLLVM.Add3KernelO0.Code`) placed at any `b`. `u1` .. `u20`,
`bodyExit` are the waves after each instruction:

| State | After | Change |
|---|---|---|
| `u1` | `s_mov_b64 s[2:3], s[0:1]` | `s[2:3] := s[0:1]` |
| `u2`, `u4`, `u6`, `u8` | `s_load_b64 s[0:1], s[2:3], off` (`off` = 0, 8, 16, 24) | `s[0:1] :=` the 8 bytes at `kernAddr s + off` |
| `u3`, `u5`, `u7`, `u9`, `u15` | `s_wait_kmcnt 0` | wait target |
| `u10` | `s_load_b64 s[0:1], s[2:3], 0x0` | `s[0:1] :=` pointer `d` |
| `u11` | `s_load_b64 s[6:7], s[2:3], 0x8` | `s[6:7] :=` pointer `a` |
| `u12` | `s_load_b64 s[4:5], s[2:3], 0x10` | `s[4:5] :=` pointer `b` |
| `u13` | `s_wait_xcnt 0` | none |
| `u14` | `s_load_b64 s[2:3], s[2:3], 0x18` | `s[2:3] :=` pointer `c` |
| `u16` | `global_load_b32 v2, v0, s[6:7]` | `v2 :=` the `a` dword of the lane |
| `u17` | `global_load_b32 v1, v0, s[4:5]` | `v1 :=` the `b` dword |
| `u18` | `global_load_b32 v3, v0, s[2:3]` | `v3 :=` the `c` dword |
| `u19` | `s_wait_loadcnt 0` | wait target |
| `u20` | `v_add3_u32 v1, v1, v2, v3` | `v1 := b + a + c` |
| `bodyExit` | `global_store_b32 v0, v1, s[0:1]` | (the bytes) |

The state definitions use the addresses in closed form: `kA s off = kernAddr s + off` for the
scalar loads (the base `s[2:3]` holds `s[0:1]` of the entry wave until the last scalar load,
`sA_eq`), `bufAddr M s i` and `execOf s` for the vector loads. The first four loads into `s[0:1]`
are dead: the fifth overwrites `s[0:1]`.

`body_reach` chains the run-invariant steps of `RjIsa.Logic.Cdna5.Lift.LaneLoad` over the 21 instructions.
Its conclusion is the one of `RjLLVM.Add3Kernel.body_reach` (`-O3`) with the same bytes
`add3Mem M s`: the values `argPtr`, `bufPtr`, `bufAddr`, `inWord`, `sumHw`, `add3Mem` of
`RjLLVM.Add3Kernel` depend only on the entry wave and the entry bytes. The `-O0` code adds the
same three dwords in the same hardware order as the `-O3` code (`b + a + c`): `v_add3_u32 v1, v1,
v2, v3` with `v1 = b`, `v2 = a`, `v3 = c`. `body_reach_ids` is the corollary for `v0[l] = l` and
all 32 lanes in EXEC.
-/

set_option maxRecDepth 100000

namespace RjLLVM.Add3KernelO0

open RjIsa RjIsa.Machine RjIsa.Exec RjIsa.Mem RjIsa.Logic RjIsa.Logic.Cdna5 RjIsa.Logic.Examples.Cdna5
  RjIsa.Logic.Cdna5.Auto
open RjIsa.Logic.Cdna5.MemLift hiding cfg
open RjIsa.Verify.MachineMem (DataOk)
open RjLLVM.ISA
open RjIsa.Logic.Cdna5.Lift
open RjLLVM.Add3Kernel (kernAddr argPtr bufPtr bufAddr inWord sumHw add3Mem laneAddr_eq_bufPtr
  sgpr_inb bufAddr_ids laneAsc_ids accessOk_ids)

attribute [local instance high] RjLLVM.ISA.fillRegs
set_option hygiene false in
local notation "cfg" => @WaveConfig.gfx1250R RjLLVM.ISA.fillRegs

variable {inp : Inputs}

/-! ## Cells after the writes -/

theorem loadW_two (f : Bytes) (D : Nat) (A : BitVec 64) :
    loadW f D 2 A = [Operand.Write.word (.sgpr D) (wordOf f A.toNat),
      Operand.Write.word (.sgpr (D + 1)) (wordOf f (A.toNat + 4))] := by
  simp [loadW, List.range_succ]

/-- A cell after two SGPR word writes. -/
theorem cA_word2 (x : Cell) {D E : Nat} (hD : D < 128) (hE : E < 128) (hDE : D ≠ E)
    (a c v : BitVec 32) :
    cellAfter x [Operand.Write.word (.sgpr D) a, Operand.Write.word (.sgpr E) c] v =
      if x = .sgpr E then c else if x = .sgpr D then a else v := by
  rw [cellAfter_cons_word, cellAfter_cons_word, cellAfter_nil]
  by_cases h1 : x = .sgpr E
  · subst h1
    simp [sgpr_inb hE]
  · by_cases h2 : x = .sgpr D
    · subst h2
      have h1' : ¬ Cell.sgpr E = Cell.sgpr D := fun h => h1 h.symm
      simp [sgpr_inb hD, h1', hDE]
    · have h1' : ¬ Cell.sgpr E = x := fun h => h1 h.symm
      have h2' : ¬ Cell.sgpr D = x := fun h => h2 h.symm
      simp [h1, h2, h1', h2']

/-- A cell after a two-dword scalar load into `s[D:D+1]`. -/
theorem cA_load2 (x : Cell) (f : Bytes) {D : Nat} (hD : D + 1 < 128) (A : BitVec 64)
    (v : BitVec 32) :
    cellAfter x (loadW f D 2 A) v =
      if x = .sgpr (D + 1) then wordOf f (A.toNat + 4) else
        if x = .sgpr D then wordOf f A.toNat else v := by
  rw [loadW_two, cA_word2 x (by omega) hD (by omega)]

/-- A cell after `s_mov_b64 s[2:3], s[0:1]`. -/
theorem cA_movW (x : Cell) (t : WaveState cfg) (v : BitVec 32) :
    cellAfter x (movW t) v =
      if x = .sgpr 3 then t.readCell (.sgpr 1) else
        if x = .sgpr 2 then t.readCell (.sgpr 0) else v :=
  cA_word2 x (by decide) (by decide) (by decide) _ _ v

/-- A VGPR cell after a per-lane load into `v[D]`. -/
theorem cA_lload_v (r l : Nat) (g : Bytes) (E : BitVec 64) (a : Nat → Nat) {D : Nat}
    (hD : D < 1024) (v : BitVec 32) :
    cellAfter (.vgpr r l) (lloadW g E a D) v =
      if D = r ∧ l < 32 ∧ E.getLsbD l = true then wordOf g (a l) else v := by
  rw [lloadW, cellAfter_vWrites_range _ _ _ _ _ hD]

/-- A cell that is not a VGPR after a per-lane load. -/
theorem cA_lload_o (x : Cell) (hx : ∀ r l, x ≠ .vgpr r l) (g : Bytes) (E : BitVec 64)
    (a : Nat → Nat) (D : Nat) (v : BitVec 32) :
    cellAfter x (lloadW g E a D) v = v := by
  rw [lloadW, cellAfter_vWrites_other _ _ _ hx]

theorem rc_postW (t : WaveState cfg) (ws : List Operand.Write) (n : Nat) (g : Option WaitTarget)
    {x : Cell} (h1 : x ≠ .pcLo) (h2 : x ≠ .pcHi) :
    (postW t ws n g).readCell x = cellAfter x ws (t.readCell x) :=
  RjLLVM.Fill.readCell_postW_eq' t ws n g h1 h2

/-! ## The states -/

/-- The scalar load address `kernAddr s + off`. -/
abbrev kA (s : WaveState cfg) (off : Nat) : BitVec 64 := kernAddr s + BitVec.ofNat 64 off

/-- After `s_mov_b64 s[2:3], s[0:1]`. -/
def u1 (s : WaveState cfg) : WaveState cfg := postW s (movW s) 1 none
/-- After `s_load_b64 s[0:1], s[2:3], 0x0`. -/
def u2 (s : WaveState cfg) (M : Bytes) : WaveState cfg := issuePost (u1 s) (loadW M 0 2 (kA s 0)) 2
def u3 (s : WaveState cfg) (M : Bytes) : WaveState cfg := postW (u2 s M) [] 1 (some kmWait)
/-- After `s_load_b64 s[0:1], s[2:3], 0x8`. -/
def u4 (s : WaveState cfg) (M : Bytes) : WaveState cfg :=
  issuePost (u3 s M) (loadW M 0 2 (kA s 8)) 2
def u5 (s : WaveState cfg) (M : Bytes) : WaveState cfg := postW (u4 s M) [] 1 (some kmWait)
/-- After `s_load_b64 s[0:1], s[2:3], 0x10`. -/
def u6 (s : WaveState cfg) (M : Bytes) : WaveState cfg :=
  issuePost (u5 s M) (loadW M 0 2 (kA s 16)) 2
def u7 (s : WaveState cfg) (M : Bytes) : WaveState cfg := postW (u6 s M) [] 1 (some kmWait)
/-- After `s_load_b64 s[0:1], s[2:3], 0x18`. -/
def u8 (s : WaveState cfg) (M : Bytes) : WaveState cfg :=
  issuePost (u7 s M) (loadW M 0 2 (kA s 24)) 2
def u9 (s : WaveState cfg) (M : Bytes) : WaveState cfg := postW (u8 s M) [] 1 (some kmWait)
/-- After `s_load_b64 s[0:1], s[2:3], 0x0`: the pointer `d`. -/
def u10 (s : WaveState cfg) (M : Bytes) : WaveState cfg :=
  issuePost (u9 s M) (loadW M 0 2 (kA s 0)) 2
/-- After `s_load_b64 s[6:7], s[2:3], 0x8`: the pointer `a`. -/
def u11 (s : WaveState cfg) (M : Bytes) : WaveState cfg :=
  issuePost (u10 s M) (loadW M 6 2 (kA s 8)) 2
/-- After `s_load_b64 s[4:5], s[2:3], 0x10`: the pointer `b`. -/
def u12 (s : WaveState cfg) (M : Bytes) : WaveState cfg :=
  issuePost (u11 s M) (loadW M 4 2 (kA s 16)) 2
/-- After `s_wait_xcnt 0`. -/
def u13 (s : WaveState cfg) (M : Bytes) : WaveState cfg := postW (u12 s M) [] 1 none
/-- After `s_load_b64 s[2:3], s[2:3], 0x18`: the pointer `c`. -/
def u14 (s : WaveState cfg) (M : Bytes) : WaveState cfg :=
  issuePost (u13 s M) (loadW M 2 2 (kA s 24)) 2
def u15 (s : WaveState cfg) (M : Bytes) : WaveState cfg := postW (u14 s M) [] 1 (some kmWait)
/-- After the load of `v2` (buffer `a`). -/
def u16 (s : WaveState cfg) (M : Bytes) : WaveState cfg :=
  issuePost (u15 s M) (lloadW M (execOf s) (bufAddr M s 1) 2) 3
/-- After the load of `v1` (buffer `b`). -/
def u17 (s : WaveState cfg) (M : Bytes) : WaveState cfg :=
  issuePost (u16 s M) (lloadW M (execOf s) (bufAddr M s 2) 1) 3
/-- After the load of `v3` (buffer `c`). -/
def u18 (s : WaveState cfg) (M : Bytes) : WaveState cfg :=
  issuePost (u17 s M) (lloadW M (execOf s) (bufAddr M s 3) 3) 3
/-- After `s_wait_loadcnt 0`. -/
def u19 (s : WaveState cfg) (M : Bytes) : WaveState cfg := postW (u18 s M) [] 1 (some lcWait)
/-- After `v_add3_u32 v1, v1, v2, v3`. -/
def u20 (s : WaveState cfg) (M : Bytes) : WaveState cfg :=
  postW (u19 s M) (wTernary 1 lane_add3_u32 (.vgpr 1) (.vgpr 2) (.vgpr 3) (u19 s M)) 2 none
/-- The exit wave: after the store. -/
def bodyExit (s : WaveState cfg) (M : Bytes) : WaveState cfg := issuePost (u20 s M) [] 3

/-! ## Cell facts -/

section
variable (s : WaveState cfg) (M : Bytes)

theorem u13_s23 :
    ((u1 s).readCell (.sgpr 2) = s.readCell (.sgpr 0) ∧
      (u1 s).readCell (.sgpr 3) = s.readCell (.sgpr 1)) ∧
    ((u3 s M).readCell (.sgpr 2) = s.readCell (.sgpr 0) ∧
      (u3 s M).readCell (.sgpr 3) = s.readCell (.sgpr 1)) ∧
    ((u5 s M).readCell (.sgpr 2) = s.readCell (.sgpr 0) ∧
      (u5 s M).readCell (.sgpr 3) = s.readCell (.sgpr 1)) ∧
    ((u7 s M).readCell (.sgpr 2) = s.readCell (.sgpr 0) ∧
      (u7 s M).readCell (.sgpr 3) = s.readCell (.sgpr 1)) ∧
    ((u9 s M).readCell (.sgpr 2) = s.readCell (.sgpr 0) ∧
      (u9 s M).readCell (.sgpr 3) = s.readCell (.sgpr 1)) ∧
    ((u10 s M).readCell (.sgpr 2) = s.readCell (.sgpr 0) ∧
      (u10 s M).readCell (.sgpr 3) = s.readCell (.sgpr 1)) ∧
    ((u11 s M).readCell (.sgpr 2) = s.readCell (.sgpr 0) ∧
      (u11 s M).readCell (.sgpr 3) = s.readCell (.sgpr 1)) ∧
    ((u13 s M).readCell (.sgpr 2) = s.readCell (.sgpr 0) ∧
      (u13 s M).readCell (.sgpr 3) = s.readCell (.sgpr 1)) := by
  simp [u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, rc_postW, readCell_issuePost_eq,
    cA_movW, cA_load2]

end

/-! ## Scalar load addresses -/

/-- The address of `s_load_b64 _, s[2:3], off` while `s[2:3]` holds `s[0:1]` of the entry wave:
`kernAddr s + off` (`off` dword aligned). -/
theorem sA_eq {t s : WaveState cfg} {off : Int} {n : Nat}
    (hoff : (BitVec.ofInt 64 off &&& ~~~(BitVec.ofNat 64 3)) = BitVec.ofNat 64 n)
    (h2 : t.readCell (.sgpr 2) = s.readCell (.sgpr 0))
    (h3 : t.readCell (.sgpr 3) = s.readCell (.sgpr 1)) :
    sA 2 off (Operand.readLoc t) = kA s n := by
  have h0 : (BitVec.ofInt 64 0 &&& ~~~(BitVec.ofNat 64 3)) = 0 := by decide
  simp only [sA, cellOf_readLoc, Nat.reduceAdd, h2, h3, kA, kernAddr, RjLLVM.Fill.kernAddr_eq,
    smemAddr, hoff, h0]
  simp

theorem kA_toNat (s : WaveState cfg) {n : Nat} (hk : (kernAddr s).toNat + 32 ≤ 2 ^ 64)
    (hn : n ≤ 24) : (kA s n).toNat = (kernAddr s).toNat + n := by
  rw [kA, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show n < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (by omega)]

theorem kA_access {L : Layout} {s : WaveState cfg}
    (hload : AccessOk L ⟨.read, kernAddr s, 32⟩) {n : Nat} (hn : n ≤ 24) :
    AccessOk L ⟨.read, kA s n, 4 * 2⟩ := by
  have hk : (kernAddr s).toNat + 32 ≤ 2 ^ 64 := hload.1
  refine ⟨?_, fun i hi => ?_⟩
  · show (kA s n).toNat + 4 * 2 ≤ 2 ^ 64
    rw [kA_toNat s hk hn]
    omega
  · show DataOk L .read ((kA s n).toNat + i)
    rw [kA_toNat s hk hn, Nat.add_assoc]
    exact hload.2 (n + i) (show n + i < 32 by simp only at hi; omega)

/-! ## The pointers in the SGPRs, `v0`, EXEC -/

section
variable (s : WaveState cfg) (M : Bytes)

theorem ptr_sgprs :
    ((u15 s M).readCell (.sgpr 6) = wordOf M (kA s 8).toNat ∧
      (u15 s M).readCell (.sgpr 7) = wordOf M ((kA s 8).toNat + 4)) ∧
    ((u16 s M).readCell (.sgpr 4) = wordOf M (kA s 16).toNat ∧
      (u16 s M).readCell (.sgpr 5) = wordOf M ((kA s 16).toNat + 4)) ∧
    ((u17 s M).readCell (.sgpr 2) = wordOf M (kA s 24).toNat ∧
      (u17 s M).readCell (.sgpr 3) = wordOf M ((kA s 24).toNat + 4)) ∧
    ((u20 s M).readCell (.sgpr 0) = wordOf M (kA s 0).toNat ∧
      (u20 s M).readCell (.sgpr 1) = wordOf M ((kA s 0).toNat + 4)) := by
  simp [u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, rc_postW, readCell_issuePost_eq,
    cA_load2, cA_lload_o, wTernary, cellAfter_vWrites_other]

theorem v0_u (l : Nat) :
    (u15 s M).readCell (.vgpr 0 l) = s.readCell (.vgpr 0 l) ∧
    (u16 s M).readCell (.vgpr 0 l) = s.readCell (.vgpr 0 l) ∧
    (u17 s M).readCell (.vgpr 0 l) = s.readCell (.vgpr 0 l) ∧
    (u20 s M).readCell (.vgpr 0 l) = s.readCell (.vgpr 0 l) := by
  simp [u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20,
    rc_postW, readCell_issuePost_eq, cA_movW, cA_load2, cA_lload_v, wTernary]

theorem exec_cells (x : Cell) (hx : x = .execLo ∨ x = .execHi) :
    (u15 s M).readCell x = s.readCell x ∧ (u16 s M).readCell x = s.readCell x ∧
    (u17 s M).readCell x = s.readCell x ∧ (u19 s M).readCell x = s.readCell x ∧
    (u20 s M).readCell x = s.readCell x := by
  rcases hx with rfl | rfl <;>
  simp [u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20,
    rc_postW, readCell_issuePost_eq, cA_movW, cA_load2, cA_lload_o, wTernary,
    cellAfter_vWrites_other]

theorem execOf_u :
    execOf (u15 s M) = execOf s ∧ execOf (u16 s M) = execOf s ∧ execOf (u17 s M) = execOf s ∧
    execOf (u19 s M) = execOf s ∧ execOf (u20 s M) = execOf s := by
  have hl := exec_cells s M .execLo (.inl rfl)
  have hh := exec_cells s M .execHi (.inr rfl)
  simp only [execOf_eq, hl, hh, and_self]

theorem execOf_bodyExit : execOf (bodyExit s M) = execOf s := by
  unfold bodyExit
  rw [execOf_post' _ (fun _ h => by cases h), (execOf_u s M).2.2.2.2]

end

/-! ### Lane addresses -/

theorem laneAddrs_eq' {t s : WaveState cfg} {M : Bytes} {S i : Nat}
    (h0 : t.readCell (.sgpr S) = wordOf M ((kernAddr s).toNat + 8 * i))
    (h1 : t.readCell (.sgpr (S + 1)) = wordOf M ((kernAddr s).toNat + 8 * i + 4))
    (hv : ∀ l, t.readCell (.vgpr 0 l) = s.readCell (.vgpr 0 l)) :
    laneAddrs t S 0 4 0 = bufAddr M s i := by
  funext l
  simp only [laneAddrs, laneAddr, bufAddr, bufPtr, argPtr, hv, h0, h1]
  exact congrArg BitVec.toNat (BitVec.add_zero _)

section
variable {s : WaveState cfg} {M : Bytes} (hk : (kernAddr s).toNat + 32 ≤ 2 ^ 64)
include hk

theorem laneAddrs_u15 : laneAddrs (u15 s M) 6 0 4 0 = bufAddr M s 1 := by
  obtain ⟨⟨h0, h1⟩, -⟩ := ptr_sgprs s M
  rw [kA_toNat s hk (by decide)] at h0 h1
  exact laneAddrs_eq' h0 h1 fun l => (v0_u s M l).1

theorem laneAddrs_u16 : laneAddrs (u16 s M) 4 0 4 0 = bufAddr M s 2 := by
  obtain ⟨-, ⟨h0, h1⟩, -⟩ := ptr_sgprs s M
  rw [kA_toNat s hk (by decide)] at h0 h1
  exact laneAddrs_eq' h0 h1 fun l => (v0_u s M l).2.1

theorem laneAddrs_u17 : laneAddrs (u17 s M) 2 0 4 0 = bufAddr M s 3 := by
  obtain ⟨-, -, ⟨h0, h1⟩, -⟩ := ptr_sgprs s M
  rw [kA_toNat s hk (by decide)] at h0 h1
  exact laneAddrs_eq' h0 h1 fun l => (v0_u s M l).2.2.1

theorem laneAddrs_u20 : laneAddrs (u20 s M) 0 0 4 0 = bufAddr M s 0 := by
  obtain ⟨-, -, -, ⟨h0, h1⟩⟩ := ptr_sgprs s M
  rw [kA_toNat s hk (by decide)] at h0 h1
  exact laneAddrs_eq' h0 h1 fun l => (v0_u s M l).2.2.2

end

/-! ### The sum -/

/-- `v1`, `v2`, `v3` after the three loads, on an EXEC lane: the `b`, `a`, `c` dwords. -/
theorem u19_v (s : WaveState cfg) (M : Bytes) {l : Nat} (hl : l < 32)
    (he : (execOf s).getLsbD l = true) :
    (u19 s M).readCell (.vgpr 1 l) = inWord M s 2 l ∧
    (u19 s M).readCell (.vgpr 2 l) = inWord M s 1 l ∧
    (u19 s M).readCell (.vgpr 3 l) = inWord M s 3 l := by
  simp [u16, u17, u18, u19, rc_postW, readCell_issuePost_eq, cA_lload_v, hl, he, inWord]

/-- `v1` after `v_add3_u32 v1, v1, v2, v3`, on an EXEC lane: the sum `sumHw` (`b + a + c`). -/
theorem u20_v1 (s : WaveState cfg) (M : Bytes) {l : Nat} (hl : l < 32)
    (he : (execOf s).getLsbD l = true) :
    (u20 s M).readCell (.vgpr 1 l) = sumHw M s l := by
  obtain ⟨h1, h2, h3⟩ := u19_v s M hl he
  unfold u20
  rw [rc_postW _ _ _ _ (by simp) (by simp), wTernary,
    cellAfter_vWrites_range _ _ _ _ _ (by decide), (execOf_u s M).2.2.2.1,
    ite_eq_left ⟨rfl, hl, he⟩]
  simp only [srcV_vgpr, h1, h2, h3, sumHw]

theorem lstore_mem {s : WaveState cfg} {M : Bytes} (hk : (kernAddr s).toNat + 32 ≤ 2 ^ 64) :
    lstoreMem M (execOf (u20 s M)) (laneAddrs (u20 s M) 0 0 4 0) (4 * 1) (laneByte (u20 s M) 1) =
      add3Mem M s := by
  rw [(execOf_u s M).2.2.2.2, laneAddrs_u20 hk]
  refine lstoreMem_congr fun l hl he j hj => ?_
  have e1 : 1 + j / 4 = 1 := by omega
  have e2 : j % 4 = j := Nat.mod_eq_of_lt hj
  simp only [laneByte, e1, e2, u20_v1 s M hl he, RjLLVM.Fill.dwordByte]

/-! ## The run -/

/-- **The machine run of the `-O0` body region** (`bodyCode` at any `b`). The premises and the
conclusion are those of `RjLLVM.Add3Kernel.body_reach` (`-O3`): from the run invariant at `b`
(wave `s`, bytes `M`), with the entry counters `w0` satisfying both waits and leaving room for
one scalar load, one vector load and one store, the 32 kernarg bytes readable, every EXEC lane's
4-byte reads at `bufPtr M s i l` (`i = 1, 2, 3`) and 4-byte write at `bufPtr M s 0 l` completing,
and the EXEC lanes' addresses ascending in each buffer, the region reaches its exit `u`, where the
run invariant holds with the wave `bodyExit s M` and the bytes `add3Mem M s`.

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
  have hk : (kernAddr s).toNat + 32 ≤ 2 ^ 64 := hload.1
  have hsl : ∀ {t : WaveState cfg}, _ → _ → ∀ {off : Int} {n : Nat}, _ → n ≤ 24 →
      sA 2 off (Operand.readLoc t) = kA s n ∧ AccessOk L ⟨.read, sA 2 off (Operand.readLoc t), 4 * 2⟩ :=
    fun h2 h3 _ _ hoff hn => ⟨sA_eq hoff h2 h3, by rw [sA_eq hoff h2 h3]; exact kA_access hload hn⟩
  obtain ⟨⟨a1, b1⟩, ⟨a3, b3⟩, ⟨a5, b5⟩, ⟨a7, b7⟩, ⟨a9, b9⟩, ⟨a10, b10⟩, ⟨a11, b11⟩, ⟨a13, b13⟩⟩ :=
    u13_s23 s M
  have hkm : (some kmWait).all (fun t => t.satisfied w0) = true := by simp [hwk]
  have p0 : s.pc = b + BitVec.ofNat 64 (4 * 0) := by rw [hpc]; exact (BitVec.add_zero b).symm
  -- word 0: `s_mov_b64 s[2:3], s[0:1]`
  obtain ⟨t1, e1, J1⟩ := minv_alu hrel (movOk b).w rfl hJ p0
  have J1 : MInv inp b bodyCode w0 L t1 (u1 s) M := J1
  have p1 : (u1 s).pc = b + BitVec.ofNat 64 (4 * 1) := pc_postW b _ 1 _ p0
  -- word 1: `s_load_b64 s[0:1], s[2:3], 0x0`
  obtain ⟨q1, r1⟩ := hsl a1 b1 (off := 0) (n := 0) (by decide) (by decide)
  obtain ⟨t2, e2, J2⟩ := minv_sload hrel ⟨hroom.1, hroom.2.1⟩ (load01 b) r1 J1 p1
  rw [q1] at J2
  have J2 : MInv inp b bodyCode w0 L t2 (u2 s M) M := J2
  have p2 : (u2 s M).pc = b + BitVec.ofNat 64 (4 * 3) := post_pc b _ 2 p1
  obtain ⟨t3, e3, J3⟩ := minv_alu hrel (waitK b (k := 3) (by decide)) hkm J2 p2
  have J3 : MInv inp b bodyCode w0 L t3 (u3 s M) M := J3
  have p3 : (u3 s M).pc = b + BitVec.ofNat 64 (4 * 4) := pc_postW b _ 1 _ p2
  -- word 4: `s_load_b64 s[0:1], s[2:3], 0x8`
  obtain ⟨q4, r4⟩ := hsl a3 b3 (off := 8) (n := 8) (by decide) (by decide)
  obtain ⟨t4, e4, J4⟩ := minv_sload hrel ⟨hroom.1, hroom.2.1⟩ (load04 b) r4 J3 p3
  rw [q4] at J4
  have J4 : MInv inp b bodyCode w0 L t4 (u4 s M) M := J4
  have p4 : (u4 s M).pc = b + BitVec.ofNat 64 (4 * 6) := post_pc b _ 2 p3
  obtain ⟨t5, e5, J5⟩ := minv_alu hrel (waitK b (k := 6) (by decide)) hkm J4 p4
  have J5 : MInv inp b bodyCode w0 L t5 (u5 s M) M := J5
  have p5 : (u5 s M).pc = b + BitVec.ofNat 64 (4 * 7) := pc_postW b _ 1 _ p4
  -- word 7: `s_load_b64 s[0:1], s[2:3], 0x10`
  obtain ⟨q7, r7⟩ := hsl a5 b5 (off := 16) (n := 16) (by decide) (by decide)
  obtain ⟨t6, e6, J6⟩ := minv_sload hrel ⟨hroom.1, hroom.2.1⟩ (load07 b) r7 J5 p5
  rw [q7] at J6
  have J6 : MInv inp b bodyCode w0 L t6 (u6 s M) M := J6
  have p6 : (u6 s M).pc = b + BitVec.ofNat 64 (4 * 9) := post_pc b _ 2 p5
  obtain ⟨t7, e7, J7⟩ := minv_alu hrel (waitK b (k := 9) (by decide)) hkm J6 p6
  have J7 : MInv inp b bodyCode w0 L t7 (u7 s M) M := J7
  have p7 : (u7 s M).pc = b + BitVec.ofNat 64 (4 * 10) := pc_postW b _ 1 _ p6
  -- word 10: `s_load_b64 s[0:1], s[2:3], 0x18`
  obtain ⟨q10, r10⟩ := hsl a7 b7 (off := 24) (n := 24) (by decide) (by decide)
  obtain ⟨t8, e8, J8⟩ := minv_sload hrel ⟨hroom.1, hroom.2.1⟩ (load10 b) r10 J7 p7
  rw [q10] at J8
  have J8 : MInv inp b bodyCode w0 L t8 (u8 s M) M := J8
  have p8 : (u8 s M).pc = b + BitVec.ofNat 64 (4 * 12) := post_pc b _ 2 p7
  obtain ⟨t9, e9, J9⟩ := minv_alu hrel (waitK b (k := 12) (by decide)) hkm J8 p8
  have J9 : MInv inp b bodyCode w0 L t9 (u9 s M) M := J9
  have p9 : (u9 s M).pc = b + BitVec.ofNat 64 (4 * 13) := pc_postW b _ 1 _ p8
  -- word 13: `s_load_b64 s[0:1], s[2:3], 0x0`
  obtain ⟨q13, r13⟩ := hsl a9 b9 (off := 0) (n := 0) (by decide) (by decide)
  obtain ⟨t10, e10, J10⟩ := minv_sload hrel ⟨hroom.1, hroom.2.1⟩ (load13 b) r13 J9 p9
  rw [q13] at J10
  have J10 : MInv inp b bodyCode w0 L t10 (u10 s M) M := J10
  have p10 : (u10 s M).pc = b + BitVec.ofNat 64 (4 * 15) := post_pc b _ 2 p9
  -- word 15: `s_load_b64 s[6:7], s[2:3], 0x8`
  obtain ⟨q15, r15⟩ := hsl a10 b10 (off := 8) (n := 8) (by decide) (by decide)
  obtain ⟨t11, e11, J11⟩ := minv_sload hrel ⟨hroom.1, hroom.2.1⟩ (load15 b) r15 J10 p10
  rw [q15] at J11
  have J11 : MInv inp b bodyCode w0 L t11 (u11 s M) M := J11
  have p11 : (u11 s M).pc = b + BitVec.ofNat 64 (4 * 17) := post_pc b _ 2 p10
  -- word 17: `s_load_b64 s[4:5], s[2:3], 0x10`
  obtain ⟨q17, r17⟩ := hsl a11 b11 (off := 16) (n := 16) (by decide) (by decide)
  obtain ⟨t12, e12, J12⟩ := minv_sload hrel ⟨hroom.1, hroom.2.1⟩ (load17 b) r17 J11 p11
  rw [q17] at J12
  have J12 : MInv inp b bodyCode w0 L t12 (u12 s M) M := J12
  have p12 : (u12 s M).pc = b + BitVec.ofNat 64 (4 * 19) := post_pc b _ 2 p11
  -- word 19: `s_wait_xcnt 0`
  obtain ⟨t13, e13, J13⟩ := minv_alu hrel (waitX b).w rfl J12 p12
  have J13 : MInv inp b bodyCode w0 L t13 (u13 s M) M := J13
  have p13 : (u13 s M).pc = b + BitVec.ofNat 64 (4 * 20) := pc_postW b _ 1 _ p12
  -- word 20: `s_load_b64 s[2:3], s[2:3], 0x18`
  obtain ⟨q20, r20⟩ := hsl a13 b13 (off := 24) (n := 24) (by decide) (by decide)
  obtain ⟨t14, e14, J14⟩ := minv_sload hrel ⟨hroom.1, hroom.2.1⟩ (load20 b) r20 J13 p13
  rw [q20] at J14
  have J14 : MInv inp b bodyCode w0 L t14 (u14 s M) M := J14
  have p14 : (u14 s M).pc = b + BitVec.ofNat 64 (4 * 22) := post_pc b _ 2 p13
  obtain ⟨t15, e15, J15⟩ := minv_alu hrel (waitK b (k := 22) (by decide)) hkm J14 p14
  have J15 : MInv inp b bodyCode w0 L t15 (u15 s M) M := J15
  have p15 : (u15 s M).pc = b + BitVec.ofNat 64 (4 * 23) := pc_postW b _ 1 _ p14
  obtain ⟨x15, x16, x17, x19, x20⟩ := execOf_u s M
  -- word 23: `global_load_b32 v2, v0, s[6:7]`
  obtain ⟨t16, e16, J16⟩ := minv_lload hrel hroom.2.2.1 (gloadA b)
    (by rw [x15, laneAddrs_u15 hk]; exact hasc 1 (by decide))
    (fun l hl he => by
      rw [laneAddr_eq_bufPtr (laneAddrs_u15 hk)]
      exact hin 1 (by decide) (by decide) l hl (by rw [← x15]; exact he)) J15 p15
  rw [x15, laneAddrs_u15 hk] at J16
  have J16 : MInv inp b bodyCode w0 L t16 (u16 s M) M := J16
  have p16 : (u16 s M).pc = b + BitVec.ofNat 64 (4 * 26) := post_pc b _ 3 p15
  -- word 26: `global_load_b32 v1, v0, s[4:5]`
  obtain ⟨t17, e17, J17⟩ := minv_lload hrel hroom.2.2.1 (gloadB b)
    (by rw [x16, laneAddrs_u16 hk]; exact hasc 2 (by decide))
    (fun l hl he => by
      rw [laneAddr_eq_bufPtr (laneAddrs_u16 hk)]
      exact hin 2 (by decide) (by decide) l hl (by rw [← x16]; exact he)) J16 p16
  rw [x16, laneAddrs_u16 hk] at J17
  have J17 : MInv inp b bodyCode w0 L t17 (u17 s M) M := J17
  have p17 : (u17 s M).pc = b + BitVec.ofNat 64 (4 * 29) := post_pc b _ 3 p16
  -- word 29: `global_load_b32 v3, v0, s[2:3]`
  obtain ⟨t18, e18, J18⟩ := minv_lload hrel hroom.2.2.1 (gloadC b)
    (by rw [x17, laneAddrs_u17 hk]; exact hasc 3 (by decide))
    (fun l hl he => by
      rw [laneAddr_eq_bufPtr (laneAddrs_u17 hk)]
      exact hin 3 (by decide) (by decide) l hl (by rw [← x17]; exact he)) J17 p17
  rw [x17, laneAddrs_u17 hk] at J18
  have J18 : MInv inp b bodyCode w0 L t18 (u18 s M) M := J18
  have p18 : (u18 s M).pc = b + BitVec.ofNat 64 (4 * 32) := post_pc b _ 3 p17
  -- word 32: `s_wait_loadcnt 0`
  obtain ⟨t19, e19, J19⟩ := minv_alu hrel (waitL b) (by simp [hwl]) J18 p18
  have J19 : MInv inp b bodyCode w0 L t19 (u19 s M) M := J19
  have p19 : (u19 s M).pc = b + BitVec.ofNat 64 (4 * 33) := pc_postW b _ 1 _ p18
  -- word 33: `v_add3_u32 v1, v1, v2, v3`
  obtain ⟨t20, e20, J20⟩ := minv_alu hrel (add3Ok b).w rfl J19 p19
  have J20 : MInv inp b bodyCode w0 L t20 (u20 s M) M := J20
  have p20 : (u20 s M).pc = b + BitVec.ofNat 64 (4 * 35) := pc_postW b _ 2 _ p19
  -- word 35: `global_store_b32 v0, v1, s[0:1]`
  obtain ⟨t21, e21, J21⟩ := minv_lstore hrel hroom.2.2.2 (storeOk b)
    (by rw [x20, laneAddrs_u20 hk]; exact hasc 0 (by decide))
    (fun l hl he => by
      rw [laneAddr_eq_bufPtr (laneAddrs_u20 hk)]
      exact hout l hl (by rw [← x20]; exact he)) J20 p20
  rw [lstore_mem hk] at J21
  have J21 : MInv inp b bodyCode w0 L t21 (bodyExit s M) (add3Mem M s) := J21
  have p21 : (bodyExit s M).pc = b + BitVec.ofNat 64 (4 * bodyCode.size) := post_pc b _ 3 p20
  refine ⟨t21, ?_, J21⟩
  exact reach_step hJ p0 (by decide) hs e1 <| reach_step J1 p1 (by decide) hs e2 <|
    reach_step J2 p2 (by decide) hs e3 <| reach_step J3 p3 (by decide) hs e4 <|
    reach_step J4 p4 (by decide) hs e5 <| reach_step J5 p5 (by decide) hs e6 <|
    reach_step J6 p6 (by decide) hs e7 <| reach_step J7 p7 (by decide) hs e8 <|
    reach_step J8 p8 (by decide) hs e9 <| reach_step J9 p9 (by decide) hs e10 <|
    reach_step J10 p10 (by decide) hs e11 <| reach_step J11 p11 (by decide) hs e12 <|
    reach_step J12 p12 (by decide) hs e13 <| reach_step J13 p13 (by decide) hs e14 <|
    reach_step J14 p14 (by decide) hs e15 <| reach_step J15 p15 (by decide) hs e16 <|
    reach_step J16 p16 (by decide) hs e17 <| reach_step J17 p17 (by decide) hs e18 <|
    reach_step J18 p18 (by decide) hs e19 <| reach_step J19 p19 (by decide) hs e20 <|
    reach_step J20 p20 (by decide) hs e21 <| reach_end J21 p21 hs

/-! ## Lane ids in `v0` -/

/-- **The `-O0` body with lane ids in `v0` and a full EXEC.** The statement of
`RjLLVM.Add3Kernel.body_reach_ids` for the `-O0` body: the region reaches its exit `u` (run
invariant as in `body_reach`), where byte `j` of each slot `l < 32` at `argPtr M s 0 + 4 l` is byte
`j` of `sumHw M s l`, and every byte outside `[argPtr M s 0, argPtr M s 0 + 128)` keeps its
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

end RjLLVM.Add3KernelO0
