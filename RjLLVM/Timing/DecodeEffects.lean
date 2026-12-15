-- SPDX-License-Identifier: MIT
import RjLLVM.Gen.Target.Analyze
import RjLLVM.Timing.Table
import RjIsa.Logic.Cdna5.MemLift.Compare

/-!
# The effects of the decoded instructions (plan §4 C1.2)

`decodeText text` decodes a whole kernel text (prologue, body, `s_endpgm`) with the gfx1250
decoder of lean-rj-isa, the decoder that `RjLLVM.Gen.Target.Analyze` uses, into one `DI` per
instruction: its word offset, class, size, SOPP immediate and its operation `Op`. The body
operations are the `TI` of `RjLLVM.Gen.Target.Prog` (`classify`, the analyzer's classification);
the prologue operations (`s_setreg_imm32_b32`, `s_mov_b64` of a constant, `v_nop`),
`s_endpgm`, `s_nop`, `s_wait_xcnt` and the waits the table does not cover are `Op`'s other
constructors. A prefetch (`global_prefetch_b8`, of the prologue or of the body,
`flat_prefetch_b8`, `s_prefetch_data`) is the body instruction `TI.nop`: lean-rj-isa runs it as
an ALU-path instruction with an empty body, so it reads and writes nothing that changes a value
(assumption A-PREFETCH for the hardware).

`effOf d` is the effect summary `Eff` of a decoded instruction: the registers it reads (`rd`),
the registers it writes in the issue step (`wr`) or at its completion (`pw`), whether it issues
a memory request (`req`), the request's counter, increment, XCNT flag and memory effect, the wait
it makes and the end rule. The register lists come from the decoded fields; the timing columns
come from the table row of the class (`RjLLVM.Timing.Table`). A class without an evidenced row
gives `none`: the checker reports it as not covered.

## Soundness of the register and memory summary

For the body operations (`TI`), whose step on the machine is `TI.wave` and `TI.mem`
(`RjLLVM.Gen.Target.minv_ti`), `decode_effects_sound` proves that the real accesses are within
the summary:

1. a cell that no register of `TI.wr` contains keeps its value (`TI.frame`);
2. the value of every cell after the step depends only on its value before, the registers of
   `TI.rd` and the memory bytes of `TI.mrd` (`TI.dep`); with 1., the written cells are a function
   of `rd`, `mrd` and their old values (inactive lanes of a VGPR destination keep the old value);
3. a byte outside `TI.mwr` keeps its value (`TI.mem_frame`);
4. the bytes after the step depend only on the bytes before and the registers of `TI.rd`
   (`TI.mem_dep`);
5. the footprints `TI.mrd` and `TI.mwr` depend only on the registers of `TI.rd`
   (`TI.foot_dep`).

`machine_step_effects` states 1. and 3. of the machine step itself, under the run invariant of
`minv_ti`.

The prologue operations, `s_endpgm`, `s_nop` and `s_wait_xcnt` have no such proof here: their
summary rests on the table's evidence only (`Op.proved` is false for them; `docs/timing.md`).
-/

set_option maxRecDepth 100000

namespace RjLLVM.Timing

open RjIsa RjIsa.Machine RjIsa.Exec RjIsa.Mem RjIsa.Logic RjIsa.Logic.Cdna5
  RjIsa.Logic.Examples.Cdna5 RjIsa.Logic.Cdna5.Auto
open RjIsa.Logic.Cdna5.MemLift hiding cfg
open RjIsa.Logic.Cdna5.Lift
open RjLLVM.Gen.Target
open RjIsa.Operand (Write writeSet readLoc)

attribute [local instance high] RjLLVM.ISA.fillRegs
set_option hygiene false in
local notation "cfg" => @WaveConfig.gfx1250R RjLLVM.ISA.fillRegs

/-! ## Registers -/

/-- A register of the summary: one SGPR dword, one VGPR (all lanes), EXEC (both halves), MODE or
SCC (the STATUS cell, whose bit 0 is SCC). -/
inductive Reg where
  | s (k : Nat)
  | v (r : Nat)
  | exec
  | mode
  | scc
  deriving DecidableEq, Repr

/-- The cells of a register. -/
def Reg.Has : Reg → Cell → Prop
  | .s k, x => x = .sgpr k
  | .v r, x => ∃ l, x = .vgpr r l
  | .exec, x => x = .execLo ∨ x = .execHi
  | .mode, x => x = .mode
  | .scc, x => x = .status

/-- Two waves agree on a register: on each of its cells. -/
def Reg.Agree (s s' : WaveState cfg) (r : Reg) : Prop :=
  ∀ x, r.Has x → s.readCell x = s'.readCell x

/-- The registers of a VALU source. -/
def srcRegs : SrcK → List Reg
  | .vgpr r => [.v r]
  | .sgpr k => [.s k]
  | .const _ => []
  | .execLo => [.exec]

/-- The SGPR dwords `s[D .. D+cnt-1]`. -/
def sregs (D cnt : Nat) : List Reg := (List.range cnt).map fun i => .s (D + i)

/-! ## The summary of a body instruction -/

/-- The registers a body instruction reads (explicit and implicit: EXEC of the vector ones). -/
def _root_.RjLLVM.Gen.Target.TI.rd : TI → List Reg
  | .sload _ _ _ _ S _ => [.s S, .s (S + 1)]
  | .wait .. => []
  | .nop .. => []
  | .smov _ S => [.s S, .s (S + 1)]
  | .vmov _ _ a => .exec :: srcRegs a
  | .vbin (.un _) _ _ a _ => .exec :: srcRegs a
  | .vbin (.s _) _ _ a c => srcRegs a ++ srcRegs c
  | .vbin (.bin _) _ _ a c => .exec :: (srcRegs a ++ srcRegs c)
  | .vbin (.dual _ _ _ aY cY) _ _ a c => .exec :: (srcRegs a ++ srcRegs c ++ srcRegs aY ++ srcRegs cY)
  | .vtern _ _ _ a c e => .exec :: (srcRegs a ++ srcRegs c ++ srcRegs e)
  | .lload _ _ S V => [.exec, .s S, .s (S + 1), .v V]
  | .lstore _ S V R => [.exec, .s S, .s (S + 1), .v V, .v R]
  | .bload _ _ V R _ => [.exec, .s R, .s (R + 1), .s (R + 2), .s (R + 3), .v V]
  | .bstore _ V R S _ => [.exec, .s R, .s (R + 1), .s (R + 2), .s (R + 3), .v V, .v S]

/-- The registers a body instruction writes. -/
def _root_.RjLLVM.Gen.Target.TI.wr : TI → List Reg
  | .sload _ _ D cnt _ _ => sregs D cnt
  | .smov D _ => [.s D, .s (D + 1)]
  | .vmov _ D _ => [.v D]
  | .vbin (.un _) _ D _ _ => [.v D]
  | .vbin (.s op) _ D _ _ => .s D :: (if op.sh.hasScc then [.scc] else [])
  | .vbin (.bin _) _ D _ _ => [.v D]
  | .vbin (.dual _ _ DY _ _) _ D _ _ => [.v D, .v DY]
  | .vtern _ _ D _ _ _ => [.v D]
  | .lload _ D _ _ => [.v D]
  | .bload _ D _ _ _ => [.v D]
  | _ => []

/-- The bytes a body instruction reads. -/
def _root_.RjLLVM.Gen.Target.TI.mrd : TI → WaveState cfg → Nat → Prop
  | .sload _ _ _ cnt S off, s, a =>
    (sA S (off : Int) (readLoc s)).toNat ≤ a ∧ a < (sA S (off : Int) (readLoc s)).toNat + 4 * cnt
  | .lload _ _ S V, s, a => ∃ l < 32, (execOf s).getLsbD l = true ∧
    laneAddrs s S V 4 0 l ≤ a ∧ a < laneAddrs s S V 4 0 l + 4
  | .bload _ _ V R c, s, a => ∃ l < 32, Buf.bvalid s R V c l = true ∧
    Buf.baddr s R V c l ≤ a ∧ a < Buf.baddr s R V c l + 4
  | _, _, _ => False

/-- The bytes a body instruction writes. -/
def _root_.RjLLVM.Gen.Target.TI.mwr : TI → WaveState cfg → Nat → Prop
  | .lstore _ S V _, s, a => ∃ l < 32, (execOf s).getLsbD l = true ∧
    laneAddrs s S V 4 0 l ≤ a ∧ a < laneAddrs s S V 4 0 l + 4
  | .bstore _ V R _ c, s, a => ∃ l < 32, Buf.bvalid s R V c l = true ∧
    Buf.baddr s R V c l ≤ a ∧ a < Buf.baddr s R V c l + 4
  | _, _, _ => False

/-- The register writes of the step (`TI.wave` is the issue of these writes). -/
def _root_.RjLLVM.Gen.Target.TI.ws : TI → WaveState cfg → Bytes → List Write
  | .sload _ _ D cnt S off, s, M => loadW M D cnt (sA S (off : Int) (readLoc s))
  | .wait .., _, _ => []
  | .nop .., _, _ => []
  | .smov D S, s, _ => movW D S s
  | .vmov _ D a, s, _ => wUnary D id a s
  | .vbin op _ D a c, s, _ => op.W D a c s
  | .vtern op _ D a c e, s, _ => wTernary D op.F a c e s
  | .lload _ D S V, s, M => lloadW M (execOf s) (laneAddrs s S V 4 0) D
  | .lstore .., _, _ => []
  | .bload _ D V R c, s, M => Buf.bloadW M s D V R c
  | .bstore .., _, _ => []

/-! ## Lemmas -/

/-- A cell that no write of `ws` targets keeps its value. -/
theorem cellAfter_frame (x : Cell) :
    ∀ (ws : List Write) (v : BitVec 32), Operand.Loc.cell x ∉ writeSet ws → cellAfter x ws v = v
  | [], _, _ => rfl
  | .bits y m w :: ws, v, h => by
    have hy : ¬ (y = x ∧ x.InBounds cfg) := by
      rintro ⟨rfl, -⟩
      exact h (by simp [writeSet, Write.locs])
    show cellAfter x ws (if y = x ∧ x.InBounds cfg then _ else v) = v
    simp only [hy, ↓reduceIte]
    exact cellAfter_frame x ws v (fun h' => h (by
      simp only [writeSet, List.flatMap_cons, List.mem_append] at h' ⊢
      exact .inr h'))
  | .error _ :: ws, v, h => cellAfter_frame x ws v (fun h' => h (by
      simp only [writeSet, List.flatMap_cons, List.mem_append] at h' ⊢
      exact .inr h'))
  | .clearError :: ws, v, h => cellAfter_frame x ws v (fun h' => h (by
      simp only [writeSet, List.flatMap_cons, List.mem_append] at h' ⊢
      exact .inr h'))

/-- A cell other than the PC after the step: the writes `TI.ws` on its old value. -/
theorem _root_.RjLLVM.Gen.Target.TI.readCell_wave (i : TI) (s : WaveState cfg) (M : Bytes) {x : Cell} (h1 : x ≠ .pcLo)
    (h2 : x ≠ .pcHi) : (i.wave s M).readCell x = cellAfter x (i.ws s M) (s.readCell x) := by
  cases i with
  | sload => exact readCell_issuePost_eq _ _ _ h1 h2
  | lload => exact readCell_issuePost_eq _ _ _ h1 h2
  | lstore => exact readCell_issuePost_eq _ _ _ h1 h2
  | bload => exact readCell_issuePost_eq _ _ _ h1 h2
  | bstore => exact readCell_issuePost_eq _ _ _ h1 h2
  | wait => exact readCell_issuePost_eq _ _ _ h1 h2
  | nop => exact readCell_issuePost_eq _ _ _ h1 h2
  | smov => exact readCell_issuePost_eq _ _ _ h1 h2
  | vmov => exact readCell_issuePost_eq _ _ _ h1 h2
  | vbin => exact readCell_issuePost_eq _ _ _ h1 h2
  | vtern => exact readCell_issuePost_eq _ _ _ h1 h2

/-- A written cell is in a register of `TI.wr`. -/
theorem _root_.RjLLVM.Gen.Target.TI.ws_sub (i : TI) (s : WaveState cfg) (M : Bytes) {x : Cell}
    (h : Operand.Loc.cell x ∈ writeSet (i.ws s M)) : ∃ r ∈ i.wr, r.Has x := by
  cases i with
  | sload cls n D cnt S off =>
    obtain ⟨j, hj, rfl⟩ := writeSet_loadW _ _ _ _ h
    exact ⟨.s (D + j), List.mem_map.2 ⟨j, List.mem_range.2 hj, rfl⟩, rfl⟩
  | smov D S =>
    simp only [TI.ws, movW, writeSet, List.flatMap_cons, List.flatMap_nil, Write.word, Write.locs,
      List.cons_append, List.nil_append, List.mem_cons, Operand.Loc.cell.injEq,
      List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact ⟨.s D, by simp [TI.wr], rfl⟩
    · exact ⟨.s (D + 1), by simp [TI.wr], rfl⟩
  | vmov n D a =>
    obtain ⟨l, -, -, he⟩ := mem_writeSet_vWrites h
    exact ⟨.v D, by simp [TI.wr], l, Operand.Loc.cell.inj he⟩
  | vbin op n D a c =>
    cases op with
    | un op =>
      obtain ⟨l, -, -, he⟩ := mem_writeSet_vWrites h
      exact ⟨.v D, by simp [TI.wr], l, Operand.Loc.cell.inj he⟩
    | s op =>
      simp only [TI.ws, VOp.W, wSalu, sWrites, writeSet, List.flatMap_cons, List.flatMap_nil,
        Write.word, Write.locs, List.cons_append, List.nil_append, List.mem_cons,
        Operand.Loc.cell.injEq] at h
      rcases h with h | h
      · subst h
        exact ⟨.s D, by simp [TI.wr], rfl⟩
      · cases hc : op.sh.hasScc
        · simp [hc] at h
        · simp only [hc, ↓reduceIte, Operand.writeSccW, List.flatMap_cons, List.flatMap_nil,
            Write.locs, List.mem_cons, Operand.Loc.cell.injEq, List.not_mem_nil, or_false,
            List.append_nil] at h
          subst h
          exact ⟨.scc, by simp [TI.wr, hc], rfl⟩
    | bin op =>
      obtain ⟨l, -, -, he⟩ := mem_writeSet_vWrites h
      exact ⟨.v D, by simp [TI.wr], l, Operand.Loc.cell.inj he⟩
    | dual x y DY aY cY =>
      simp only [TI.ws, VOp.W, Dual.wDual, wBinary, writeSet_append, List.mem_append] at h
      rcases h with h | h
      · obtain ⟨l, -, -, he⟩ := mem_writeSet_vWrites h
        exact ⟨.v D, by simp [TI.wr], l, Operand.Loc.cell.inj he⟩
      · obtain ⟨l, -, -, he⟩ := mem_writeSet_vWrites h
        exact ⟨.v DY, by simp [TI.wr], l, Operand.Loc.cell.inj he⟩
  | vtern op n D a c e =>
    obtain ⟨l, -, -, he⟩ := mem_writeSet_vWrites h
    exact ⟨.v D, by simp [TI.wr], l, Operand.Loc.cell.inj he⟩
  | lload n D S V =>
    obtain ⟨l, -, -, he⟩ := mem_writeSet_vWrites h
    exact ⟨.v D, by simp [TI.wr], l, Operand.Loc.cell.inj he⟩
  | bload n D V R c =>
    obtain ⟨l, -, -, he⟩ := mem_writeSet_vWrites h
    exact ⟨.v D, by simp [TI.wr], l, Operand.Loc.cell.inj he⟩
  | wait => simp [TI.ws, writeSet] at h
  | nop => simp [TI.ws, writeSet] at h
  | lstore => simp [TI.ws, writeSet] at h
  | bstore => simp [TI.ws, writeSet] at h

theorem execOf_congr {s s' : WaveState cfg} (h : Reg.exec.Agree s s') : execOf s = execOf s' := by
  rw [execOf_eq, execOf_eq, h .execLo (.inl rfl), h .execHi (.inr rfl)]

theorem srcV_congr {s s' : WaveState cfg} {a : SrcK} (h : ∀ r ∈ srcRegs a, r.Agree s s')
    (l : Nat) : srcV s a l = srcV s' a l := by
  cases a with
  | vgpr r => exact h (.v r) (by simp [srcRegs]) _ ⟨l, rfl⟩
  | sgpr k => exact h (.s k) (by simp [srcRegs]) _ rfl
  | const v => rfl
  | execLo => exact h .exec (by simp [srcRegs]) _ (.inl rfl)

theorem vWrites_congr (r : Nat) (m : BitVec 64) {f g : Nat → BitVec 32} :
    ∀ ls : List Nat, (∀ l ∈ ls, m.getLsbD l = true → f l = g l) → vWrites r m f ls = vWrites r m g ls
  | [], _ => rfl
  | l :: ls, h => by
    rw [vWrites_cons, vWrites_cons, vWrites_congr r m ls (fun k hk => h k (List.mem_cons_of_mem _ hk))]
    by_cases hm : m.getLsbD l = true
    · rw [h l (List.mem_cons_self) hm]
    · simp only [hm, Bool.false_eq_true, ↓reduceIte]

theorem laneAddrs_congr {s s' : WaveState cfg} {S V : Nat} (hS : (Reg.s S).Agree s s')
    (hS1 : (Reg.s (S + 1)).Agree s s') (hV : (Reg.v V).Agree s s') (sc : Nat) (ioff : BitVec 64) :
    laneAddrs s S V sc ioff = laneAddrs s' S V sc ioff := by
  funext l
  simp only [laneAddrs, laneAddr, hS _ rfl, hS1 _ rfl, hV _ ⟨l, rfl⟩]

theorem sA_congr {s s' : WaveState cfg} {S : Nat} (hS : (Reg.s S).Agree s s')
    (hS1 : (Reg.s (S + 1)).Agree s s') (off : Int) : sA S off (readLoc s) = sA S off (readLoc s') := by
  simp only [sA, cellOf_readLoc, hS _ rfl, hS1 _ rfl]

theorem wordOf_congr {M M' : Bytes} {a : Nat} (h : ∀ j < 4, M (a + j) = M' (a + j)) :
    wordOf M a = wordOf M' a := by
  have h0 := h 0 (by decide)
  simp only [Nat.add_zero] at h0
  simp only [wordOf, h0, h 1 (by decide), h 2 (by decide), h 3 (by decide)]

/-- The store bytes after the lanes of `L` depend only on the bytes each lane writes. -/
theorem foldl_laneWrite_congr (a : Nat → Nat) (size : Nat) {b₁ b₂ : Nat → Nat → BitVec 8}
    (hb : ∀ l, ∀ j < size, b₁ l j = b₂ l j) :
    ∀ (L : List Nat) (g : Nat → BitVec 8), L.foldl (laneWrite a size b₁) g = L.foldl (laneWrite a size b₂) g
  | [], _ => rfl
  | l :: L, g => by
    simp only [List.foldl_cons]
    have : laneWrite a size b₁ g l = laneWrite a size b₂ g l := by
      funext x
      simp only [laneWrite]
      split
      · rename_i h
        exact hb l _ (by omega)
      · rfl
    rw [this]
    exact foldl_laneWrite_congr a size hb L _

/-- A byte that no lane of `L` writes keeps its value. -/
theorem foldl_laneWrite_frame (a : Nat → Nat) (size : Nat) (b : Nat → Nat → BitVec 8) (x : Nat) :
    ∀ (L : List Nat) (g : Nat → BitVec 8), (∀ l ∈ L, ¬ (a l ≤ x ∧ x < a l + size)) →
      L.foldl (laneWrite a size b) g x = g x
  | [], _, _ => rfl
  | l :: L, g, h => by
    simp only [List.foldl_cons]
    rw [foldl_laneWrite_frame a size b x L _ (fun k hk => h k (List.mem_cons_of_mem _ hk))]
    simp only [laneWrite]
    rw [ite_eq_right_iff.2 (fun hc => absurd hc (h l List.mem_cons_self))]

theorem bres_congr {s s' : WaveState cfg} {R : Nat} (h0 : (Reg.s R).Agree s s')
    (h1 : (Reg.s (R + 1)).Agree s s') (h2 : (Reg.s (R + 2)).Agree s s')
    (h3 : (Reg.s (R + 3)).Agree s s') : Buf.bres s R = Buf.bres s' R := by
  simp only [Buf.bres, h0 _ rfl, h1 _ rfl, h2 _ rfl, h3 _ rfl]

theorem bvalid_congr {s s' : WaveState cfg} {R V : Nat} (hB : Buf.bres s R = Buf.bres s' R)
    (hV : (Reg.v V).Agree s s') (c : Nat) : Buf.bvalid s R V c = Buf.bvalid s' R V c := by
  funext l
  simp only [Buf.bvalid, hB, hV _ ⟨l, rfl⟩]

theorem baddr_congr {s s' : WaveState cfg} {R V : Nat} (hB : Buf.bres s R = Buf.bres s' R)
    (hV : (Reg.v V).Agree s s') (c : Nat) : Buf.baddr s R V c = Buf.baddr s' R V c := by
  funext l
  simp only [Buf.baddr, hB, hV _ ⟨l, rfl⟩]

/-! ## The five properties -/

/-- **1. Frame**: a cell outside the registers of `TI.wr` keeps its value. -/
theorem _root_.RjLLVM.Gen.Target.TI.frame (i : TI) (s : WaveState cfg) (M : Bytes) {x : Cell} (h1 : x ≠ .pcLo)
    (h2 : x ≠ .pcHi) (hx : ∀ r ∈ i.wr, ¬ r.Has x) : (i.wave s M).readCell x = s.readCell x := by
  rw [i.readCell_wave s M h1 h2]
  refine cellAfter_frame x _ _ fun h => ?_
  obtain ⟨r, hr, hh⟩ := i.ws_sub s M h
  exact hx r hr hh

/-- The writes depend only on `TI.rd` and the bytes of `TI.mrd`. -/
theorem _root_.RjLLVM.Gen.Target.TI.ws_dep (i : TI) {s s' : WaveState cfg} {M M' : Bytes} (hr : ∀ r ∈ i.rd, r.Agree s s')
    (hm : ∀ a, i.mrd s a → M a = M' a) : i.ws s M = i.ws s' M' := by
  cases i with
  | sload cls n D cnt S off =>
    have hS : (Reg.s S).Agree s s' := hr _ (by simp [TI.rd])
    have hS1 : (Reg.s (S + 1)).Agree s s' := hr _ (by simp [TI.rd])
    simp only [TI.ws]
    rw [← sA_congr hS hS1]
    simp only [loadW]
    refine List.map_congr_left fun j hj => ?_
    rw [List.mem_range] at hj
    rw [wordOf_congr fun k hk => hm _ ⟨by omega, by omega⟩]
  | wait => rfl
  | nop => rfl
  | lstore => rfl
  | smov D S =>
    have hS : (Reg.s S).Agree s s' := hr _ (by simp [TI.rd])
    have hS1 : (Reg.s (S + 1)).Agree s s' := hr _ (by simp [TI.rd])
    simp only [TI.ws, movW, hS _ rfl, hS1 _ rfl]
  | vmov n D a =>
    have he : Reg.exec.Agree s s' := hr _ (by simp [TI.rd])
    simp only [TI.ws, wUnary, execOf_congr he]
    congr 1
    funext l
    rw [srcV_congr (fun r h => hr r (by simp [TI.rd, h])) l]
  | vbin op n D a c =>
    cases op with
    | un op =>
      have he : Reg.exec.Agree s s' := hr _ (by simp [TI.rd])
      simp only [TI.ws, VOp.W, wUnary, execOf_congr he]
      congr 1
      funext l
      rw [srcV_congr (fun r h => hr r (by simp [TI.rd, h])) l]
    | s op =>
      simp only [TI.ws, VOp.W, wSalu]
      rw [srcV_congr (fun r h => hr r (by simp [TI.rd, h])) 0,
        srcV_congr (fun r h => hr r (by simp [TI.rd, h])) 0, op.K_indep _ _ (sccOf s) (sccOf s')]
    | bin op =>
      have he : Reg.exec.Agree s s' := hr _ (by simp [TI.rd])
      simp only [TI.ws, VOp.W, wBinary, execOf_congr he]
      congr 1
      funext l
      rw [srcV_congr (fun r h => hr r (by simp [TI.rd, h])) l,
        srcV_congr (fun r h => hr r (by simp [TI.rd, h])) l]
    | dual x y DY aY cY =>
      have he : Reg.exec.Agree s s' := hr _ (by simp [TI.rd])
      simp only [TI.ws, VOp.W, Dual.wDual, wBinary, execOf_congr he]
      congr 2
      · funext l
        rw [srcV_congr (fun r h => hr r (by simp [TI.rd, h])) l,
          srcV_congr (fun r h => hr r (by simp [TI.rd, h])) l]
      · funext l
        rw [srcV_congr (fun r h => hr r (by simp [TI.rd, h])) l,
          srcV_congr (fun r h => hr r (by simp [TI.rd, h])) l]
  | vtern op n D a c e =>
    have he : Reg.exec.Agree s s' := hr _ (by simp [TI.rd])
    simp only [TI.ws, wTernary, execOf_congr he]
    congr 1
    funext l
    rw [srcV_congr (fun r h => hr r (by simp [TI.rd, h])) l,
      srcV_congr (fun r h => hr r (by simp [TI.rd, h])) l,
      srcV_congr (fun r h => hr r (by simp [TI.rd, h])) l]
  | lload n D S V =>
    have he : Reg.exec.Agree s s' := hr _ (by simp [TI.rd])
    have hS : (Reg.s S).Agree s s' := hr _ (by simp [TI.rd])
    have hS1 : (Reg.s (S + 1)).Agree s s' := hr _ (by simp [TI.rd])
    have hV : (Reg.v V).Agree s s' := hr _ (by simp [TI.rd])
    simp only [TI.ws, lloadW]
    rw [← execOf_congr he, ← laneAddrs_congr hS hS1 hV]
    refine vWrites_congr _ _ _ fun l hl hE => wordOf_congr fun j hj => hm _ ?_
    exact ⟨l, List.mem_range.1 hl, hE, by omega, by omega⟩
  | bload n D V R c =>
    have hB : Buf.bres s R = Buf.bres s' R := bres_congr (hr _ (by simp [TI.rd]))
      (hr _ (by simp [TI.rd])) (hr _ (by simp [TI.rd])) (hr _ (by simp [TI.rd]))
    have hV : (Reg.v V).Agree s s' := hr _ (by simp [TI.rd])
    simp only [TI.ws, Buf.bloadW]
    rw [← bvalid_congr hB hV c, ← baddr_congr hB hV c]
    refine vWrites_congr _ _ _ fun l hl _ => ?_
    split
    · rename_i hv
      exact wordOf_congr fun j hj => hm _ ⟨l, List.mem_range.1 hl, hv, by omega, by omega⟩
    · rfl
  | bstore => rfl

/-- **2. Dependence**: every cell other than the PC after the step depends only on its own value
before, the registers of `TI.rd` and the bytes of `TI.mrd`. -/
theorem _root_.RjLLVM.Gen.Target.TI.dep (i : TI) {s s' : WaveState cfg} {M M' : Bytes} (hr : ∀ r ∈ i.rd, r.Agree s s')
    (hm : ∀ a, i.mrd s a → M a = M' a) {x : Cell} (h1 : x ≠ .pcLo) (h2 : x ≠ .pcHi)
    (hx : s.readCell x = s'.readCell x) : (i.wave s M).readCell x = (i.wave s' M').readCell x := by
  rw [i.readCell_wave s M h1 h2, i.readCell_wave s' M' h1 h2, i.ws_dep hr hm, hx]

/-- **3. Memory frame**: a byte outside `TI.mwr` keeps its value. -/
theorem _root_.RjLLVM.Gen.Target.TI.mem_frame (i : TI) (s : WaveState cfg) (M : Bytes) {a : Nat} (ha : ¬ i.mwr s a) :
    i.mem s M a = M a := by
  cases i with
  | lstore n S V R =>
    simp only [TI.mem, lstoreMem]
    refine foldl_laneWrite_frame _ _ _ _ _ _ fun l hl hc => ha ?_
    rw [RjIsa.Verify.MachineMem.mem_lanesOf, BitVec.testBit_toNat] at hl
    exact ⟨l, hl.1, hl.2, hc⟩
  | bstore n V R S c =>
    simp only [TI.mem, lstoreMem]
    refine foldl_laneWrite_frame _ _ _ _ _ _ fun l hl hc => ha ?_
    obtain ⟨hl32, hv⟩ := Buf.mem_lanesOf_bmask.1 hl
    exact ⟨l, hl32, hv, hc⟩
  | _ => rfl

/-- **4. Memory dependence**: the bytes after the step depend only on the bytes before and the
registers of `TI.rd`. -/
theorem _root_.RjLLVM.Gen.Target.TI.mem_dep (i : TI) {s s' : WaveState cfg} (hr : ∀ r ∈ i.rd, r.Agree s s') (M : Bytes) :
    i.mem s M = i.mem s' M := by
  cases i with
  | lstore n S V R =>
    have he : Reg.exec.Agree s s' := hr _ (by simp [TI.rd])
    have hS : (Reg.s S).Agree s s' := hr _ (by simp [TI.rd])
    have hS1 : (Reg.s (S + 1)).Agree s s' := hr _ (by simp [TI.rd])
    have hV : (Reg.v V).Agree s s' := hr _ (by simp [TI.rd])
    have hR : (Reg.v R).Agree s s' := hr _ (by simp [TI.rd])
    simp only [TI.mem, lstoreMem]
    rw [execOf_congr he, laneAddrs_congr hS hS1 hV]
    refine foldl_laneWrite_congr _ _ (fun l j hj => ?_) _ _
    have : R + j / 4 = R := by rw [Nat.div_eq_of_lt (by omega)]; rfl
    simp only [laneByte, this, hR _ ⟨l, rfl⟩]
  | bstore n V R S c =>
    have hB : Buf.bres s R = Buf.bres s' R := bres_congr (hr _ (by simp [TI.rd]))
      (hr _ (by simp [TI.rd])) (hr _ (by simp [TI.rd])) (hr _ (by simp [TI.rd]))
    have hV : (Reg.v V).Agree s s' := hr _ (by simp [TI.rd])
    have hS : (Reg.v S).Agree s s' := hr _ (by simp [TI.rd])
    simp only [TI.mem, lstoreMem, Buf.bmask]
    rw [bvalid_congr hB hV c, baddr_congr hB hV c]
    refine foldl_laneWrite_congr _ _ (fun l j hj => ?_) _ _
    have : S + j / 4 = S := by rw [Nat.div_eq_of_lt (by omega)]; rfl
    simp only [laneByte, this, hS _ ⟨l, rfl⟩]
  | _ => rfl

/-- **5. Footprints**: `TI.mrd` and `TI.mwr` depend only on the registers of `TI.rd`. -/
theorem _root_.RjLLVM.Gen.Target.TI.foot_dep (i : TI) {s s' : WaveState cfg} (hr : ∀ r ∈ i.rd, r.Agree s s') :
    i.mrd s = i.mrd s' ∧ i.mwr s = i.mwr s' := by
  cases i with
  | sload cls n D cnt S off =>
    have hS : (Reg.s S).Agree s s' := hr _ (by simp [TI.rd])
    have hS1 : (Reg.s (S + 1)).Agree s s' := hr _ (by simp [TI.rd])
    refine ⟨?_, rfl⟩
    funext a
    simp only [TI.mrd, sA_congr hS hS1]
  | lload n D S V =>
    have he : Reg.exec.Agree s s' := hr _ (by simp [TI.rd])
    have hS : (Reg.s S).Agree s s' := hr _ (by simp [TI.rd])
    have hS1 : (Reg.s (S + 1)).Agree s s' := hr _ (by simp [TI.rd])
    have hV : (Reg.v V).Agree s s' := hr _ (by simp [TI.rd])
    refine ⟨?_, rfl⟩
    funext a
    simp only [TI.mrd, execOf_congr he, laneAddrs_congr hS hS1 hV]
  | lstore n S V R =>
    have he : Reg.exec.Agree s s' := hr _ (by simp [TI.rd])
    have hS : (Reg.s S).Agree s s' := hr _ (by simp [TI.rd])
    have hS1 : (Reg.s (S + 1)).Agree s s' := hr _ (by simp [TI.rd])
    have hV : (Reg.v V).Agree s s' := hr _ (by simp [TI.rd])
    refine ⟨rfl, ?_⟩
    funext a
    simp only [TI.mwr, execOf_congr he, laneAddrs_congr hS hS1 hV]
  | bload n D V R c =>
    have hB : Buf.bres s R = Buf.bres s' R := bres_congr (hr _ (by simp [TI.rd]))
      (hr _ (by simp [TI.rd])) (hr _ (by simp [TI.rd])) (hr _ (by simp [TI.rd]))
    have hV : (Reg.v V).Agree s s' := hr _ (by simp [TI.rd])
    refine ⟨?_, rfl⟩
    funext a
    simp only [TI.mrd, bvalid_congr hB hV c, baddr_congr hB hV c]
  | bstore n V R S c =>
    have hB : Buf.bres s R = Buf.bres s' R := bres_congr (hr _ (by simp [TI.rd]))
      (hr _ (by simp [TI.rd])) (hr _ (by simp [TI.rd])) (hr _ (by simp [TI.rd]))
    have hV : (Reg.v V).Agree s s' := hr _ (by simp [TI.rd])
    refine ⟨rfl, ?_⟩
    funext a
    simp only [TI.mwr, bvalid_congr hB hV c, baddr_congr hB hV c]
  | _ => exact ⟨rfl, rfl⟩

/-- The summary of a body instruction is sound for its step (`TI.wave`, `TI.mem`). -/
structure EffSound (i : TI) : Prop where
  frame : ∀ (s : WaveState cfg) (M : Bytes) (x : Cell), x ≠ .pcLo → x ≠ .pcHi →
    (∀ r ∈ i.wr, ¬ r.Has x) → (i.wave s M).readCell x = s.readCell x
  dep : ∀ (s s' : WaveState cfg) (M M' : Bytes), (∀ r ∈ i.rd, r.Agree s s') →
    (∀ a, i.mrd s a → M a = M' a) → ∀ x, x ≠ .pcLo → x ≠ .pcHi →
    s.readCell x = s'.readCell x → (i.wave s M).readCell x = (i.wave s' M').readCell x
  memFrame : ∀ (s : WaveState cfg) (M : Bytes) (a : Nat), ¬ i.mwr s a → i.mem s M a = M a
  memDep : ∀ (s s' : WaveState cfg) (M : Bytes), (∀ r ∈ i.rd, r.Agree s s') →
    i.mem s M = i.mem s' M
  footDep : ∀ (s s' : WaveState cfg), (∀ r ∈ i.rd, r.Agree s s') →
    i.mrd s = i.mrd s' ∧ i.mwr s = i.mwr s'

/-- **`decode_effects_sound`**: for every body instruction, the real register and memory
accesses of its step are within the summary `TI.rd`, `TI.wr`, `TI.mrd`, `TI.mwr`. -/
theorem decode_effects_sound (i : TI) : EffSound i where
  frame s M _ h1 h2 hx := i.frame s M h1 h2 hx
  dep _ _ _ _ hr hm _ h1 h2 hx := i.dep hr hm h1 h2 hx
  memFrame s M _ ha := i.mem_frame s M ha
  memDep _ _ M hr := i.mem_dep hr M
  footDep _ _ hr := i.foot_dep hr

/-- **The machine step is within the summary**: under the run invariant of `minv_ti`, the step of
the machine at a body instruction changes no cell outside `TI.wr` (other than the PC) and no
byte outside `TI.mwr`. -/
theorem machine_step_effects {inp : Inputs} (hrel : ∀ k, inp.releases k = []) {b : BitVec 64}
    {code : Array (BitVec 32)} {w0 : WaitCounters} {L : Layout} {st : Isa.cdna5.State cfg}
    {s : WaveState cfg} {M : Bytes} {k : Nat} {i : TI}
    (hroom : w0.kmcnt.toNat < 30 ∧ w0.lgkmcnt.toNat < 62 ∧ w0.vmcnt.toNat < 63 ∧
      w0.vscnt.toNat < 63)
    (hI : TI.Ok b code k i) (hpre : i.Pre w0 L s)
    (hJ : MInv inp b code w0 L st s M) (hpc : s.pc = b + BitVec.ofNat 64 (4 * k)) :
    ∃ u, (mmachine cfg Exec.Table.forms5 inp).step b () st = .next u ∧
      (∀ x, x ≠ .pcLo → x ≠ .pcHi → (∀ r ∈ i.wr, ¬ r.Has x) →
        u.slot.wave.readCell x = st.slot.wave.readCell x) ∧
      (∀ a, ¬ i.mwr s a → u.cu.mem.vm.mem.get a = st.cu.mem.vm.mem.get a) := by
  obtain ⟨-, u, hu, hJ', -⟩ := minv_ti hrel hroom hI hpre hJ hpc
  refine ⟨u, hu, fun x h1 h2 hx => ?_, fun a ha => ?_⟩
  · have e1 := congrArg (fun w => w.readCell x) hJ'.wave
    have e0 := congrArg (fun w => w.readCell x) hJ.wave
    simp only [readCell_withClocks] at e1 e0
    rw [e1, i.frame s M h1 h2 hx, ← e0]
  · rw [hJ'.mem, i.mem_frame s M ha, ← hJ.mem]

/-! ## Decoded instructions -/

/-- The operation of a decoded instruction. -/
inductive Op where
  /-- A body instruction (`RjLLVM.Gen.Target.classify`). -/
  | ti (t : TI)
  /-- `s_wait_xcnt imm`. -/
  | waitX (imm : Nat)
  /-- `s_setreg_imm32_b32` (writes a MODE field). -/
  | setreg
  /-- `s_mov_b64 s[D:D+1]` of an inline constant. -/
  | smovImm (D : Nat)
  | vnop
  | snop
  | endpgm
  | codeEnd
  /-- An `s_wait_*` of a class the table does not cover. -/
  | waitUnknown (cls : Nat)
  deriving DecidableEq, Repr

/-- The step of the operation has a proof of `decode_effects_sound` (the body instructions other
than `s_wait_xcnt`). -/
def Op.proved : Op → Bool
  | .ti _ => true
  | _ => false

/-- A decoded instruction: word offset in the text, class, size in words, SOPP immediate
(`simm16`, the low half of the first word), operation. -/
structure DI where
  k : Nat
  cls : Nat
  n : Nat
  imm : Nat
  op : Op
  deriving DecidableEq, Repr

/-- The number of SGPRs (`s0`-`s105`): a register operand of the summary is below it. -/
def sgprTop : Nat := 106

/-- The operation of a decoded instruction of `n` words, or `none` outside the supported set. -/
def classifyX (d : Decode.Cdna5.DecodedInst) (n : Nat) : Option Op :=
  let i := Step.Cdna5.instOfDecoded d
  let imm := (d.words.getD 0 0).toNat % 65536
  match d.cls with
  | 173 => some (.waitX imm)
  | 187 => some .setreg
  | 291 => some .vnop
  | 137 => some .snop
  | 159 => some .endpgm
  | 151 => some .codeEnd
  -- `buffer_load_b32`, `buffer_store_b32`: no row in the table (no buffer operation in the
  -- asynchronous model of lean-rj-isa).
  | 1393 => none
  | 1399 => none
  | 2 =>
    let D := (Cdna5.opnd i.dsts 0).ev
    let o := Cdna5.opnd i.srcs 0
    if D + 1 < sgprTop then
      if o.ev + 1 < sgprTop then (classify d n).map .ti
      else if 128 ≤ o.ev ∧ o.ev ≤ 208 then some (.smovImm D) else none
    else none
  | c =>
    if c ∈ unknownWaitClasses then some (.waitUnknown c)
    else
      match classify d n with
      | some (.sload cls n D cnt S off) =>
        if D + cnt ≤ sgprTop ∧ S + 1 < sgprTop then some (.ti (.sload cls n D cnt S off)) else none
      | some (.lload n D S V) => if S + 1 < sgprTop then some (.ti (.lload n D S V)) else none
      | some (.lstore n S V R) => if S + 1 < sgprTop then some (.ti (.lstore n S V R)) else none
      | some t => some (.ti t)
      | none => none

/-- Why a text is not covered: the word offset and the reason. -/
abbrev Gap := Nat × String

/-- Decode from word `k`; `fuel` bounds the number of instructions. -/
def decodeFrom (text : Array (BitVec 32)) : Nat → Nat → Except Gap (List DI)
  | 0, k => .error (k, "out of fuel")
  | fuel + 1, k =>
    if k = text.size then .ok []
    else if text.size < k then .error (k, "an instruction runs past the text")
    else
      match Decode.Cdna5.decodeWindow Decode.Cdna5.gfx1250Features (text.extract k text.size) with
      | .ok (d, n) =>
        if n = 0 then .error (k, "an empty instruction")
        else
          match classifyX d n with
          | none => .error (k, s!"class {d.cls} ({d.mnemonic}) is not in the supported set")
          | some op => do
            let P ← decodeFrom text fuel (k + n)
            pure (⟨k, d.cls, n, (d.words.getD 0 0).toNat % 65536, op⟩ :: P)
      | .error e => .error (k, s!"decode failure: {e}")

/-- The text as a list of decoded instructions. -/
def decodeText (text : Array (BitVec 32)) : Except Gap (List DI) :=
  decodeFrom text (text.size + 1) 0

/-! ## Effects -/

/-- What a wait instruction waits for. -/
inductive WaitK where
  /-- Counter `c` at most `n`. -/
  | ctr (c : Ctr) (n : Nat)
  /-- At most `n` XCNT-counted requests with sources not captured. -/
  | x (n : Nat)
  /-- A wait the table does not cover. -/
  | unknown (cls : Nat)
  deriving DecidableEq, Repr

/-- The effect summary of one instruction. -/
structure Eff where
  /-- Registers read (at the issue, or at the capture of a request). -/
  rd : List Reg := []
  /-- Registers written in the issue step. -/
  wr : List Reg := []
  /-- Registers written at the request's completion (not ready until then). -/
  pw : List Reg := []
  /-- The instruction issues a memory request. -/
  req : Bool := false
  /-- The request's counter, and the increment of the issue. -/
  ctr : Option Ctr := none
  inc : Nat := 0
  /-- XCNT counts the request until its sources are captured. -/
  xc : Bool := false
  /-- The request reads memory. -/
  mr : Bool := false
  /-- The request writes memory (not visible until the completion). -/
  mw : Bool := false
  wait : Option WaitK := none
  /-- `s_endpgm`. -/
  isEnd : Bool := false
  deriving DecidableEq, Repr

/-- The registers an operation reads: the body instruction's `TI.rd`, and MODE for the vector
ones (the VGPR MSBs of the operand decoding). -/
def Op.rd : Op → List Reg
  | .ti t =>
    match t with
    | .vbin (.s _) .. => t.rd
    | .vmov .. | .vbin .. | .vtern .. | .lload .. | .lstore .. | .bload .. | .bstore .. =>
      t.rd ++ [.mode]
    | _ => t.rd
  | _ => []

/-- The registers an operation writes (in the issue step or at the completion). -/
def Op.wr : Op → List Reg
  | .ti t => t.wr
  | .setreg => [.mode]
  | .smovImm D => [.s D, .s (D + 1)]
  | _ => []

theorem _root_.RjLLVM.Gen.Target.TI.rd_sub_op (t : TI) : ∀ r ∈ t.rd, r ∈ (Op.ti t).rd := by
  intro r hr
  cases t with
  | vbin op =>
    cases op <;> simp only [Op.rd, List.mem_append] <;> first | exact .inl hr | exact hr
  | _ => simp only [Op.rd, List.mem_append] <;> first | exact .inl hr | exact hr

/-- The wait of a row on the immediate `imm`. -/
def WaitSpec.on (imm : Nat) : WaitSpec → WaitK
  | .ctr c mask => .ctr c (imm &&& mask)
  | .xcnt mask => .x (imm &&& mask)

/-- **The effect of a decoded instruction**: registers from the decoded fields, timing columns
from the table row of its class. `none`: the class has no row, or a cell without evidence. -/
def effOf (d : DI) : Option Eff :=
  match d.op with
  | .waitUnknown c => some { wait := some (.unknown c) }
  | op =>
    match rowOf d.cls with
    | none => none
    | some row =>
      if row.evidenced then
        let async := row.writeback == .completion
        some { rd := op.rd
               wr := if async then [] else op.wr
               pw := if async then op.wr else []
               req := row.capture != .none
               ctr := row.counter.map (·.1)
               inc := (row.counter.map (·.2)).getD 0
               xc := row.capture == .xcnt
               mr := row.mem == .read
               mw := row.mem == .write
               wait := row.wait.map (WaitSpec.on d.imm)
               isEnd := row.ends }
      else none

end RjLLVM.Timing
