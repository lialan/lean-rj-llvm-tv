-- SPDX-License-Identifier: MIT
import RjLLVM.Gen.Target.Facts
import RjLLVM.Gen.CFG.Cond
import RjIsa.Logic.Cdna5.Auto.Cmpx
import RjIsa.Logic.Cdna5.Auto.SaluLanes

/-!
# Control flow, target side: the EXEC-mask and branch instructions

The machine facts of the instructions of divergent if/else code (gfx1250, `llc -O2`), at the
launch's register counts (`fillRegs`), in the form of `RjLLVM.Gen.Target.Prog`:

* `InstOkE`: an issue whose writes may set EXEC (`XPlainW`) to a mask of lanes 0-31; unlike
  `InstOkX` it may add lanes, and `ready_postE` keeps `Ready` when the VGPR write mask holds
  lanes 0-31;
* the CMPX of a 32-bit integer compare (`wCmpxF`), `s_and_not1_saveexec_b32` (`wSaveN1`), the
  32-bit SALU operations into `exec_lo` (`wExecOp`), with the closed forms of EXEC, the SGPRs, the
  VGPRs and VCC after them; the SALU mask operations into an SGPR (`wSalu`);
* `S_CBRANCH_EXECZ` to any word of the code (`BrOkT`);
* the 32-bit integer compares into VCC or an SGPR (`wCmpF`) and `v_cndmask_b32` (`wCnd`);
* facts by decode (`*_ok`) and one tactic per form (`cfg_fact_*`);
* the steps of the run invariant (`minv_e`, `minv_brt`).

On gfx1250 Wave32 EXEC is the low word: `execOf s = (s.readCell .execLo).setWidth 64`
(`execOf_lo`). The EXEC-writing SALU forms write `exec_lo` only (EXEC_HI is scalar scratch on a
Wave32 wave), and CMPX writes EXEC_HI under the zero lane mask; neither changes `execOf` beyond
the low word.

The CMPX and compare lemmas of `RjIsa.Logic.Cdna5.Auto.Cmp`/`Cmpx` are stated at
`gfx1250Full`; they are restated here at `fillRegs` (`cmpBodyF`, `exec_cmpxF`, `exec_cmpF`,
`commitX_execF`, `commitIs_vccF`, `commitIs_sdstF`).
-/

set_option maxRecDepth 100000

namespace RjLLVM.Gen.CFG.Target

open RjIsa RjIsa.Machine RjIsa.Exec RjIsa.Mem RjIsa.Logic RjIsa.Logic.Cdna5
  RjIsa.Logic.Examples.Cdna5 RjIsa.Logic.Cdna5.Auto
open RjIsa.Logic.Cdna5.MemLift hiding cfg
open RjLLVM.ISA
open RjIsa.Logic.Cdna5.Lift
open RjLLVM.Gen.Target
open RjIsa.Operand (Write Rd readLoc writeSet failed execMaskP writeSccW)

-- The launch's register counts (`fillRegs`: 128 SGPRs, 16 VGPRs).
attribute [local instance high] RjLLVM.ISA.fillRegs
set_option hygiene false in
local notation "cfg" => @WaveConfig.gfx1250R RjLLVM.ISA.fillRegs

/-! ## EXEC on a Wave32 -/

theorem laneMask_eq : (cfg).laneMask = BitVec.ofNat 64 (2 ^ 32 - 1) := by decide

theorem laneMask_getLsbD' (l : Nat) : (cfg).laneMask.getLsbD l = decide (l < 32) := by
  rw [laneMask_eq, BitVec.getLsbD_ofNat, Nat.testBit_two_pow_sub_one]
  by_cases h : l < 32
  · simp [h, show l < 64 by omega]
  · simp [h]

/-- EXEC is the low word. -/
theorem execOf_lo (s : WaveState cfg) : execOf s = (s.readCell .execLo).setWidth 64 := by
  rw [execOf_eq]
  apply BitVec.eq_of_getLsbD_eq
  intro l hl
  rw [BitVec.getLsbD_and, laneMask_getLsbD', pack, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
    BitVec.getLsbD_setWidth, BitVec.getLsbD_setWidth]
  by_cases h : l < 32
  · simp [h, show l < 64 by omega]
  · have hv : (s.readCell .execLo).getLsbD l = false := BitVec.getLsbD_of_ge _ l (by omega)
    simp [h, hv]

theorem setWidth_setWidth32 (v : BitVec 32) : (v.setWidth 64).setWidth 32 = v := by
  apply BitVec.eq_of_getLsbD_eq
  intro l hl
  simp [hl]

theorem execOf_setWidth (s : WaveState cfg) : (execOf s).setWidth 32 = s.readCell .execLo := by
  rw [execOf_lo, setWidth_setWidth32]

/-- The scalar source `exec_lo` is the low EXEC word. -/
theorem srcV_execLo_eq (s : WaveState cfg) (l : Nat) :
    srcV s .execLo l = (execOf s).setWidth 32 := by
  rw [execOf_setWidth]; rfl

/-- EXEC holds lanes 0-31 only. -/
theorem execOf_lt32 (t : WaveState cfg) : ∀ l, (execOf t).getLsbD l = true → l < 32 := by
  intro l hl
  refine Classical.byContradiction fun h => ?_
  rw [execOf_ge t (by omega)] at hl
  cases hl

/-! ## Issues that write EXEC -/

/-- The EXEC-writing issue at word `k`: from every `Ready` state there the step is the plain
issue of the `XPlainW` writes `W s`, after which EXEC holds lanes 0-31 only. EXEC may gain
lanes. -/
def InstOkE (b : BitVec 64) (code : Array (BitVec 32)) (k n : Nat)
    (W : WaveState cfg → List Write) : Prop :=
  k < code.size ∧ ∀ s : WaveState cfg, Ready s → s.pc = b + BitVec.ofNat 64 (4 * k) →
    XPlainW (W s) ∧ (∀ l, (execOf (issuePost s (W s) n)).getLsbD l = true → l < 32) ∧
    (aluMachine cfg).step b code s = .next (issuePost s (W s) n)

/-- An `XPlainW` issue keeps `Ready` when the VGPR write mask holds lanes 0-31 and EXEC after
the issue holds lanes 0-31 only. -/
theorem ready_postE {s : WaveState cfg} {ws : List Write} (n : Nat) (hr : Ready s)
    (hv : XPlainW ws) (hwm : ∀ l < 32, s.vgprWriteMaskView.getLsbD l = true)
    (h32 : ∀ l, (execOf (issuePost s ws n)).getLsbD l = true → l < 32) :
    Ready (issuePost s ws n) := by
  refine ⟨?_, ?_, fun l hl => ?_, ?_⟩
  · rw [issuable_issuePost n (status_applyWrites_x hv _ (.inl rfl))
      (status_applyWrites_x hv _ (.inr (.inl rfl))) (status_applyWrites_x hv _ (.inr (.inr rfl)))]
    exact hr.iss
  · have hm : (issuePost s ws n).mode = s.mode := mode_post_x n hv
    simp only [WaveState.vgprMsbMode, hm]
    exact hr.bank
  · rw [wm_post]
    exact hwm l (h32 l hl)
  · rw [issuePost_trap]
    exact hr.pend

/-- An issue that only removes EXEC lanes. -/
theorem instOkE_of_instOkX' {b : BitVec 64} {code : Array (BitVec 32)} {k n : Nat}
    {W : WaveState cfg → List Write} (h : InstOkX b code k n W) : InstOkE b code k n W :=
  ⟨h.1, fun s hr hpc =>
    let ⟨h1, _, h3⟩ := h.2 s hr hpc
    ⟨h1, execOf_lt32 _, h3⟩⟩

/-- `instOkE_of_instOkX'` with the bound of EXEC as a premise (it always holds:
`execOf_lt32`). -/
theorem instOkE_of_instOkX {b : BitVec 64} {code : Array (BitVec 32)} {k n : Nat}
    {W : WaveState cfg → List Write} (h : InstOkX b code k n W)
    (_h32 : ∀ s, Ready s → ∀ l, (execOf (issuePost s (W s) n)).getLsbD l = true → l < 32) :
    InstOkE b code k n W :=
  instOkE_of_instOkX' h

/-- An instruction whose decoded form passes `PlainAlu` and whose body has the `XPlainW`
writes `W s` on every `Ready` state. -/
theorem instOkE_of_body {b : BitVec 64} {code : Array (BitVec 32)} {k n : Nat}
    {d : Decode.Cdna5.DecodedInst} {W : WaveState cfg → List Write}
    (hp : PlainAlu d.cls = true) (hk : k < code.size) (hs : code.size < 2 ^ 32)
    (hd : Decode.Cdna5.decodeWindow Decode.Cdna5.gfx1250Features (code.extract k code.size) =
      .ok (d, n))
    (hsz : d.words.size = n)
    (hb : ∀ s : WaveState cfg, Ready s → bodyRun d s = .ok { writes := W s })
    (hw : ∀ s : WaveState cfg, XPlainW (W s)) : InstOkE b code k n W :=
  ⟨hk, fun s hr hpc => ⟨hw s, execOf_lt32 _,
    step_aluX hp hr (by rw [hpc]; exact Examples.V5.fetch_at b code k hk hs) hd hsz (hb s hr) rfl
      rfl (hw s)⟩⟩

/-! ## The compares at `fillRegs` (ported from `Auto/Cmp.lean`, `Auto/Cmpx.lean`) -/

section Cmp
open RjIsa.Exec.Cdna5 RjIsa.Operand.Cdna5 RjIsa.Exec.Hand.Cdna5

/-- `MirrorK` at `fillRegs`. -/
def MirrorKF (m : RjArith.Mirror) (P : BitVec 32 → BitVec 32 → Bool) : Prop :=
  (∀ (e : BitVec 64) (a b : Nat → BitVec 32), e.toNat < 2 ^ 32 → e.setWidth 32 ≠ 0#32 →
    ∃ out, m (frame32 (cfg).arithmeticFlags 0 e [("a", lanes32 a), ("b", lanes32 b)]) = .ok out ∧
      outMask out "d" = (cmpMask (e.setWidth 32) fun l => P (a l) (b l)).setWidth 64) ∧
  ∃ out, m (frame32 (cfg).arithmeticFlags 0 0 [("a", Glue.Cdna5.zeroInput 32),
    ("b", Glue.Cdna5.zeroInput 32)]) = .ok out ∧ outMask out "d" = 0

/-- The flags do not depend on the register counts. -/
theorem mirrorKF_of {m : RjArith.Mirror} {P : BitVec 32 → BitVec 32 → Bool} (h : MirrorK m P) :
    MirrorKF m P := h

/-- Every 32-bit integer compare entry (`CompareInt.mirrorWave32 .b32`). -/
theorem mirrorKF_int (sg : Bool) (p : RjArith.ComparePredicate) :
    MirrorKF (RjArith.Api.CompareInt.mirrorWave32 .b32 sg p) (icmp sg p) :=
  mirrorKF_of (mirrorK_int sg p)

/-- `cmpBody` at `fillRegs`. -/
def cmpBodyF (name : String) (m : RjArith.Mirror) (a b : Opnd)
    (commit : BitVec 64 → Rd (List Write)) : Body :=
  Glue.Cdna5.withSourceUb cfg [{ o := a }, { o := b }]
    (RjIsa.Exec.Hand.Cdna5.Vint.compareInputsUbP cfg { o := a } { o := b } 32 32 false) <|
  Glue.Cdna5.executeCompare cfg name m 32 32 0 { o := a } { o := b } false commit

/-- `set_exec` (CMPX). -/
theorem commitX_execF (x : RjIsa.Exec.Cdna5.Dpp.Ctx) (hx : x.dpp16 = false) (o : Opnd) :
    CommitX (fun r => Glue.Cdna5.runMaskCommit cfg o .exec
      (RjIsa.Exec.Hand.Cdna5.Dpp.Ctx.cmpResult x r)) := by
  intro v g
  have hl : RjIsa.lo32 (cfg).laneMask = BitVec.allOnes 32 := by decide
  have hh : RjIsa.hi32 (cfg).laneMask = 0 := by decide
  simp only [Glue.Cdna5.runMaskCommit, RjIsa.Exec.Hand.Cdna5.Dpp.Ctx.cmpResult, hx,
    Bool.false_eq_true, ↓reduceIte, Rd.run_pure', RjIsa.Operand.setExecW, hl, hh, lo32_setWidth,
    hi32_setWidth, wExec, Write.word]

/-- `set_vcc_mask` (VOPC). -/
theorem commitIs_vccF (x : RjIsa.Exec.Cdna5.Dpp.Ctx) (hx : x.dpp16 = false) (o : Opnd) :
    CommitIs (fun r => Glue.Cdna5.runMaskCommit cfg o .vcc
      (RjIsa.Exec.Hand.Cdna5.Dpp.Ctx.cmpResult x r)) .vccLo true := by
  intro v g
  have hl : RjIsa.lo32 (cfg).laneMask = BitVec.allOnes 32 := by decide
  have hh : RjIsa.hi32 (cfg).laneMask = 0 := by decide
  have hw : (cfg).waveSize = .w32 := rfl
  have hv0 : (cfg).vccCell false = .vccLo := rfl
  have hv1 : (cfg).vccCell true = .vccHi := rfl
  simp only [hw, hv0, hv1, Glue.Cdna5.runMaskCommit, RjIsa.Exec.Hand.Cdna5.Dpp.Ctx.cmpResult, hx,
    Bool.false_eq_true, ↓reduceIte, Rd.run_pure', RjIsa.Operand.setVccW, hl, hh, lo32_setWidth,
    hi32_setWidth, wMask, Write.word]

/-- `write_wave_mask_scalar(sdst)` (VOP3) to an SGPR `s0`-`s101`. -/
theorem commitIs_sdstF (x : RjIsa.Exec.Cdna5.Dpp.Ctx) (hx : x.dpp16 = false) {o : Opnd} {k : Nat}
    (h : sdstOf? o = some k) :
    CommitIs (fun r => Glue.Cdna5.runMaskCommit cfg o .sdst
      (RjIsa.Exec.Hand.Cdna5.Dpp.Ctx.cmpResult x r)) (.sgpr k) false := by
  intro v g
  have hw : (cfg).waveSize = .w32 := rfl
  simp only [Glue.Cdna5.runMaskCommit, RjIsa.Exec.Hand.Cdna5.Dpp.Ctx.cmpResult, hx,
    Bool.false_eq_true, ↓reduceIte, writeWaveMaskScalarP, hw, lo32_setWidth,
    writeScalar32P_sdst h, wMask]

section
variable {s : WaveState cfg}

/-- The body of a 32-bit compare without modifiers, with the commit `commit` of its mask. -/
theorem exec_cmpGen {name : String} {m : RjArith.Mirror} {P : BitVec 32 → BitVec 32 → Bool}
    {a b : Opnd} {commit : BitVec 64 → Rd (List Write)} {C : BitVec 32 → List Write}
    {va vb : Nat → BitVec 32}
    (hxa : ([a, b].any fun o => RjIsa.Operand.scalarPairCrossesRegion cfg o.ev) = false)
    (ha : LaneSrc s a va) (hbs : LaneSrc s b vb)
    (hc : ∀ (v : BitVec 32) (g : RjIsa.Operand.Loc → BitVec 64),
      (commit (v.setWidth 64)).run g = C v)
    (hm : MirrorKF m P) :
    (ExceptT.run (cmpBodyF name m a b commit)).run (readLoc s) =
      .ok { writes := C (cmpMask ((execOf s).setWidth 32) fun l => P (va l) (vb l)) } := by
  have hex : (execMaskP cfg).run (readLoc s) = execOf s := rfl
  have hu : ([({ o := a } : Src), { o := b }].any fun t =>
      RjIsa.Operand.scalarPairCrossesRegion cfg t.o.ev) = false := by
    simpa using hxa
  unfold cmpBodyF Glue.Cdna5.withSourceUb
  rw [hu]
  simp only [Bool.cond_false]
  have h64 : ((32 : Nat) == 64) = false := rfl
  have h16 : ((32 : Nat) == 16) = false := rfl
  by_cases h0 : execOf s = 0
  · obtain ⟨out, hout, hd⟩ := hm.2
    have hz : cmpMask ((execOf s).setWidth 32) (fun l => P (va l) (vb l)) = 0 := by
      rw [h0]; exact cmpMask_zero _
    have hc0 := hc 0 (readLoc s)
    have hz64 : ((0 : BitVec 32).setWidth 64) = 0 := by decide
    rw [hz64] at hc0
    rw [hz]
    unfold Glue.Cdna5.executeCompare Glue.Cdna5.compareInputsP
    simp only [run_bindX, run_liftRd, hex, h0, Bool.false_or, beq_self_eq_true, ↓reduceIte,
      Rd.run_pure', failed_nil, Bool.false_eq_true]
    rw [callMirror_ok hout]
    simp only [run_bindX, run_liftRd, hd, hc0, run_pureX, List.nil_append]
  · have h0' : (execOf s == 0) = false := by simpa using h0
    obtain ⟨hw1, hw2⟩ := srcInput_lane ha (execOf s)
    obtain ⟨hv1, hv2⟩ := srcInput_lane hbs (execOf s)
    generalize hva : (srcInput32P cfg { o := a } (execOf s)).run (readLoc s) = va' at hw1 hw2
    generalize hvb : (srcInput32P cfg { o := b } (execOf s)).run (readLoc s) = vb' at hv1 hv2
    obtain ⟨va', wa⟩ := va'
    obtain ⟨vb', wb⟩ := vb'
    simp only at hw1 hw2 hv1 hv2
    subst hw1 hv1
    obtain ⟨out, hout, hd⟩ := hm.1 (execOf s) va' vb' (execOf_lt s)
      (setWidth_ne (execOf_lt s) h0)
    have hmask : (cmpMask ((execOf s).setWidth 32) fun l => P (va' l) (vb' l)) =
        cmpMask ((execOf s).setWidth 32) fun l => P (va l) (vb l) := by
      apply cmpMask_congr
      intro l hl he
      rw [setWidth_getLsbD hl] at he
      rw [hw2 l hl he, hv2 l hl he]
    unfold Glue.Cdna5.executeCompare Glue.Cdna5.compareInputsP Glue.Cdna5.compareInputP
    simp only [run_bindX, run_liftRd, hex, h0', Bool.or_false, Bool.false_eq_true, ↓reduceIte,
      h64, h16, Rd.run_bind, Rd.run_pure', srcInput32BytesP_F, hva, hvb, List.append_nil,
      failed_nil]
    rw [callMirror_ok hout]
    simp only [run_bindX, run_liftRd, hd, hc _ (readLoc s), hmask, run_pureX, List.nil_append]

end

end Cmp

/-! ## Cells after an issue -/

/-- A cell outside the writes keeps its value across the issue. -/
theorem readCell_post_of {s : WaveState cfg} {ws : List Write} (n : Nat) {x : Cell}
    (hx : ∀ w ∈ ws, Operand.Loc.cell x ∉ w.locs) (h1 : x ≠ .pcLo) (h2 : x ≠ .pcHi) :
    (issuePost s ws n).readCell x = s.readCell x := by
  refine readCell_issuePost_of s ws n ?_ h1 h2
  intro hm
  simp only [writeSet, List.mem_flatMap] at hm
  obtain ⟨w, hw, hl⟩ := hm
  exact hx w hw hl

theorem locs_word (x : Cell) (v : BitVec 32) : (Write.word x v).locs = [.cell x] := rfl

theorem not_mem_locs_word {x y : Cell} (h : x ≠ y) (v : BitVec 32) :
    Operand.Loc.cell x ∉ (Write.word y v).locs := by
  rw [locs_word]
  simp [h]

theorem not_mem_locs_bits {x y : Cell} (h : x ≠ y) (m v : BitVec 32) :
    Operand.Loc.cell x ∉ (Write.bits y m v).locs := by
  simp [Write.locs, h]

theorem not_mem_locs_scc {x : Cell} (h : x ≠ .status) (c : Bool) :
    ∀ w ∈ writeSccW c, Operand.Loc.cell x ∉ w.locs := by
  intro w hw
  simp only [writeSccW, List.mem_singleton] at hw
  subst hw
  exact not_mem_locs_bits h _ _

/-! ## CMPX -/

/-- A CMPX of sources `a`, `c` by `P`: EXEC becomes the lanes of EXEC where `P` holds. -/
def wCmpxF (P : BitVec 32 → BitVec 32 → Bool) (a c : SrcK) (s : WaveState cfg) : List Write :=
  wExec (cmpMask ((execOf s).setWidth 32) fun l => P (srcV s a l) (srcV s c l))

theorem xplain_wExecF (v : BitVec 32) : XPlainW (wExec v) :=
  xplainW_cons rfl (xplainW_cons rfl xplainW_nil)

theorem inBounds_execLo : Cell.InBounds cfg .execLo := by decide
theorem inBounds_execHi : Cell.InBounds cfg .execHi := by decide

/-- EXEC after the commit of `v`: `v`. -/
theorem execOf_wExecF (s : WaveState cfg) (v : BitVec 32) (n : Nat) :
    execOf (issuePost s (wExec v) n) = v.setWidth 64 := by
  rw [execOf_lo, readCell_issuePost_eq s _ n (by simp) (by simp)]
  simp [wExec, inBounds_execLo]

/-- A cell other than EXEC keeps its value across the commit. -/
theorem readCell_wExec (s : WaveState cfg) (v : BitVec 32) (n : Nat) {x : Cell}
    (h1 : x ≠ .execLo) (h2 : x ≠ .execHi) (h3 : x ≠ .pcLo) (h4 : x ≠ .pcHi) :
    (issuePost s (wExec v) n).readCell x = s.readCell x :=
  readCell_post_of n (fun w hw => by
    simp only [wExec, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact not_mem_locs_word h1 _
    · exact not_mem_locs_bits h2 _ _) h3 h4

theorem xplain_wCmpxF (P : BitVec 32 → BitVec 32 → Bool) (a c : SrcK) (s : WaveState cfg) :
    XPlainW (wCmpxF P a c s) := xplain_wExecF _

/-- **EXEC after a CMPX**: the lanes of EXEC where `P` holds. -/
theorem execOf_wCmpxF (s : WaveState cfg) (P : BitVec 32 → BitVec 32 → Bool) (a c : SrcK)
    (n : Nat) :
    execOf (issuePost s (wCmpxF P a c s) n) =
      (cmpMask ((execOf s).setWidth 32) fun l => P (srcV s a l) (srcV s c l)).setWidth 64 :=
  execOf_wExecF s _ n

theorem sgpr_wCmpxF (s : WaveState cfg) (P : BitVec 32 → BitVec 32 → Bool) (a c : SrcK)
    (n j : Nat) : (issuePost s (wCmpxF P a c s) n).readCell (.sgpr j) = s.readCell (.sgpr j) :=
  readCell_wExec s _ n (by simp) (by simp) (by simp) (by simp)

theorem vgpr_wCmpxF (s : WaveState cfg) (P : BitVec 32 → BitVec 32 → Bool) (a c : SrcK)
    (n r l : Nat) :
    (issuePost s (wCmpxF P a c s) n).readCell (.vgpr r l) = s.readCell (.vgpr r l) :=
  readCell_wExec s _ n (by simp) (by simp) (by simp) (by simp)

theorem vccLo_wCmpxF (s : WaveState cfg) (P : BitVec 32 → BitVec 32 → Bool) (a c : SrcK)
    (n : Nat) : (issuePost s (wCmpxF P a c s) n).readCell .vccLo = s.readCell .vccLo :=
  readCell_wExec s _ n (by simp) (by simp) (by simp) (by simp)

section
open RjIsa.Exec.Cdna5 RjIsa.Operand.Cdna5 RjIsa.Exec.Hand.Cdna5

/-- **A 32-bit integer CMPX without modifiers** (VOPC): `instOkX_cmpx` at `fillRegs`. -/
theorem instOkE_cmpx {b : BitVec 64} {code : Array (BitVec 32)} {k n : Nat}
    {d : Decode.Cdna5.DecodedInst} {f : Cdna5.Form} {bd : WaveConfig → Cdna5.Inst → Body}
    {name : String} {m : RjArith.Mirror} {P : BitVec 32 → BitVec 32 → Bool} {a c : Opnd}
    {commit : BitVec 64 → Rd (List Write)} {ka kc : SrcK}
    (hp : PlainAlu d.cls = true) (hk : k < code.size) (hs : code.size < 2 ^ 32)
    (hd : Decode.Cdna5.decodeWindow Decode.Cdna5.gfx1250Features (code.extract k code.size) =
      .ok (d, n))
    (hsz : d.words.size = n) (hf : Table.forms5 d.cls = some f) (hkern : f.kernel = .body bd)
    (hsalu : f.isSalu = false) (hm : MirrorKF m P)
    (hbody : bd cfg (Step.Cdna5.instOfDecoded d) = cmpBodyF name m a c commit)
    (hxa : ([a, c].any fun o => RjIsa.Operand.scalarPairCrossesRegion cfg o.ev) = false)
    (ha : SrcIs a ka) (hc : SrcIs c kc) (hcm : CommitX commit) :
    InstOkE b code k n (wCmpxF P ka kc) :=
  instOkE_of_body hp hk hs hd hsz
    (fun s hr => bodyRun_of hf hkern hsalu (by
      rw [hbody]
      exact exec_cmpGen hxa (laneSrc_srcIs hr.bank ha) (laneSrc_srcIs hr.bank hc) hcm hm))
    (fun s => xplain_wExecF _)

/-! ## Compares into VCC or an SGPR -/

/-- A compare of sources `a`, `c` by `P` committed to cell `x` (and VCC_HI, `hi`): `wCmp` at
`fillRegs`. -/
def wCmpF (x : Cell) (hi : Bool) (P : BitVec 32 → BitVec 32 → Bool) (a c : SrcK)
    (s : WaveState cfg) : List Write :=
  wMask x hi (cmpMask ((execOf s).setWidth 32) fun l => P (srcV s a l) (srcV s c l))

theorem plain_wCmpF {x : Cell} (hx : okWrite (.word x 0) = true) (hi : Bool)
    (P : BitVec 32 → BitVec 32 → Bool) (a c : SrcK) (s : WaveState cfg) :
    PlainW (wCmpF x hi P a c s) := by
  unfold wCmpF wMask
  apply plainW_cons (by simpa [okWrite, Write.word] using hx)
  cases hi
  · exact plainW_nil
  · exact plainW_cons (by decide) plainW_nil

/-- A 32-bit integer compare without modifiers (VOPC or VOP3, not CMPX): `instOk_cmp` at
`fillRegs`. -/
theorem instOk_cmpF {b : BitVec 64} {code : Array (BitVec 32)} {k n : Nat}
    {d : Decode.Cdna5.DecodedInst} {f : Cdna5.Form} {bd : WaveConfig → Cdna5.Inst → Body}
    {name : String} {m : RjArith.Mirror} {P : BitVec 32 → BitVec 32 → Bool} {a c : Opnd}
    {commit : BitVec 64 → Rd (List Write)} {ka kc : SrcK} {x : Cell} {hi : Bool}
    (hp : PlainAlu d.cls = true) (hk : k < code.size) (hs : code.size < 2 ^ 32)
    (hd : Decode.Cdna5.decodeWindow Decode.Cdna5.gfx1250Features (code.extract k code.size) =
      .ok (d, n))
    (hsz : d.words.size = n) (hf : Table.forms5 d.cls = some f) (hkern : f.kernel = .body bd)
    (hsalu : f.isSalu = false) (hm : MirrorKF m P)
    (hbody : bd cfg (Step.Cdna5.instOfDecoded d) = cmpBodyF name m a c commit)
    (hxa : ([a, c].any fun o => RjIsa.Operand.scalarPairCrossesRegion cfg o.ev) = false)
    (ha : SrcIs a ka) (hc : SrcIs c kc) (hcm : CommitIs commit x hi)
    (hx : okWrite (.word x 0) = true) :
    InstOk b code k n (wCmpF x hi P ka kc) :=
  instOk_of_body hp hk hs hd hsz
    (fun s hr => bodyRun_of hf hkern hsalu (by
      rw [hbody]
      exact exec_cmpGen hxa (laneSrc_srcIs hr.bank ha) (laneSrc_srcIs hr.bank hc) hcm hm))
    (plain_wCmpF hx hi P ka kc)

end

/-- The mask of a compare into cell `x`. -/
theorem cell_wCmpF (s : WaveState cfg) (x : Cell) (hx : x.InBounds cfg) (hi : Bool)
    (P : BitVec 32 → BitVec 32 → Bool) (a c : SrcK) (n : Nat) (h1 : x ≠ .pcLo) (h2 : x ≠ .pcHi)
    (h3 : x ≠ .vccHi) :
    (issuePost s (wCmpF x hi P a c s) n).readCell x =
      cmpMask ((execOf s).setWidth 32) fun l => P (srcV s a l) (srcV s c l) := by
  rw [readCell_issuePost_eq s _ n h1 h2]
  cases hi <;> simp [wCmpF, wMask, hx, Ne.symm h3]

/-- A cell other than the compare's destination and VCC_HI keeps its value. -/
theorem readCell_wCmpF (s : WaveState cfg) (x : Cell) (hi : Bool)
    (P : BitVec 32 → BitVec 32 → Bool) (a c : SrcK) (n : Nat) {y : Cell} (hy : y ≠ x)
    (h0 : y ≠ .vccHi) (h1 : y ≠ .pcLo) (h2 : y ≠ .pcHi) :
    (issuePost s (wCmpF x hi P a c s) n).readCell y = s.readCell y := by
  refine readCell_post_of n (fun w hw => ?_) h1 h2
  simp only [wCmpF, wMask, List.mem_cons] at hw
  rcases hw with rfl | hw
  · exact not_mem_locs_word hy _
  · cases hi
    · simp at hw
    · simp only [↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hw
      subst hw
      exact not_mem_locs_bits h0 _ _

theorem execOf_wCmpF (s : WaveState cfg) (x : Cell) (hi : Bool)
    (P : BitVec 32 → BitVec 32 → Bool) (a c : SrcK) (n : Nat) (hx : x ≠ .execLo) :
    execOf (issuePost s (wCmpF x hi P a c s) n) = execOf s := by
  rw [execOf_lo, execOf_lo, readCell_wCmpF s x hi P a c n (fun h => hx h.symm) (by simp) (by simp)
    (by simp)]

theorem vgpr_wCmpF (s : WaveState cfg) (x : Cell) (hx : ∀ r l, x ≠ .vgpr r l) (hi : Bool)
    (P : BitVec 32 → BitVec 32 → Bool) (a c : SrcK) (n r l : Nat) :
    (issuePost s (wCmpF x hi P a c s) n).readCell (.vgpr r l) = s.readCell (.vgpr r l) :=
  readCell_wCmpF s x hi P a c n (fun h => hx r l h.symm) (by simp) (by simp) (by simp)

/-! ## `v_cndmask_b32` -/

/-- **The VGPRs after `v_cndmask_b32 vR, a, c` under the condition cell `x`.** -/
theorem vgpr_wCnd (s : WaveState cfg) {r : Nat} (hr : r < 1024) (a c : SrcK) (x : Cell)
    (n r' l : Nat) :
    (issuePost s (wCnd r a c x s) n).readCell (.vgpr r' l) =
      if r = r' ∧ l < 32 ∧ (execOf s).getLsbD l = true then
        (if (s.readCell x).getLsbD l then srcV s c l else srcV s a l)
      else s.readCell (.vgpr r' l) := by
  rw [readCell_issuePost_eq s _ n (by simp) (by simp)]
  exact cellAfter_vWrites_range r _ _ r' l hr _

/-- A cell other than the VGPRs keeps its value across `v_cndmask_b32`. -/
theorem readCell_wCnd (s : WaveState cfg) (r : Nat) (a c : SrcK) (x : Cell) (n : Nat) {y : Cell}
    (hy : ∀ r' l, y ≠ .vgpr r' l) (h1 : y ≠ .pcLo) (h2 : y ≠ .pcHi) :
    (issuePost s (wCnd r a c x s) n).readCell y = s.readCell y := by
  rw [readCell_issuePost_eq s _ n h1 h2]
  exact cellAfter_vWrites_other r _ _ hy _ _

theorem sgpr_wCnd (s : WaveState cfg) (r : Nat) (a c : SrcK) (x : Cell) (n j : Nat) :
    (issuePost s (wCnd r a c x s) n).readCell (.sgpr j) = s.readCell (.sgpr j) :=
  readCell_wCnd s r a c x n (by simp) (by simp) (by simp)

theorem vccLo_wCnd (s : WaveState cfg) (r : Nat) (a c : SrcK) (x : Cell) (n : Nat) :
    (issuePost s (wCnd r a c x s) n).readCell .vccLo = s.readCell .vccLo :=
  readCell_wCnd s r a c x n (by simp) (by simp) (by simp)

theorem execOf_wCnd (s : WaveState cfg) (r : Nat) (a c : SrcK) (x : Cell) (n : Nat) :
    execOf (issuePost s (wCnd r a c x s) n) = execOf s := by
  rw [execOf_lo, execOf_lo, readCell_wCnd s r a c x n (by simp) (by simp) (by simp)]

/-! ## SALU operations into `exec_lo` and `s_and_not1_saveexec_b32` -/

section Salu
open RjIsa.Exec.Cdna5 RjIsa.Operand.Cdna5
open RjIsa.Exec.Cdna5.Salu (In Out opAt)

/-- A plain scalar destination that selects EXEC_LO (126). -/
def execLoDst (o : Opnd) : Bool := o.writable && !o.isVgpr && o.ev == 126

theorem writeScalar32P_execLo {o : Opnd} (h : execLoDst o = true) (v : BitVec 32)
    (g : RjIsa.Operand.Loc → BitVec 64) :
    (writeScalar32P cfg o v).run g = [.word .execLo v] := by
  simp only [execLoDst, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at h
  obtain ⟨⟨hw, hv⟩, he⟩ := h
  have hf : (cfg).family.usesLegacyFlatScratchSgprs = false := rfl
  have hn : RjIsa.Operand.scalarSelectorIsNull (cfg).family 126 = false := rfl
  simp [writeScalar32P, hv, writeScalarExecP, hw, RjIsa.Operand.resolveDstWriteP, he, hf, hn,
    RjIsa.Operand.Sel.sgprLast, RjIsa.Operand.Sel.vccLo, RjIsa.Operand.Sel.vccHi,
    RjIsa.Operand.Sel.ttmpFirst, RjIsa.Operand.Sel.ttmpLast, RjIsa.Operand.Cdna5.m0Ev,
    RjIsa.Operand.Sel.modernM0, RjIsa.Operand.Sel.execLo, RjIsa.Operand.Sel.flatScratchLo,
    RjIsa.Operand.Sel.flatScratchHi]

theorem scc_bne (c : Bool) : (RjArith.Scalar.scc c != 0#32) = c := by
  cases c <;> rfl

theorem scc_bne0 (c : Bool) : (RjArith.Scalar.scc c != (0 : BitVec 32)) = c := by
  cases c <;> rfl

theorem ofNat_mod_setWidth (x : BitVec 64) :
    BitVec.ofNat 32 (x.toNat % 4294967296) = x.setWidth 32 := by
  apply BitVec.eq_of_toNat_eq
  simp

theorem ofNat_not_setWidth (x : BitVec 64) :
    BitVec.ofNat 32 (4294967295 - x.toNat % 4294967296) = ~~~(x.setWidth 32) := by
  apply BitVec.eq_of_toNat_eq
  have h : x.toNat % 4294967296 < 4294967296 := Nat.mod_lt _ (by decide)
  simp only [BitVec.toNat_ofNat, BitVec.toNat_not, BitVec.toNat_setWidth]
  omega

theorem writeOuts_execLo {sp : Exec.Cdna5.Salu.Spec} {ops : List Opnd} {vals : List (BitVec 64)}
    (hd : execLoDst (opAt ops 2) = true) (r : BitVec 32 × BitVec 32)
    (g : RjIsa.Operand.Loc → BitVec 64) :
    (Glue.Cdna5.Scalar.writeOuts cfg ops (Exec.Cdna5.Salu.outVal (SShape.s2c.out r) sp vals)
      SShape.s2c.outsOf).run g = .word .execLo r.1 :: writeSccW (r.2 != 0) := by
  simp [SShape.outsOf, SShape.hasD, SShape.hasScc, SShape.out,
    Glue.Cdna5.Scalar.writeOuts, Glue.Cdna5.Scalar.writeOut, Rd.run_bind,
    Exec.Cdna5.Salu.outVal, RjIsa.Exec.Salu.outNat?, RjArith.Scalar.out, RjArith.Output.mask,
    writeScalar32P_execLo hd, setWidth64_ne']

/-- The SALU body of shape `s2c` into `exec_lo`. -/
theorem exec_sexec {sp : Exec.Cdna5.Salu.Spec} {ops : List Opnd}
    {K : BitVec 32 → BitVec 32 → Bool → BitVec 32 × BitVec 32} {ka kb : SrcK}
    {s : WaveState cfg}
    (hsh : shapeOf sp = some .s2c) (hm : MirrorS .s2c sp.mirror K) (ha : SSrc (opAt ops 0) ka)
    (hb : SSrc (opAt ops 1) kb) (hd : execLoDst (opAt ops 2) = true) :
    (ExceptT.run (Glue.Cdna5.Scalar.run cfg sp ops)).run (readLoc s) =
      .ok { writes := .word .execLo (K (srcV s ka 0) (srcV s kb 0) (sccOf s)).1 ::
        writeSccW ((K (srcV s ka 0) (srcV s kb 0) (sccOf s)).2 != 0) } := by
  obtain ⟨hg, hf, hx, hi, hargs, ho⟩ := shapeOf_spec hsh
  have hr := readIns_shape (s := s) (sh := .s2c) ha (fun _ => hb)
  rw [← hi] at hr
  have hmf : sp.mirror (Glue.Cdna5.Scalar.frameOf (cfg).arithmeticFlags sp
      (SShape.s2c.vals (srcV s ka 0) (srcV s kb 0) (sccOf s))) =
      .ok (SShape.s2c.out (K (srcV s ka 0) (srcV s kb 0) (sccOf s))) := by
    rw [frameOf_shape hargs hx]
    exact hm _ _ _
  rw [run_salu hg hf hr hmf, ho, writeOuts_execLo hd]

/-- A 32-bit SALU operation `F` of sources `a`, `c` into `exec_lo`, and SCC (`F a c ≠ 0`). -/
def wExecOp (F : BitVec 32 → BitVec 32 → BitVec 32) (a c : SrcK) (s : WaveState cfg) :
    List Write :=
  .word .execLo (F (srcV s a 0) (srcV s c 0)) :: writeSccW (F (srcV s a 0) (srcV s c 0) != 0)

theorem xplain_writeSccW (c : Bool) : XPlainW (writeSccW c) :=
  xplainW_of_plainW (plainW_writeSccW c)

theorem xplain_wExecOp (F : BitVec 32 → BitVec 32 → BitVec 32) (a c : SrcK) (s : WaveState cfg) :
    XPlainW (wExecOp F a c s) :=
  xplainW_cons rfl (xplain_writeSccW _)

/-- **A 32-bit SALU operation into `exec_lo`** (shape `s2c`: `s_and_b32`, `s_or_b32`,
`s_xor_b32`, `s_and_not1_b32`, ...) whose kernel is `withScc ∘ F`. -/
theorem instOkE_sexec {b : BitVec 64} {code : Array (BitVec 32)} {k n : Nat}
    {d : Decode.Cdna5.DecodedInst} {f : Cdna5.Form} {bd : WaveConfig → Cdna5.Inst → Body}
    {sp : Exec.Cdna5.Salu.Spec} {ops : List Opnd} {m : RjArith.Mirror}
    {K : BitVec 32 → BitVec 32 → Bool → BitVec 32 × BitVec 32}
    {F : BitVec 32 → BitVec 32 → BitVec 32} {ka kb : SrcK}
    (hp : PlainAlu d.cls = true) (hk : k < code.size) (hs : code.size < 2 ^ 32)
    (hd : Decode.Cdna5.decodeWindow Decode.Cdna5.gfx1250Features (code.extract k code.size) =
      .ok (d, n))
    (hsz : d.words.size = n) (hf : Table.forms5 d.cls = some f) (hkern : f.kernel = .body bd)
    (hbody : bd cfg (Step.Cdna5.instOfDecoded d) = Glue.Cdna5.Scalar.runForm cfg sp ops)
    (hx : (ops.any fun o => RjIsa.Operand.scalarPairCrossesRegion cfg o.ev) = false)
    (hn : noTtmp (Step.Cdna5.instOfDecoded d).dsts = true)
    (hsh : shapeOf sp = some .s2c) (hmir : sp.mirror = m) (hm : MirrorS .s2c m K)
    (hK : ∀ a b c, K a b c = RjArith.Scalar.withScc (F a b))
    (ha : SSrc (opAt ops 0) ka) (hb : SSrc (opAt ops 1) kb)
    (hdst : execLoDst (opAt ops 2) = true) :
    InstOkE b code k n (wExecOp F ka kb) :=
  instOkE_of_body hp hk hs hd hsz
    (fun s _ => bodyRun_of_noTtmp hf hkern hn (by
      rw [hbody]
      unfold Glue.Cdna5.Scalar.runForm
      rw [hx]
      simp only [Bool.cond_false]
      rw [exec_sexec hsh (hmir ▸ hm) ha hb hdst, hK]
      simp only [wExecOp, RjArith.Scalar.withScc, scc_bne0]))
    (xplain_wExecOp F ka kb)

/-- **EXEC after a SALU operation into `exec_lo`**: its result. -/
theorem execOf_wExecOp (s : WaveState cfg) (F : BitVec 32 → BitVec 32 → BitVec 32) (a c : SrcK)
    (n : Nat) :
    execOf (issuePost s (wExecOp F a c s) n) = (F (srcV s a 0) (srcV s c 0)).setWidth 64 := by
  rw [execOf_lo, readCell_issuePost_eq s _ n (by simp) (by simp)]
  simp [wExecOp, writeSccW, inBounds_execLo]

/-- A cell other than EXEC_LO and STATUS keeps its value. -/
theorem readCell_wExecOp (s : WaveState cfg) (F : BitVec 32 → BitVec 32 → BitVec 32) (a c : SrcK)
    (n : Nat) {x : Cell} (h1 : x ≠ .execLo) (h2 : x ≠ .status) (h3 : x ≠ .pcLo) (h4 : x ≠ .pcHi) :
    (issuePost s (wExecOp F a c s) n).readCell x = s.readCell x :=
  readCell_post_of n (fun w hw => by
    simp only [wExecOp, List.mem_cons] at hw
    rcases hw with rfl | hw
    · exact not_mem_locs_word h1 _
    · exact not_mem_locs_scc h2 _ w hw) h3 h4

theorem sgpr_wExecOp (s : WaveState cfg) (F : BitVec 32 → BitVec 32 → BitVec 32) (a c : SrcK)
    (n j : Nat) : (issuePost s (wExecOp F a c s) n).readCell (.sgpr j) = s.readCell (.sgpr j) :=
  readCell_wExecOp s F a c n (by simp) (by simp) (by simp) (by simp)

theorem vgpr_wExecOp (s : WaveState cfg) (F : BitVec 32 → BitVec 32 → BitVec 32) (a c : SrcK)
    (n r l : Nat) :
    (issuePost s (wExecOp F a c s) n).readCell (.vgpr r l) = s.readCell (.vgpr r l) :=
  readCell_wExecOp s F a c n (by simp) (by simp) (by simp) (by simp)

theorem vccLo_wExecOp (s : WaveState cfg) (F : BitVec 32 → BitVec 32 → BitVec 32) (a c : SrcK)
    (n : Nat) : (issuePost s (wExecOp F a c s) n).readCell .vccLo = s.readCell .vccLo :=
  readCell_wExecOp s F a c n (by simp) (by simp) (by simp) (by simp)

/-- The writes of `s_and_not1_saveexec_b32 sD, src` (the model's order): `sD` gets the old EXEC,
`exec_lo` gets `src & ~EXEC`, SCC is `src & ~EXEC ≠ 0`. EXEC_HI is not written. -/
def wSaveN1 (D : Nat) (S : SrcK) (s : WaveState cfg) : List Write :=
  [.word (.sgpr D) ((execOf s).setWidth 32),
    .word .execLo (srcV s S 0 &&& ~~~((execOf s).setWidth 32))] ++
    writeSccW ((srcV s S 0 &&& ~~~((execOf s).setWidth 32)) != 0)

/-- The entry of `s_and_not1_saveexec_b32`. -/
theorem mirror_saveN1 (a e : BitVec 32) :
    RjArith.Api.rj_arith_s_and_not1_saveexec_b32 (.complete (cfg).arithmeticFlags (some 0)
      (some e.toNat) [("d", .ofWord (0 : BitVec 32)), ("a", .ofWord a),
        ("exec", .ofWord (0 : BitVec 32)), ("scc", .ofWord (0 : BitVec 32))]) =
    .ok (RjArith.Scalar.out [.mask "d" e, .mask "exec" (a &&& ~~~e),
      .mask "scc" (RjArith.Scalar.scc ((a &&& ~~~e) != 0))]) := by
  rw [RjArith.Api.rj_arith_s_and_not1_saveexec_b32_eq]
  rfl

theorem toNat_and_lo (x : BitVec 64) : (x &&& 0xFFFFFFFF#64).toNat = (x.setWidth 32).toNat := by
  rw [BitVec.toNat_and, BitVec.toNat_setWidth]
  exact Nat.and_two_pow_sub_one_eq_mod x.toNat 32

/-- The body of `s_and_not1_saveexec_b32`. -/
theorem exec_saveN1 {ops : List Opnd} {S : SrcK} {D : Nat} {s : WaveState cfg}
    (ha : SSrc (opAt ops 0) S) (hd : sdstOf? (opAt ops 1) = some D) :
    (ExceptT.run (Glue.Cdna5.Scalar.run cfg
      RjIsa.Exec.Gen.Cdna5.Salu.sAndNot1SaveexecB32Sop1 ops)).run (readLoc s) =
      .ok { writes := wSaveN1 D S s } := by
  have hex : (execMaskP cfg).run (readLoc s) = execOf s := rfl
  have hr : (Glue.Cdna5.Scalar.readIns cfg ops
      RjIsa.Exec.Gen.Cdna5.Salu.sAndNot1SaveexecB32Sop1.ins).run (readLoc s) =
      ([(srcV s S 0).setWidth 64, execOf s &&& 0xFFFFFFFF#64, 0, 0, 0], []) := by
    simp [RjIsa.Exec.Gen.Cdna5.Salu.sAndNot1SaveexecB32Sop1, Glue.Cdna5.Scalar.readIns,
      Glue.Cdna5.Scalar.readIn, Rd.run_bind, ha s, ofNat_mod32, hex]
  have hm := mirror_saveN1 (srcV s S 0) ((execOf s).setWidth 32)
  rw [← toNat_and_lo] at hm
  have h1 : (srcV s S 0).toNat % 4294967296 = (srcV s S 0).toNat :=
    Nat.mod_eq_of_lt (by simpa using (srcV s S 0).isLt)
  have hfr : Glue.Cdna5.Scalar.frameOf (cfg).arithmeticFlags
      RjIsa.Exec.Gen.Cdna5.Salu.sAndNot1SaveexecB32Sop1
      [(srcV s S 0).setWidth 64, execOf s &&& 0xFFFFFFFF#64, 0, 0, 0] =
      .complete (cfg).arithmeticFlags (some 0) (some (execOf s &&& 0xFFFFFFFF#64).toNat)
        [("d", .ofWord (0 : BitVec 32)), ("a", .ofWord (srcV s S 0)),
          ("exec", .ofWord (0 : BitVec 32)), ("scc", .ofWord (0 : BitVec 32))] := by
    simp [Glue.Cdna5.Scalar.frameOf, RjIsa.Exec.Gen.Cdna5.Salu.sAndNot1SaveexecB32Sop1,
      Exec.Cdna5.Salu.argNat, Exec.Cdna5.Salu.val, RjArith.Operand.ofWord, h1]
  rw [← hfr] at hm
  rw [run_salu rfl rfl hr hm]
  simp [RjIsa.Exec.Gen.Cdna5.Salu.sAndNot1SaveexecB32Sop1, Glue.Cdna5.Scalar.writeOuts,
    Glue.Cdna5.Scalar.writeOut, Rd.run_bind, Exec.Cdna5.Salu.outVal, RjIsa.Exec.Salu.outNat?,
    RjArith.Scalar.out, RjArith.Output.mask, writeScalar32P_sdst hd, setWidth64_ne', wSaveN1,
    ofNat_mod_setWidth, ofNat_not_setWidth, scc_bne]

theorem sdstOf_le {o : Opnd} {k : Nat} (h : sdstOf? o = some k) : k ≤ 101 := by
  unfold sdstOf? at h
  split at h
  · rename_i hc
    cases h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    exact hc.2
  · cases h

theorem okWriteX_sgpr {D : Nat} (hD : D ≤ 101) (v : BitVec 32) :
    okWriteX (.word (.sgpr D) v) = true :=
  okWrite_sgpr hD v

theorem xplain_wSaveN1 {D : Nat} (hD : D ≤ 101) (S : SrcK) (s : WaveState cfg) :
    XPlainW (wSaveN1 D S s) := by
  intro w hw
  simp only [wSaveN1, List.cons_append, List.nil_append, List.mem_cons] at hw
  rcases hw with rfl | rfl | hw
  · exact okWriteX_sgpr hD _
  · rfl
  · exact xplain_writeSccW _ w hw

/-- **`s_and_not1_saveexec_b32 sD, src`** (class 48). -/
theorem instOkE_saveN1 {b : BitVec 64} {code : Array (BitVec 32)} {k n : Nat}
    {d : Decode.Cdna5.DecodedInst} {f : Cdna5.Form} {bd : WaveConfig → Cdna5.Inst → Body}
    {ops : List Opnd} {S : SrcK} {D : Nat}
    (hp : PlainAlu d.cls = true) (hk : k < code.size) (hs : code.size < 2 ^ 32)
    (hd : Decode.Cdna5.decodeWindow Decode.Cdna5.gfx1250Features (code.extract k code.size) =
      .ok (d, n))
    (hsz : d.words.size = n) (hf : Table.forms5 d.cls = some f) (hkern : f.kernel = .body bd)
    (hbody : bd cfg (Step.Cdna5.instOfDecoded d) = Glue.Cdna5.Scalar.runForm cfg
      RjIsa.Exec.Gen.Cdna5.Salu.sAndNot1SaveexecB32Sop1 ops)
    (hx : (ops.any fun o => RjIsa.Operand.scalarPairCrossesRegion cfg o.ev) = false)
    (hn : noTtmp (Step.Cdna5.instOfDecoded d).dsts = true)
    (ha : SSrc (opAt ops 0) S) (hdst : sdstOf? (opAt ops 1) = some D) :
    InstOkE b code k n (wSaveN1 D S) :=
  instOkE_of_body hp hk hs hd hsz
    (fun s _ => bodyRun_of_noTtmp hf hkern hn (by
      rw [hbody]
      unfold Glue.Cdna5.Scalar.runForm
      rw [hx]
      simp only [Bool.cond_false]
      exact exec_saveN1 ha hdst))
    (xplain_wSaveN1 (sdstOf_le hdst) S)

/-- **EXEC after `s_and_not1_saveexec_b32`**: `src & ~EXEC`. -/
theorem execOf_wSaveN1 (s : WaveState cfg) (D : Nat) (S : SrcK) (n : Nat) :
    execOf (issuePost s (wSaveN1 D S s) n) =
      (srcV s S 0 &&& ~~~((execOf s).setWidth 32)).setWidth 64 := by
  rw [execOf_lo, readCell_issuePost_eq s _ n (by simp) (by simp)]
  simp [wSaveN1, writeSccW, inBounds_execLo]

/-- **The SGPRs after `s_and_not1_saveexec_b32`**: `sD` holds the old EXEC. -/
theorem sgpr_wSaveN1 (s : WaveState cfg) {D : Nat} (hD : D ≤ 101) (S : SrcK) (n j : Nat) :
    (issuePost s (wSaveN1 D S s) n).readCell (.sgpr j) =
      if j = D then (execOf s).setWidth 32 else s.readCell (.sgpr j) := by
  rw [readCell_issuePost_eq s _ n (by simp) (by simp)]
  by_cases h : j = D
  · subst h
    simp [wSaveN1, writeSccW, inBounds_sgpr hD]
  · simp [wSaveN1, writeSccW, h, Ne.symm h]

/-- A cell other than `sD`, EXEC_LO and STATUS keeps its value. -/
theorem readCell_wSaveN1 (s : WaveState cfg) (D : Nat) (S : SrcK) (n : Nat) {x : Cell}
    (h0 : x ≠ .sgpr D) (h1 : x ≠ .execLo) (h2 : x ≠ .status) (h3 : x ≠ .pcLo) (h4 : x ≠ .pcHi) :
    (issuePost s (wSaveN1 D S s) n).readCell x = s.readCell x :=
  readCell_post_of n (fun w hw => by
    simp only [wSaveN1, List.cons_append, List.nil_append, List.mem_cons] at hw
    rcases hw with rfl | rfl | hw
    · exact not_mem_locs_word h0 _
    · exact not_mem_locs_word h1 _
    · exact not_mem_locs_scc h2 _ w hw) h3 h4

theorem vgpr_wSaveN1 (s : WaveState cfg) (D : Nat) (S : SrcK) (n r l : Nat) :
    (issuePost s (wSaveN1 D S s) n).readCell (.vgpr r l) = s.readCell (.vgpr r l) :=
  readCell_wSaveN1 s D S n (by simp) (by simp) (by simp) (by simp) (by simp)

theorem vccLo_wSaveN1 (s : WaveState cfg) (D : Nat) (S : SrcK) (n : Nat) :
    (issuePost s (wSaveN1 D S s) n).readCell .vccLo = s.readCell .vccLo :=
  readCell_wSaveN1 s D S n (by simp) (by simp) (by simp) (by simp) (by simp)

/-! ## SALU mask operations into an SGPR -/

/-- **The SGPRs after a SALU operation into `sD`**. -/
theorem sgpr_wSalu (s : WaveState cfg) {D : Nat} (hD : D ≤ 101) (c : Bool)
    (K : BitVec 32 → BitVec 32 → Bool → BitVec 32 × BitVec 32) (a a' : SrcK) (n j : Nat) :
    (issuePost s (wSalu (some D) c K a a' s) n).readCell (.sgpr j) =
      if j = D then (K (srcV s a 0) (srcV s a' 0) (sccOf s)).1 else s.readCell (.sgpr j) := by
  rw [readCell_issuePost_eq s _ n (by simp) (by simp)]
  by_cases h : j = D
  · subst h
    cases c <;> simp [wSalu, sWrites, writeSccW, inBounds_sgpr hD]
  · cases c <;> simp [wSalu, sWrites, writeSccW, h, Ne.symm h]

/-- A cell other than `sD` and STATUS keeps its value. -/
theorem readCell_wSalu (s : WaveState cfg) (D : Nat) (c : Bool)
    (K : BitVec 32 → BitVec 32 → Bool → BitVec 32 × BitVec 32) (a a' : SrcK) (n : Nat)
    {x : Cell} (h0 : x ≠ .sgpr D) (h2 : x ≠ .status) (h3 : x ≠ .pcLo) (h4 : x ≠ .pcHi) :
    (issuePost s (wSalu (some D) c K a a' s) n).readCell x = s.readCell x :=
  readCell_post_of n (fun w hw => by
    simp only [wSalu, sWrites, List.cons_append, List.nil_append, List.mem_cons] at hw
    rcases hw with rfl | hw
    · exact not_mem_locs_word h0 _
    · cases c
      · simp at hw
      · exact not_mem_locs_scc h2 _ w hw) h3 h4

theorem vgpr_wSalu (s : WaveState cfg) (D : Nat) (c : Bool)
    (K : BitVec 32 → BitVec 32 → Bool → BitVec 32 × BitVec 32) (a a' : SrcK) (n r l : Nat) :
    (issuePost s (wSalu (some D) c K a a' s) n).readCell (.vgpr r l) = s.readCell (.vgpr r l) :=
  readCell_wSalu s D c K a a' n (by simp) (by simp) (by simp) (by simp)

theorem vccLo_wSalu (s : WaveState cfg) (D : Nat) (c : Bool)
    (K : BitVec 32 → BitVec 32 → Bool → BitVec 32 × BitVec 32) (a a' : SrcK) (n : Nat) :
    (issuePost s (wSalu (some D) c K a a' s) n).readCell .vccLo = s.readCell .vccLo :=
  readCell_wSalu s D c K a a' n (by simp) (by simp) (by simp) (by simp)

/-- EXEC is kept by a SALU operation into `sD`. -/
theorem execOf_wSalu (s : WaveState cfg) (D : Nat) (c : Bool)
    (K : BitVec 32 → BitVec 32 → Bool → BitVec 32 × BitVec 32) (a a' : SrcK) (n : Nat) :
    execOf (issuePost s (wSalu (some D) c K a a' s) n) = execOf s := by
  rw [execOf_lo, execOf_lo, readCell_wSalu s D c K a a' n (by simp) (by simp) (by simp) (by simp)]

/-- `postW` of no wait target is the plain issue. -/
theorem postW_none (s : WaveState cfg) (ws : List Write) (n : Nat) :
    postW s ws n none = issuePost s ws n := rfl

end Salu

/-! ## The compare predicates -/

/-- The `icmp` entry parameters of a predicate (signedness, `rj_arith` predicate). -/
def _root_.RjLLVM.Gen.CFG.CmpP.icmpOf : CmpP → Bool × RjArith.ComparePredicate
  | .eq => (false, .equal)
  | .ne => (false, .notEqual)
  | .ult => (false, .less)
  | .ule => (false, .lessEqual)
  | .ugt => (false, .greater)
  | .uge => (false, .greaterEqual)
  | .slt => (true, .less)
  | .sle => (true, .lessEqual)
  | .sgt => (true, .greater)
  | .sge => (true, .greaterEqual)

/-- The decoder class of `v_cmpx_<p>_e32` (`eq`/`ne`: the `u32` forms). -/
def _root_.RjLLVM.Gen.CFG.CmpP.cmpxCls : CmpP → Nat
  | .eq => 543 | .ne => 546 | .ult => 542 | .ule => 544 | .ugt => 545 | .uge => 547
  | .slt => 536 | .sle => 538 | .sgt => 539 | .sge => 541

/-- The decoder class of `v_cmp_<p>_e32` (VOPC, into VCC; `eq`/`ne`: the `u32` forms). -/
def _root_.RjLLVM.Gen.CFG.CmpP.cmpE32Cls : CmpP → Nat
  | .eq => 462 | .ne => 465 | .ult => 461 | .ule => 463 | .ugt => 464 | .uge => 466
  | .slt => 455 | .sle => 457 | .sgt => 458 | .sge => 460

/-- The decoder class of `v_cmp_<p>_e64` (VOP3, into an SGPR; `eq`/`ne`: the `u32` forms). -/
def _root_.RjLLVM.Gen.CFG.CmpP.cmpE64Cls : CmpP → Nat
  | .eq => 1050 | .ne => 1053 | .ult => 1049 | .ule => 1051 | .ugt => 1052 | .uge => 1054
  | .slt => 1043 | .sle => 1045 | .sgt => 1046 | .sge => 1048

theorem nat_xor_sign (t : Nat) (h : t < 2 ^ 32) :
    t ^^^ 2 ^ 31 = if t < 2 ^ 31 then t + 2 ^ 31 else t - 2 ^ 31 := by
  have h1 : (t ^^^ 2 ^ 31) % 2 ^ 31 = t % 2 ^ 31 := by
    rw [Nat.xor_mod_two_pow, Nat.mod_self, Nat.xor_zero]
  have h2 : (t ^^^ 2 ^ 31) / 2 ^ 31 = t / 2 ^ 31 ^^^ 1 := by
    rw [Nat.xor_div_two_pow, Nat.div_self (by decide)]
  have h3 := Nat.div_add_mod (t ^^^ 2 ^ 31) (2 ^ 31)
  have h4 := Nat.div_add_mod t (2 ^ 31)
  have hq : t / 2 ^ 31 = 0 ∨ t / 2 ^ 31 = 1 := by omega
  rcases hq with hq | hq
  · rw [hq] at h2 h4
    have : (0 : Nat) ^^^ 1 = 1 := by decide
    rw [this] at h2
    split <;> omega
  · rw [hq] at h2 h4
    have : (1 : Nat) ^^^ 1 = 0 := by decide
    rw [this] at h2
    split <;> omega

theorem toNat_xor_sign (x : BitVec 32) :
    (x.setWidth 64 ^^^ (0x80000000 : BitVec 64)).toNat =
      if x.toNat < 2 ^ 31 then x.toNat + 2 ^ 31 else x.toNat - 2 ^ 31 := by
  have hx := x.isLt
  rw [BitVec.toNat_xor, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]
  exact nat_xor_sign _ hx

theorem toInt_cond (x : BitVec 32) :
    x.toInt = if x.toNat < 2 ^ 31 then (x.toNat : Int) else (x.toNat : Int) - 2 ^ 32 := by
  rw [BitVec.toInt_eq_toNat_cond]
  by_cases h : x.toNat < 2 ^ 31
  · simp only [show 2 * x.toNat < 2 ^ 32 by omega, h, ↓reduceIte]
  · simp only [show ¬ 2 * x.toNat < 2 ^ 32 by omega, h, ↓reduceIte]
    simp

theorem laneCompare_u (x y : BitVec 32) :
    RjArith.Int.laneCompare .b32 false 0 x 0 y 0 = (x.ult y, x == y) := by
  have hx := x.isLt
  have hy := y.isLt
  simp only [RjArith.Int.laneCompare, RjArith.Int.laneValue, RjArith.Int.laneOperand,
    Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq]
  constructor
  · simp only [BitVec.ult, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega : x.toNat < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : y.toNat < 2 ^ 64)]
  · apply Bool.eq_iff_iff.2
    simp only [beq_iff_eq, ← BitVec.toNat_inj, BitVec.toNat_setWidth]
    omega

theorem laneCompare_s (x y : BitVec 32) :
    RjArith.Int.laneCompare .b32 true 0 x 0 y 0 = (x.slt y, x == y) := by
  have hx := x.isLt
  have hy := y.isLt
  simp only [RjArith.Int.laneCompare, RjArith.Int.laneValue, RjArith.Int.laneOperand,
    ↓reduceIte, Prod.mk.injEq, RjArith.Int.Width.signBit]
  constructor
  · apply Bool.eq_iff_iff.2
    simp only [BitVec.ult, decide_eq_true_eq, BitVec.slt_iff_toInt_lt]
    rw [toNat_xor_sign, toNat_xor_sign, toInt_cond, toInt_cond]
    split <;> split <;> omega
  · apply Bool.eq_iff_iff.2
    simp only [beq_iff_eq, ← BitVec.toNat_inj, BitVec.toNat_xor, BitVec.toNat_setWidth]
    rw [Nat.mod_eq_of_lt (by omega : x.toNat < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : y.toNat < 2 ^ 64)]
    constructor
    · intro h
      have := congrArg (· ^^^ 2147483648) h
      simpa [Nat.xor_assoc] using this
    · intro h; rw [h]

theorem ule_swap32 {w : Nat} (x y : BitVec w) : (x.ult y || x == y) = !(y.ult x) := by
  apply Bool.eq_iff_iff.2
  simp only [Bool.or_eq_true, BitVec.ult, decide_eq_true_eq, beq_iff_eq, Bool.not_eq_true',
    decide_eq_false_iff_not, ← BitVec.toNat_inj]
  omega

theorem ugt_swap32 {w : Nat} (x y : BitVec w) : (!(x.ult y || x == y)) = y.ult x := by
  rw [ule_swap32, Bool.not_not]

theorem sle_swap32 (x y : BitVec 32) : (x.slt y || x == y) = !(y.slt x) := by
  have h1 := @BitVec.slt_iff_toInt_lt 32 x y
  have h2 := @BitVec.slt_iff_toInt_lt 32 y x
  have h3 : (x == y) = true ↔ x.toInt = y.toInt := by rw [beq_iff_eq, BitVec.toInt_inj]
  revert h1 h2 h3
  generalize x.slt y = a
  generalize y.slt x = c
  generalize (x == y) = e
  cases a <;> cases c <;> cases e <;> simp <;> omega

theorem sgt_swap32 (x y : BitVec 32) : (!(x.slt y || x == y)) = y.slt x := by
  rw [sle_swap32, Bool.not_not]

/-- **The compare of each predicate is its `icmp` entry.** -/
theorem _root_.RjLLVM.Gen.CFG.CmpP.icmp_eq (p : CmpP) :
    (fun x y => icmp p.icmpOf.1 p.icmpOf.2 x y) = p.f := by
  funext x y
  cases p <;>
    simp only [CmpP.icmpOf, CmpP.f, icmp, icr_bit, laneCompare_u, laneCompare_s, ule_swap32,
      sle_swap32, Bool.not_not]

/-! ## `S_CBRANCH_EXECZ` to any word -/

open RjIsa.Glue.Sctrl (jumpW branchTarget) in
/-- `S_CBRANCH_EXECZ` at word `k` of `n` words with SIMM16 `j`, whose target is word `t`. -/
def BrOkT (b : BitVec 64) (code : Array (BitVec 32)) (k n j t : Nat) : Prop :=
  k < code.size ∧
    BitVec.ofNat 64 (4 * k) + 4 + (BitVec.ofNat 16 j).signExtend 64 * 4 =
      BitVec.ofNat 64 (4 * t) ∧
    ∀ s : WaveState cfg, Ready s → s.pc = b + BitVec.ofNat 64 (4 * k) →
      (aluMachine cfg).step b code s = .next (brPost s n j)

open RjIsa.Glue.Sctrl (jumpW branchTarget) in
theorem brOkT_of {b : BitVec 64} {code : Array (BitVec 32)} {k n j t : Nat}
    {d : Decode.Cdna5.DecodedInst}
    (hp : PlainAlu d.cls = true) (hk : k < code.size) (hs : code.size < 2 ^ 32)
    (hd : Decode.Cdna5.decodeWindow Decode.Cdna5.gfx1250Features (code.extract k code.size) =
      .ok (d, n))
    (hsz : d.words.size = n)
    (htgt : BitVec.ofNat 64 (4 * k) + 4 + (BitVec.ofNat 16 j).signExtend 64 * 4 =
      BitVec.ofNat 64 (4 * t))
    (hb : ∀ s : WaveState cfg, bodyRun d s =
      .ok { writes := if execOf s = 0 then jumpW (branchTarget s.pc j) (4 * n) else [] }) :
    BrOkT b code k n j t :=
  ⟨hk, htgt, fun s hr hpc =>
    step_brz hp hr (by rw [hpc]; exact Examples.V5.fetch_at b code k hk hs) hd hsz (hb s)⟩

open RjIsa.Glue.Sctrl (branchTarget) in
/-- The branch's target from word `k` is word `t`. -/
theorem brTarget_t {b : BitVec 64} {code : Array (BitVec 32)} {k n j t : Nat}
    (h : BrOkT b code k n j t) {s : WaveState cfg} (hpc : s.pc = b + BitVec.ofNat 64 (4 * k)) :
    branchTarget s.pc j = b + BitVec.ofNat 64 (4 * t) := by
  rw [← h.2.1, hpc]
  simp only [branchTarget]
  ac_rfl

/-- **The taken branch** (EXEC zero) lands on word `t`. -/
theorem brPost_pc_taken {b : BitVec 64} {code : Array (BitVec 32)} {k n j t : Nat}
    (h : BrOkT b code k n j t) {s : WaveState cfg} (hpc : s.pc = b + BitVec.ofNat 64 (4 * k))
    (h0 : execOf s = 0) : (brPost s n j).pc = b + BitVec.ofNat 64 (4 * t) := by
  rw [brPost_of_eq n j h0, pc_brTaken, brTarget_t h hpc]

/-- **The branch not taken** (EXEC non-zero) falls through to word `k + n`. -/
theorem brPost_pc_fall (b : BitVec 64) {k n j : Nat} {s : WaveState cfg}
    (hpc : s.pc = b + BitVec.ofNat 64 (4 * k)) (h0 : execOf s ≠ 0) :
    (brPost s n j).pc = b + BitVec.ofNat 64 (4 * (k + n)) := by
  rw [brPost_of_ne n j h0]
  exact Examples.Cdna5.post_pc b _ n hpc

/-- The branch keeps every cell but the PC. -/
theorem readCell_brPostT (s : WaveState cfg) (n j : Nat) {x : Cell} (h1 : x ≠ .pcLo)
    (h2 : x ≠ .pcHi) : (brPost s n j).readCell x = s.readCell x :=
  readCell_brPost s n j h1 h2

/-! ## The VGPR write mask -/

theorem wm_issuePost (s : WaveState cfg) (ws : List Write) (n : Nat) :
    (issuePost s ws n).vgprWriteMaskView = s.vgprWriteMaskView :=
  wm_post s ws n

theorem wm_brPost (s : WaveState cfg) (n j : Nat) :
    (brPost s n j).vgprWriteMaskView = s.vgprWriteMaskView := by
  unfold brPost brTaken
  split
  · exact wm_post s [] n
  · exact wm_post s [] n

theorem wm_postW (s : WaveState cfg) (ws : List Write) (n : Nat) (g : Option WaitTarget) :
    (postW s ws n g).vgprWriteMaskView = s.vgprWriteMaskView := by
  cases g
  · exact wm_post s ws n
  · exact wm_post s ws n

/-! ## The run invariant -/

section
variable {inp : Inputs}

/-- **An EXEC-writing step keeps the run invariant** when the VGPR write mask holds lanes
0-31. -/
theorem minv_e (hrel : ∀ k, inp.releases k = []) {b : BitVec 64} {code : Array (BitVec 32)}
    {w0 : WaitCounters} {L : Layout} {st : Isa.cdna5.State cfg} {s : WaveState cfg} {M : Bytes}
    {k n : Nat} {W : WaveState cfg → List Write}
    (hI : InstOkE b code k n W) (hwm : ∀ l < 32, s.vgprWriteMaskView.getLsbD l = true)
    (hJ : MInv inp b code w0 L st s M) (hpc : s.pc = b + BitVec.ofNat 64 (4 * k)) :
    ∃ u, (mmachine cfg Table.forms5 inp).step b () st = .next u ∧
      MInv inp b code w0 L u (issuePost s (W s) n) M := by
  obtain ⟨hpw, h32, hst⟩ := hI.2 s hJ.ready hpc
  obtain ⟨u, h1, h2, h3, h4, h5, h6, h7, -⟩ := RjIsa.Logic.Cdna5.MemLift.machine_step_alu hrel hst
    hJ.wave hJ.ready.iss hJ.idle hJ.loaded
  exact ⟨u, h1, ⟨h2, by rw [h6]; exact hJ.mem, ready_postE n hJ.ready hpw hwm h32,
    by rw [RjIsa.Logic.Cdna5.Auto.wait_issuePost]; exact hJ.wait, h3, h4,
    fun j => by rw [h7]; exact hJ.script j, by rw [h5]; exact hJ.layout⟩⟩

/-- **A branch step keeps the run invariant.** -/
theorem minv_brt (hrel : ∀ k, inp.releases k = []) {b : BitVec 64} {code : Array (BitVec 32)}
    {w0 : WaitCounters} {L : Layout} {st : Isa.cdna5.State cfg} {s : WaveState cfg} {M : Bytes}
    {k n j t : Nat}
    (hB : BrOkT b code k n j t) (hJ : MInv inp b code w0 L st s M)
    (hpc : s.pc = b + BitVec.ofNat 64 (4 * k)) :
    ∃ u, (mmachine cfg Table.forms5 inp).step b () st = .next u ∧
      MInv inp b code w0 L u (brPost s n j) M := by
  have hst := hB.2.2 s hJ.ready hpc
  obtain ⟨u, h1, h2, h3, h4, h5, h6, h7, -⟩ := RjIsa.Logic.Cdna5.MemLift.machine_step_alu hrel hst
    hJ.wave hJ.ready.iss hJ.idle hJ.loaded
  exact ⟨u, h1, ⟨h2, by rw [h6]; exact hJ.mem, ready_brPost n j hJ.ready,
    by rw [wait_brPost]; exact hJ.wait, h3, h4, fun j => by rw [h7]; exact hJ.script j,
    by rw [h5]; exact hJ.layout⟩⟩

end

/-! ## Facts by decode

Each `*_ok` lemma gives the fact of one instruction at word `k` from premises about the decoded
instruction `dOf cls code k n`; for a given body every premise is closed by evaluation
(`decide`, `rfl`, `tgt_dec`, `body_rfl`, `tgt_src`, `cfg_ssrc`). -/

section Facts
open RjIsa.Exec.Cdna5 RjIsa.Operand.Cdna5 RjIsa.Exec.Hand.Cdna5
open RjIsa.Exec.Cdna5.Salu (opAt)

theorem mirrorKF_cmpP (p : CmpP) :
    MirrorKF (RjArith.Api.CompareInt.mirrorWave32 .b32 p.icmpOf.1 p.icmpOf.2) p.f := by
  have h := mirrorKF_int p.icmpOf.1 p.icmpOf.2
  rwa [show (icmp p.icmpOf.1 p.icmpOf.2) = p.f from p.icmp_eq] at h

/-- **`v_cmpx_<p>_e32 a, c`** (class `p.cmpxCls`). -/
theorem cmpx_ok {b : BitVec 64} {code : Array (BitVec 32)} {k n : Nat} {p : CmpP}
    {a c : SrcK} {f : Cdna5.Form} {bd : WaveConfig → Cdna5.Inst → Body} {name : String}
    {m : RjArith.Mirror} {oa oc : Opnd} {commit : BitVec 64 → Rd (List Write)}
    (hp : PlainAlu p.cmpxCls = true) (hk : k < code.size) (hs : code.size < 2 ^ 32)
    (hd : DecAt code k (dOf p.cmpxCls code k n) n)
    (hsz : (dOf p.cmpxCls code k n).words.size = n)
    (hf : Table.forms5 (dOf p.cmpxCls code k n).cls = some f) (hkern : f.kernel = .body bd)
    (hsalu : f.isSalu = false)
    (hbody : bd cfg (Step.Cdna5.instOfDecoded (dOf p.cmpxCls code k n)) =
      cmpBodyF name m oa oc commit)
    (hm : m = RjArith.Api.CompareInt.mirrorWave32 .b32 p.icmpOf.1 p.icmpOf.2)
    (hxa : ([oa, oc].any fun o => RjIsa.Operand.scalarPairCrossesRegion cfg o.ev) = false)
    (ha : SrcIs oa a) (hc : SrcIs oc c) (hcm : CommitX commit) :
    InstOkE b code k n (wCmpxF p.f a c) := by
  subst hm
  exact instOkE_cmpx hp hk hs hd hsz hf hkern hsalu (mirrorKF_cmpP p) hbody hxa ha hc hcm

/-- **`s_and_not1_saveexec_b32 sD, src`** (class 48). -/
theorem saven1_ok {b : BitVec 64} {code : Array (BitVec 32)} {k n D : Nat} {S : SrcK}
    {f : Cdna5.Form} {bd : WaveConfig → Cdna5.Inst → Body} {ops : List Opnd}
    (hp : PlainAlu 48 = true) (hk : k < code.size) (hs : code.size < 2 ^ 32)
    (hd : DecAt code k (dOf 48 code k n) n) (hsz : (dOf 48 code k n).words.size = n)
    (hf : Table.forms5 (dOf 48 code k n).cls = some f) (hkern : f.kernel = .body bd)
    (hbody : bd cfg (Step.Cdna5.instOfDecoded (dOf 48 code k n)) = Glue.Cdna5.Scalar.runForm cfg
      RjIsa.Exec.Gen.Cdna5.Salu.sAndNot1SaveexecB32Sop1 ops)
    (hx : (ops.any fun o => RjIsa.Operand.scalarPairCrossesRegion cfg o.ev) = false)
    (hn : noTtmp (Step.Cdna5.instOfDecoded (dOf 48 code k n)).dsts = true)
    (ha : SSrc (opAt ops 0) S) (hdst : sdstOf? (opAt ops 1) = some D) :
    InstOkE b code k n (wSaveN1 D S) :=
  instOkE_saveN1 hp hk hs hd hsz hf hkern hbody hx hn ha hdst

/-- **A 32-bit SALU operation into `exec_lo`** (class `cls`: 210 `s_and_b32`, 212 `s_or_b32`,
214 `s_xor_b32`, 222 `s_and_not1_b32`). -/
theorem sexec_ok {b : BitVec 64} {code : Array (BitVec 32)} {k n cls : Nat}
    {F : BitVec 32 → BitVec 32 → BitVec 32} {a c : SrcK} {f : Cdna5.Form}
    {bd : WaveConfig → Cdna5.Inst → Body} {sp : Exec.Cdna5.Salu.Spec} {ops : List Opnd}
    {m : RjArith.Mirror} {K : BitVec 32 → BitVec 32 → Bool → BitVec 32 × BitVec 32}
    (hp : PlainAlu cls = true) (hk : k < code.size) (hs : code.size < 2 ^ 32)
    (hd : DecAt code k (dOf cls code k n) n) (hsz : (dOf cls code k n).words.size = n)
    (hf : Table.forms5 (dOf cls code k n).cls = some f) (hkern : f.kernel = .body bd)
    (hbody : bd cfg (Step.Cdna5.instOfDecoded (dOf cls code k n)) =
      Glue.Cdna5.Scalar.runForm cfg sp ops)
    (hx : (ops.any fun o => RjIsa.Operand.scalarPairCrossesRegion cfg o.ev) = false)
    (hn : noTtmp (Step.Cdna5.instOfDecoded (dOf cls code k n)).dsts = true)
    (hsh : shapeOf sp = some .s2c) (hmir : sp.mirror = m) (hm : MirrorS .s2c m K)
    (hK : ∀ a b c, K a b c = RjArith.Scalar.withScc (F a b))
    (ha : SSrc (opAt ops 0) a) (hb : SSrc (opAt ops 1) c)
    (hdst : execLoDst (opAt ops 2) = true) :
    InstOkE b code k n (wExecOp F a c) :=
  instOkE_sexec hp hk hs hd hsz hf hkern hbody hx hn hsh hmir hm hK ha hb hdst

/-- **A 32-bit SALU operation into `sD`** (`instOk_salu`). -/
theorem smask_ok {b : BitVec 64} {code : Array (BitVec 32)} {k n cls D : Nat} {c : Bool}
    {K : BitVec 32 → BitVec 32 → Bool → BitVec 32 × BitVec 32} {a a' : SrcK} {f : Cdna5.Form}
    {bd : WaveConfig → Cdna5.Inst → Body} {sh : SShape} {sp : Exec.Cdna5.Salu.Spec}
    {ops : List Opnd} {m : RjArith.Mirror}
    (hp : PlainAlu cls = true) (hk : k < code.size) (hs : code.size < 2 ^ 32)
    (hd : DecAt code k (dOf cls code k n) n) (hsz : (dOf cls code k n).words.size = n)
    (hf : Table.forms5 (dOf cls code k n).cls = some f) (hkern : f.kernel = .body bd)
    (hbody : bd cfg (Step.Cdna5.instOfDecoded (dOf cls code k n)) =
      Glue.Cdna5.Scalar.runForm cfg sp ops)
    (hx : (ops.any fun o => RjIsa.Operand.scalarPairCrossesRegion cfg o.ev) = false)
    (hn : noTtmp (Step.Cdna5.instOfDecoded (dOf cls code k n)).dsts = true)
    (hsh : shapeOf sp = some sh) (hmir : sp.mirror = m) (hm : MirrorS sh m K)
    (ha : SSrc (opAt ops 0) a) (hb : sh.twoSrc = true → SSrc (opAt ops 1) a')
    (hdst : sh.dstOf ops = some D) (hdd : sh.hasD = true) (hc : sh.hasScc = c) :
    InstOkW b code k n (wSalu (some D) c K a a') none := by
  subst hc
  exact (instOk_salu hp hk hs hd hsz hf hkern hbody hx hn hsh hmir hm ha hb hdst
    (by rw [hdd]; rfl)).w

/-- **`s_cbranch_execz j`** (class 157) at word `k`, whose target is word `t`. -/
theorem brt_ok {b : BitVec 64} {code : Array (BitVec 32)} {k n j t : Nat}
    (hp : PlainAlu 157 = true) (hk : k < code.size) (hs : code.size < 2 ^ 32)
    (hd : DecAt code k (dOf 157 code k n) n) (hsz : (dOf 157 code k n).words.size = n)
    (htgt : BitVec.ofNat 64 (4 * k) + 4 + (BitVec.ofNat 16 j).signExtend 64 * 4 =
      BitVec.ofNat 64 (4 * t))
    (hn : noTtmp (Step.Cdna5.instOfDecoded (dOf 157 code k n)).dsts = true)
    (hj : RjIsa.Exec.Families.Cdna5.Sctrl.simm (Step.Cdna5.instOfDecoded (dOf 157 code k n)) = j)
    (hz : (Step.Cdna5.instOfDecoded (dOf 157 code k n)).words.size = n) :
    BrOkT b code k n j t :=
  brOkT_of hp hk hs hd hsz htgt (bodyRun_brz rfl hn hj hz)

/-- **`v_cmp_<p>_e32 a, c`** (class `p.cmpE32Cls`): the mask into VCC. -/
theorem vcmp32_ok {b : BitVec 64} {code : Array (BitVec 32)} {k n : Nat} {p : CmpP}
    {a c : SrcK} {f : Cdna5.Form} {bd : WaveConfig → Cdna5.Inst → Body} {name : String}
    {m : RjArith.Mirror} {oa oc : Opnd} {commit : BitVec 64 → Rd (List Write)}
    (hp : PlainAlu p.cmpE32Cls = true) (hk : k < code.size) (hs : code.size < 2 ^ 32)
    (hd : DecAt code k (dOf p.cmpE32Cls code k n) n)
    (hsz : (dOf p.cmpE32Cls code k n).words.size = n)
    (hf : Table.forms5 (dOf p.cmpE32Cls code k n).cls = some f) (hkern : f.kernel = .body bd)
    (hsalu : f.isSalu = false)
    (hbody : bd cfg (Step.Cdna5.instOfDecoded (dOf p.cmpE32Cls code k n)) =
      cmpBodyF name m oa oc commit)
    (hm : m = RjArith.Api.CompareInt.mirrorWave32 .b32 p.icmpOf.1 p.icmpOf.2)
    (hxa : ([oa, oc].any fun o => RjIsa.Operand.scalarPairCrossesRegion cfg o.ev) = false)
    (ha : SrcIs oa a) (hc : SrcIs oc c) (hcm : CommitIs commit .vccLo true) :
    InstOkW b code k n (wCmpF .vccLo true p.f a c) none := by
  subst hm
  exact (instOk_cmpF hp hk hs hd hsz hf hkern hsalu (mirrorKF_cmpP p) hbody hxa ha hc hcm
    rfl).w

/-- **`v_cmp_<p>_e64 sD, a, c`** (class `p.cmpE64Cls`): the mask into `sD`. -/
theorem vcmp64_ok {b : BitVec 64} {code : Array (BitVec 32)} {k n D : Nat} {p : CmpP}
    {a c : SrcK} {f : Cdna5.Form} {bd : WaveConfig → Cdna5.Inst → Body} {name : String}
    {m : RjArith.Mirror} {oa oc : Opnd} {commit : BitVec 64 → Rd (List Write)}
    (hp : PlainAlu p.cmpE64Cls = true) (hk : k < code.size) (hs : code.size < 2 ^ 32)
    (hd : DecAt code k (dOf p.cmpE64Cls code k n) n)
    (hsz : (dOf p.cmpE64Cls code k n).words.size = n)
    (hf : Table.forms5 (dOf p.cmpE64Cls code k n).cls = some f) (hkern : f.kernel = .body bd)
    (hsalu : f.isSalu = false)
    (hbody : bd cfg (Step.Cdna5.instOfDecoded (dOf p.cmpE64Cls code k n)) =
      cmpBodyF name m oa oc commit)
    (hm : m = RjArith.Api.CompareInt.mirrorWave32 .b32 p.icmpOf.1 p.icmpOf.2)
    (hxa : ([oa, oc].any fun o => RjIsa.Operand.scalarPairCrossesRegion cfg o.ev) = false)
    (ha : SrcIs oa a) (hc : SrcIs oc c) (hcm : CommitIs commit (.sgpr D) false)
    (hD : D ≤ 101) :
    InstOkW b code k n (wCmpF (.sgpr D) false p.f a c) none := by
  subst hm
  exact (instOk_cmpF hp hk hs hd hsz hf hkern hsalu (mirrorKF_cmpP p) hbody hxa ha hc hcm
    (okWrite_sgpr hD 0)).w

/-- **`v_cndmask_b32 vD, a, c`** (class 563, `_e32`, condition VCC; class 724, `_e64`,
condition an SGPR): `instOk_cnd`. -/
theorem cnd_ok {b : BitVec 64} {code : Array (BitVec 32)} {k n cls r : Nat} {a c : SrcK}
    {x : Cell} {f : Cdna5.Form} {bd : WaveConfig → Cdna5.Inst → Body} {name : String}
    {m : RjArith.Mirror} {dst oa oc : Opnd} {cr : Rd (BitVec 64 × List Write)}
    (hp : PlainAlu cls = true) (hk : k < code.size) (hs : code.size < 2 ^ 32)
    (hd : DecAt code k (dOf cls code k n) n) (hsz : (dOf cls code k n).words.size = n)
    (hf : Table.forms5 (dOf cls code k n).cls = some f) (hkern : f.kernel = .body bd)
    (hsalu : f.isSalu = false) (hm : MirrorC m)
    (hbody : bd cfg (Step.Cdna5.instOfDecoded (dOf cls code k n)) = cndBody name m dst oa oc cr)
    (hdst : vgprOf? dst = some r) (ha : SrcIs oa a) (hc : SrcIs oc c) (hx : CondIs cr x) :
    InstOkW b code k n (wCnd r a c x) none :=
  (instOk_cnd hp hk hs hd hsz hf hkern hsalu hm hbody hdst ha hc hx).w

end Facts

/-! ## The tactics -/

/-- A scalar source of a SALU instruction: `exec_lo`, an SGPR, or a constant. -/
macro "cfg_ssrc" : tactic => `(tactic| first
  | exact sSrc_execLo (by decide)
  | exact sSrc_sgpr (by decide)
  | exact sSrc_const (fun _ => rfl))

/-- The fact `InstOkE b code k n (wCmpxF (CmpP.f p) a c)` of one `v_cmpx_*_e32`. -/
macro "cfg_fact_cmpx" : tactic => `(tactic| (
  refine cmpx_ok (f := ?f) (bd := ?bd) (name := ?name) (m := ?m) (oa := ?oa) (oc := ?oc)
    (commit := ?commit) ?hp ?hk ?hs ?hd ?hsz ?hf ?hkern ?hsalu ?hbody ?hm ?hxa ?ha ?hc ?hcm
  case hd => tgt_dec
  case hp => decide
  case hk => decide
  case hs => decide
  case hsz => rfl
  case hf => rfl
  case hkern => rfl
  case hsalu => rfl
  case hbody => body_rfl
  case hm => rfl
  case hxa => decide
  case ha => tgt_src
  case hc => tgt_src
  case hcm => exact commitX_execF _ rfl _))

/-- The fact `InstOkE b code k n (wSaveN1 D S)` of one `s_and_not1_saveexec_b32`. -/
macro "cfg_fact_saven1" : tactic => `(tactic| (
  refine saven1_ok (f := ?f) (bd := ?bd) (ops := ?ops) ?hp ?hk ?hs ?hd ?hsz ?hf ?hkern ?hbody
    ?hx ?hn ?ha ?hdst
  case hd => tgt_dec
  case hp => decide
  case hk => decide
  case hs => decide
  case hsz => rfl
  case hf => rfl
  case hkern => rfl
  case hbody => rfl
  case hx => decide
  case hn => decide
  case ha => cfg_ssrc
  case hdst => decide))

/-- `sexec_ok` at class `cls` with the mirror lemma `hm`. -/
macro "cfg_fact_sexec_at" cls:num hm:ident : tactic => `(tactic| (
  refine sexec_ok (cls := $cls) (f := ?f) (bd := ?bd) (sp := ?sp) (ops := ?ops) (m := ?m)
    (K := ?K) ?hp ?hk ?hs ?hd ?hsz ?hf ?hkern ?hbody ?hx ?hn ?hsh ?hmir ?hm ?hK ?ha ?hb ?hdst
  case hd => tgt_dec
  case hp => decide
  case hk => decide
  case hs => decide
  case hsz => rfl
  case hf => rfl
  case hkern => rfl
  case hbody => rfl
  case hx => decide
  case hn => decide
  case hsh => rfl
  case hmir => rfl
  case hm => exact $hm
  case hK => (intro _ _ _; rfl)
  case ha => cfg_ssrc
  case hb => cfg_ssrc
  case hdst => decide
  done))

/-- The fact `InstOkE b code k n (wExecOp F a c)` of one `s_{and,or,xor,and_not1}_b32 exec_lo,
a, c`. -/
macro "cfg_fact_sexec" : tactic => `(tactic| first
  | cfg_fact_sexec_at 212 mirrorS_s_or_b32
  | cfg_fact_sexec_at 210 mirrorS_s_and_b32
  | cfg_fact_sexec_at 214 mirrorS_s_xor_b32
  | cfg_fact_sexec_at 222 mirrorS_s_and_not1_b32)

/-- `smask_ok` at class `cls` with the mirror lemma `hm`. -/
macro "cfg_fact_smask_at" cls:num hm:ident : tactic => `(tactic| (
  refine smask_ok (cls := $cls) (f := ?f) (bd := ?bd) (sh := ?sh) (sp := ?sp) (ops := ?ops)
    (m := ?m) ?hp ?hk ?hs ?hd ?hsz ?hf ?hkern ?hbody ?hx ?hn ?hsh ?hmir ?hm ?ha ?hb ?hdst ?hdd ?hc
  case hd => tgt_dec
  case hp => decide
  case hk => decide
  case hs => decide
  case hsz => rfl
  case hf => rfl
  case hkern => rfl
  case hbody => rfl
  case hx => decide
  case hn => decide
  case hsh => rfl
  case hmir => rfl
  case hm => exact $hm
  case ha => cfg_ssrc
  case hb => first | (intro h; exact absurd h (by decide)) | (intro _; cfg_ssrc)
  case hdst => decide
  case hdd => rfl
  case hc => rfl
  done))

/-- The fact `InstOkW b code k n (wSalu (some D) c K a a') none` of one `s_mov_b32` or
`s_{and,or,xor,and_not1}_b32` into an SGPR. -/
macro "cfg_fact_smask" : tactic => `(tactic| first
  | cfg_fact_smask_at 1 mirrorS_s_mov_b32
  | cfg_fact_smask_at 214 mirrorS_s_xor_b32
  | cfg_fact_smask_at 212 mirrorS_s_or_b32
  | cfg_fact_smask_at 210 mirrorS_s_and_b32
  | cfg_fact_smask_at 222 mirrorS_s_and_not1_b32)

/-- The fact `BrOkT b code k n j t` of one `s_cbranch_execz`. -/
macro "cfg_fact_brt" : tactic => `(tactic| (
  refine brt_ok ?hp ?hk ?hs ?hd ?hsz ?htgt ?hn ?hj ?hz
  case hd => tgt_dec
  case hp => decide
  case hk => decide
  case hs => decide
  case hsz => rfl
  case htgt => first | decide | rfl
  case hn => decide
  case hj => rfl
  case hz => rfl))

/-- The fact `InstOkW b code k n (wCmpF .vccLo true (CmpP.f p) a c) none` of one
`v_cmp_*_e32`, or `InstOkW b code k n (wCmpF (.sgpr D) false (CmpP.f p) a c) none` of one
`v_cmp_*_e64`. -/
macro "cfg_fact_vcmp" : tactic => `(tactic| first
  | (refine vcmp32_ok (f := ?f) (bd := ?bd) (name := ?name) (m := ?m) (oa := ?oa) (oc := ?oc)
      (commit := ?commit) ?hp ?hk ?hs ?hd ?hsz ?hf ?hkern ?hsalu ?hbody ?hm ?hxa ?ha ?hc ?hcm
     case hd => tgt_dec
     case hp => decide
     case hk => decide
     case hs => decide
     case hsz => rfl
     case hf => rfl
     case hkern => rfl
     case hsalu => rfl
     case hbody => body_rfl
     case hm => rfl
     case hxa => decide
     case ha => tgt_src
     case hc => tgt_src
     case hcm => exact commitIs_vccF _ rfl _
     done)
  | (refine vcmp64_ok (f := ?f) (bd := ?bd) (name := ?name) (m := ?m) (oa := ?oa) (oc := ?oc)
      (commit := ?commit) ?hp ?hk ?hs ?hd ?hsz ?hf ?hkern ?hsalu ?hbody ?hm ?hxa ?ha ?hc ?hcm ?hD
     case hd => tgt_dec
     case hp => decide
     case hk => decide
     case hs => decide
     case hsz => rfl
     case hf => rfl
     case hkern => rfl
     case hsalu => rfl
     case hbody => body_rfl
     case hm => rfl
     case hxa => decide
     case ha => tgt_src
     case hc => tgt_src
     case hcm => exact commitIs_sdstF _ rfl (by decide)
     case hD => decide
     done))

/-- `cnd_ok` at class `cls`. -/
macro "cfg_fact_cnd_at" cls:num : tactic => `(tactic| (
  refine cnd_ok (cls := $cls) (f := ?f) (bd := ?bd) (name := ?name) (m := ?m) (dst := ?dst)
    (oa := ?oa) (oc := ?oc) (cr := ?cr) ?hp ?hk ?hs ?hd ?hsz ?hf ?hkern ?hsalu ?hm ?hbody ?hdst
    ?ha ?hc ?hx
  case hd => tgt_dec
  case hp => decide
  case hk => decide
  case hs => decide
  case hsz => rfl
  case hf => rfl
  case hkern => rfl
  case hsalu => rfl
  case hbody => body_rfl
  case hm => exact mirrorC_cndmask
  case hdst => rfl
  case ha => tgt_src
  case hc => tgt_src
  case hx => first
    | exact condIs_vcc _ _
    | exact condIs_scalar _ _ _ (scalarIs_sgpr (by decide))
  done))

/-- The fact `InstOkW b code k n (wCnd r a c x) none` of one `v_cndmask_b32` (`_e32`: `x` is
VCC_LO; `_e64`: `x` is an SGPR). -/
macro "cfg_fact_cnd" : tactic => `(tactic| first
  | cfg_fact_cnd_at 563
  | cfg_fact_cnd_at 724)

end RjLLVM.Gen.CFG.Target
