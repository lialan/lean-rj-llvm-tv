-- SPDX-License-Identifier: MIT
import RjLLVM.Gen.CFG.Target.Analyze
import RjLLVM.Gen.CFG.Fold
import RjLLVM.Gen.Target.Sound

/-!
# Control flow, target side: the analysis is sound

`CRel ps M s0 E A t Mt`: the wave `t` and bytes `Mt` meet the abstract state `A` on every lane
`l < 32`, in the environment `E l` of the body's entry wave `s0` and bytes `M`:
the lane's EXEC bit is `A.g`, the SGPRs `s0`-`s101` meet `A.sg` and `A.sm`, a VGPR lane whose
abstract value is defined holds that value, the VGPR write mask holds the 32 lanes, and the bytes
are the entry bytes or the entry bytes with the one store.

* `step_sound`: one executed item keeps `CRel` (and, for a straight-line instruction, its
  run-time requirement `TI.Pre` holds);
* `run_inert`: the items a taken branch skips keep `CRel` of the unchanged wave when no lane's
  EXEC condition holds;
* `crun_reach`: from the run invariant `MInv` at word `k`, a list whose facts cover the code and
  whose analysis succeeds, the machine region reaches its exit, where `MInv` and `CRel` of the
  final abstract state hold. A branch is taken exactly when EXEC is empty
  (`brPost_pc_taken`); then the run continues at the target with the state after the skipped
  items.
-/

set_option maxRecDepth 100000
set_option linter.unusedSectionVars false

namespace RjLLVM.Gen.CFG.Target

open RjIsa RjIsa.Machine RjIsa.Exec RjIsa.Mem RjIsa.Logic RjIsa.Logic.Cdna5
  RjIsa.Logic.Examples.Cdna5 RjIsa.Logic.Cdna5.Auto
open RjIsa.Logic.Cdna5.MemLift hiding cfg
open RjLLVM.ISA
open RjIsa.Logic.Cdna5.Lift
open RjLLVM.Fill (kernAddr kernAddr_eq dwordByte)
open RjLLVM.Gen.Target (TI SV SVOk argPtr tgtEnv kargOff paramAt_spec sA_toNat accessOk_sub
  cellAfter_loadW_vgpr VBin VTern VUn VOp movW plainW_movW TPre sgExpr)
open RjIsa.Operand (Write)

attribute [local instance high] RjLLVM.ISA.fillRegs
set_option hygiene false in
local notation "cfg" => @WaveConfig.gfx1250R RjLLVM.ISA.fillRegs

variable {inp : Inputs}

/-! ## The relation -/

/-- The value `v` of an SGPR meets its abstract value, in the environments `E`. -/
def SVOkE (M : Bytes) (s0 : WaveState cfg) (E : Nat → Env) : SV → BitVec 32 → Prop
  | .kLo, v => v = s0.readCell (.sgpr 0)
  | .kHi, v => v = s0.readCell (.sgpr 1)
  | .karg o, v => v = wordOf M ((kernAddr s0).toNat + o)
  | .val e, v => ∀ l < 32, v = e.eval (E l)
  | .unk, _ => True

/-- The environments `E` agree with `tgtEnv` on the buffers, the lane and the parameters. -/
def EnvOk (ps : List Param) (M : Bytes) (s0 : WaveState cfg) (E : Nat → Env) : Prop :=
  ∀ l, EnvAgree (argLt ps.length) (E l) (tgtEnv ps M s0 l)

theorem envOk_tgt (ps : List Param) (M : Bytes) (s0 : WaveState cfg) :
    EnvOk ps M s0 (tgtEnv ps M s0) := fun l => EnvAgree.refl _ _

/-- `EnvOk` as a class, so that the lemmas find it. -/
class EnvOkC (ps : List Param) (M : Bytes) (s0 : WaveState cfg) (E : Nat → Env) : Prop where
  out : EnvOk ps M s0 E

instance envOkC_tgt (ps : List Param) (M : Bytes) (s0 : WaveState cfg) :
    EnvOkC ps M s0 (tgtEnv ps M s0) := ⟨envOk_tgt ps M s0⟩

theorem idxAt_lt {want : Param} {o : Nat} :
    ∀ (ps : List Param) (xs : List Nat) (j i : Nat), RjLLVM.Gen.Target.idxAt want o ps xs j = some i →
      i < j + ps.length
  | [], _, _, _, h => by simp [RjLLVM.Gen.Target.idxAt] at h
  | _ :: _, [], _, _, h => by simp [RjLLVM.Gen.Target.idxAt] at h
  | p :: ps, x :: xs, j, i, h => by
    simp only [RjLLVM.Gen.Target.idxAt] at h
    split at h
    · cases h; simp
    · have := idxAt_lt ps xs (j + 1) i h
      simp only [List.length_cons]; omega

theorem paramAt_lt {ps : List Param} {want : Param} {o i : Nat}
    (h : RjLLVM.Gen.Target.paramAt ps want o = some i) : i < ps.length := by
  have := idxAt_lt ps _ 0 i h
  omega

/-- The wave `t` and bytes `Mt` meet the abstract state `A` (entry wave `s0`, entry bytes `M`),
in the environment `E l` of lane `l`. -/
structure CRel (ps : List Param) (M : Bytes) (s0 : WaveState cfg) (E : Nat → Env) (A : CState)
    (t : WaveState cfg) (Mt : Bytes) : Prop where
  exec : ∀ l < 32, (execOf t).getLsbD l = A.g.eval (E l)
  wm : ∀ l < 32, t.vgprWriteMaskView.getLsbD l = true
  sg : ∀ j ≤ 101, SVOkE M s0 E (A.sg j) (t.readCell (.sgpr j))
  sm : ∀ j ≤ 101, ∀ b, A.sm j = some b → ∀ l < 32,
    (t.readCell (.sgpr j)).getLsbD l = b.eval (E l)
  vg : ∀ r l, l < 32 → ∀ v, (A.vg r).evalP (E l) = some v → t.readCell (.vgpr r l) = v
  mem0 : A.out = none → Mt = M
  mem1 : ∀ p e, A.out = some (p, e) → ∃ (EX : BitVec 64) (a : Nat → Nat) (byte : Nat → Nat → BitVec 8),
    (∀ l < 32, EX.getLsbD l = true) ∧
    (∀ l < 32, a l = (argPtr ps M s0 p).toNat + 4 * l) ∧
    (∀ l < 32, ∀ j < 4, byte l j = dwordByte (e.eval (E l)) j) ∧
    Mt = lstoreMem M EX a 4 byte
  vcc : ∀ b, A.vcc = some b → ∀ l < 32,
    (t.readCell .vccLo).getLsbD l = b.eval (E l)

/-- The accesses of the abstract state are allowed. -/
structure CBnd (ps : List Param) (L : Layout) (M : Bytes) (s0 : WaveState cfg) (A : CState) :
    Prop where
  karg : AccessOk L ⟨.read, kernAddr s0, A.kmax⟩
  loads : ∀ p ∈ A.loads, AccessOk L ⟨.read, argPtr ps M s0 p, 128⟩
  out : ∀ p e, A.out = some (p, e) → AccessOk L ⟨.write, argPtr ps M s0 p, 128⟩

/-- `A'` extends `A`: more kernarg bytes, more loads, the same store. -/
structure CLe (A A' : CState) : Prop where
  kmax : A.kmax ≤ A'.kmax
  loads : ∀ p ∈ A.loads, p ∈ A'.loads
  out : ∀ x, A.out = some x → A'.out = some x

theorem CLe.refl (A : CState) : CLe A A := ⟨Nat.le_refl _, fun _ h => h, fun _ h => h⟩

theorem CLe.trans {A B C : CState} (h1 : CLe A B) (h2 : CLe B C) : CLe A C :=
  ⟨Nat.le_trans h1.kmax h2.kmax, fun p h => h2.loads p (h1.loads p h),
    fun x h => h2.out x (h1.out x h)⟩

theorem CBnd.of_le {ps : List Param} {L : Layout} {M : Bytes} {s0 : WaveState cfg}
    {A A' : CState} (h : CBnd ps L M s0 A') (hle : CLe A A') : CBnd ps L M s0 A :=
  ⟨accessOk_sub h.karg (d := 0) rfl (by have := hle.kmax; omega),
    fun p hp => h.loads p (hle.loads p hp), fun p e he => h.out p e (hle.out _ he)⟩

/-! ## Values -/

theorem evalP_guardV (ρ : Env) (g : BExpr) (e old : CExpr) :
    (guardV g e old).evalP ρ = if g.eval ρ then e.evalP ρ else old.evalP ρ := by
  unfold guardV
  split
  · rename_i h; subst h; rfl
  · rw [CExpr.evalP_mkIte]
    simp only [CExpr.evalP]
    split
    · rename_i hg
      exact CExpr.evalP_prune g e (fun x hx => by simp [hx]) (fun x hx => by simp [hx]) hg
    · rename_i hg
      exact CExpr.evalP_prune (.not g) old (fun x hx => by simp [BExpr.atoms] at hx; simp [hx])
        (fun x hx => by simp [hx]) (by simpa [BExpr.eval] using hg)

theorem execOf_getLsbD_hi (t : WaveState cfg) {l : Nat} (hl : 32 ≤ l) :
    (execOf t).getLsbD l = false := by
  have h := execOf_lt t
  rw [BitVec.getLsbD]
  exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide) hl))

section
variable {ps : List Param} {M : Bytes} {s0 : WaveState cfg} {E : Nat → Env}
  [hE : EnvOkC ps M s0 E]

/-- The value of an SGPR whose abstract value is an `LExpr` (`sgExpr`). -/
theorem sgExpr_evalC {A : CState} {t : WaveState cfg} {Mt : Bytes}
    (hR : CRel ps M s0 E A t Mt) {j : Nat} (hj : j ≤ 101) {e : LExpr} (h : sgExpr ps (A.sg j) = some e) {l : Nat}
    (hl : l < 32) : t.readCell (.sgpr j) = e.eval (E l) := by
  have hs := hR.sg j hj
  rcases e1 : A.sg j with _ | _ | o | e' | _ <;> simp [sgExpr, e1] at h
  · obtain ⟨i, hi, rfl⟩ := h
    rw [e1] at hs
    simp only [SVOkE] at hs
    rw [hs]
    simp only [LExpr.eval]
    rw [(hE.out l).arg i (by simp [argLt, paramAt_lt hi])]
    simp only [tgtEnv, paramAt_spec hi]
  · subst h
    rw [e1] at hs
    exact hs l hl

/-- A VALU source's lane value. -/
theorem srcC_eval {A : CState} {t : WaveState cfg} {Mt : Bytes} (hR : CRel ps M s0 E A t Mt)
    {a : SrcK} {c : CExpr} (h : srcC ps A a = some c) {l : Nat} (hl : l < 32) :
    ∀ v, c.evalP (E l) = some v → srcV t a l = v := by
  intro v hv
  cases a with
  | vgpr r =>
    simp only [srcC, Option.some.injEq] at h
    subst h
    exact hR.vg r l hl v hv
  | sgpr j =>
    simp only [srcC] at h
    split at h
    · rename_i hj
      obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.mp h
      simp only [CExpr.evalP, Option.some.injEq] at hv
      rw [srcV_sgpr, ← hv]
      exact sgExpr_evalC hR hj he hl
    · cases h
  | const w =>
    simp only [srcC, Option.some.injEq] at h
    subst h
    simp only [CExpr.evalP, Option.some.injEq] at hv
    rw [← hv]
    simp [LExpr.eval]
  | execLo => simp [srcC] at h

/-- A SALU source's value, the same on every lane. -/
theorem ssrcC_eval {A : CState} {t : WaveState cfg} {Mt : Bytes} (hR : CRel ps M s0 E A t Mt)
    {a : SrcK} {e : LExpr} (h : ssrcC ps A a = some e) {l : Nat} (hl : l < 32) :
    srcV t a 0 = e.eval (E l) := by
  cases a with
  | vgpr r => simp [ssrcC] at h
  | sgpr j =>
    simp only [ssrcC] at h
    split at h
    · rename_i hj
      rw [srcV_sgpr]
      exact sgExpr_evalC hR hj h hl
    · cases h
  | const v =>
    simp only [ssrcC, Option.some.injEq] at h
    subst h
    simp [LExpr.eval]
  | execLo => simp [ssrcC] at h

theorem srcL_eval {A : CState} {t : WaveState cfg} {Mt : Bytes} (hR : CRel ps M s0 E A t Mt)
    {a : SrcK} {e : LExpr} (h : srcL ps A a = some e) {l : Nat} (hl : l < 32) :
    srcV t a l = e.eval (E l) := by
  unfold srcL at h
  split at h
  · rename_i e' he
    simp only [Option.some.injEq] at h
    subst h
    exact srcC_eval hR he hl _ rfl
  · cases h

/-- A SALU source's lane bit. -/
theorem maskOf_bit {A : CState} {t : WaveState cfg} {Mt : Bytes} (hR : CRel ps M s0 E A t Mt)
    {a : SrcK} {x : BExpr} (h : maskOf A a = some x) {l : Nat} (hl : l < 32) :
    (srcV t a 0).getLsbD l = x.eval (E l) := by
  cases a with
  | execLo =>
    simp only [maskOf, Option.some.injEq] at h
    subst h
    rw [srcV_execLo_eq, setWidth_getLsbD hl]
    exact hR.exec l hl
  | sgpr j =>
    simp only [maskOf] at h
    split at h
    · rename_i hj
      exact hR.sm j hj x h l hl
    · cases h
  | const w =>
    simp only [maskOf] at h
    split at h
    · rename_i h0
      simp only [Option.some.injEq] at h
      subst h h0
      simp [BExpr.eval]
    · split at h
      · rename_i h1
        simp only [Option.some.injEq] at h
        subst h
        rw [srcV_const, h1, BitVec.getLsbD_allOnes]
        simp [BExpr.eval, hl]
      · cases h
  | vgpr r => simp [maskOf] at h

/-! ## Steps that write VGPR lanes -/

/-- A write of `F` into `v[D]` on the lanes of EXEC. -/
theorem crel_vW {A : CState} {t : WaveState cfg} {Mt : Bytes} (hR : CRel ps M s0 E A t Mt)
    {D : Nat} (hD : D < 1024) {F : Nat → BitVec 32} {e : CExpr}
    (hF : ∀ l < 32, A.g.eval (E l) = true → ∀ v,
      e.evalP (E l) = some v → F l = v) (n : Nat) (g : Option WaitTarget) :
    CRel ps M s0 E (A.setV D e)
      (postW t (RjIsa.Logic.Examples.Cdna5.vWrites D (execOf t) F (List.range 32)) n g) Mt := by
  refine ⟨fun l hl => ?_, fun l hl => ?_, fun j hj => ?_, fun j hj b hb l hl => ?_,
    fun r l hl v hv => ?_, hR.mem0, hR.mem1, fun b hb l hl => ?_⟩
  · rw [RjLLVM.Fill.execOf_postW' t n g (plainW_vWrites_range hD _ _)]
    exact hR.exec l hl
  · rw [wm_postW]; exact hR.wm l hl
  · rw [RjLLVM.Fill.readCell_postW_eq' _ _ _ _ (by simp) (by simp),
      cellAfter_vWrites_other _ _ _ (by simp)]
    exact hR.sg j hj
  · rw [RjLLVM.Fill.readCell_postW_eq' _ _ _ _ (by simp) (by simp),
      cellAfter_vWrites_other _ _ _ (by simp)]
    exact hR.sm j hj b hb l hl
  · rw [RjLLVM.Fill.readCell_postW_eq' _ _ _ _ (by simp) (by simp),
      cellAfter_vWrites_range _ _ _ _ _ hD]
    simp only [CState.setV] at hv
    by_cases hr : r = D
    · subst hr
      simp only [ite_true, evalP_guardV] at hv
      rw [hR.exec l hl]
      by_cases hg : A.g.eval (E l) = true
      · rw [hg] at hv ⊢
        simp only [ite_true, true_and, hl]
        exact hF l hl hg v hv
      · simp only [Bool.not_eq_true] at hg
        rw [hg] at hv ⊢
        simp only [Bool.false_eq_true, ite_false, and_false] at hv ⊢
        exact hR.vg r l hl v hv
    · rw [ite_eq_right hr] at hv
      rw [ite_eq_right (fun h => hr h.1.symm)]
      exact hR.vg r l hl v hv
  · rw [RjLLVM.Fill.readCell_postW_eq' _ _ _ _ (by simp) (by simp),
      cellAfter_vWrites_other _ _ _ (by simp)]
    exact hR.vcc b hb l hl

/-- `CRel` sees the wave only through EXEC, the VGPR write mask and the cells other than the
PC. -/
theorem crel_wave {A : CState} {t u : WaveState cfg} {Mt : Bytes} (hR : CRel ps M s0 E A t Mt)
    (he : execOf u = execOf t) (hw : u.vgprWriteMaskView = t.vgprWriteMaskView)
    (hc : ∀ x : Cell, x ≠ .pcLo → x ≠ .pcHi → u.readCell x = t.readCell x) :
    CRel ps M s0 E A u Mt := by
  refine ⟨fun l hl => ?_, fun l hl => ?_, fun j hj => ?_, fun j hj b hb l hl => ?_,
    fun r l hl v hv => ?_, hR.mem0, hR.mem1, fun b hb l hl => ?_⟩
  · rw [he]; exact hR.exec l hl
  · rw [hw]; exact hR.wm l hl
  · rw [hc _ (by simp) (by simp)]; exact hR.sg j hj
  · rw [hc _ (by simp) (by simp)]; exact hR.sm j hj b hb l hl
  · rw [hc _ (by simp) (by simp)]; exact hR.vg r l hl v hv
  · rw [hc _ (by simp) (by simp)]; exact hR.vcc b hb l hl

/-- The writes of a VOPD pair: `F1` into `v[D1]` on the lanes of EXEC, then `F2` into `v[D2]`;
both values are functions of the wave before the pair. -/
theorem crel_vW2 {A : CState} {t : WaveState cfg} {Mt : Bytes} (hR : CRel ps M s0 E A t Mt)
    {D1 D2 : Nat} (hD1 : D1 < 1024) (hD2 : D2 < 1024) {F1 F2 : Nat → BitVec 32} {e1 e2 : CExpr}
    (hF1 : ∀ l < 32, A.g.eval (E l) = true → ∀ v, e1.evalP (E l) = some v → F1 l = v)
    (hF2 : ∀ l < 32, A.g.eval (E l) = true → ∀ v, e2.evalP (E l) = some v → F2 l = v)
    (n : Nat) (g : Option WaitTarget) :
    CRel ps M s0 E ((A.setV D1 e1).setV D2 e2)
      (postW t (RjIsa.Logic.Examples.Cdna5.vWrites D1 (execOf t) F1 (List.range 32) ++
        RjIsa.Logic.Examples.Cdna5.vWrites D2 (execOf t) F2 (List.range 32)) n g) Mt := by
  have hp1 := plainW_vWrites_range hD1 (execOf t) F1
  have hex1 := RjLLVM.Fill.execOf_postW' t n g hp1
  have h2 := crel_vW (crel_vW hR hD1 hF1 n g) hD2 (e := e2) (F := F2) hF2 n g
  rw [hex1] at h2
  refine crel_wave h2 ?_ ?_ (fun x h1 h2' => ?_)
  · rw [RjLLVM.Fill.execOf_postW' t n g (plainW_append hp1 (plainW_vWrites_range hD2 _ _)),
      RjLLVM.Fill.execOf_postW' _ n g (plainW_vWrites_range hD2 _ _), hex1]
  · rw [wm_postW, wm_postW, wm_postW]
  · rw [RjLLVM.Fill.readCell_postW_eq' _ _ _ _ h1 h2', RjLLVM.Fill.readCell_postW_eq' _ _ _ _ h1 h2',
      RjLLVM.Fill.readCell_postW_eq' _ _ _ _ h1 h2', cellAfter_append]

/-- `v[D]` written under a condition that no lane holds: the wave is unchanged. -/
theorem crel_setV_off {A : CState} {t : WaveState cfg} {Mt : Bytes} (hR : CRel ps M s0 E A t Mt)
    (hoff : ∀ l < 32, A.g.eval (E l) = false) (D : Nat) (e : CExpr) :
    CRel ps M s0 E (A.setV D e) t Mt := by
  refine ⟨hR.exec, hR.wm, hR.sg, hR.sm, fun r l hl v hv => ?_, hR.mem0, hR.mem1, hR.vcc⟩
  simp only [CState.setV] at hv
  split at hv
  · rename_i hr
    subst hr
    rw [evalP_guardV, hoff l hl] at hv
    exact hR.vg r l hl v hv
  · exact hR.vg r l hl v hv

theorem crel_loads {A : CState} {t : WaveState cfg} {Mt : Bytes} (hR : CRel ps M s0 E A t Mt)
    (x : List Nat) : CRel ps M s0 E { A with loads := x } t Mt :=
  ⟨hR.exec, hR.wm, hR.sg, hR.sm, hR.vg, hR.mem0, hR.mem1, hR.vcc⟩

theorem crel_postW_nil {A : CState} {t : WaveState cfg} {Mt : Bytes} (hR : CRel ps M s0 E A t Mt)
    (n : Nat) (g : Option WaitTarget) : CRel ps M s0 E A (postW t [] n g) Mt := by
  refine ⟨fun l hl => ?_, fun l hl => ?_, fun j hj => ?_, fun j hj b hb l hl => ?_,
    fun r l hl v hv => ?_, hR.mem0, hR.mem1, fun b hb l hl => ?_⟩
  · rw [RjLLVM.Fill.execOf_postW' t n g plainW_nil]; exact hR.exec l hl
  · rw [wm_postW]; exact hR.wm l hl
  · rw [RjLLVM.Fill.readCell_postW_eq' _ _ _ _ (by simp) (by simp), cellAfter_nil]
    exact hR.sg j hj
  · rw [RjLLVM.Fill.readCell_postW_eq' _ _ _ _ (by simp) (by simp), cellAfter_nil]
    exact hR.sm j hj b hb l hl
  · rw [RjLLVM.Fill.readCell_postW_eq' _ _ _ _ (by simp) (by simp), cellAfter_nil]
    exact hR.vg r l hl v hv
  · rw [RjLLVM.Fill.readCell_postW_eq' _ _ _ _ (by simp) (by simp), cellAfter_nil]
    exact hR.vcc b hb l hl

/-- A branch's post-state: only the PC changes. -/
theorem crel_brPost {A : CState} {t : WaveState cfg} {Mt : Bytes} (hR : CRel ps M s0 E A t Mt)
    (n j : Nat) : CRel ps M s0 E A (brPost t n j) Mt := by
  refine ⟨fun l hl => ?_, fun l hl => ?_, fun i hi => ?_, fun i hi b hb l hl => ?_,
    fun r l hl v hv => ?_, hR.mem0, hR.mem1, fun b hb l hl => ?_⟩
  · rw [execOf_brPost]; exact hR.exec l hl
  · rw [wm_brPost]; exact hR.wm l hl
  · rw [readCell_brPost t n j (by simp) (by simp)]; exact hR.sg i hi
  · rw [readCell_brPost t n j (by simp) (by simp)]; exact hR.sm i hi b hb l hl
  · rw [readCell_brPost t n j (by simp) (by simp)]; exact hR.vg r l hl v hv
  · rw [readCell_brPost t n j (by simp) (by simp)]; exact hR.vcc b hb l hl

/-- A SALU write of `op` into `sD`: the value is the same on every lane, whatever EXEC is. SCC,
which the relation does not describe, may change (a SALU operation does not keep SCC,
`CI.keepsScc`). -/
theorem crel_salu {A : CState} {t : WaveState cfg} {Mt : Bytes} (hR : CRel ps M s0 E A t Mt)
    {op : RjLLVM.Gen.Target.SOp} {D n : Nat} (hD : D ≤ 101) {a c : SrcK} {ea ec e : LExpr}
    (ha : ssrcC ps A a = some ea) (hc : ssrcC ps A c = some ec) (he : op.expr ea ec = some e) :
    CRel ps M s0 E { A with sg := fun j => if j = D then .val e else A.sg j,
                            sm := fun j => if j = D then none else A.sm j }
      (postW t (wSalu (some D) op.sh.hasScc op.K a c t) n none) Mt := by
  have hw : ∀ x : Cell, x ≠ .status → ∀ v,
      cellAfter x (wSalu (some D) op.sh.hasScc op.K a c t) v =
        cellAfter x [.word (.sgpr D) (op.K (srcV t a 0) (srcV t c 0) (sccOf t)).1] v := by
    intro x hx v
    simp only [wSalu, sWrites, cellAfter_append]
    split
    · simp only [cellAfter_writeSccW_other hx]
    · simp only [cellAfter_nil]
  have hp := plain_wSalu (d := some D) (by simpa using hD) op.sh.hasScc op.K a c t
  have hiD : (Cell.sgpr D).InBounds cfg := RjLLVM.Add3Kernel.sgpr_inb (by omega)
  refine ⟨fun l hl => ?_, fun l hl => ?_, fun j hj => ?_, fun j hj b hb l hl => ?_,
    fun r l hl v hv => ?_, hR.mem0, hR.mem1, fun b hb l hl => ?_⟩
  · rw [RjLLVM.Fill.execOf_postW' t n none hp]; exact hR.exec l hl
  · rw [wm_postW]; exact hR.wm l hl
  · rw [RjLLVM.Fill.readCell_postW_eq' _ _ _ _ (by simp) (by simp), hw _ (by simp)]
    show SVOkE M s0 E (if j = D then _ else _) _
    simp only [cellAfter_cons_word, cellAfter_nil, Cell.sgpr.injEq]
    by_cases h0 : j = D
    · subst j
      simp only [hiD, and_self, ↓reduceIte, SVOkE]
      intro l hl
      rw [RjLLVM.Gen.Target.SOp.eval_expr he _ (sccOf t), ssrcC_eval hR ha hl, ssrcC_eval hR hc hl]
    · simp only [h0, Ne.symm h0, false_and, ↓reduceIte]
      exact hR.sg j hj
  · simp only at hb
    split at hb
    · cases hb
    · rename_i h0
      rw [RjLLVM.Fill.readCell_postW_eq' _ _ _ _ (by simp) (by simp), hw _ (by simp)]
      simp only [cellAfter_cons_word, cellAfter_nil, Cell.sgpr.injEq]
      simp only [Ne.symm h0, false_and, ↓reduceIte]
      exact hR.sm j hj b hb l hl
  · rw [RjLLVM.Fill.readCell_postW_eq' _ _ _ _ (by simp) (by simp), hw _ (by simp)]
    simp only [cellAfter_cons_word, cellAfter_nil]
    simp only [reduceCtorEq, false_and, ite_false]
    exact hR.vg r l hl v hv
  · rw [RjLLVM.Fill.readCell_postW_eq' _ _ _ _ (by simp) (by simp), hw _ (by simp)]
    simp only [cellAfter_cons_word, cellAfter_nil]
    simp only [reduceCtorEq, false_and, ite_false]
    exact hR.vcc b hb l hl

/-! ## Lane addresses -/

theorem laneAddr_ptrC {A : CState} {t : WaveState cfg} {Mt : Bytes} {S V p : Nat}
    (hR : CRel ps M s0 E A t Mt) (hp : ptrAtC ps A S = some p) (hV : A.vg V = .leaf .lane)
    (hA : (argPtr ps M s0 p).toNat + 128 ≤ 2 ^ 64) {l : Nat} (hl : l < 32) :
    (laneAddr t S V 4 0 l).toNat = (argPtr ps M s0 p).toNat + 4 * l := by
  unfold ptrAtC at hp
  split at hp
  · rename_i hS1
    have hS := hR.sg S (by omega)
    have hS1' := hR.sg (S + 1) hS1
    have hv : t.readCell (.vgpr V l) = BitVec.ofNat 32 l :=
      hR.vg V l hl _ (by rw [hV]; simp [CExpr.evalP, LExpr.eval, (hE.out l).lane, tgtEnv])
    rcases e1 : A.sg S with _ | _ | o | _ | _ <;> rcases e2 : A.sg (S + 1) with _ | _ | o' | _ | _ <;>
      simp [e1, e2] at hp
    obtain ⟨rfl, hp⟩ := hp
    have hk := paramAt_spec hp
    rw [e1] at hS
    rw [e2] at hS1'
    simp only [SVOkE] at hS hS1'
    have e : laneAddr t S V 4 0 l = argPtr ps M s0 p + BitVec.ofNat 64 l * BitVec.ofNat 64 4 := by
      simp only [laneAddr, argPtr, hk, hS, hS1', hv, RjLLVM.Fill.signExtend_ofNat_lt hl,
        Nat.add_assoc]
      exact BitVec.add_zero _
    rw [e]
    simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]
    have e1 : l % 2 ^ 64 = l := Nat.mod_eq_of_lt (by omega)
    have e2 : 4 % 2 ^ 64 = 4 := rfl
    rw [e1, e2, Nat.mod_eq_of_lt (show l * 4 < 2 ^ 64 by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  · cases hp

/-! ## Scalar steps -/

theorem cellAfter_loadW_vccLo (f : Bytes) (D : Nat) (A : BitVec 64) (v : BitVec 32) :
    ∀ cnt, cellAfter .vccLo (loadW f D cnt A) v = v
  | 0 => rfl
  | cnt + 1 => by
    have e : loadW f D (cnt + 1) A = loadW f D cnt A ++
        [Operand.Write.word (.sgpr (D + cnt)) (wordOf f (A.toNat + 4 * cnt))] := by
      simp [loadW, List.range_succ]
    rw [e, cellAfter_append, cellAfter_loadW_vccLo f D A v cnt]
    simp

theorem crel_sload {A : CState} {t : WaveState cfg} (hR : CRel ps M s0 E A t M) {D cnt S off n : Nat}
    (hD : D + cnt ≤ 128)
    (hA : (sA S (off : Int) (Operand.readLoc t)).toNat = (kernAddr s0).toNat + off) :
    CRel ps M s0 E { A with
        sg := fun j => if D ≤ j ∧ j < D + cnt then .karg (off + 4 * (j - D)) else A.sg j,
        sm := fun j => if D ≤ j ∧ j < D + cnt then none else A.sm j,
        kmax := max A.kmax (off + 4 * cnt) }
      (issuePost t (loadW M D cnt (sA S (off : Int) (Operand.readLoc t))) n) M := by
  have hinb : ∀ i < cnt, (Cell.sgpr (D + i)).InBounds cfg := fun i hi =>
    RjLLVM.Add3Kernel.sgpr_inb (by omega)
  refine ⟨fun l hl => ?_, fun l hl => ?_, fun j hj => ?_, fun j hj b hb l hl => ?_,
    fun r l hl v hv => ?_, hR.mem0, hR.mem1, fun b hb l hl => ?_⟩
  · rw [execOf_post' n (plainW_loadW M _ hinb)]; exact hR.exec l hl
  · rw [wm_post]; exact hR.wm l hl
  · rw [readCell_issuePost_eq _ _ _ (by simp) (by simp), RjLLVM.Add3Kernel.cellAfter_loadW_sgpr]
    show SVOkE M s0 E (if D ≤ j ∧ j < D + cnt then _ else _) _
    by_cases hj' : D ≤ j ∧ j < D + cnt
    · have hinbj : (Cell.sgpr j).InBounds cfg := RjLLVM.Add3Kernel.sgpr_inb (by omega)
      simp only [hj', hinbj, and_self, ↓reduceIte, SVOkE, hA, Nat.add_assoc]
    · have hn : ¬ (D ≤ j ∧ j < D + cnt ∧ (Cell.sgpr j).InBounds cfg) := fun h => hj' ⟨h.1, h.2.1⟩
      simp only [hn, hj', ↓reduceIte]
      exact hR.sg j hj
  · simp only at hb
    split at hb
    · cases hb
    · rename_i hj'
      have hn : ¬ (D ≤ j ∧ j < D + cnt ∧ (Cell.sgpr j).InBounds cfg) := fun h => hj' ⟨h.1, h.2.1⟩
      rw [readCell_issuePost_eq _ _ _ (by simp) (by simp), RjLLVM.Add3Kernel.cellAfter_loadW_sgpr]
      simp only [hn, ↓reduceIte]
      exact hR.sm j hj b hb l hl
  · rw [readCell_issuePost_eq _ _ _ (by simp) (by simp), cellAfter_loadW_vgpr]
    exact hR.vg r l hl v hv
  · rw [readCell_issuePost_eq _ _ _ (by simp) (by simp), cellAfter_loadW_vccLo]
    exact hR.vcc b hb l hl

theorem crel_smov {A : CState} {t : WaveState cfg} {Mt : Bytes} (hR : CRel ps M s0 E A t Mt)
    {D S : Nat} (hD : D + 1 ≤ 101) (hS : S + 1 ≤ 101) :
    CRel ps M s0 E { A with
        sg := fun j => if j = D then A.sg S else if j = D + 1 then A.sg (S + 1) else A.sg j,
        sm := fun j => if j = D then A.sm S else if j = D + 1 then A.sm (S + 1) else A.sm j }
      (postW t (movW D S t) 1 none) Mt := by
  have hiD : (Cell.sgpr D).InBounds cfg := RjLLVM.Add3Kernel.sgpr_inb (by omega)
  have hiD1 : (Cell.sgpr (D + 1)).InBounds cfg := RjLLVM.Add3Kernel.sgpr_inb (by omega)
  have key : ∀ j, (postW t (movW D S t) 1 none).readCell (.sgpr j) =
      if j = D then t.readCell (.sgpr S) else if j = D + 1 then t.readCell (.sgpr (S + 1))
      else t.readCell (.sgpr j) := by
    intro j
    rw [RjLLVM.Fill.readCell_postW_eq' _ _ _ _ (by simp) (by simp)]
    simp only [movW, cellAfter_cons_word, cellAfter_nil, Cell.sgpr.injEq]
    by_cases h1 : j = D + 1
    · subst h1
      simp [hiD1, show D + 1 ≠ D by omega]
    · by_cases h0 : j = D
      · subst j
        simp [hiD]
      · simp [h0, h1, Ne.symm h0, Ne.symm h1]
  refine ⟨fun l hl => ?_, fun l hl => ?_, fun j hj => ?_, fun j hj b hb l hl => ?_,
    fun r l hl v hv => ?_, hR.mem0, hR.mem1, fun b hb l hl => ?_⟩
  · rw [RjLLVM.Fill.execOf_postW' t 1 none (plainW_movW hD t)]; exact hR.exec l hl
  · rw [wm_postW]; exact hR.wm l hl
  · rw [key]
    show SVOkE M s0 E (if j = D then _ else if j = D + 1 then _ else _) _
    split
    · exact hR.sg S (by omega)
    · split
      · exact hR.sg (S + 1) hS
      · exact hR.sg j hj
  · rw [key]
    simp only at hb
    split
    · rename_i h; rw [if_pos h] at hb; exact hR.sm S (by omega) b hb l hl
    · rename_i h; rw [if_neg h] at hb
      split
      · rename_i h'; rw [if_pos h'] at hb; exact hR.sm (S + 1) hS b hb l hl
      · rename_i h'; rw [if_neg h'] at hb; exact hR.sm j hj b hb l hl
  · rw [RjLLVM.Fill.readCell_postW_eq' _ _ _ _ (by simp) (by simp)]
    simp only [movW, cellAfter_cons_word, cellAfter_nil]
    simp only [reduceCtorEq, false_and, ite_false]
    exact hR.vg r l hl v hv
  · rw [RjLLVM.Fill.readCell_postW_eq' _ _ _ _ (by simp) (by simp)]
    simp only [movW, cellAfter_cons_word, cellAfter_nil]
    simp only [reduceCtorEq, false_and, ite_false]
    exact hR.vcc b hb l hl

/-- A SGPR set to a lane mask and EXEC set to the lane condition `g'`. -/
theorem crel_setSG {A : CState} {t t' : WaveState cfg} {Mt : Bytes} (hR : CRel ps M s0 E A t Mt)
    {D : Nat} {b g' : BExpr} {v : BitVec 32}
    (hexec : ∀ l < 32, (execOf t').getLsbD l = g'.eval (E l))
    (hwm : t'.vgprWriteMaskView = t.vgprWriteMaskView)
    (hs : ∀ j ≤ 101, t'.readCell (.sgpr j) = if j = D then v else t.readCell (.sgpr j))
    (hv : ∀ r l, t'.readCell (.vgpr r l) = t.readCell (.vgpr r l))
    (hvcc : t'.readCell .vccLo = t.readCell .vccLo)
    (hb : ∀ l < 32, v.getLsbD l = b.eval (E l)) :
    CRel ps M s0 E { A.setS D b with g := g' } t' Mt := by
  refine ⟨hexec, fun l hl => ?_, fun j hj => ?_, fun j hj b' hb' l hl => ?_,
    fun r l hl w hw => ?_, hR.mem0, hR.mem1, fun b' hb' l hl => ?_⟩
  · rw [hwm]; exact hR.wm l hl
  · rw [hs j hj]
    simp only [CState.setS]
    split
    · trivial
    · exact hR.sg j hj
  · rw [hs j hj]
    simp only [CState.setS] at hb'
    split
    · rename_i h; rw [if_pos h, Option.some.injEq] at hb'; subst hb'; exact hb l hl
    · rename_i h; rw [if_neg h] at hb'; exact hR.sm j hj b' hb' l hl
  · rw [hv]; exact hR.vg r l hl w hw
  · rw [hvcc]; exact hR.vcc b' hb' l hl

/-- An SGPR set to the value `v`, with the abstract value `sv` and lane mask `mo`. -/
theorem crel_setSV {A : CState} {t t' : WaveState cfg} {Mt : Bytes} (hR : CRel ps M s0 E A t Mt)
    {D : Nat} {sv : SV} {mo : Option BExpr} {v : BitVec 32}
    (hexec : execOf t' = execOf t) (hwm : t'.vgprWriteMaskView = t.vgprWriteMaskView)
    (hs : ∀ j ≤ 101, t'.readCell (.sgpr j) = if j = D then v else t.readCell (.sgpr j))
    (hv : ∀ r l, t'.readCell (.vgpr r l) = t.readCell (.vgpr r l))
    (hvcc : t'.readCell .vccLo = t.readCell .vccLo)
    (hsv : SVOkE M s0 E sv v)
    (hmo : ∀ b, mo = some b → ∀ l < 32, v.getLsbD l = b.eval (E l)) :
    CRel ps M s0 E { A with sg := fun j => if j = D then sv else A.sg j,
                            sm := fun j => if j = D then mo else A.sm j } t' Mt := by
  refine ⟨fun l hl => ?_, fun l hl => ?_, fun j hj => ?_, fun j hj b' hb' l hl => ?_,
    fun r l hl w hw => ?_, hR.mem0, hR.mem1, fun b' hb' l hl => ?_⟩
  · rw [hexec]; exact hR.exec l hl
  · rw [hwm]; exact hR.wm l hl
  · rw [hs j hj]
    show SVOkE M s0 E (if j = D then _ else _) _
    split
    · exact hsv
    · exact hR.sg j hj
  · rw [hs j hj]
    simp only at hb'
    split
    · rename_i h; rw [if_pos h] at hb'; exact hmo b' hb' l hl
    · rename_i h; rw [if_neg h] at hb'; exact hR.sm j hj b' hb' l hl
  · rw [hv]; exact hR.vg r l hl w hw
  · rw [hvcc]; exact hR.vcc b' hb' l hl

/-- The relation reads only `g`, `sg`, `sm`, `vcc`, `vg` and `out`. -/
theorem crel_congr {A A' : CState} {t : WaveState cfg} {Mt : Bytes} (hR : CRel ps M s0 E A t Mt)
    (hg : A'.g = A.g) (hsg : A'.sg = A.sg) (hsm : A'.sm = A.sm) (hvcc : A'.vcc = A.vcc)
    (hvg : A'.vg = A.vg) (hout : A'.out = A.out) : CRel ps M s0 E A' t Mt := by
  refine ⟨fun l hl => ?_, hR.wm, fun j hj => ?_, fun j hj b hb l hl => ?_,
    fun r l hl w hw => ?_, fun h => hR.mem0 (hout ▸ h), fun p e h => hR.mem1 p e (hout ▸ h),
    fun b hb l hl => ?_⟩
  · rw [hg]; exact hR.exec l hl
  · rw [hsg]; exact hR.sg j hj
  · rw [hsm] at hb; exact hR.sm j hj b hb l hl
  · rw [hvg] at hw; exact hR.vg r l hl w hw
  · rw [hvcc] at hb; exact hR.vcc b hb l hl

/-- Every register the relation reads kept. -/
theorem crel_keep {A : CState} {t t' : WaveState cfg} {Mt : Bytes} (hR : CRel ps M s0 E A t Mt)
    (hexec : execOf t' = execOf t) (hwm : t'.vgprWriteMaskView = t.vgprWriteMaskView)
    (hs : ∀ j ≤ 101, t'.readCell (.sgpr j) = t.readCell (.sgpr j))
    (hv : ∀ r l, t'.readCell (.vgpr r l) = t.readCell (.vgpr r l))
    (hvcc : t'.readCell .vccLo = t.readCell .vccLo) : CRel ps M s0 E A t' Mt := by
  refine ⟨fun l hl => ?_, fun l hl => ?_, fun j hj => ?_, fun j hj b hb l hl => ?_,
    fun r l hl w hw => ?_, hR.mem0, hR.mem1, fun b hb l hl => ?_⟩
  · rw [hexec]; exact hR.exec l hl
  · rw [hwm]; exact hR.wm l hl
  · rw [hs j hj]; exact hR.sg j hj
  · rw [hs j hj]; exact hR.sm j hj b hb l hl
  · rw [hv]; exact hR.vg r l hl w hw
  · rw [hvcc]; exact hR.vcc b hb l hl

/-- A SGPR set to a lane mask. -/
theorem crel_setS {A : CState} {t t' : WaveState cfg} {Mt : Bytes} (hR : CRel ps M s0 E A t Mt)
    {D : Nat} {b : BExpr} {v : BitVec 32}
    (hexec : execOf t' = execOf t) (hwm : t'.vgprWriteMaskView = t.vgprWriteMaskView)
    (hs : ∀ j ≤ 101, t'.readCell (.sgpr j) = if j = D then v else t.readCell (.sgpr j))
    (hv : ∀ r l, t'.readCell (.vgpr r l) = t.readCell (.vgpr r l))
    (hvcc : t'.readCell .vccLo = t.readCell .vccLo)
    (hb : ∀ l < 32, v.getLsbD l = b.eval (E l)) :
    CRel ps M s0 E (A.setS D b) t' Mt :=
  crel_setSG hR (g' := A.g) (fun l hl => by rw [hexec]; exact hR.exec l hl) hwm hs hv hvcc hb

/-- EXEC set to the lane condition `g'`, every register kept. -/
theorem crel_setG {A : CState} {t t' : WaveState cfg} {Mt : Bytes} (hR : CRel ps M s0 E A t Mt)
    {g' : BExpr} (hexec : ∀ l < 32, (execOf t').getLsbD l = g'.eval (E l))
    (hwm : t'.vgprWriteMaskView = t.vgprWriteMaskView)
    (hs : ∀ j ≤ 101, t'.readCell (.sgpr j) = t.readCell (.sgpr j))
    (hv : ∀ r l, t'.readCell (.vgpr r l) = t.readCell (.vgpr r l))
    (hvcc : t'.readCell .vccLo = t.readCell .vccLo) :
    CRel ps M s0 E { A with g := g' } t' Mt := by
  refine ⟨hexec, fun l hl => ?_, fun j hj => ?_, fun j hj b hb l hl => ?_,
    fun r l hl w hw => ?_, hR.mem0, hR.mem1, fun b hb l hl => ?_⟩
  · rw [hwm]; exact hR.wm l hl
  · rw [hs j hj]; exact hR.sg j hj
  · rw [hs j hj]; exact hR.sm j hj b hb l hl
  · rw [hv]; exact hR.vg r l hl w hw
  · rw [hvcc]; exact hR.vcc b hb l hl

/-- VCC_LO set to the lane mask `b`, every other register kept. -/
theorem crel_setVcc {A : CState} {t t' : WaveState cfg} {Mt : Bytes} (hR : CRel ps M s0 E A t Mt)
    {b : BExpr} {v : BitVec 32}
    (hexec : execOf t' = execOf t) (hwm : t'.vgprWriteMaskView = t.vgprWriteMaskView)
    (hs : ∀ j ≤ 101, t'.readCell (.sgpr j) = t.readCell (.sgpr j))
    (hv : ∀ r l, t'.readCell (.vgpr r l) = t.readCell (.vgpr r l))
    (hvcc : t'.readCell .vccLo = v)
    (hb : ∀ l < 32, v.getLsbD l = b.eval (E l)) :
    CRel ps M s0 E { A with vcc := some b } t' Mt := by
  refine ⟨fun l hl => ?_, fun l hl => ?_, fun j hj => ?_, fun j hj b' hb' l hl => ?_,
    fun r l hl w hw => ?_, hR.mem0, hR.mem1, fun b' hb' l hl => ?_⟩
  · rw [hexec]; exact hR.exec l hl
  · rw [hwm]; exact hR.wm l hl
  · rw [hs j hj]; exact hR.sg j hj
  · rw [hs j hj]; exact hR.sm j hj b' hb' l hl
  · rw [hv]; exact hR.vg r l hl w hw
  · simp only [Option.some.injEq] at hb'
    subst hb'
    rw [hvcc]; exact hb l hl

end

/-! ## One step -/

theorem cle_setV (A : CState) (D : Nat) (e : CExpr) : CLe A (A.setV D e) :=
  ⟨Nat.le_refl _, fun _ h => h, fun _ h => h⟩

theorem stepTI_le {ps : List Param} {i : TI} {A A' : CState} (h : A.stepTI ps i = some A') :
    CLe A A' := by
  cases i with
  | sload =>
    simp only [CState.stepTI] at h
    split at h
    · split at h
      · cases h; exact ⟨Nat.le_max_left _ _, fun _ h => h, fun _ h => h⟩
      · cases h
    · cases h
  | wait =>
    simp only [CState.stepTI] at h
    split at h
    · cases h; exact CLe.refl _
    · cases h
  | nop => simp only [CState.stepTI, Option.some.injEq] at h; subst h; exact CLe.refl _
  | smov =>
    simp only [CState.stepTI] at h
    split at h
    · cases h; exact ⟨Nat.le_refl _, fun _ h => h, fun _ h => h⟩
    · cases h
  | vmov =>
    simp only [CState.stepTI] at h
    split at h
    · obtain ⟨e, -, rfl⟩ := Option.map_eq_some_iff.mp h; exact cle_setV _ _ _
    · cases h
  | vbin op =>
    cases op with
    | bin =>
      simp only [CState.stepTI] at h
      split at h
      · split at h
        · obtain ⟨e, -, rfl⟩ := Option.map_eq_some_iff.mp h; exact cle_setV _ _ _
        · cases h
      · cases h
    | un =>
      simp only [CState.stepTI] at h
      split at h
      · split at h
        · obtain ⟨e, -, rfl⟩ := Option.map_eq_some_iff.mp h; exact cle_setV _ _ _
        · cases h
      · cases h
    | s =>
      simp only [CState.stepTI] at h
      split at h
      · split at h
        · obtain ⟨e, -, rfl⟩ := Option.map_eq_some_iff.mp h
          exact ⟨Nat.le_refl _, fun _ h => h, fun _ h => h⟩
        · cases h
      · cases h
    | dual =>
      simp only [CState.stepTI] at h
      split at h
      · split at h
        · split at h
          · cases h; exact ⟨Nat.le_refl _, fun _ h => h, fun _ h => h⟩
          · cases h
        · cases h
      · cases h
  | vtern =>
    simp only [CState.stepTI] at h
    split at h
    · split at h
      · obtain ⟨e, -, rfl⟩ := Option.map_eq_some_iff.mp h; exact cle_setV _ _ _
      · cases h
    · cases h
  | lload =>
    simp only [CState.stepTI] at h
    split at h
    · split at h
      · obtain ⟨p, -, rfl⟩ := Option.map_eq_some_iff.mp h
        exact ⟨Nat.le_refl _, fun _ h => List.mem_cons_of_mem _ h, fun _ h => h⟩
      · cases h
    · cases h
  | lstore =>
    simp only [CState.stepTI] at h
    split at h
    · rename_i ho _
      split at h
      · obtain ⟨p, -, rfl⟩ := Option.map_eq_some_iff.mp h
        exact ⟨Nat.le_refl _, fun _ h => h, fun x hx => by rw [ho] at hx; cases hx⟩
      · cases h
    · cases h
  | bload | bstore => simp [CState.stepTI] at h

theorem step_le {ps : List Param} {A A' : CState} {k : Nat} {P : List CI} {i : CI}
    (h : A.step ps k P i = some A') : CLe A A' := by
  cases i with
  | ti i => exact stepTI_le h
  | smask op n D a c =>
    simp only [CState.step] at h
    split at h
    · split at h
      · cases hm : maskOf A a <;> cases he : ssrcC ps A a <;> simp only [hm, he] at h
        all_goals (cases h; try exact ⟨Nat.le_refl _, fun _ h => h, fun _ h => h⟩)
      · split at h
        · cases h; exact ⟨Nat.le_refl _, fun _ h => h, fun _ h => h⟩
        · cases h
    · cases h
  | scmp =>
    simp only [CState.step] at h
    split at h
    · split at h
      · cases h; exact ⟨Nat.le_refl _, fun _ h => h, fun _ h => h⟩
      · cases h
    · cases h
  | sarith =>
    simp only [CState.step] at h
    split at h
    · split at h
      · cases h; exact ⟨Nat.le_refl _, fun _ h => h, fun _ h => h⟩
      · cases h
    · cases h
  | brc => simp [CState.step] at h
  | xe n x =>
    cases x with
    | cmpx =>
      simp only [CState.step] at h
      split at h
      · cases h; exact ⟨Nat.le_refl _, fun _ h => h, fun _ h => h⟩
      · cases h
    | saven1 =>
      simp only [CState.step] at h
      split at h
      · split at h
        · cases h; exact ⟨Nat.le_refl _, fun _ h => h, fun _ h => h⟩
        · cases h
      · cases h
    | sexec =>
      simp only [CState.step] at h
      split at h
      · cases h; exact ⟨Nat.le_refl _, fun _ h => h, fun _ h => h⟩
      · cases h
  | brz =>
    simp only [CState.step] at h
    split at h
    · split at h
      · split at h
        · cases h; exact CLe.refl _
        · cases h
      · cases h
    · cases h
  | vcmp p n D a c =>
    simp only [CState.step] at h
    split at h
    · cases D with
      | none => cases h; exact ⟨Nat.le_refl _, fun _ h => h, fun _ h => h⟩
      | some j =>
        simp only at h
        split at h
        · cases h; exact ⟨Nat.le_refl _, fun _ h => h, fun _ h => h⟩
        · cases h
    · cases h
  | cnd =>
    simp only [CState.step] at h
    split at h
    · split at h
      · cases h; exact cle_setV _ _ _
      · cases h
    · cases h

theorem run_le {ps : List Param} : ∀ (P : List CI) {A Af : CState} {k : Nat},
    A.run ps k P = some Af → CLe A Af
  | [], A, Af, k, h => by
    simp only [CState.run, Option.some.injEq] at h
    subst h
    exact CLe.refl _
  | i :: P, A, Af, k, h => by
    simp only [CState.run] at h
    split at h
    · rename_i A' hA'
      exact (step_le hA').trans (run_le P h)
    · cases h

/-- An item other than a branch does not read the items after it. -/
theorem step_rest {ps : List Param} {A : CState} {k : Nat} {P P' : List CI} {i : CI}
    (hi : i.inert = true) : A.step ps k P i = A.step ps k P' i := by
  cases i with
  | brz => simp [CI.inert] at hi
  | xe n x => cases x <;> rfl
  | _ => rfl

theorem run_append {ps : List Param} : ∀ (Q : List CI) {R : List CI} {A Af : CState} {k : Nat},
    Q.all CI.inert = true → A.run ps k (Q ++ R) = some Af →
      ∃ Am, A.run ps k Q = some Am ∧ Am.run ps (k + sizeOf Q) R = some Af
  | [], R, A, Af, k, _, h => ⟨A, rfl, by simpa [sizeOf] using h⟩
  | i :: Q, R, A, Af, k, hQ, h => by
    simp only [List.all_cons, Bool.and_eq_true] at hQ
    simp only [List.cons_append, CState.run] at h
    split at h
    · rename_i A' hA'
      rw [step_rest (P' := Q) hQ.1] at hA'
      obtain ⟨Am, h1, h2⟩ := run_append Q hQ.2 h
      refine ⟨Am, ?_, ?_⟩
      · simp only [CState.run]
        rw [hA']
        exact h1
      · simpa [sizeOf, Nat.add_assoc] using h2
    · cases h

section
variable {ps : List Param} {M : Bytes} {s0 : WaveState cfg} {E : Nat → Env}
  [hE : EnvOkC ps M s0 E] {L : Layout}

/-- **One executed straight-line instruction.** -/
theorem stepTI_sound {i : TI} {A A' : CState} {t : WaveState cfg} {Mt : Bytes}
    (h : A.stepTI ps i = some A') (hR : CRel ps M s0 E A t Mt) (hB : CBnd ps L M s0 A') :
    i.Pre {} L t ∧ CRel ps M s0 E A' (i.wave t Mt) (i.mem t Mt) := by
  cases i with
  | bload | bstore => simp [CState.stepTI] at h
  | sload cls n D cnt S off =>
    simp only [CState.stepTI] at h
    split at h
    · rename_i e1 e2 e3
      split at h
      · rename_i hc
        cases h
        obtain rfl := hR.mem0 e3
        have h0 : t.readCell (.sgpr S) = s0.readCell (.sgpr 0) := by
          have := hR.sg S (by omega); rw [e1] at this; exact this
        have h1 : t.readCell (.sgpr (S + 1)) = s0.readCell (.sgpr 1) := by
          have := hR.sg (S + 1) hc.2.2.2; rw [e2] at this; exact this
        have hk := hB.karg.1
        have hkm : off + 4 * cnt ≤ max A.kmax (off + 4 * cnt) := Nat.le_max_right _ _
        have hk' : (kernAddr s0).toNat + max A.kmax (off + 4 * cnt) ≤ 2 ^ 64 := hk
        have hA := sA_toNat h0 h1 hc.1 (by omega)
        exact ⟨accessOk_sub hB.karg hA (by simpa using hkm), crel_sload hR (by omega) hA⟩
      · cases h
    · cases h
  | wait cls n imm =>
    simp only [CState.stepTI] at h
    split at h
    · rename_i hs
      cases h
      exact ⟨hs, crel_postW_nil hR n (some (RjLLVM.Gen.Target.waitT cls imm))⟩
    · cases h
  | nop cls n =>
    simp only [CState.stepTI, Option.some.injEq] at h
    subst h
    exact ⟨trivial, crel_postW_nil hR n none⟩
  | smov D S =>
    simp only [CState.stepTI] at h
    split at h
    · rename_i hD
      cases h
      exact ⟨trivial, crel_smov hR hD.1 hD.2⟩
    · cases h
  | vmov n D a =>
    simp only [CState.stepTI] at h
    split at h
    · rename_i hD
      obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.mp h
      exact ⟨trivial, crel_vW hR hD (fun l hl _ v hv => srcC_eval hR he hl v hv) n none⟩
    · cases h
  | vbin op n D a c =>
    cases op with
    | bin op =>
      simp only [CState.stepTI] at h
      split at h
      · rename_i hD
        split at h
        · rename_i ea ec ha hc
          obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.mp h
          refine ⟨trivial, ?_⟩
          show CRel ps M s0 E _ (postW t (wBinary D op.F a c t) n none) Mt
          refine crel_vW hR hD (fun l hl _ v hv => ?_) n none
          obtain ⟨u, w, hu, hw, rfl⟩ := CExpr.evalP_map2 (F := op.F) _
            (fun e1 e2 e' h' => VBin.eval_expr h' _) he v hv
          show op.F _ _ = _
          rw [srcC_eval hR ha hl u hu, srcC_eval hR hc hl w hw]
        · cases h
      · cases h
    | un op =>
      simp only [CState.stepTI] at h
      split at h
      · rename_i hD
        split at h
        · rename_i ea ha
          obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.mp h
          refine ⟨trivial, ?_⟩
          show CRel ps M s0 E _ (postW t (wUnary D op.F a t) n none) Mt
          refine crel_vW hR hD (fun l hl _ v hv => ?_) n none
          obtain ⟨u, hu, rfl⟩ := CExpr.evalP_map1 (F := op.F) _
            (fun e e' h' => by
              simp only [Option.some.injEq] at h'; subst h'; exact VUn.eval_expr op e _) he v hv
          show op.F _ = _
          rw [srcC_eval hR ha hl u hu]
        · cases h
      · cases h
    | s op =>
      simp only [CState.stepTI] at h
      split at h
      · rename_i hD
        split at h
        · rename_i ea ec ha hc
          obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.mp h
          exact ⟨trivial, crel_salu hR hD ha hc he⟩
        · cases h
      · cases h
    | dual x y DY aY cY =>
      simp only [CState.stepTI] at h
      split at h
      · rename_i hD
        split at h
        · rename_i a1 c1 a2 c2 ha1 hc1 ha2 hc2
          split at h
          · rename_i e1 e2 he1 he2
            cases h
            refine ⟨trivial, ?_⟩
            show CRel ps M s0 E _ (postW t (RjLLVM.Gen.Target.Dual.wDual D x.F a c DY y.F aY cY t) n none) Mt
            refine crel_vW2 hR hD.1 hD.2 (fun l hl _ v hv => ?_) (fun l hl _ v hv => ?_) n none
            · obtain ⟨u, w, hu, hw, rfl⟩ := CExpr.evalP_map2 (F := x.F) _
                (fun e1 e2 e' h' => RjLLVM.Gen.Target.DOp.eval_expr h' _) he1 v hv
              show x.F _ _ = _
              rw [srcC_eval hR ha1 hl u hu, srcC_eval hR hc1 hl w hw]
            · obtain ⟨u, w, hu, hw, rfl⟩ := CExpr.evalP_map2 (F := y.F) _
                (fun e1 e2 e' h' => RjLLVM.Gen.Target.DOp.eval_expr h' _) he2 v hv
              show y.F _ _ = _
              rw [srcC_eval hR ha2 hl u hu, srcC_eval hR hc2 hl w hw]
          · cases h
        · cases h
      · cases h
  | vtern op n D a c e =>
    simp only [CState.stepTI] at h
    split at h
    · rename_i hD
      split at h
      · rename_i ea ec ee ha hc he'
        obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.mp h
        refine ⟨trivial, crel_vW hR hD (fun l hl _ v hv => ?_) n none⟩
        obtain ⟨u, w, q, hu, hw, hq, rfl⟩ := CExpr.evalP_map3 (F := op.F) _
          (fun e1 e2 e3 e' h' => VTern.eval_expr h' _) he v hv
        show op.F _ _ _ = _
        rw [srcC_eval hR ha hl u hu, srcC_eval hR hc hl w hw, srcC_eval hR he' hl q hq]
      · cases h
    · cases h
  | lload n D S V =>
    simp only [CState.stepTI] at h
    split at h
    · rename_i ho hv
      split at h
      · rename_i hD
        obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.mp h
        have hMt := hR.mem0 ho
        subst Mt
        have hBp := hB.loads p (List.mem_cons_self ..)
        have hA := hBp.1
        have ha := fun l (hl : l < 32) => laneAddr_ptrC hR hp hv hA hl
        refine ⟨⟨fun q l hql hl _ _ => ?_, fun l hl _ => ?_⟩, ?_⟩
        · simp only [laneAddrs]
          rw [ha q (by omega), ha l hl]
          omega
        · exact accessOk_sub hBp (ha l hl) (by omega)
        · refine crel_loads (crel_vW hR hD (fun l hl _ v hv' => ?_) n none) _
          simp only [CExpr.evalP, Option.some.injEq] at hv'
          rw [← hv']
          simp only [laneAddrs, ha l hl, LExpr.eval, (hE.out l).buf, tgtEnv]
      · cases h
    · cases h
  | lstore n S V R =>
    simp only [CState.stepTI] at h
    split at h
    · rename_i ho hv
      split at h
      · rename_i hc
        obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.mp h
        have hMt := hR.mem0 ho
        subst Mt
        have hBp := hB.out p (A.vg R) rfl
        have hA := hBp.1
        have ha := fun l (hl : l < 32) => laneAddr_ptrC hR hp hv hA hl
        have hall : ∀ l < 32, (execOf t).getLsbD l = true := fun l hl => by
          rw [hR.exec l hl]
          exact taut_sound hc.1 (fun x hx => hx) _
        have hdef : ∀ l < 32, (A.vg R).evalP (E l) =
            some ((A.vg R).eval (E l)) := fun l hl => by
          obtain ⟨w, hw⟩ := defAll_sound hc.2 (E l)
          rw [CExpr.eval, hw]; rfl
        refine ⟨⟨fun q l hql hl _ _ => ?_, fun l hl _ => ?_⟩, ?_⟩
        · simp only [laneAddrs]
          rw [ha q (by omega), ha l hl]
          omega
        · exact accessOk_sub hBp (ha l hl) (by omega)
        · refine ⟨fun l hl => ?_, fun l hl => ?_, fun j hj => ?_, fun j hj b hb l hl => ?_,
            fun r l hl v hv' => ?_, (fun h => by cases h), fun p' e' he => ?_,
            fun b hb l hl => ?_⟩
          · rw [TI.wave, execOf_post' n plainW_nil]; exact hR.exec l hl
          · rw [TI.wave, wm_post]; exact hR.wm l hl
          · rw [TI.wave, readCell_issuePost_eq _ _ _ (by simp) (by simp), cellAfter_nil]
            exact hR.sg j hj
          · rw [TI.wave, readCell_issuePost_eq _ _ _ (by simp) (by simp), cellAfter_nil]
            exact hR.sm j hj b hb l hl
          · rw [TI.wave, readCell_issuePost_eq _ _ _ (by simp) (by simp), cellAfter_nil]
            exact hR.vg r l hl v hv'
          · simp only [Option.some.injEq, Prod.mk.injEq] at he
            obtain ⟨rfl, rfl⟩ := he
            refine ⟨execOf t, laneAddrs t S V 4 0, laneByte t R, hall, fun l hl => ha l hl,
              fun l hl j hj => ?_, rfl⟩
            simp only [laneByte, Nat.div_eq_of_lt hj, Nat.mod_eq_of_lt hj, Nat.add_zero,
              hR.vg R l hl _ (hdef l hl), dwordByte]
          · rw [TI.wave, readCell_issuePost_eq _ _ _ (by simp) (by simp), cellAfter_nil]
            exact hR.vcc b hb l hl
      · cases h
    · cases h

/-- **One straight-line instruction under a condition that no lane holds**: an inert
instruction leaves the wave as the abstract state after it describes it. -/
theorem stepTI_off {i : TI} {A A' : CState} {t : WaveState cfg} {Mt : Bytes}
    (hi : (CI.ti i).inert = true) (h : A.stepTI ps i = some A') (hR : CRel ps M s0 E A t Mt)
    (hoff : ∀ l < 32, A.g.eval (E l) = false) :
    CRel ps M s0 E A' t Mt ∧ A'.g = A.g := by
  cases i with
  | wait =>
    simp only [CState.stepTI] at h
    split at h
    · cases h; exact ⟨hR, rfl⟩
    · cases h
  | nop => simp only [CState.stepTI, Option.some.injEq] at h; subst h; exact ⟨hR, rfl⟩
  | vmov =>
    simp only [CState.stepTI] at h
    split at h
    · obtain ⟨e, -, rfl⟩ := Option.map_eq_some_iff.mp h
      exact ⟨crel_setV_off hR hoff _ _, rfl⟩
    · cases h
  | vbin op =>
    cases op with
    | bin =>
      simp only [CState.stepTI] at h
      split at h
      · split at h
        · obtain ⟨e, -, rfl⟩ := Option.map_eq_some_iff.mp h
          exact ⟨crel_setV_off hR hoff _ _, rfl⟩
        · cases h
      · cases h
    | un =>
      simp only [CState.stepTI] at h
      split at h
      · split at h
        · obtain ⟨e, -, rfl⟩ := Option.map_eq_some_iff.mp h
          exact ⟨crel_setV_off hR hoff _ _, rfl⟩
        · cases h
      · cases h
    | s => simp [CI.inert] at hi
    | dual =>
      simp only [CState.stepTI] at h
      split at h
      · split at h
        · split at h
          · cases h
            exact ⟨crel_setV_off (crel_setV_off hR hoff _ _) hoff _ _, rfl⟩
          · cases h
        · cases h
      · cases h
  | vtern =>
    simp only [CState.stepTI] at h
    split at h
    · split at h
      · obtain ⟨e, -, rfl⟩ := Option.map_eq_some_iff.mp h
        exact ⟨crel_setV_off hR hoff _ _, rfl⟩
      · cases h
    · cases h
  | lload =>
    simp only [CState.stepTI] at h
    split at h
    · split at h
      · obtain ⟨p, -, rfl⟩ := Option.map_eq_some_iff.mp h
        exact ⟨crel_loads (crel_setV_off hR hoff _ _) _, rfl⟩
      · cases h
    · cases h
  | sload | smov | lstore | bload | bstore => simp [CI.inert] at hi

/-- **The items a taken branch skips** leave the wave as the abstract state after them describes
it, when no lane's EXEC condition holds. -/
theorem run_inert {t : WaveState cfg} {Mt : Bytes} : ∀ (Q : List CI) {A A' : CState} {k : Nat},
    Q.all CI.inert = true → A.run ps k Q = some A' → CRel ps M s0 E A t Mt →
    (∀ l < 32, A.g.eval (E l) = false) → CRel ps M s0 E A' t Mt
  | [], A, A', k, _, h, hR, _ => by
    simp only [CState.run, Option.some.injEq] at h
    subst h
    exact hR
  | i :: Q, A, A', k, hQ, h, hR, hoff => by
    simp only [List.all_cons, Bool.and_eq_true] at hQ
    simp only [CState.run] at h
    split at h
    · rename_i A1 h1
      have key : CRel ps M s0 E A1 t Mt ∧ ∀ l < 32, A1.g.eval (E l) = false := by
        cases i with
        | ti i =>
          obtain ⟨h2, h3⟩ := stepTI_off hQ.1 h1 hR hoff
          exact ⟨h2, fun l hl => by rw [h3]; exact hoff l hl⟩
        | xe n x =>
          cases x with
          | cmpx p a c =>
            simp only [CState.step] at h1
            split at h1
            · cases h1
              refine ⟨⟨fun l hl => ?_, hR.wm, hR.sg, hR.sm, hR.vg, hR.mem0, hR.mem1, hR.vcc⟩,
                fun l hl => ?_⟩
              · simp only [BExpr.eval_mkAnd, hR.exec l hl, hoff l hl, Bool.false_and]
              · simp only [BExpr.eval_mkAnd, hoff l hl, Bool.false_and]
            · cases h1
          | _ => simp [CI.inert] at hQ
        | cnd n r a c x =>
          simp only [CState.step] at h1
          split at h1
          · split at h1
            · cases h1; exact ⟨crel_setV_off hR hoff _ _, hoff⟩
            · cases h1
          · cases h1
        | _ => simp [CI.inert] at hQ
      exact run_inert Q hQ.2 h key.1 key.2
    · cases h

end

/-! ## The run -/

section
variable {ps : List Param} {M : Bytes} {s0 : WaveState cfg} {E : Nat → Env}
  [hE : EnvOkC ps M s0 E]

/-- One EXEC-writing item. -/
theorem stepXE_sound {n : Nat} {x : XK} {A A' : CState} {k : Nat} {P : List CI}
    {t : WaveState cfg} {Mt : Bytes} (h : A.step ps k P (.xe n x) = some A')
    (hR : CRel ps M s0 E A t Mt) : CRel ps M s0 E A' (issuePost t (x.W t) n) Mt := by
  cases x with
  | cmpx p a c =>
    simp only [CState.step] at h
    split at h
    · rename_i ea ec ha hc
      cases h
      refine crel_setG hR (fun l hl => ?_) (wm_post _ _ _) (fun j _ => sgpr_wCmpxF _ _ _ _ _ _)
        (fun r l => vgpr_wCmpxF _ _ _ _ _ _ _) (vccLo_wCmpxF _ _ _ _ _)
      simp only [XK.W]
      rw [execOf_wCmpxF, BitVec.getLsbD_setWidth, getLsbD_cmpMask, setWidth_getLsbD hl,
        hR.exec l hl, srcL_eval hR ha hl, srcL_eval hR hc hl]
      simp [BExpr.eval_mkAnd, BExpr.eval, CmpP.f, hl, show l < 64 by omega]
    · cases h
  | saven1 D S =>
    simp only [CState.step] at h
    split at h
    · rename_i hD
      split at h
      · rename_i m hm
        cases h
        refine crel_setSG hR (v := (execOf t).setWidth 32) (fun l hl => ?_) (wm_post _ _ _)
          (fun j hj => sgpr_wSaveN1 _ hD _ _ _) (fun r l => vgpr_wSaveN1 _ _ _ _ _ _)
          (vccLo_wSaveN1 _ _ _ _)
          (fun l hl => by rw [setWidth_getLsbD hl]; exact hR.exec l hl)
        simp only [XK.W]
        rw [execOf_wSaveN1, BitVec.getLsbD_setWidth, BitVec.getLsbD_and, BitVec.getLsbD_not,
          setWidth_getLsbD hl, maskOf_bit hR hm hl, hR.exec l hl]
        simp [BExpr.eval, hl, show l < 64 by omega]
      · cases h
    · cases h
  | sexec op a c =>
    simp only [CState.step] at h
    split at h
    · rename_i x y hx hy
      cases h
      refine crel_setG hR (fun l hl => ?_) (wm_post _ _ _) (fun j _ => sgpr_wExecOp _ _ _ _ _ _)
        (fun r l => vgpr_wExecOp _ _ _ _ _ _ _) (vccLo_wExecOp _ _ _ _ _)
      simp only [XK.W]
      rw [execOf_wExecOp, BitVec.getLsbD_setWidth]
      simp only [show l < 64 by omega, decide_true, Bool.true_and]
      exact SOp.getLsbD_F op _ _ hl x y _ (maskOf_bit hR hx hl) (maskOf_bit hR hy hl)
    · cases h

/-- One SALU item into an SGPR. -/
theorem stepSM_sound {op : SOp} {n D : Nat} {a c : SrcK} {A A' : CState} {k : Nat} {P : List CI}
    {t : WaveState cfg} {Mt : Bytes} (h : A.step ps k P (.smask op n D a c) = some A')
    (hR : CRel ps M s0 E A t Mt) :
    D ≤ 101 ∧ CRel ps M s0 E A' (postW t (wSalu (some D) op.c op.K a c t) n none) Mt := by
  simp only [CState.step] at h
  split at h
  · rename_i hD
    split at h
    · rename_i hop
      subst hop
      refine ⟨hD, ?_⟩
      have hval : (SOp.mov.K (srcV t a 0) (srcV t c 0) (sccOf t)).1 = srcV t a 0 := by
        rw [SOp.K_fst]; rfl
      rcases hm : maskOf A a with _ | x <;> rcases he : ssrcC ps A a with _ | ea <;>
        simp only [hm, he, reduceCtorEq, Option.some.injEq] at h
      all_goals
        subst h
        refine crel_setSV hR (execOf_wSalu _ _ _ _ _ _ _) (wm_postW _ _ _ _)
          (fun j _ => sgpr_wSalu _ hD _ _ _ _ _ _) (fun r l => vgpr_wSalu _ _ _ _ _ _ _ _ _)
          (vccLo_wSalu _ _ _ _ _ _ _) ?_ ?_
      all_goals first
        | trivial
        | (intro l hl; rw [hval]; exact ssrcC_eval hR he hl)
        | (intro b hb l hl; simp only [Option.some.injEq] at hb; subst hb; rw [hval]
           exact maskOf_bit hR hm hl)
        | (intro b hb; cases hb)
    · split at h
      · rename_i x y hx hy
        cases h
        refine ⟨hD, crel_setS hR (execOf_wSalu _ _ _ _ _ _ _) (wm_postW _ _ _ _)
          (fun j _ => sgpr_wSalu _ hD _ _ _ _ _ _) (fun r l => vgpr_wSalu _ _ _ _ _ _ _ _ _)
          (vccLo_wSalu _ _ _ _ _ _ _) (fun l hl => ?_)⟩
        rw [SOp.K_fst]
        exact SOp.getLsbD_F op _ _ hl x y _ (maskOf_bit hR hx hl) (maskOf_bit hR hy hl)
      · cases h
  · cases h

/-- One scalar compare: only SCC changes, to the compare. -/
theorem stepScmp_sound {p : CmpP} {sg : Bool} {n : Nat} {a c : SrcK} {A A' : CState} {k : Nat}
    {P : List CI} {t : WaveState cfg} {Mt : Bytes}
    (h : A.step ps k P (.scmp p sg n a c) = some A') (hR : CRel ps M s0 E A t Mt) :
    CRel ps M s0 E A' (postW t (wSalu none true (scmpK p sg) a c t) n none) Mt ∧
      ∀ x, A'.scc = some x → ∀ l < 32,
        sccOf (postW t (wSalu none true (scmpK p sg) a c t) n none) = x.eval (E l) := by
  simp only [CState.step] at h
  split at h
  · rename_i hsg
    split at h
    · rename_i ea ec ha hc
      cases h
      have hk : ∀ {x : Cell}, x ≠ .status → x ≠ .pcLo → x ≠ .pcHi →
          (postW t (wSalu none true (scmpK p sg) a c t) n none).readCell x = t.readCell x :=
        fun h1 h2 h3 => readCell_wSaluC t none true _ a c n h1 (fun _ h => by cases h) h2 h3
      refine ⟨crel_congr (crel_keep hR ?_ (wm_postW _ _ _ _)
        (fun j _ => hk (by simp) (by simp) (by simp)) (fun r l => hk (by simp) (by simp) (by simp))
        (hk (by simp) (by simp) (by simp))) rfl rfl rfl rfl rfl rfl, ?_⟩
      · rw [execOf_lo, execOf_lo, hk (by simp) (by simp) (by simp)]
      · intro x hx l hl
        simp only [Option.some.injEq] at hx
        subst hx
        rw [sccOf_wSalu, integerScc_cmpP p sg hsg, ssrcC_eval hR ha hl, ssrcC_eval hR hc hl]
        rfl
    · cases h
  · cases h

/-- One SALU operation into an SGPR that writes SCC. -/
theorem stepSarith_sound {op : SAOp} {n D : Nat} {a c : SrcK} {A A' : CState} {k : Nat}
    {P : List CI} {t : WaveState cfg} {Mt : Bytes}
    (h : A.step ps k P (.sarith op n D a c) = some A') (hR : CRel ps M s0 E A t Mt) :
    D ≤ 101 ∧ CRel ps M s0 E A' (postW t (wSalu (some D) true op.K a c t) n none) Mt := by
  simp only [CState.step] at h
  split at h
  · rename_i hD
    split at h
    · rename_i ea ec ha hc
      cases h
      refine ⟨hD, crel_setSV hR (execOf_wSalu _ _ _ _ _ _ _) (wm_postW _ _ _ _)
        (fun j _ => sgpr_wSalu _ hD _ _ _ _ _ _) (fun r l => vgpr_wSalu _ _ _ _ _ _ _ _ _)
        (vccLo_wSalu _ _ _ _ _ _ _) ?_ (fun b hb => by cases hb)⟩
      intro l hl
      rw [SAOp.eval_exprN, SAOp.eval_expr op ea ec _ (sccOf t), ← ssrcC_eval hR ha hl,
        ← ssrcC_eval hR hc hl]
    · cases h
  · cases h

end

section
variable {ps : List Param} {M : Bytes} {s0 : WaveState cfg} {E : Nat → Env}
  [hE : EnvOkC ps M s0 E]

/-- One compare into a mask cell. -/
theorem stepVcmp_sound {p : CmpP} {n : Nat} {D : Option Nat} {a c : SrcK} {A A' : CState}
    {k : Nat} {P : List CI} {t : WaveState cfg} {Mt : Bytes}
    (h : A.step ps k P (.vcmp p n D a c) = some A') (hR : CRel ps M s0 E A t Mt) :
    CRel ps M s0 E A' (postW t (wCmpF (mcell D) D.isNone p.f a c t) n none) Mt := by
  simp only [CState.step] at h
  split at h
  · rename_i ea ec ha hc
    have hbit : ∀ l < 32,
        (cmpMask ((execOf t).setWidth 32) fun l => p.f (srcV t a l) (srcV t c l)).getLsbD l =
          (BExpr.mkAnd A.g (.cmp p ea ec)).eval (E l) := fun l hl => by
      rw [getLsbD_cmpMask, setWidth_getLsbD hl, hR.exec l hl, srcL_eval hR ha hl,
        srcL_eval hR hc hl]
      simp [BExpr.eval_mkAnd, BExpr.eval, CmpP.f, hl]
    cases D with
    | none =>
      cases h
      exact crel_setVcc hR (execOf_wCmpF _ _ _ _ _ _ _ (by simp [mcell])) (wm_postW _ _ _ _)
        (fun j _ => readCell_wCmpF _ _ _ _ _ _ _ (by simp [mcell]) (by simp) (by simp) (by simp))
        (fun r l => readCell_wCmpF _ _ _ _ _ _ _ (by simp [mcell]) (by simp) (by simp) (by simp))
        (cell_wCmpF _ _ (by decide) _ _ _ _ _ (by simp [mcell]) (by simp [mcell]) (by simp [mcell])) hbit
    | some j =>
      simp only at h
      split at h
      · rename_i hj
        cases h
        refine crel_setS hR (execOf_wCmpF _ _ _ _ _ _ _ (by simp [mcell])) (wm_postW _ _ _ _)
          (fun i _ => ?_)
          (fun r l => readCell_wCmpF _ _ _ _ _ _ _ (by simp [mcell]) (by simp) (by simp) (by simp))
          (readCell_wCmpF _ _ _ _ _ _ _ (by simp [mcell]) (by simp) (by simp) (by simp)) hbit
        by_cases hij : i = j
        · subst hij
          rw [if_pos rfl]
          exact cell_wCmpF _ (.sgpr i) (RjLLVM.Add3Kernel.sgpr_inb (by omega)) _ _ _ _ _
            (by simp) (by simp) (by simp)
        · rw [if_neg hij]
          exact readCell_wCmpF _ _ _ _ _ _ _ (by simpa [mcell] using hij) (by simp) (by simp)
            (by simp)
      · cases h
  · cases h

/-- One `v_cndmask_b32`. -/
theorem stepCnd_sound {n r : Nat} {a c : SrcK} {x : Option Nat} {A A' : CState} {k : Nat}
    {P : List CI} {t : WaveState cfg} {Mt : Bytes} (h : A.step ps k P (.cnd n r a c x) = some A')
    (hR : CRel ps M s0 E A t Mt) :
    CRel ps M s0 E A' (postW t (wCnd r a c (mcell x) t) n none) Mt := by
  simp only [CState.step] at h
  split at h
  · rename_i hr
    split at h
    · rename_i ea ec m ha hc hm
      cases h
      refine crel_vW hR hr
        (F := fun l => if (t.readCell (mcell x)).getLsbD l then srcV t c l else srcV t a l)
        (fun l hl _ v hv => ?_) n none
      rw [CExpr.evalP_mkIte] at hv
      simp only [CExpr.evalP] at hv
      have hb : (t.readCell (mcell x)).getLsbD l = m.eval (E l) := by
        cases x with
        | none => exact hR.vcc m hm l hl
        | some j =>
          simp only [mbit] at hm
          split at hm
          · rename_i hj
            exact hR.sm j hj m hm l hl
          · cases hm
      show (if (t.readCell (mcell x)).getLsbD l then srcV t c l else srcV t a l) = v
      rw [hb]
      split at hv
      · rename_i h1; rw [if_pos h1]; exact srcC_eval hR hc hl v hv
      · rename_i h1; rw [if_neg h1]; exact srcC_eval hR ha hl v hv
    · cases h
  · cases h

end

/-- The counters of the body: empty, with room for every access. -/
theorem room0 : (({} : WaitCounters).kmcnt.toNat < 30 ∧ ({} : WaitCounters).lgkmcnt.toNat < 62 ∧
    ({} : WaitCounters).vmcnt.toNat < 63 ∧ ({} : WaitCounters).vscnt.toNat < 63) := by decide

/-- The item is an EXEC branch. -/
def CI.isBrz : CI → Bool
  | .brz .. => true
  | _ => false

theorem sccOf_postW_nil (t : WaveState cfg) (n : Nat) (g : Option WaitTarget) :
    sccOf (postW t [] n g) = sccOf t := by
  simp only [sccOf]
  rw [RjLLVM.Fill.readCell_postW_eq' _ _ _ _ (by simp) (by simp), cellAfter_nil]

/-- A VALU write of one VGPR does not change SCC. -/
theorem sccOf_postW_vWrites (t : WaveState cfg) (D : Nat) (m : BitVec 64) (F : Nat → BitVec 32)
    (n : Nat) (g : Option WaitTarget) :
    sccOf (postW t (RjIsa.Logic.Examples.Cdna5.vWrites D m F (List.range 32)) n g) = sccOf t := by
  simp only [sccOf]
  rw [RjLLVM.Fill.readCell_postW_eq' _ _ _ _ (by simp) (by simp),
    cellAfter_vWrites_other _ _ _ (by simp)]

/-- **One item that is not a branch**: the machine step, the run invariant and the relation at
the next word; SCC is the abstract SCC when the item keeps it. -/
theorem item_sound (hrel : ∀ k, inp.releases k = []) {ps : List Param} {M : Bytes}
    {s0 : WaveState cfg} {E : Nat → Env} [EnvOkC ps M s0 E] {b : BitVec 64} {code : Array (BitVec 32)} {L : Layout} {i : CI}
    {k : Nat} {P : List CI} {A A' : CState} {st : Isa.cdna5.State cfg} {t : WaveState cfg}
    {Mt : Bytes} (hI : i.Ok b code k) (hnb : i.isBrz = false) (hA' : A.step ps k P i = some A')
    (hJ : MInv inp b code {} L st t Mt) (hpc : t.pc = b + BitVec.ofNat 64 (4 * k))
    (hR : CRel ps M s0 E A t Mt) (hB' : CBnd ps L M s0 A') :
    ∃ u t' Mt', (mmachine cfg Table.forms5 inp).step b () st = .next u ∧ k < code.size ∧
      MInv inp b code {} L u t' Mt' ∧ t'.pc = b + BitVec.ofNat 64 (4 * (k + i.size)) ∧
      CRel ps M s0 E A' t' Mt' ∧
      (i.keepsScc = true → (∀ x, A.scc = some x → ∀ l < 32, sccOf t = x.eval (E l)) →
        ∀ x, A'.scc = some x → ∀ l < 32, sccOf t' = x.eval (E l)) := by
  cases i with
  | ti i =>
    obtain ⟨hpre, hR'⟩ := stepTI_sound hA' hR hB'
    obtain ⟨hk, u, h1, hJ', hpc'⟩ := RjLLVM.Gen.Target.minv_ti hrel room0 hI hpre hJ hpc
    refine ⟨u, _, _, h1, hk, hJ', hpc', hR', fun hks hsc x hx l hl => ?_⟩
    cases i with
    | wait cls n imm =>
      simp only [CState.step, CState.stepTI] at hA'
      split at hA'
      · cases hA'
        simp only [TI.wave]
        rw [sccOf_postW_nil]; exact hsc x hx l hl
      · cases hA'
    | nop cls n =>
      simp only [CState.step, CState.stepTI, Option.some.injEq] at hA'
      subst hA'
      simp only [TI.wave]
      rw [sccOf_postW_nil]; exact hsc x hx l hl
    | vmov n D a =>
      simp only [CState.step, CState.stepTI] at hA'
      split at hA'
      · obtain ⟨e, -, rfl⟩ := Option.map_eq_some_iff.mp hA'
        simp only [TI.wave, wUnary]
        rw [sccOf_postW_vWrites]; exact hsc x hx l hl
      · cases hA'
    | vtern op n D a c e =>
      simp only [CState.step, CState.stepTI] at hA'
      split at hA'
      · split at hA'
        · obtain ⟨e, -, rfl⟩ := Option.map_eq_some_iff.mp hA'
          simp only [TI.wave, wTernary]
          rw [sccOf_postW_vWrites]; exact hsc x hx l hl
        · cases hA'
      · cases hA'
    | vbin op n D a c =>
      cases op with
      | bin op =>
        simp only [CState.step, CState.stepTI] at hA'
        split at hA'
        · split at hA'
          · obtain ⟨e, -, rfl⟩ := Option.map_eq_some_iff.mp hA'
            simp only [TI.wave, VOp.W, wBinary]
            rw [sccOf_postW_vWrites]; exact hsc x hx l hl
          · cases hA'
        · cases hA'
      | un op =>
        simp only [CState.step, CState.stepTI] at hA'
        split at hA'
        · split at hA'
          · obtain ⟨e, -, rfl⟩ := Option.map_eq_some_iff.mp hA'
            simp only [TI.wave, VOp.W, wUnary]
            rw [sccOf_postW_vWrites]; exact hsc x hx l hl
          · cases hA'
        · cases hA'
      | s op => simp [CI.keepsScc] at hks
      | dual => simp [CI.keepsScc] at hks
    | _ => simp [CI.keepsScc] at hks
  | smask op n D a c =>
    obtain ⟨-, hR'⟩ := stepSM_sound hA' hR
    obtain ⟨u, h1, hJ'⟩ := minv_alu hrel hI rfl hJ hpc
    exact ⟨u, _, _, h1, hI.1, hJ', pc_postW b _ n none hpc, hR', fun h => by simp [CI.keepsScc] at h⟩
  | vcmp p n D a c =>
    have hR' := stepVcmp_sound hA' hR
    obtain ⟨u, h1, hJ'⟩ := minv_alu hrel hI rfl hJ hpc
    exact ⟨u, _, _, h1, hI.1, hJ', pc_postW b _ n none hpc, hR', fun h => by simp [CI.keepsScc] at h⟩
  | cnd n r a c x =>
    have hR' := stepCnd_sound hA' hR
    obtain ⟨u, h1, hJ'⟩ := minv_alu hrel hI rfl hJ hpc
    exact ⟨u, _, _, h1, hI.1, hJ', pc_postW b _ n none hpc, hR', fun h => by simp [CI.keepsScc] at h⟩
  | xe n x =>
    have hR' := stepXE_sound hA' hR
    obtain ⟨u, h1, hJ'⟩ := minv_e hrel hI hR.wm hJ hpc
    exact ⟨u, _, _, h1, hI.1, hJ', post_pc b _ n hpc, hR', fun h => by simp [CI.keepsScc] at h⟩
  | scmp p sg n a c =>
    obtain ⟨hR', hscc⟩ := stepScmp_sound hA' hR
    obtain ⟨u, h1, hJ'⟩ := minv_alu hrel hI rfl hJ hpc
    exact ⟨u, _, _, h1, hI.1, hJ', pc_postW b _ n none hpc, hR', fun _ _ => hscc⟩
  | sarith op n D a c =>
    obtain ⟨-, hR'⟩ := stepSarith_sound hA' hR
    obtain ⟨u, h1, hJ'⟩ := minv_alu hrel hI rfl hJ hpc
    exact ⟨u, _, _, h1, hI.1, hJ', pc_postW b _ n none hpc, hR', fun h => by simp [CI.keepsScc] at h⟩
  | brz => simp [CI.isBrz] at hnb
  | brc => simp [CState.step] at hA'

/-- **The machine run of a body with control flow.** From the run invariant at word `k` (empty
counters), a list of items whose facts cover the code from `k` and whose analysis from `A`
succeeds with `Af`, a wave and bytes that meet `A` and the accesses of `Af` allowed, the machine
region reaches its exit, where the run invariant holds with a wave and bytes that meet `Af`. -/
theorem crun_reach (hrel : ∀ k, inp.releases k = []) {ps : List Param} {M : Bytes}
    {s0 : WaveState cfg} {E : Nat → Env} [EnvOkC ps M s0 E] {b : BitVec 64} {code : Array (BitVec 32)} {L : Layout}
    (hs : code.size < 2 ^ 32) (Pr : Isa.cdna5.State cfg → Prop) :
    ∀ (fuel : Nat) (P : List CI) (k : Nat) (A Af : CState) (st : Isa.cdna5.State cfg)
      (t : WaveState cfg) (Mt : Bytes), P.length ≤ fuel →
      CFacts b code k P → A.run ps k P = some Af → MInv inp b code {} L st t Mt →
      t.pc = b + BitVec.ofNat 64 (4 * k) → CRel ps M s0 E A t Mt → CBnd ps L M s0 Af →
      ∃ u w Mw, Reach ((mregion b code.size Pr).sys (mmachine cfg Table.forms5 inp))
          ((mregion b code.size Pr).exitTest (mmachine cfg Table.forms5 inp)) st (.exit u) ∧
        MInv inp b code {} L u w Mw ∧ CRel ps M s0 E Af w Mw
  | _, [], k, A, Af, st, t, Mt, _, hP, h, hJ, hpc, hR, _ => by
    cases hP
    simp only [CState.run, Option.some.injEq] at h
    subst h
    exact ⟨st, t, Mt, reach_end hJ hpc hs, hJ, hR⟩
  | 0, _ :: _, _, _, _, _, _, _, hf, _, _, _, _, _, _ => by simp at hf
  | fuel + 1, i :: P, k, A, Af, st, t, Mt, hf, hP, h, hJ, hpc, hR, hB => by
    have hlen : P.length ≤ fuel := by simpa using hf
    cases hP with
    | cons hI hP =>
    simp only [CState.run] at h
    split at h
    · rename_i A' hA'
      have hB' : CBnd ps L M s0 A' := hB.of_le (run_le P h)
      cases hbz : i.isBrz with
      | false =>
        obtain ⟨u, t', Mt', h1, hk, hJ', hpc', hR', -⟩ := item_sound hrel hI hbz hA' hJ hpc hR hB'
        obtain ⟨v, w, Mw, hv, hJv, hRv⟩ :=
          crun_reach hrel hs Pr fuel P _ A' Af u t' Mt' hlen hP h hJ' hpc' hR' hB
        exact ⟨v, w, Mw, reach_step hJ hpc hk hs h1 hv, hJv, hRv⟩
      | true =>
      cases i with
      | brz n j tg =>
        simp only [CState.step] at hA'
        split at hA'
        · rename_i hc
          split at hA'
          · rename_i Q R hQR
            split at hA'
            · rename_i hQ
              cases hA'
              obtain ⟨u, h1, hJ'⟩ := minv_brt hrel hI hJ hpc
              have hR1 := crel_brPost hR n j
              by_cases h0 : execOf t = 0
              · -- taken: every lane is off; continue at the target with the skipped items' state
                obtain ⟨rfl, hsz⟩ := skipW_spec P j hQR
                obtain ⟨Am, hAm, hrest⟩ := run_append Q hQ h
                have hoff : ∀ l < 32, A.g.eval (E l) = false := fun l hl => by
                  rw [← hR.exec l hl, h0]; simp
                have hRm := run_inert Q hQ hAm hR1 hoff
                have hPR := cfacts_append Q hP
                have hpcT : (brPost t n j).pc = b + BitVec.ofNat 64 (4 * (k + n + sizeOf Q)) := by
                  rw [brPost_pc_taken hI hpc h0, hsz, hc.2]
                have hlen' : R.length ≤ fuel := by
                  simp only [List.length_append] at hlen; omega
                obtain ⟨v, w, Mw, hv, hJv, hRv⟩ := crun_reach hrel hs Pr fuel R _ Am Af u _ _
                  hlen' hPR hrest hJ' hpcT hRm hB
                exact ⟨v, w, Mw, reach_step hJ hpc hI.1 hs h1 hv, hJv, hRv⟩
              · have hpcN : (brPost t n j).pc = b + BitVec.ofNat 64 (4 * (k + n)) := by
                  rw [brPost_of_ne n j h0]; exact post_pc b _ n hpc
                obtain ⟨v, w, Mw, hv, hJv, hRv⟩ := crun_reach hrel hs Pr fuel P _ A Af u _ _
                  hlen hP h hJ' hpcN hR1 hB
                exact ⟨v, w, Mw, reach_step hJ hpc hI.1 hs h1 hv, hJv, hRv⟩
            · cases hA'
          · cases hA'
        · cases hA'
      | _ => simp [CI.isBrz] at hbz
    · cases h

end RjLLVM.Gen.CFG.Target
