-- SPDX-License-Identifier: MIT
import RjLLVM.Gen.CFG.Target.Isa

/-!
# Control flow, target side: uniform branches and scalar compares

The machine facts of the instructions of uniform control flow (gfx1250, `llc -O2`): a branch on
SCC, an unconditional branch, a scalar compare into SCC, and the SALU operations that write an
SGPR and SCC.

* `brPostC c s n j`: the issue of a SOPP branch of `n` words with SIMM16 `j` whose condition is
  `c` in the state `s`: `brTaken s n j` (the PC at the target) when `c` holds, else the plain
  issue of no writes. `step_brC` is the step of the three classes `s_branch` (152, `c` true),
  `s_cbranch_scc0` (153, `c = !sccOf s`), `s_cbranch_scc1` (154, `c = sccOf s`); `BrOkC` is its
  fact at a word of the code (as `BrOkT` for `s_cbranch_execz`).
* `brCond cls s`: the condition of class `cls` in state `s`.
* `scmp_ok`: `s_cmp_<p>_{i32,u32} a, c` (classes 91-102): the SALU shape `scmp`, whose only
  write is SCC (`wSalu none true`). `integerScc_cmpP`: SCC is the compare `CmpP.f`.
* `sarith_ok`: `s_add_co_{i32,u32}`, `s_sub_co_{i32,u32}`, `s_{min,max}_{i32,u32}` (shape `s2c`,
  `wSalu (some D) true`).
* `minv_brc`: the run invariant across the branch.
-/

set_option maxRecDepth 100000

namespace RjLLVM.Gen.CFG.Target

open RjIsa RjIsa.Machine RjIsa.Exec RjIsa.Mem RjIsa.Logic RjIsa.Logic.Cdna5
  RjIsa.Logic.Examples.Cdna5 RjIsa.Logic.Cdna5.Auto
open RjIsa.Logic.Cdna5.MemLift hiding cfg
open RjLLVM.ISA
open RjIsa.Logic.Cdna5.Lift
open RjLLVM.Gen.Target
open RjIsa.Operand (Write Rd readLoc writeSet failed applyWrites writeSccW)
open RjIsa.Glue.Sctrl (jumpW branchTarget setPcW pcP)
open RjIsa.Glue.Cdna5.ScalarCtrl (branchIf branchCond)

attribute [local instance high] RjLLVM.ISA.fillRegs
set_option hygiene false in
local notation "cfg" => @WaveConfig.gfx1250R RjLLVM.ISA.fillRegs

/-! ## The branch on a condition -/

/-- The issue of a SOPP branch of `n` words with SIMM16 `j`, taken when `c`. -/
def brPostC (c : Bool) (s : WaveState cfg) (n j : Nat) : WaveState cfg :=
  if c then brTaken s n j else issuePost s [] n

/-- The condition of the branch classes: `s_branch` (152), `s_cbranch_scc0` (153),
`s_cbranch_scc1` (154). -/
def brCond (cls : Nat) (s : WaveState cfg) : Bool :=
  match cls with
  | 153 => !sccOf s
  | 154 => sccOf s
  | _ => true

/-- The step of a branch whose body jumps when `c`, from a `Ready` state. -/
theorem step_brC {b : BitVec 64} {code w : Array (BitVec 32)} {s : WaveState cfg}
    {d : Decode.Cdna5.DecodedInst} {n j : Nat} {c : Bool} (hp : PlainAlu d.cls = true)
    (hr : Ready s) (hfetch : Wave.fetch b code s.pc = some w)
    (hd : Decode.Cdna5.decodeWindow Decode.Cdna5.gfx1250Features w = .ok (d, n))
    (hsz : d.words.size = n)
    (hb : bodyRun d s =
      .ok { writes := if c then jumpW (branchTarget s.pc j) (4 * n) else [] }) :
    (aluMachine cfg).step b code s = .next (brPostC c s n j) := by
  cases c with
  | true =>
    have hj : jumpW (branchTarget s.pc j) (4 * n) =
        setPcW (branchTarget s.pc j - BitVec.ofNat 64 (4 * n)) := rfl
    simp only [↓reduceIte, hj] at hb
    generalize hv : branchTarget s.pc j - BitVec.ofNat 64 (4 * n) = v at hb
    obtain ⟨hmem, hcv, hub, f, bd, hf, htrap, hend, hind, hmsb, hk⟩ := plainAlu_spec hp
    have hb' : (ExceptT.run (Step.Cdna5.lockedBody f (Step.Cdna5.instOfDecoded d)
        (bd cfg (Step.Cdna5.instOfDecoded d)))).run (readLoc s) =
        .ok { writes := setPcW v } := by
      have h := hb
      unfold bodyRun at h
      rw [hf] at h
      simp only [hk] at h
      exact h
    have hiss : Step.issuable (issuePost s (setPcW v) n) = true := by
      rw [issuable_issuePost n (status_jump _ _ _) (status_jump _ _ _) (status_jump _ _ _)]
      exact hr.iss
    have hi := issue_alu_pc (c := cfg) (table := Table.forms5)
      (r := { writes := setPcW v }) rfl hd hf htrap hend hind hmsb hk hub hsz hb' rfl rfl rfl hiss
    have ht : brPostC true s n j =
        { issuePost s [] n with pc := v + BitVec.ofNat 64 (4 * n) } := by
      simp only [brPostC, ↓reduceIte, brTaken, ← hv, BitVec.sub_add_cancel]
    rw [ht, ← issuePost_jump]
    have hiss' : Step.issuable { issuePost s (setPcW v) n with
        pc := (applyWrites (issuePre s) (setPcW v)).pc + BitVec.ofNat 64 (4 * n) } = true := hiss
    rw [Wave.machine_step hfetch]
    show aluStep cfg Table.forms5 w s = _
    have hpl : plainIssue cfg Table.forms5 w s { issuePost s (setPcW v) n with
        pc := (applyWrites (issuePre s) (setPcW v)).pc + BitVec.ofNat 64 (4 * n) } = true := by
      unfold plainIssue
      rw [show Machine.Cdna5.decode w = .ok (d, n) from hd, hi]
      have h1 := issuePost_sleep s (setPcW v) n
      have h2 := issuePost_cu s (setPcW v) n
      have h3 := issuePost_trap s (setPcW v) n
      simp only [hmem, hcv, Bool.not_false, Bool.and_true, h1, h2, h3, hr.pend,
        beq_self_eq_true]
      rfl
    unfold aluStep issueStep
    rw [hi]
    simp only [Bool.false_eq_true, ↓reduceIte, hiss', bne_self_eq_false, hpl]
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at hb
    have hok : BodyOk d s := BodyOk.of_run hb rfl rfl plainW_nil
    rw [step_alu hp hr hfetch hd hsz hok, writesOf_of_run hb]
    simp only [brPostC, Bool.false_eq_true, ↓reduceIte]

/-- The body of a branch class `cls` (152-154) with SIMM16 `j` and size `z` bytes. -/
theorem branchIf_brCond_run (s : WaveState cfg) (cls j z : Nat)
    (hc : cls = 152 ∨ cls = 153 ∨ cls = 154) :
    (ExceptT.run (branchIf (branchCond cfg cls) j z)).run (readLoc s) =
      .ok { writes := if brCond cls s then jumpW (branchTarget s.pc j) z else [] } := by
  have hscc : RjIsa.Operand.sccP.run (readLoc s) = sccOf s := by
    simp only [RjIsa.Operand.sccP, Rd.run_bind, RjIsa.Operand.getCell_run, Rd.run_pure']
    rfl
  have hcond : Rd.run (readLoc s) (branchCond cfg cls) = brCond cls s := by
    rcases hc with rfl | rfl | rfl
    · rfl
    · simp only [branchCond, Rd.run_map, hscc, brCond]
    · simp only [branchCond, hscc, brCond]
  simp only [branchIf, run_bindX, run_liftRd, RjIsa.Exec.done, hcond]
  cases brCond cls s
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rfl
  · simp only [↓reduceIte, run_bindX, run_liftRd, pcP_run]
    rfl

theorem bodyRun_brc_of {d : Decode.Cdna5.DecodedInst} {n j cls : Nat} {name : String}
    (hf : Table.forms5 d.cls = some (RjIsa.Exec.Families.Cdna5.Sctrl.bodyForm name
      fun c i => branchIf (branchCond c cls) (RjIsa.Exec.Families.Cdna5.Sctrl.simm i)
        (RjIsa.Exec.Families.Cdna5.Sctrl.size i)))
    (hcls : cls = 152 ∨ cls = 153 ∨ cls = 154)
    (hn : noTtmp (Step.Cdna5.instOfDecoded d).dsts = true)
    (hj : RjIsa.Exec.Families.Cdna5.Sctrl.simm (Step.Cdna5.instOfDecoded d) = j)
    (hz : (Step.Cdna5.instOfDecoded d).words.size = n) (s : WaveState cfg) :
    bodyRun d s =
      .ok { writes := if brCond cls s then jumpW (branchTarget s.pc j) (4 * n) else [] } := by
  refine bodyRun_of_noTtmp hf rfl hn ?_
  have h := branchIf_brCond_run s cls j (4 * n) hcls
  simp only [RjIsa.Exec.Families.Cdna5.Sctrl.size, hz, hj]
  exact h

/-- The body of a decoded branch of class `cls` (152-154), `n` words, SIMM16 `j`. -/
theorem bodyRun_brc {d : Decode.Cdna5.DecodedInst} {n j cls : Nat} (hc : d.cls = cls)
    (hcls : cls = 152 ∨ cls = 153 ∨ cls = 154)
    (hn : noTtmp (Step.Cdna5.instOfDecoded d).dsts = true)
    (hj : RjIsa.Exec.Families.Cdna5.Sctrl.simm (Step.Cdna5.instOfDecoded d) = j)
    (hz : (Step.Cdna5.instOfDecoded d).words.size = n) (s : WaveState cfg) :
    bodyRun d s =
      .ok { writes := if brCond cls s then jumpW (branchTarget s.pc j) (4 * n) else [] } := by
  rcases hcls with rfl | rfl | rfl
  · exact bodyRun_brc_of (name := "s_branch") (by rw [hc]; rfl) (.inl rfl) hn hj hz s
  · exact bodyRun_brc_of (name := "s_cbranch_scc0") (by rw [hc]; rfl) (.inr (.inl rfl)) hn hj
      hz s
  · exact bodyRun_brc_of (name := "s_cbranch_scc1") (by rw [hc]; rfl) (.inr (.inr rfl)) hn hj
      hz s

/-- **A SOPP branch** (`s_branch`, `s_cbranch_scc0`, `s_cbranch_scc1`: class `cls`) at word `k`
of `n` words with SIMM16 `j`, whose target is word `t`. -/
def BrOkC (b : BitVec 64) (code : Array (BitVec 32)) (k n j t cls : Nat) : Prop :=
  k < code.size ∧
    BitVec.ofNat 64 (4 * k) + 4 + (BitVec.ofNat 16 j).signExtend 64 * 4 =
      BitVec.ofNat 64 (4 * t) ∧
    ∀ s : WaveState cfg, Ready s → s.pc = b + BitVec.ofNat 64 (4 * k) →
      (aluMachine cfg).step b code s = .next (brPostC (brCond cls s) s n j)

/-- **The fact of a branch** by decode. -/
theorem brc_ok {b : BitVec 64} {code : Array (BitVec 32)} {k n j t cls : Nat}
    (hcls : cls = 152 ∨ cls = 153 ∨ cls = 154)
    (hp : PlainAlu cls = true) (hk : k < code.size) (hs : code.size < 2 ^ 32)
    (hd : DecAt code k (dOf cls code k n) n) (hsz : (dOf cls code k n).words.size = n)
    (htgt : BitVec.ofNat 64 (4 * k) + 4 + (BitVec.ofNat 16 j).signExtend 64 * 4 =
      BitVec.ofNat 64 (4 * t))
    (hn : noTtmp (Step.Cdna5.instOfDecoded (dOf cls code k n)).dsts = true)
    (hj : RjIsa.Exec.Families.Cdna5.Sctrl.simm (Step.Cdna5.instOfDecoded (dOf cls code k n)) = j)
    (hz : (Step.Cdna5.instOfDecoded (dOf cls code k n)).words.size = n) :
    BrOkC b code k n j t cls :=
  ⟨hk, htgt, fun s hr hpc =>
    step_brC hp hr (by rw [hpc]; exact Examples.V5.fetch_at b code k hk hs) hd hsz
      (bodyRun_brc rfl hcls hn hj hz s)⟩

open RjIsa.Glue.Sctrl (branchTarget) in
theorem brTarget_c {b : BitVec 64} {code : Array (BitVec 32)} {k n j t cls : Nat}
    (h : BrOkC b code k n j t cls) {s : WaveState cfg}
    (hpc : s.pc = b + BitVec.ofNat 64 (4 * k)) :
    branchTarget s.pc j = b + BitVec.ofNat 64 (4 * t) := by
  rw [← h.2.1, hpc]
  simp only [branchTarget]
  ac_rfl

/-- The taken branch lands on word `t`. -/
theorem brPostC_pc_taken {b : BitVec 64} {code : Array (BitVec 32)} {k n j t cls : Nat}
    (h : BrOkC b code k n j t cls) {s : WaveState cfg}
    (hpc : s.pc = b + BitVec.ofNat 64 (4 * k)) {c : Bool} (hc : c = true) :
    (brPostC c s n j).pc = b + BitVec.ofNat 64 (4 * t) := by
  subst hc
  simp only [brPostC, ↓reduceIte]
  rw [pc_brTaken, brTarget_c h hpc]

/-- The branch not taken falls through to word `k + n`. -/
theorem brPostC_pc_fall (b : BitVec 64) {k n j : Nat} {s : WaveState cfg}
    (hpc : s.pc = b + BitVec.ofNat 64 (4 * k)) {c : Bool} (hc : c = false) :
    (brPostC c s n j).pc = b + BitVec.ofNat 64 (4 * (k + n)) := by
  subst hc
  simp only [brPostC, Bool.false_eq_true, ↓reduceIte]
  exact Examples.Cdna5.post_pc b _ n hpc

/-- The branch keeps every cell but the PC. -/
theorem readCell_brPostC (c : Bool) (s : WaveState cfg) (n j : Nat) {x : Cell} (h1 : x ≠ .pcLo)
    (h2 : x ≠ .pcHi) : (brPostC c s n j).readCell x = s.readCell x := by
  have h := readCell_issuePost_of s [] n (x := x) (by simp [writeSet]) h1 h2
  unfold brPostC brTaken
  split
  · rw [readCell_withPc _ _ h1 h2, h]
  · exact h

theorem execOf_brPostC (c : Bool) (s : WaveState cfg) (n j : Nat) :
    execOf (brPostC c s n j) = execOf s := by
  rw [execOf_eq, execOf_eq, readCell_brPostC c s n j (by simp) (by simp),
    readCell_brPostC c s n j (by simp) (by simp)]

theorem sccOf_brPostC (c : Bool) (s : WaveState cfg) (n j : Nat) :
    sccOf (brPostC c s n j) = sccOf s := by
  simp only [sccOf, readCell_brPostC c s n j (x := .status) (by simp) (by simp)]

theorem wait_brPostC (c : Bool) (s : WaveState cfg) (n j : Nat) :
    (brPostC c s n j).wait = s.wait := by
  unfold brPostC brTaken
  split
  · exact wait_issuePost s [] n
  · exact wait_issuePost s [] n

theorem wm_brPostC (c : Bool) (s : WaveState cfg) (n j : Nat) :
    (brPostC c s n j).vgprWriteMaskView = s.vgprWriteMaskView := by
  unfold brPostC brTaken
  split
  · exact wm_post s [] n
  · exact wm_post s [] n

/-- The branch keeps `Ready`. -/
theorem ready_brPostC {s : WaveState cfg} (c : Bool) (n j : Nat) (hr : Ready s) :
    Ready (brPostC c s n j) := by
  have h0 : Ready (issuePost s [] n) := ready_post' n hr plainW_nil
  unfold brPostC brTaken
  split
  · exact ⟨h0.iss, h0.bank, h0.wm, h0.pend⟩
  · exact h0

section
variable {inp : Inputs}

/-- **A branch step keeps the run invariant.** -/
theorem minv_brc (hrel : ∀ k, inp.releases k = []) {b : BitVec 64} {code : Array (BitVec 32)}
    {w0 : WaitCounters} {L : Layout} {st : Isa.cdna5.State cfg} {s : WaveState cfg} {M : Bytes}
    {k n j t cls : Nat}
    (hB : BrOkC b code k n j t cls) (hJ : MInv inp b code w0 L st s M)
    (hpc : s.pc = b + BitVec.ofNat 64 (4 * k)) :
    ∃ u, (mmachine cfg Table.forms5 inp).step b () st = .next u ∧
      MInv inp b code w0 L u (brPostC (brCond cls s) s n j) M := by
  have hst := hB.2.2 s hJ.ready hpc
  obtain ⟨u, h1, h2, h3, h4, h5, h6, h7, -⟩ := RjIsa.Logic.Cdna5.MemLift.machine_step_alu hrel hst
    hJ.wave hJ.ready.iss hJ.idle hJ.loaded
  exact ⟨u, h1, ⟨h2, by rw [h6]; exact hJ.mem, ready_brPostC _ n j hJ.ready,
    by rw [wait_brPostC]; exact hJ.wait, h3, h4, fun j => by rw [h7]; exact hJ.script j,
    by rw [h5]; exact hJ.layout⟩⟩

end

/-! ## Scalar compares -/

/-- The SCC word of `s_cmp_<p>` with signedness `sg`. -/
def scmpK (p : CmpP) (sg : Bool) : BitVec 32 → BitVec 32 → Bool → BitVec 32 × BitVec 32 :=
  fun a b _ => (0, RjArith.Scalar.FpCompare.integerScc sg p.icmpOf.2 a b)

/-- The signedness `sg` is the predicate's (`eq` and `ne` take either). -/
def scmpSg (p : CmpP) (sg : Bool) : Bool :=
  match p with
  | .eq | .ne => true
  | _ => sg == p.icmpOf.1

theorem xor_flip_lt (sg : Bool) (a b : BitVec 32) :
    decide ((a ^^^ (if sg then BitVec.ofNat 32 (2 ^ 31) else 0)) <
      (b ^^^ (if sg then BitVec.ofNat 32 (2 ^ 31) else 0))) =
      (if sg then a.slt b else a.ult b) := by
  have hx := a.isLt
  have hy := b.isLt
  cases sg
  · simp [BitVec.ult, BitVec.lt_def]
  · simp only [↓reduceIte]
    apply Bool.eq_iff_iff.2
    simp only [decide_eq_true_eq, BitVec.lt_def, BitVec.slt_iff_toInt_lt, BitVec.toNat_xor,
      BitVec.toNat_ofNat]
    rw [toInt_cond, toInt_cond, show 2 ^ 31 % 2 ^ 32 = 2 ^ 31 by rfl,
      nat_xor_sign _ hx, nat_xor_sign _ hy]
    split <;> split <;> omega

theorem xor_flip_eq (sg : Bool) (a b : BitVec 32) :
    ((a ^^^ (if sg then BitVec.ofNat 32 (2 ^ 31) else 0)) ==
      (b ^^^ (if sg then BitVec.ofNat 32 (2 ^ 31) else 0))) = (a == b) := by
  apply Bool.eq_iff_iff.2
  simp only [beq_iff_eq]
  constructor
  · intro h
    have := congrArg (· ^^^ (if sg then BitVec.ofNat 32 (2 ^ 31) else 0)) h
    simpa [BitVec.xor_assoc] using this
  · intro h; rw [h]

theorem ofBool_bne (x : Bool) : ((BitVec.ofBool x).setWidth 32 != (0 : BitVec 32)) = x := by
  cases x <;> decide

theorem setWidth1_bne (x : BitVec 1) : (x.setWidth 32 != (0 : BitVec 32)) = x.getLsbD 0 := by
  have : x = 0#1 ∨ x = 1#1 := by
    have := x.isLt
    rcases (show x.toNat = 0 ∨ x.toNat = 1 by omega) with h | h
    · exact .inl (BitVec.eq_of_toNat_eq h)
    · exact .inr (BitVec.eq_of_toNat_eq h)
  rcases this with rfl | rfl <;> decide

/-- **The SCC of a scalar compare** is the compare. -/
theorem integerScc_cmpP (p : CmpP) (sg : Bool) (h : scmpSg p sg = true) (a b : BitVec 32)
    (c : Bool) : ((scmpK p sg a b c).2 != 0) = p.f a b := by
  simp only [scmpK, RjArith.Scalar.FpCompare.integerScc]
  have hw : (32 - 1 : Nat) = 31 := rfl
  have hl := xor_flip_lt sg a b
  have he := xor_flip_eq sg a b
  simp only [hw] at hl he ⊢
  rw [setWidth1_bne, icr_bit]
  cases p <;> simp only [scmpSg, CmpP.icmpOf, beq_iff_eq] at h <;>
    simp only [CmpP.icmpOf, CmpP.f, hl, he] <;> (try subst h) <;>
    simp only [Bool.false_eq_true, ↓reduceIte, ule_swap32, sle_swap32, Bool.not_not]

section Facts
open RjIsa.Exec.Cdna5 RjIsa.Operand.Cdna5 RjIsa.Exec.Hand.Cdna5
open RjIsa.Exec.Cdna5.Salu (opAt)

/-- **`s_cmp_<p> a, c`** (shape `scmp`): only SCC is written. -/
theorem scmp_ok {b : BitVec 64} {code : Array (BitVec 32)} {k n cls : Nat}
    {K : BitVec 32 → BitVec 32 → Bool → BitVec 32 × BitVec 32} {a c : SrcK} {f : Cdna5.Form}
    {bd : WaveConfig → Cdna5.Inst → Body} {sp : Exec.Cdna5.Salu.Spec}
    {ops : List Opnd} {m : RjArith.Mirror}
    (hp : PlainAlu cls = true) (hk : k < code.size) (hs : code.size < 2 ^ 32)
    (hd : DecAt code k (dOf cls code k n) n) (hsz : (dOf cls code k n).words.size = n)
    (hf : Table.forms5 (dOf cls code k n).cls = some f) (hkern : f.kernel = .body bd)
    (hbody : bd cfg (Step.Cdna5.instOfDecoded (dOf cls code k n)) =
      Glue.Cdna5.Scalar.runForm cfg sp ops)
    (hx : (ops.any fun o => RjIsa.Operand.scalarPairCrossesRegion cfg o.ev) = false)
    (hn : noTtmp (Step.Cdna5.instOfDecoded (dOf cls code k n)).dsts = true)
    (hsh : shapeOf sp = some .scmp) (hmir : sp.mirror = m) (hm : MirrorS .scmp m K)
    (ha : SSrc (opAt ops 0) a) (hb : SSrc (opAt ops 1) c) :
    InstOkW b code k n (wSalu none true K a c) none :=
  (instOk_salu hp hk hs hd hsz hf hkern hbody hx hn hsh hmir hm ha (fun _ => hb) rfl rfl).w

end Facts

/-! ## Cells after a SALU write -/

theorem cellAfter_writeSccW_status (c : Bool) (v : BitVec 32) :
    (cellAfter .status (writeSccW c) v).getLsbD 0 = c := by
  have hm : WaveState.bitMask 0 = 1#32 := by decide
  cases c <;> simp [writeSccW, cellAfter_cons_bits, cellAfter_nil, hm, inBounds_status]

theorem cellAfter_writeSccW_other {x : Cell} (hx : x ≠ .status) (c : Bool) (v : BitVec 32) :
    cellAfter x (writeSccW c) v = v := by
  simp [RjIsa.Operand.writeSccW, cellAfter_cons_bits, cellAfter_nil, Ne.symm hx]

/-- SCC after a SALU write that writes SCC. -/
theorem sccOf_wSalu (s : WaveState cfg) (d : Option Nat) (K : BitVec 32 → BitVec 32 → Bool →
    BitVec 32 × BitVec 32) (a c : SrcK) (n : Nat) :
    sccOf (postW s (wSalu d true K a c s) n none) =
      ((K (srcV s a 0) (srcV s c 0) (sccOf s)).2 != 0) := by
  simp only [sccOf]
  rw [RjLLVM.Fill.readCell_postW_eq' _ _ _ _ (by simp) (by simp)]
  simp only [wSalu, sWrites, ↓reduceIte, cellAfter_append]
  rw [cellAfter_writeSccW_status]
  rfl

/-- A cell other than SCC and the destination after a SALU write. -/
theorem readCell_wSaluC (s : WaveState cfg) (d : Option Nat) (cc : Bool)
    (K : BitVec 32 → BitVec 32 → Bool → BitVec 32 × BitVec 32) (a c : SrcK) (n : Nat) {x : Cell}
    (hx : x ≠ .status) (hd : ∀ j, d = some j → x ≠ .sgpr j) (h1 : x ≠ .pcLo) (h2 : x ≠ .pcHi) :
    (postW s (wSalu d cc K a c s) n none).readCell x = s.readCell x := by
  rw [RjLLVM.Fill.readCell_postW_eq' _ _ _ _ h1 h2]
  simp only [wSalu, sWrites, cellAfter_append]
  cases d with
  | none =>
    cases cc
    · simp [cellAfter_nil]
    · simp [cellAfter_nil, cellAfter_writeSccW_other hx]
  | some j =>
    have hj := hd j rfl
    cases cc
    · simp [cellAfter_cons_word, cellAfter_nil, Ne.symm hj]
    · simp [cellAfter_cons_word, cellAfter_nil, Ne.symm hj, cellAfter_writeSccW_other hx]

/-! ## SALU operations that write an SGPR and SCC -/

/-- A 32-bit SALU operation of shape `s2c` (value into `sD`, SCC written). -/
inductive SAOp where
  | addI | subI | addU | subU | minI | maxI | minU | maxU
  deriving DecidableEq, Repr

namespace SAOp

/-- The decoder class. -/
def cls : SAOp → Nat
  | .addU => 189 | .subU => 190 | .addI => 191 | .subI => 192
  | .minI => 206 | .minU => 207 | .maxI => 208 | .maxU => 209

def ofCls : Nat → Option SAOp
  | 189 => some .addU | 190 => some .subU | 191 => some .addI | 192 => some .subI
  | 206 => some .minI | 207 => some .minU | 208 => some .maxI | 209 => some .maxU
  | _ => none

/-- The kernel of the `rj_arith` entry. -/
def K : SAOp → BitVec 32 → BitVec 32 → Bool → BitVec 32 × BitVec 32
  | .addI => fun a b _ => RjArith.Scalar.addCoI32 a b
  | .subI => fun a b _ => RjArith.Scalar.subCoI32 a b
  | .addU => fun a b _ => RjArith.Scalar.addCoU32 a b
  | .subU => fun a b _ => RjArith.Scalar.subCoU32 a b
  | .minI => fun a b _ => RjArith.Scalar.minI32 a b
  | .maxI => fun a b _ => RjArith.Scalar.maxI32 a b
  | .minU => fun a b _ => RjArith.Scalar.minU32 a b
  | .maxU => fun a b _ => RjArith.Scalar.maxU32 a b

/-- The value as an `LExpr`. -/
def expr : SAOp → LExpr → LExpr → LExpr
  | .addI, a, b | .addU, a, b => .ac .add a b
  | .subI, a, b | .subU, a, b => .sub a b
  | .minI, a, b => .ac .smin a b
  | .maxI, a, b => .ac .smax a b
  | .minU, a, b => .ac .umin a b
  | .maxU, a, b => .ac .umax a b

theorem ite_ult_umin (x y : BitVec 32) : (if x.ult y then x else y) = uminV x y := by
  unfold uminV
  simp only [BitVec.ult, BitVec.le_def, decide_eq_true_eq]
  split <;> split <;> first | rfl | (exact BitVec.eq_of_toNat_eq (by omega)) | omega

theorem ite_ult_umax (x y : BitVec 32) : (if y.ult x then x else y) = umaxV x y := by
  unfold umaxV
  simp only [BitVec.ult, BitVec.le_def, decide_eq_true_eq]
  split <;> split <;> first | rfl | (exact BitVec.eq_of_toNat_eq (by omega)) | omega

theorem xor_sb (x : BitVec 32) : x ^^^ 0x80000000#32 ^^^ 0x80000000#32 = x := by
  rw [BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]

theorem eval_expr (op : SAOp) (a b : LExpr) (ρ : Env) (c : Bool) :
    (op.expr a b).eval ρ = (op.K (a.eval ρ) (b.eval ρ) c).1 := by
  cases op
  · rfl
  · rfl
  · show _ = (RjArith.Scalar.addCoU32 _ _).1
    rw [addCoU32_fst]; rfl
  · rfl
  · show sminV _ _ = (if _ then _ else _)
    unfold sminV sbias
    rw [← ite_ult_umin, apply_ite (· ^^^ 0x80000000#32), xor_sb, xor_sb]
    rfl
  · show smaxV _ _ = (if _ then _ else _)
    unfold smaxV sbias
    rw [← ite_ult_umax, apply_ite (· ^^^ 0x80000000#32), xor_sb, xor_sb]
    rfl
  · show uminV _ _ = (if _ then _ else _)
    rw [← ite_ult_umin]
  · show umaxV _ _ = (if _ then _ else _)
    rw [← ite_ult_umax]

/-- `expr`, folded to a constant when it reads no leaf. -/
def exprN (op : SAOp) (a b : LExpr) : LExpr :=
  let e := op.expr a b
  if e.isGround then .const (e.eval env0).toNat else e

theorem eval_exprN (op : SAOp) (a b : LExpr) (ρ : Env) :
    (op.exprN a b).eval ρ = (op.expr a b).eval ρ := by
  simp only [exprN]
  by_cases h : (op.expr a b).isGround = true
  · rw [if_pos h]
    simp only [LExpr.eval, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    exact LExpr.eval_ground h env0 ρ
  · rw [if_neg h]

end SAOp

end RjLLVM.Gen.CFG.Target
