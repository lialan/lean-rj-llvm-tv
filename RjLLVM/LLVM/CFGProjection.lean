-- SPDX-License-Identifier: MIT
import RjLLVM.Gen.CFG.Source
import RjLLVM.LLVM.Projection

/-!
# The full module for kernels with control flow

`RjLLVM.Gen.CFG.Source` proves the source theorem of the control-flow class for the projected
call `laneCall` (empty function tables, memory `memD`). `RjLLVM.LLVM.Projection` proves the
straight-line class in every environment: any function tables where the intrinsics are the
semantics' intrinsics (`envAllow`), and any layout of the buffers (`Layout`). This module does
the same for the control-flow class.

The proof is that of `RjLLVM.Gen.CFG.Source.Steps`/`Walk`/`Entry`, with the state `CStE` (the
tables are any tables with `envAllow`, not `∅`), the register invariant `CtxOkI L.ι` and the
memory `memAtL L`. The straight-line instructions are the cases of `run_detHaltsE`.

## Results

* `cf_lane_detHaltsE`: in every such environment, the call of work-item `l` (`callE`) has one
  behaviour: it halts and leaves word `l` of `out` set to `cfOutWords sp bufs args l`.
* `cf_seqRunE_of`, `cf_full_seqRun`: the 32 work-items in any order end with
  `out = cfOutWords sp bufs args` (`SeqRunE`), for the tables of a module that `envOk` accepts.
* `cf_callE_results`, `cf_projection_refines_full`: the results of the full call and of the
  projected call `laneCall` are the same (`Refinement.Equiv`).
-/

set_option linter.unusedSimpArgs false

namespace RjLLVM.LLVM.Projection

open LeanNanoLlvm LeanNanoLlvm.AST LeanNanoLlvm.Semantics RjLLVM.LLVM RjLLVM.Gen
open RjLLVM.Gen.Source RjLLVM.Gen.CFG
open RjLLVM.LLVM.Fill (valByte valBytes wrBytes laneCfg)
open RjLLVM.LLVM.Add3K (bufOf bufObj)
open RjLLVM.CheckedModule (envOk libNames)
open RjLLVM.Refinement

/-! ## The state of a work-item on a path, in an environment -/

/-- The only frame runs `cs` of block `cur` (terminator `term`) of `D`; the calls of the
work-item intrinsic and of the intrinsics of `libNames` are the semantics' intrinsics; the
memory is `mem`. -/
structure CStE (D : Definition) (dl : DataLayout) (l : Nat) (st : MachineState) (fr : CallFrame)
    (cur : BlockId) (term : Terminator) (cs : List CInstr) (mem : MemoryState) : Prop where
  frames : st.frames = [fr]
  code : fr.remainingCode = cs.map CInstr.enc
  cur : fr.curBlock = cur
  term : fr.terminator.2 = term
  defn : fr.defn = D
  allocas : fr.frameAllocas = []
  allow : st.allowLibcallsFor widName = true
  lib : ∀ f ∈ libNames, st.allowLibcallsFor f = true
  cfg : st.config = laneCfg l
  dl : st.dataLayout = dl
  mem : st.memory = mem

theorem CStE.step {D : Definition} {dl : DataLayout} {l : Nat} {st : MachineState}
    {fr : CallFrame} {cur : BlockId} {term : Terminator} {c : CInstr} {cs : List CInstr}
    {mem : MemoryState} (h : CStE D dl l st fr cur term (c :: cs) mem)
    (regs : AssocMap Identifier RegisterValue) {mem' mem'' : MemoryState} (hm : mem'' = mem') :
    CStE D dl l (st.withFramesAndMemory [fr.advance (cs.map CInstr.enc) regs fr.frameAllocas] mem'')
      (fr.advance (cs.map CInstr.enc) regs fr.frameAllocas) cur term cs mem' := by
  subst hm
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := h
  rcases st with ⟨⟩
  rcases fr with ⟨⟩
  exact ⟨rfl, rfl, h3, h4, h5, h6, h7, h8, h9, h10, rfl⟩

theorem CStE.jump {D : Definition} {dl : DataLayout} {l : Nat} {st : MachineState}
    {fr : CallFrame} {pred : BlockId} {term : Terminator} {mem : MemoryState}
    (hS : CStE D dl l st fr pred term [] mem) (blk : Block) {cs : List CInstr}
    (hcs : cs.map CInstr.enc = (splitPhis blk.code).2) (regs : AssocMap Identifier RegisterValue) :
    CStE D dl l (st.withFramesAndMemory
        [fr.jumpTo blk.id (splitPhis blk.code).2 blk.terminator regs] st.memory)
      (fr.jumpTo blk.id (splitPhis blk.code).2 blk.terminator regs) blk.id blk.terminator.2 cs
      mem ∧
    (fr.jumpTo blk.id (splitPhis blk.code).2 blk.terminator regs).registers = regs := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := hS
  rcases st with ⟨⟩
  rcases fr with ⟨⟩
  exact ⟨⟨rfl, hcs.symm, rfl, rfl, h5, h6, h7, h8, h9, h10, h11⟩, rfl⟩

/-- A register that is not in `Γ`. -/
theorem CtxOkI.insert_fresh {ι : Nat → Nat} {ps : List Param} {ρ : Env}
    {bases : Nat → BitVec 64} {l : Nat} {Γ : Ctx} {regs : AssocMap Identifier RegisterValue}
    (h : CtxOkI ι ps ρ bases l Γ regs) {r : RawId} (hr : look Γ r = none) (v : RegisterValue) :
    CtxOkI ι ps ρ bases l Γ (regs.insert (.local_id r) v) := by
  refine ⟨fun r' a ha => ?_, h.ok⟩
  have hne : r' ≠ r := by rintro rfl; rw [hr] at ha; cases ha
  rw [get?_insert_ne hne]
  exact h.get r' a ha

/-! ## Straight-line shapes -/

/-- **A straight-line instruction** in an environment, the cases of `run_detHaltsE` with a
continuation. -/
theorem base_stepE {D : Definition} {dl : DataLayout} {sp : EWSpec} {bases : Nat → BitVec 64}
    (L : Layout sp bases) {bufs : Nat → Fin 32 → BitVec 32} {args : Nat → BitVec 32}
    {w : Fin 32 → BitVec 32} {l : Fin 32} (hphi : D.phisChoiceFree = true) (hdl : DlFacts dl)
    (hB : SrcBases sp bases) (hw : w l = bufs sp.out l) {v : RegisterValue} {M : MemoryState}
    {s : SInstr} {cs : List CInstr} {Γ Γ' : Ctx} {Δ : Conds} {stored stored' : Stored}
    {st : MachineState} {fr : CallFrame} {cur : BlockId} {term : Terminator}
    (hs : absStep Γ stored s = some (Γ', stored'))
    (hfresh : freshIn Δ (sdst s) = true)
    (hobl : ∀ o ∈ oblOf Γ s, o.holds (laneEnv bufs args l) = true)
    (hout : ∀ k e, stored' = some (k, e) → k = sp.out)
    (hS : CStE D dl l.val st fr cur term (.base s :: cs) (memAtL L bufs args w l stored))
    (hΓ : CtxOkI L.ι sp.params (laneEnv bufs args l) bases l.val Γ fr.registers)
    (hΔ : DOk (laneEnv bufs args l) Δ fr.registers)
    (hwf : Config.WellFormed (.running st))
    (K : ∀ st' fr', CStE D dl l.val st' fr' cur term cs (memAtL L bufs args w l stored') →
      CtxOkI L.ι sp.params (laneEnv bufs args l) bases l.val Γ' fr'.registers →
      DOk (laneEnv bufs args l) Δ fr'.registers → Config.WellFormed (.running st') →
      DetHalts v M (.running st')) :
    DetHalts v M (.running st) := by
  have hphi' : fr.defn.phisChoiceFree = true := by rw [hS.defn]; exact hphi
  have hc : fr.remainingCode = s.enc :: cs.map CInstr.enc := hS.code
  have hfr : ∀ d, sdst s = some d → Δ.lookup d = none := by
    intro d hd; rw [hd] at hfresh; simpa [freshIn] using hfresh
  cases s with
  | wid dst fmf nr site =>
    simp only [absStep, Option.some.injEq, Prod.mk.injEq] at hs
    obtain ⟨rfl, rfl⟩ := hs
    refine detHalts_exec (ncf_wid hS.frames hc hphi') (fun o => by
      rw [exec_widE o hS.frames hc hS.allocas hS.allow (by rw [hS.cfg]; rfl) (by omega)]
      exact ⟨rfl, rfl⟩) hwf fun hwf' => ?_
    exact K _ _ (hS.step _ hS.mem) (by rw [advance_regs]; exact hΓ.cons dst (.val .lane) trivial)
      (by rw [advance_regs]; exact hΔ.insert (hfr dst rfl) _) hwf'
  | ext dst op src =>
    simp only [absStep] at hs
    split at hs
    · rename_i hcnd
      simp only [Option.some.injEq, Prod.mk.injEq] at hs
      obtain ⟨rfl, rfl⟩ := hs
      simp only [Bool.and_eq_true, beq_iff_eq] at hcnd
      obtain ⟨hop, hsrc⟩ := hcnd
      have hiff := Step.conversionOp_leaf_iff hS.frames hc (leaf_reg (hΓ.get src _ hsrc))
        (fun o => conv_ok _ _ _ op hop l.val l.isLt o)
      refine detHalts_next hiff hwf fun hwf' => ?_
      exact K _ _ (hS.step _ hS.mem) (by rw [advance_regs]; exact hΓ.cons dst .idx trivial)
        (by rw [advance_regs]; exact hΔ.insert (hfr dst rfl) _) hwf'
    · cases hs
  | gep dst flags bt p it i =>
    simp only [absStep] at hs
    split at hs
    · rename_i k hp
      split at hs
      · rename_i hcnd
        simp only [Option.some.injEq, Prod.mk.injEq] at hs
        obtain ⟨rfl, rfl⟩ := hs
        simp only [Bool.and_eq_true] at hcnd
        obtain ⟨hty, hidx⟩ := hcnd
        have hk : isPtrAt sp.params k = true := hΓ.ok p _ hp
        have hobj : st.memory.resolveObject? (basePtr (L.ι k) (bases k)) =
            some (bufObj (L.ι k + 1) (bases k)
              (if k = sp.out then bufOf (outAt bufs args w l stored) else bufOf (bufs k))) := by
          rw [hS.mem]; exact L.get _ k hk
        have hgep := fun (wd : Nat) (x : BitVec wd) hcan =>
          gep_val st.dataLayout (by rw [hS.dl]; exact hdl.idx1) bt
            (by rw [hS.dl]; exact gepTy_size hdl hty) st.memory flags (L.ι k) (bases k) l.val _
            wd x hcan l.isLt (hB.fits k hk) hobj rfl rfl
        rcases gepIdx_cases hidx with ⟨rfl, hi⟩ | ⟨rfl, hi⟩
        · refine detHalts_exec (ncf_gep hS.frames hc hphi') (fun o => by
            rw [exec_gep o hS.frames hc (hΓ.get p _ hp) (hΓ.get i _ hi)
              (hgep 64 _ (can64 flags l.val))]
            exact ⟨rfl, rfl⟩) hwf fun hwf' => ?_
          exact K _ _ (hS.step _ hS.mem) (by rw [advance_regs]; exact hΓ.cons dst (.slot k) hk)
            (by rw [advance_regs]; exact hΔ.insert (hfr dst rfl) _) hwf'
        · refine detHalts_exec (ncf_gep hS.frames hc hphi') (fun o => by
            rw [exec_gep o hS.frames hc (hΓ.get p _ hp) (hΓ.get i _ hi)
              (hgep 32 _ (can32 flags l.val l.isLt))]
            exact ⟨rfl, rfl⟩) hwf fun hwf' => ?_
          exact K _ _ (hS.step _ hS.mem) (by rw [advance_regs]; exact hΓ.cons dst (.slot k) hk)
            (by rw [advance_regs]; exact hΔ.insert (hfr dst rfl) _) hwf'
      · cases hs
    · cases hs
  | load dst q nu =>
    simp only [absStep] at hs
    split at hs
    · rename_i k hq
      simp only [Option.some.injEq, Prod.mk.injEq] at hs
      obtain ⟨rfl, rfl⟩ := hs
      have hk : isPtrAt sp.params k = true := hΓ.ok q _ hq
      have hver := verify_slot st.memory (L.ι k) (bases k)
        (if k = sp.out then bufOf (outAt bufs args w l none) else bufOf (bufs k)) l.val false
        (by rw [hS.mem]; exact L.get _ k hk) (by rw [hS.mem]; exact L.inacc _) (hB.align k hk)
        (hB.fits k hk) l.isLt
      refine detHalts_load (rv := .bv 32 (.value (bufs k l))) hS.frames hc
        (leaf_reg (hΓ.get q _ hq)) (by rw [hS.dl, hdl.store32]; exact hver) (fun o => ?_)
        (loadValueChecks_i32 _ _ nu _) hwf fun hwf' => ?_
      · rw [show outAt bufs args w l none = w from rfl, hS.dl, hdl.store32,
          read_atI sp bufs w l hw k]
        exact bytesToValue_int_concrete _ _ _ 32 _ o hdl.bits32 (by decide)
          (getLogicalBit_valBytes hdl _)
      · exact K _ _ (hS.step _ (by rw [hS.mem]; exact bindWildcard_concrete _ _ _))
          (by rw [advance_regs]; exact hΓ.cons dst (.val (.buf k)) trivial)
          (by rw [advance_regs]; exact hΔ.insert (hfr dst rfl) _) hwf'
    · cases hs
  | bin dst op a b =>
    simp only [absStep] at hs
    split at hs
    · rename_i ea eb ha hb
      split at hs
      · rename_i e he
        simp only [Option.some.injEq, Prod.mk.injEq] at hs
        obtain ⟨rfl, rfl⟩ := hs
        have hiff := Step.intBinaryOp_leaf_iff hS.frames hc (absOpnd_leafI hΓ ha)
          (absOpnd_leafI hΓ hb)
        have hbin := bin_ok op ea eb e b (laneEnv bufs args l) he
          (shift_eval hb (laneEnv bufs args l)) (fun hn => by
            have := hobl (.bin op ea eb) (by simp [oblOf, ha, hb, hn])
            simpa [Obl.holds] using this)
        have hlift : liftBinaryPure (LlvmType.int 32).scalarType
            (.bv 32 (.value (ea.eval (laneEnv bufs args l))))
            (.bv 32 (.value (eb.eval (laneEnv bufs args l)))) (evalIntBinaryScalarPure op) =
            .ok (.bv 32 (.value (e.eval (laneEnv bufs args l)))) := hbin
        rw [hlift] at hiff
        refine detHalts_next hiff hwf fun hwf' => ?_
        exact K _ _ (hS.step _ hS.mem) (by rw [advance_regs]; exact hΓ.cons dst (.val e) trivial)
          (by rw [advance_regs]; exact hΔ.insert (hfr dst rfl) _) hwf'
      · cases hs
    · cases hs
  | store iid sv q =>
    simp only [absStep] at hs
    split at hs
    · rename_i k e hq hv
      simp only [Option.some.injEq, Prod.mk.injEq] at hs
      obtain ⟨rfl, rfl⟩ := hs
      have hko := hout k e rfl
      subst hko
      have hk : isPtrAt sp.params sp.out = true := hΓ.ok q _ hq
      have hver := verify_slot st.memory (L.ι sp.out) (bases sp.out)
        (if sp.out = sp.out then bufOf (outAt bufs args w l none) else bufOf (bufs sp.out))
        l.val true (by rw [hS.mem]; exact L.get _ _ hk) (by rw [hS.mem]; exact L.inacc _)
        (hB.align _ hk) (hB.fits _ hk) l.isLt
      refine detHalts_store hS.frames hc (absOpnd_leafI hΓ hv) (leaf_reg (hΓ.get q _ hq))
        (by rw [hS.dl, hdl.store32]; exact hver) hwf fun hwf' => ?_
      refine K _ _ (hS.step _ ?_) (by rw [advance_regs]; exact hΓ)
        (by rw [advance_regs]; exact hΔ) hwf'
      simp only [slotP, bufObj]
      rw [hS.mem, bindWildcard_concrete, hS.dl, valueToBytes_i32 hdl, L.write]
      apply congrArg L.M
      funext j
      by_cases hj : j = sp.out
      · subst hj; simp only [ite_true, outAt]; exact wr_bufOf w l _
      · simp only [hj, ite_false]
    · cases hs
  | mm dst k fmf a b nr site =>
    simp only [absStep] at hs
    split at hs
    · rename_i ea eb ha hb
      simp only [Option.some.injEq, Prod.mk.injEq] at hs
      obtain ⟨rfl, rfl⟩ := hs
      have hal : st.allowLibcallsFor (.name k.name) = true :=
        hS.lib _ (by cases k <;> simp [libNames, MM.name])
      refine detHalts_exec (ncf_mm hS.frames hc hphi') (fun o => by
        rw [exec_mmL o hS.frames hc hS.allocas hal
          (fun _ _ _ => absOpnd_leafI hΓ ha) (fun _ _ _ => absOpnd_leafI hΓ hb)]
        exact ⟨rfl, rfl⟩) hwf fun hwf' => ?_
      exact K _ _ (hS.step _ hS.mem)
        (by rw [advance_regs]; exact hΓ.cons dst (.val (.ac k.op ea eb)) trivial)
        (by rw [advance_regs]; exact hΔ.insert (hfr dst rfl) _) hwf'
    · cases hs
  | abs dst fmf a p nr site =>
    simp only [absStep] at hs
    split at hs
    · rename_i ea ha
      simp only [Option.some.injEq, Prod.mk.injEq] at hs
      obtain ⟨rfl, rfl⟩ := hs
      have hal : st.allowLibcallsFor absName = true := hS.lib _ (by simp [libNames])
      have hx : p = true → ea.eval (laneEnv bufs args l) ≠ BitVec.intMin 32 := by
        intro hp
        have := hobl (.notMin ea) (by simp [oblOf, ha, hp])
        simpa [Obl.holds] using this
      refine detHalts_exec (ncf_abs hS.frames hc hphi') (fun o => by
        rw [exec_absL o hS.frames hc hS.allocas hal (fun _ _ _ => absOpnd_leafI hΓ ha) hx]
        exact ⟨rfl, rfl⟩) hwf fun hwf' => ?_
      exact K _ _ (hS.step _ hS.mem)
        (by rw [advance_regs]; exact hΓ.cons dst (.val (absE ea)) trivial)
        (by rw [advance_regs]; exact hΔ.insert (hfr dst rfl) _) hwf'
    · cases hs

/-! ## `icmp` and `select` -/

/-- **`%dst = icmp [samesign] p i32 a, b`** in an environment. -/
theorem icmp_stepE {D : Definition} {dl : DataLayout} {ι : Nat → Nat} {ps : List Param}
    {bases : Nat → BitVec 64} {bufs : Nat → Fin 32 → BitVec 32} {args : Nat → BitVec 32}
    {l : Fin 32} {v : RegisterValue} {M mem : MemoryState} {dst : RawId} {ss : Bool}
    {p : ICmpPred} {a b : Opnd} {ea eb : LExpr} {cs : List CInstr} {Γ : Ctx} {Δ : Conds}
    {st : MachineState} {fr : CallFrame} {cur : BlockId} {term : Terminator}
    (ha : absOpnd Γ a = some ea) (hb : absOpnd Γ b = some eb) (hfr : look Γ dst = none)
    (hss : (!ss || (nonneg ea && nonneg eb)) = true)
    (hS : CStE D dl l.val st fr cur term (.icmp dst ss p a b :: cs) mem)
    (hΓ : CtxOkI ι ps (laneEnv bufs args l) bases l.val Γ fr.registers)
    (hΔ : DOk (laneEnv bufs args l) Δ fr.registers)
    (hwf : Config.WellFormed (.running st))
    (K : ∀ st' fr', CStE D dl l.val st' fr' cur term cs mem →
      CtxOkI ι ps (laneEnv bufs args l) bases l.val Γ fr'.registers →
      DOk (laneEnv bufs args l) ((dst, .cmp (cmpOf p) ea eb) :: Δ) fr'.registers →
      Config.WellFormed (.running st') → DetHalts v M (.running st')) :
    DetHalts v M (.running st) := by
  have hc : fr.remainingCode = (.id dst, .icmp ss p (.int 32) a.exp b.exp) :: cs.map CInstr.enc :=
    hS.code
  have hiff := Step.icmp_leaf_iff hS.frames hc (absOpnd_leafI hΓ ha) (absOpnd_leafI hΓ hb)
  have hm : (!ss || (!(ea.eval (laneEnv bufs args l)).msb && !(eb.eval (laneEnv bufs args l)).msb))
      = true := by
    cases ss
    · rfl
    · simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true] at hss
      simp [nonneg_msb hss.1 _ (laneEnv_lane_lt bufs args l),
        nonneg_msb hss.2 _ (laneEnv_lane_lt bufs args l)]
  rw [icmp_ok _ ss p _ _ hm] at hiff
  refine detHalts_next hiff hwf fun hwf' => ?_
  exact K _ _ (hS.step _ hS.mem) (by rw [advance_regs]; exact hΓ.insert_fresh hfr _)
    (by rw [advance_regs]; exact hΔ.cons dst _) hwf'

/-- **`%dst = select i1 %c, i32 a, i32 b`** in an environment. -/
theorem sel_stepE {D : Definition} {dl : DataLayout} {ι : Nat → Nat} {ps : List Param}
    {bases : Nat → BitVec 64} {bufs : Nat → Fin 32 → BitVec 32} {args : Nat → BitVec 32}
    {l : Fin 32} {v : RegisterValue} {M mem : MemoryState} {dst c : RawId} {a b : Opnd}
    {bc : BExpr} {ea eb : LExpr} {cs : List CInstr} {Γ : Ctx} {Δ : Conds} {st : MachineState}
    {fr : CallFrame} {cur : BlockId} {term : Terminator}
    (hcnd : Δ.lookup c = some bc) (ha : absOpnd Γ a = some ea) (hb : absOpnd Γ b = some eb)
    (hfr : Δ.lookup dst = none)
    (hS : CStE D dl l.val st fr cur term (.sel dst c a b :: cs) mem)
    (hΓ : CtxOkI ι ps (laneEnv bufs args l) bases l.val Γ fr.registers)
    (hΔ : DOk (laneEnv bufs args l) Δ fr.registers)
    (hwf : Config.WellFormed (.running st))
    (K : ∀ st' fr', CStE D dl l.val st' fr' cur term cs mem →
      CtxOkI ι ps (laneEnv bufs args l) bases l.val
        ((dst, .val (if bc.eval (laneEnv bufs args l) then ea else eb)) :: Γ) fr'.registers →
      DOk (laneEnv bufs args l) Δ fr'.registers →
      Config.WellFormed (.running st') → DetHalts v M (.running st')) :
    DetHalts v M (.running st) := by
  have hc : fr.remainingCode = (.id dst, .select {} (.int 1) (.identifier (.local_id c)) (.int 32)
      a.exp b.exp) :: cs.map CInstr.enc := hS.code
  have hiff := Step.select_leaf_iff hS.frames hc (leaf_reg (hΔ c bc hcnd)) (absOpnd_leafI hΓ ha)
    (absOpnd_leafI hΓ hb)
  have hsel : evalSelectPure (.bv 1 (.value (BitVec.ofBool (bc.eval (laneEnv bufs args l)))))
      (.bv 32 (.value (ea.eval (laneEnv bufs args l))))
      (.bv 32 (.value (eb.eval (laneEnv bufs args l)))) =
      .ok (concI ι (laneEnv bufs args l) bases l.val
        (AVal.val (if bc.eval (laneEnv bufs args l) then ea else eb))) := by
    rw [select_ok]; cases bc.eval (laneEnv bufs args l) <;> rfl
  rw [hsel] at hiff
  refine detHalts_next hiff hwf fun hwf' => ?_
  exact K _ _ (hS.step _ hS.mem) (by rw [advance_regs]; exact hΓ.cons dst _ trivial)
    (by rw [advance_regs]; exact hΔ.insert hfr _) hwf'

/-! ## Phis -/

theorem phiUps_soundI {ι : Nat → Nat} {ps : List Param} {ρ : Env} {bases : Nat → BitVec 64}
    {l : Nat} {Γ : Ctx} {Δ : Conds} {pred : BlockId} {regs : AssocMap Identifier RegisterValue}
    (hΓ : CtxOkI ι ps ρ bases l Γ regs) {dl : DataLayout} {cfg : SemanticsConfig}
    {mem : MemoryState} :
    ∀ (phis : Code) (ups : List (RawId × LExpr)), phiUps Γ Δ pred phis = some ups →
      (∀ res, EvalPhis dl cfg regs pred mem phis res ↔ res = .ok (upsConc ρ bases l ups, mem)) ∧
      ∀ u ∈ ups, Δ.lookup u.1 = none
  | [], ups, h => by
    simp only [phiUps, Option.some.injEq] at h
    subst h
    exact ⟨fun res => EvalPhis.nil_iff, by simp⟩
  | x :: rest, ups, h => by
    simp only [phiUps] at h
    split at h
    · rename_i rid incs hx
      have hx' := decodePhi_sound hx
      subst hx'
      split at h
      · rename_i hfr
        split at h
        · rename_i ie b hfind
          split at h
          · rename_i o ho
            split at h
            · rename_i e ups' he hrest
              simp only [Option.some.injEq] at h
              subst h
              obtain ⟨ih1, ih2⟩ := phiUps_soundI hΓ rest ups' hrest
              refine ⟨fun res => ?_, ?_⟩
              · have hl := absOpnd_leafI (dl := dl) (cfg := cfg) (mem := mem) hΓ he
                rw [decodeOpnd_sound ho] at hl
                exact EvalPhis.cons_leaf_iff hfind hl ih1 res
              · intro u hu
                rcases List.mem_cons.1 hu with rfl | hu
                · simpa using hfr
                · exact ih2 u hu
            · cases h
          · cases h
        · cases h
      · cases h
    · cases h

theorem pushUps_okI {ι : Nat → Nat} {ps : List Param} {ρ : Env} {bases : Nat → BitVec 64}
    {l : Nat} :
    ∀ (ups : List (RawId × LExpr)) (Γ : Ctx) (regs : AssocMap Identifier RegisterValue),
      CtxOkI ι ps ρ bases l Γ regs →
      CtxOkI ι ps ρ bases l (pushUps Γ ups) (commitPhiUpdates regs (upsConc ρ bases l ups))
  | [], _, _, h => h
  | (r, e) :: ups, _, _, h => pushUps_okI ups _ _ (h.cons r (.val e) trivial)

/-! ## The paths -/

section Paths

variable {D : Definition} {dl : DataLayout} {sp : EWSpec} {bases : Nat → BitVec 64}
  {L : Layout sp bases} {bufs : Nat → Fin 32 → BitVec 32} {args : Nat → BitVec 32}
  {w : Fin 32 → BitVec 32} {l : Fin 32}

/-- The final memory of a work-item that stores `x`, in the layout `L`. -/
abbrev memFinL (L : Layout sp bases) (bufs : Nat → Fin 32 → BitVec 32) (w : Fin 32 → BitVec 32)
    (l : Fin 32) (x : BitVec 32) : MemoryState :=
  memL L bufs (bufOf (setW w l x))

/-- **The continuation at a jump** in an environment (`JumpOk` for `CStE`, `CtxOkI L.ι`,
`memAtL L`). -/
def JumpOkE (D : Definition) (dl : DataLayout) (sp : EWSpec) (bases : Nat → BitVec 64)
    (L : Layout sp bases) (bufs : Nat → Fin 32 → BitVec 32) (args : Nat → BitVec 32)
    (w : Fin 32 → BitVec 32) (l : Fin 32) (J : Jump) : Prop :=
  ∀ pred dest Γ Δ stored v, J pred dest Γ Δ stored = some (sp.out, v) →
  ∀ st fr term, CStE D dl l.val st fr pred term [] (memAtL L bufs args w l stored) →
    CtxOkI L.ι sp.params (laneEnv bufs args l) bases l.val Γ fr.registers →
    DOk (laneEnv bufs args l) Δ fr.registers →
    ∃ blk ups, D.findBlock? dest = some blk ∧
      (∀ res, EvalPhis st.dataLayout st.config fr.registers fr.curBlock st.memory
        (splitPhis blk.code).1 res ↔ res = .ok (ups, st.memory)) ∧
      (Config.WellFormed (.running (st.withFramesAndMemory
          [fr.jumpTo blk.id (splitPhis blk.code).2 blk.terminator
            (commitPhiUpdates fr.registers ups)] st.memory)) →
        DetHalts .void (memFinL L bufs w l (v.eval (laneEnv bufs args l)))
          (.running (st.withFramesAndMemory
            [fr.jumpTo blk.id (splitPhis blk.code).2 blk.terminator
              (commitPhiUpdates fr.registers ups)] st.memory)))

/-- **A terminator** in an environment. -/
theorem term_okE (hnr : D.prototype.isNoReturn = false) (hret : D.retType? = some .void)
    {J : Jump} (hJ : JumpOkE D dl sp bases L bufs args w l J) {cur : BlockId} {term : Terminator}
    {Γ : Ctx} {Δ : Conds} {stored : Stored} {st : MachineState} {fr : CallFrame} {v : CExpr}
    (h : runTerm J cur term Γ Δ stored = some (sp.out, v))
    (hS : CStE D dl l.val st fr cur term [] (memAtL L bufs args w l stored))
    (hΓ : CtxOkI L.ι sp.params (laneEnv bufs args l) bases l.val Γ fr.registers)
    (hΔ : DOk (laneEnv bufs args l) Δ fr.registers)
    (hwf : Config.WellFormed (.running st)) :
    DetHalts .void (memFinL L bufs w l (v.eval (laneEnv bufs args l))) (.running st) := by
  have hc : fr.remainingCode = [] := hS.code
  unfold runTerm at h
  split at h
  · rename_i k e
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    have hiff := Step.retVoid_top_iff (tid := fr.terminator.1) hS.frames hc
      (by rw [hS.defn]; exact hret) (term_eq hS.term) (hnr := by rw [hS.defn]; exact hnr)
    refine detHalts_next hiff hwf fun _ => ?_
    rw [hS.allocas, freeAllocaList, hS.mem]
    exact .halted
  · rename_i dest
    obtain ⟨blk, ups, hfind, hphis, hK⟩ := hJ _ _ _ _ _ _ h st fr _ hS hΓ hΔ
    have hiff := Step.br_det_iff hS.frames hc (term_eq hS.term) (by rw [hS.defn]; exact hfind) rfl
      (by rw [hS.cur] at hphis ⊢; exact hphis)
    exact detHalts_next hiff hwf hK
  · rename_i c t f
    split at h
    · rename_i bc hbc
      split at h
      · rename_i hd
        have hcond := leaf_reg (dl := st.dataLayout) (cfg := st.config) (mem := st.memory)
          (ty := .i1) (hΔ c bc hbc)
        rw [BExpr.decide?_sound hd] at hcond
        obtain ⟨blk, ups, hfind, hphis, hK⟩ := hJ _ _ _ _ _ _ h st fr _ hS hΓ hΔ
        have hiff := Step.condBr_val_det_iff hS.frames hc (term_eq hS.term) hcond
          (by rw [hS.defn]; exact hfind) rfl (by rw [hS.cur] at hphis ⊢; exact hphis)
        exact detHalts_next hiff hwf hK
      · rename_i hd
        have hcond := leaf_reg (dl := st.dataLayout) (cfg := st.config) (mem := st.memory)
          (ty := .i1) (hΔ c bc hbc)
        rw [BExpr.decide?_sound hd] at hcond
        obtain ⟨blk, ups, hfind, hphis, hK⟩ := hJ _ _ _ _ _ _ h st fr _ hS hΓ hΔ
        have hiff := Step.condBr_val_det_iff hS.frames hc (term_eq hS.term) hcond
          (by rw [hS.defn]; exact hfind) rfl (by rw [hS.cur] at hphis ⊢; exact hphis)
        exact detHalts_next hiff hwf hK
      obtain ⟨v₁, v₂, h₁, h₂, rfl⟩ := joinRes_some h
      rw [CExpr.eval_mkIte]
      have hcond := leaf_reg (dl := st.dataLayout) (cfg := st.config) (mem := st.memory)
        (ty := .i1) (hΔ c bc hbc)
      cases hb : bc.eval (laneEnv bufs args l)
      · obtain ⟨blk, ups, hfind, hphis, hK⟩ := hJ _ _ _ _ _ _ h₂ st fr _ hS hΓ hΔ
        rw [hb] at hcond
        have hiff := Step.condBr_val_det_iff hS.frames hc (term_eq hS.term) hcond
          (by rw [hS.defn]; exact hfind) rfl (by rw [hS.cur] at hphis ⊢; exact hphis)
        exact detHalts_next hiff hwf hK
      · obtain ⟨blk, ups, hfind, hphis, hK⟩ := hJ _ _ _ _ _ _ h₁ st fr _ hS hΓ hΔ
        rw [hb] at hcond
        have hiff := Step.condBr_val_det_iff hS.frames hc (term_eq hS.term) hcond
          (by rw [hS.defn]; exact hfind) rfl (by rw [hS.cur] at hphis ⊢; exact hphis)
        exact detHalts_next hiff hwf hK
    · cases h
  · cases h

/-- **The paths from a point of a block**, in an environment. -/
theorem code_okE (hphi : D.phisChoiceFree = true) (hnr : D.prototype.isNoReturn = false)
    (hret : D.retType? = some .void) (hdl : DlFacts dl) (hB : SrcBases sp bases)
    (hw : w l = bufs sp.out l) {J : Jump} (hJ : JumpOkE D dl sp bases L bufs args w l J)
    (hJk : KOk J) {cur : BlockId} {term : Terminator} :
    ∀ (cs : List CInstr) (Γ : Ctx) (Δ : Conds) (stored : Stored) (st : MachineState)
      (fr : CallFrame) (v : CExpr),
      runCode J cur term cs Γ Δ stored = some (sp.out, v) →
      CStE D dl l.val st fr cur term cs (memAtL L bufs args w l stored) →
      CtxOkI L.ι sp.params (laneEnv bufs args l) bases l.val Γ fr.registers →
      DOk (laneEnv bufs args l) Δ fr.registers →
      Config.WellFormed (.running st) →
      DetHalts .void (memFinL L bufs w l (v.eval (laneEnv bufs args l))) (.running st)
  | [], _, _, _, _, _, _, h, hS, hΓ, hΔ, hwf => term_okE hnr hret hJ h hS hΓ hΔ hwf
  | .base s :: cs, Γ, Δ, stored, st, fr, v, h, hS, hΓ, hΔ, hwf => by
    simp only [CFG.runCode] at h
    split at h
    · rename_i hfo
      simp only [Bool.and_eq_true, List.all_eq_true] at hfo
      split at h
      · rename_i Γ' st' hs
        refine base_stepE L hphi hdl hB hw hs hfo.1
          (fun o ho => Obl.holds_of_groundOk (hfo.2 o ho) _) (fun k e he => ?_) hS hΓ hΔ hwf
          (fun st'' fr'' hS' hΓ' hΔ' hwf' =>
            code_okE hphi hnr hret hdl hB hw hJ hJk cs Γ' Δ st' st'' fr'' v h hS' hΓ' hΔ' hwf')
        subst he
        exact (runCode_k hJk cs _ _ _ _ _ h).symm
      · cases h
    · cases h
  | .icmp dst ss p a b :: cs, Γ, Δ, stored, st, fr, v, h, hS, hΓ, hΔ, hwf => by
    simp only [CFG.runCode] at h
    split at h
    · rename_i ea eb ha hb
      split at h
      · rename_i hc
        simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at hc
        exact icmp_stepE ha hb hc.1 hc.2 hS hΓ hΔ hwf (fun st' fr' hS' hΓ' hΔ' hwf' =>
          code_okE hphi hnr hret hdl hB hw hJ hJk cs Γ _ stored st' fr' v h hS' hΓ' hΔ' hwf')
      · cases h
    · cases h
  | .sel dst c a b :: cs, Γ, Δ, stored, st, fr, v, h, hS, hΓ, hΔ, hwf => by
    simp only [CFG.runCode] at h
    split at h
    · rename_i bc ea eb hbc ha hb
      split at h
      · rename_i hfr
        simp only [Option.isNone_iff_eq_none] at hfr
        obtain ⟨v₁, v₂, h₁, h₂, rfl⟩ := joinRes_some h
        rw [CExpr.eval_mkIte]
        refine sel_stepE hbc ha hb hfr hS hΓ hΔ hwf (fun st' fr' hS' hΓ' hΔ' hwf' => ?_)
        cases hcv : bc.eval (laneEnv bufs args l)
        · simp only [hcv, Bool.false_eq_true, ite_false] at hΓ' ⊢
          exact code_okE hphi hnr hret hdl hB hw hJ hJk cs _ Δ stored st' fr' v₂ h₂ hS' hΓ' hΔ'
            hwf'
        · simp only [hcv, ite_true] at hΓ' ⊢
          exact code_okE hphi hnr hret hdl hB hw hJ hJk cs _ Δ stored st' fr' v₁ h₁ hS' hΓ' hΔ'
            hwf'
      · cases h
    · cases h

/-- **The jumps with fuel `n`**, in an environment. -/
theorem walk_okE (hphi : D.phisChoiceFree = true) (hnr : D.prototype.isNoReturn = false)
    (hret : D.retType? = some .void) (hdl : DlFacts dl) (hB : SrcBases sp bases)
    (hw : w l = bufs sp.out l) : ∀ n, JumpOkE D dl sp bases L bufs args w l (walk D n)
  | 0 => by
    intro pred dest Γ Δ stored v h
    simp [walk] at h
  | n + 1 => by
    intro pred dest Γ Δ stored v h st fr term hS hΓ hΔ
    simp only [walk] at h
    split at h
    · rename_i blk hfind
      split at h
      · rename_i ups cs hups hcs
        obtain ⟨hphis, hfr⟩ := phiUps_soundI (dl := st.dataLayout) (cfg := st.config)
          (mem := st.memory) hΓ _ ups hups
        refine ⟨blk, upsConc (laneEnv bufs args l) bases l.val ups, hfind, ?_, fun hwf => ?_⟩
        · rw [hS.cur]; exact hphis
        · obtain ⟨hS', hregs⟩ := hS.jump blk (decodeAllC_sound hcs)
            (commitPhiUpdates fr.registers (upsConc (laneEnv bufs args l) bases l.val ups))
          exact code_okE hphi hnr hret hdl hB hw (walk_okE hphi hnr hret hdl hB hw n) (walk_k D n)
            cs _ Δ stored _ _ v h hS' (by rw [hregs]; exact pushUps_okI ups Γ _ hΓ)
            (by rw [hregs]; exact commit_DOk ups _ hΔ hfr) hwf
      · cases h
    · cases h

end Paths

/-! ## The entry frame, in an environment -/

/-- **The entry frame** of the call of work-item `l` with the tables `fns`, `decls` and the
layout `L`. -/
theorem cf_entryE {D : Definition} {dl : DataLayout} {sp : EWSpec} {argTys : List LlvmType}
    {blk : Block} {rest : List Block} {cs : List CInstr}
    (hA : Analyzed D dl sp) (hty : D.prototype.type = .function .void argTys false)
    (hbl : D.blocks = blk :: rest) (hps : paramsOf argTys = some sp.params)
    (hcs : decodeAllC blk.code = some cs) (hlen : D.args.length = sp.params.length)
    {bases : Nat → BitVec 64} (L : Layout sp bases) (hB : SrcBases sp bases)
    {fns : AssocMap FunctionId Definition} {decls : AssocMap FunctionId Declaration}
    (henv : envAllow fns decls = true)
    (bufs : Nat → Fin 32 → BitVec 32) (args : Nat → BitVec 32) (b : Array MemByte) (l : Fin 32) :
    ∃ st fr, callE fns decls L D dl bufs args b l.val = .running st ∧
      CStE D dl l.val st fr blk.id blk.terminator.2 cs (memL L bufs b) ∧
      CtxOkI L.ι sp.params (laneEnv bufs args l) bases l.val (initCtx 0 D.args sp.params [])
        fr.registers := by
  have hfine : ∀ k, isPtrAt sp.params k = true →
      ArgFine dl (memL L bufs b) (.ptr 1 (.value (basePtr (L.ι k) (bases k)))) := by
    intro k hk
    have h0 : (bases k).toNat ≠ 0 := fun h =>
      hB.nonnull k hk (BitVec.eq_of_toNat_eq (by simpa using h))
    refine Or.inr ⟨_, rfl, ?_, hB.align k hk, _, L.get _ k hk, rfl, ?_, rfl, rfl⟩
    · have hn := (DlFacts.of hA.dl).null1
      simp only [DataLayout.getNullPtrValue] at hn
      simp [Pointer.isNull, basePtr, DataLayout.getNullPtrValue, hn, h0]
    · simp [MemoryState.isInaccessible, L.inacc]
  obtain ⟨regs, hgo, hctx⟩ := bind_goI L.ι dl (memL L bufs b) D.prototype.argAttrs hA.attrs
    sp.params bases bufs args l hfine argTys 0 D.args ∅ [] (by simpa using hps)
    (by simpa using hlen) (CtxOkI.nil _ _ _ _ _ _)
  simp only [List.drop_zero] at hgo hctx
  have hlt := paramsOf_length hps
  have hal := argValsI_length L.ι bases args 0 sp.params
  simp only [envAllow, Bool.and_eq_true, List.all_eq_true] at henv
  have hwid : (MachineState.mk [] (memL L bufs b) (laneCfg l.val) dl fns decls {} []).allowLibcallsFor
      widName = true := henv.2
  have hlib : ∀ f ∈ libNames,
      (MachineState.mk [] (memL L bufs b) (laneCfg l.val) dl fns decls {} []).allowLibcallsFor f =
        true := henv.1
  refine ⟨MachineState.mk [⟨D, blk.id, blk.code, blk.terminator, regs, [], none⟩]
      (memL L bufs b) (laneCfg l.val) dl fns decls {} [],
    ⟨D, blk.id, blk.code, blk.terminator, regs, [], none⟩, ?_,
    ⟨rfl, ?_, rfl, rfl, rfl, rfl, hwid, hlib, rfl, rfl, rfl⟩, hctx⟩
  · simp only [callE, initCallConfig, mkEntryFrameWithMem,
      Definition.atVScale_of_hasScalable_false hA.scal, mkEntryFrame, hty, hbl, bindFrameArgs,
      hlt, hal, hlen, bne_self_eq_false, Bool.false_or, Bool.false_eq_true, ite_false, hgo,
      splitPhis_decodedC hcs, List.isEmpty_nil, Bool.not_true, applyByValCopies]
    rw [ite_eq_right]
    intro hb
    · simp only [List.any_eq_true] at hb
      obtain ⟨as, has, a, ha, hab⟩ := hb
      have := List.all_eq_true.1 (List.all_eq_true.1 hA.attrs as has) a ha
      cases a <;> simp_all [attrOk]
  · exact (decodeAllC_sound hcs).symm

/-! ## One work-item in any environment -/

/-- **One work-item of a kernel with control flow, in any environment.** With tables where the
intrinsics are the semantics' intrinsics (`envAllow`) and any layout of the buffers
(well-formed memory), the call of work-item `l` halts and leaves word `l` of `out` set to
`cfOutWords sp bufs args l`. -/
theorem cf_lane_detHaltsE {D : Definition} {dl : DataLayout} {sp : CFSpec}
    (h : cfSrcAnalyze D dl = some sp) {bases : Nat → BitVec 64} (hB : SrcBases sp.toEW bases)
    (L : Layout sp.toEW bases) (hLwf : ∀ bytes, (L.M bytes).WellFormed)
    {fns : AssocMap FunctionId Definition} {decls : AssocMap FunctionId Declaration}
    (henv : envAllow fns decls = true)
    (bufs : Nat → Fin 32 → BitVec 32) (args : Nat → BitVec 32) (w : Fin 32 → BitVec 32)
    (l : Fin 32) (hw : w l = bufs sp.out l) :
    DetHalts .void (memL L bufs (bufOf (setW w l (cfOutWords sp bufs args l))))
      (callE fns decls L D dl bufs args (bufOf w) l.val) := by
  obtain ⟨hA, argTys, blk, cs, hS⟩ := cf_analyzed h
  obtain ⟨rest, hbl⟩ := hS.blocks
  obtain ⟨st, fr, hc, hL, hctx⟩ :=
    cf_entryE hA hS.type hbl hS.params hS.code hS.len L hB henv bufs args (bufOf w) l
  have hwf : Config.WellFormed (.running st) := by
    show MemoryState.WellFormed st.memory
    rw [hL.mem]
    exact hLwf _
  rw [hc]
  exact code_okE (args := args) hA.phi hA.nr (retType_void hS.type) (DlFacts.of hA.dl) hB hw
    (walk_okE hA.phi hA.nr (retType_void hS.type) (DlFacts.of hA.dl) hB hw _) (walk_k D _) cs _ []
    none st fr sp.val hS.run hL hctx (DOk.nil _ _) hwf

/-! ## The kernel in any environment -/

theorem cf_seqRunE_of {D : Definition} {dl : DataLayout} {sp : CFSpec}
    (h : cfSrcAnalyze D dl = some sp) {bases : Nat → BitVec 64} (hB : SrcBases sp.toEW bases)
    (L : Layout sp.toEW bases) (hLwf : ∀ bytes, (L.M bytes).WellFormed)
    {fns : AssocMap FunctionId Definition} {decls : AssocMap FunctionId Declaration}
    (henv : envAllow fns decls = true) (bufs : Nat → Fin 32 → BitVec 32) (args : Nat → BitVec 32) :
    ∀ (is : List Nat) (w : Fin 32 → BitVec 32), (∀ i ∈ is, i < 32) → is.Nodup →
      (∀ j : Fin 32, j.val ∈ is → w j = bufs sp.out j) →
      SeqRunE fns decls D dl L bufs args is (bufOf w)
        (bufOf (fun j => if j.val ∈ is then cfOutWords sp bufs args j else w j))
  | [], w, _, _, _ => by
    have h0 : SeqRunE fns decls D dl L bufs args [] (bufOf w) (bufOf w) := SeqRunE.nil _
    simpa using h0
  | i :: is, w, hlt, hnd, hw => by
    have hi : i < 32 := hlt i List.mem_cons_self
    have hnd' := List.nodup_cons.1 hnd
    have hl := cf_lane_detHaltsE h hB L hLwf henv bufs args w ⟨i, hi⟩ (hw _ List.mem_cons_self)
    have ih := cf_seqRunE_of h hB L hLwf henv bufs args is
      (setW w ⟨i, hi⟩ (cfOutWords sp bufs args ⟨i, hi⟩))
      (fun j hj => hlt j (List.mem_cons_of_mem _ hj)) hnd'.2 (fun j hj => by
        have hne : j ≠ ⟨i, hi⟩ := fun he => hnd'.1 (by subst he; exact hj)
        simp only [setW, hne, ite_false]
        exact hw j (List.mem_cons_of_mem _ hj))
    have heq : (fun j : Fin 32 => if j.val ∈ is then cfOutWords sp bufs args j
        else setW w ⟨i, hi⟩ (cfOutWords sp bufs args ⟨i, hi⟩) j) =
        (fun j : Fin 32 => if j.val ∈ i :: is then cfOutWords sp bufs args j else w j) := by
      funext j
      by_cases hj : j.val ∈ is
      · simp [hj]
      · by_cases hji : j = ⟨i, hi⟩
        · subst hji; simp [setW]
        · have : j.val ≠ i := fun he => hji (Fin.ext he)
          simp [hj, setW, hji, this]
    rw [heq] at ih
    exact .cons hl ih

/-- **The source semantics of a kernel with control flow in the full module.** For the tables of
a module that `envOk` accepts and the full module's layouts `Lf` (well-formed memory): for every
input of the contract, the 32 work-items in any order, each call its only behaviour, end with
`out = bufOf (cfOutWords sp bufs args)` (`SeqRunE`). -/
theorem cf_full_seqRun {D : Definition} {dl : DataLayout} {sp : CFSpec}
    (h : cfSrcAnalyze D dl = some sp) {fns : AssocMap FunctionId Definition}
    {decls : AssocMap FunctionId Declaration} (henv : envOk fns decls = true)
    (Lf : (bases : Nat → BitVec 64) → Layout sp.toEW bases)
    (hLwf : ∀ bases, SrcBases sp.toEW bases → ∀ bytes, ((Lf bases).M bytes).WellFormed) :
    ∀ bases, SrcBases sp.toEW bases → ∀ (bufs : Nat → Fin 32 → BitVec 32) (args : Nat → BitVec 32)
      (order : List Nat), order.Perm (List.range 32) →
      SeqRunE fns decls D dl (Lf bases) bufs args order (bufOf (bufs sp.out))
        (bufOf (cfOutWords sp bufs args)) := by
  intro bases hB bufs args order hperm
  have hr := cf_seqRunE_of h hB (Lf bases) (hLwf bases hB) (envAllow_of_envOk henv) bufs args
    order (bufs sp.out) (fun i hi => List.mem_range.1 (hperm.subset hi))
    (hperm.nodup_iff.2 List.nodup_range) (fun _ _ => rfl)
  have heq : (fun j : Fin 32 => if j.val ∈ order then cfOutWords sp bufs args j
      else bufs sp.out j) = cfOutWords sp bufs args := by
    funext j
    rw [ite_eq_left (hperm.mem_iff.2 (List.mem_range.2 j.isLt))]
  rw [heq] at hr
  exact hr

/-! ## The full call and the projected call -/

/-- The bytes of `out` after the work-item, for a kernel with control flow. -/
def cfLaneOut (sp : CFSpec) (i : LaneIn) : Array MemByte :=
  bufOf (setW i.w i.l (cfOutWords sp i.bufs i.args i.l))

theorem cf_out_ptr {D : Definition} {dl : DataLayout} {sp : CFSpec}
    (h : cfSrcAnalyze D dl = some sp) : isPtrAt sp.toEW.params sp.toEW.out = true := by
  obtain ⟨_, _, _, _, hS⟩ := cf_analyzed h
  have := hS.wf
  simp only [CFSpec.wf, Bool.and_eq_true] at this
  exact this.1

/-- In any environment, the results of the call are exactly `done (some (cfLaneOut sp i))`. -/
theorem cf_callE_results {D : Definition} {dl : DataLayout} {sp : CFSpec}
    (h : cfSrcAnalyze D dl = some sp) {i : LaneIn} (hi : i.ok sp.toEW) (L : Layout sp.toEW i.bases)
    (hLwf : ∀ bytes, (L.M bytes).WellFormed) {fns : AssocMap FunctionId Definition}
    {decls : AssocMap FunctionId Declaration} (henv : envAllow fns decls = true)
    (r : Result (Option (Array MemByte))) :
    runResult llvmRel isHalted (outObs L) (callE fns decls L D dl i.bufs i.args (bufOf i.w) i.l.val) r
      ↔ r = .done (some (cfLaneOut sp i)) := by
  have hd := cf_lane_detHaltsE h hi.1 L hLwf henv i.bufs i.args i.w i.l hi.2
  obtain ⟨n, hp'⟩ := detPath_isHalted hd
  rw [hp'.runResult_iff, outObs_memL L (cf_out_ptr h)]
  exact Iff.rfl

/-- **Projection theorem for kernels with control flow.** For tables of the full module that
`envOk` accepts and the full module's layouts `Lf` (well-formed memory): on every input of the
contract the full call and the projected call `laneCall` have the same results. -/
theorem cf_projection_refines_full {D : Definition} {dl : DataLayout} {sp : CFSpec}
    (h : cfSrcAnalyze D dl = some sp) {fns : AssocMap FunctionId Definition}
    {decls : AssocMap FunctionId Declaration} (henv : envOk fns decls = true)
    (Lf : (bases : Nat → BitVec 64) → Layout sp.toEW bases)
    (hLwf : ∀ bases, SrcBases sp.toEW bases → ∀ bytes, ((Lf bases).M bytes).WellFormed) :
    Equiv (LaneIn.ok sp.toEW) (fullBeh fns decls D dl sp.toEW Lf) (projBeh D dl sp.toEW) := by
  have key : ∀ i, i.ok sp.toEW → ∀ r,
      fullBeh fns decls D dl sp.toEW Lf i r ↔ projBeh D dl sp.toEW i r := by
    intro i hi r
    simp only [fullBeh, projBeh, laneCall_eq]
    rw [cf_callE_results h hi _ (hLwf _ hi.1) (envAllow_of_envOk henv),
      cf_callE_results h hi _ (memOf_wf hi.1 (cf_out_ptr h)) envAllow_empty]
  exact ⟨fun i hi o ho => (key i hi o).2 ho, fun i hi o ho => (key i hi o).1 ho⟩

end RjLLVM.LLVM.Projection
