-- SPDX-License-Identifier: MIT
import RjLLVM.Gen.CFG.Source.Analyze
import RjLLVM.Gen.Source.Lane

/-!
# One instruction of a path

The state of a work-item at a point of a path (`CSt`): the only frame runs the decoded
instructions `cs` of block `cur`, then the terminator `term`. The registers agree with the
abstract registers: `CtxOk` (`RjLLVM.Gen.Source.Lane`) for `Γ`, `DOk` for the `i1` registers
`Δ`.

Each lemma takes one instruction: from a state at `c :: cs` and a continuation for the states at
`cs` (`K`), it gives the run from the state at `c :: cs`. The straight-line shapes (`base_step`)
use the step rules of the straight-line class (the cases of `run_detHalts`); `icmp_step` and
`sel_step` are new. `sel_step` gives the continuation of the alternative that the lane takes.
-/

set_option linter.unusedSimpArgs false

namespace RjLLVM.Gen.CFG

open LeanNanoLlvm LeanNanoLlvm.AST LeanNanoLlvm.Semantics RjLLVM.LLVM RjLLVM.Gen RjLLVM.Gen.Source
open RjLLVM.LLVM.Fill (valByte valBytes wrBytes laneCfg)
open RjLLVM.LLVM.Add3K (bufOf bufObj)

/-! ## Decoding -/

theorem decodeNew_sound {x : InstructionId × Instruction} {c : CInstr} (h : decodeNew x = some c) :
    c.enc = x := by
  unfold decodeNew at h
  split at h
  · split at h
    · rename_i h1 h2; cases h; simp [CInstr.enc, decodeOpnd_sound h1, decodeOpnd_sound h2]
    · cases h
  · split at h
    · rename_i hf
      split at h
      · rename_i h1 h2; cases h; subst hf; simp [CInstr.enc, decodeOpnd_sound h1, decodeOpnd_sound h2]
      · cases h
    · cases h
  · cases h

theorem cdecode_sound {x : InstructionId × Instruction} {c : CInstr} (h : cdecode x = some c) :
    c.enc = x := by
  unfold cdecode at h
  split at h
  · rename_i s hs; cases h; exact decode_sound hs
  · exact decodeNew_sound h

theorem decodeAllC_sound :
    ∀ {xs : List (InstructionId × Instruction)} {cs : List CInstr}, decodeAllC xs = some cs →
      cs.map CInstr.enc = xs
  | [], cs, h => by simp only [decodeAllC, Option.some.injEq] at h; subst h; rfl
  | x :: xs, cs, h => by
    simp only [decodeAllC] at h
    split at h
    · rename_i c cs' h1 h2
      cases h
      simp [cdecode_sound h1, decodeAllC_sound h2]
    · cases h

theorem CInstr.enc_not_phi (c : CInstr) : splitPhis [c.enc] = ([], [c.enc]) := by
  rcases c with ⟨s⟩ | _ | _ <;> try rfl
  cases s <;> rfl

theorem splitPhis_decodedC : ∀ {code : Code} {cs : List CInstr}, decodeAllC code = some cs →
    splitPhis code = ([], code)
  | [], _, _ => rfl
  | x :: xs, cs, h => by
    have hm := decodeAllC_sound h
    cases cs with
    | nil => cases hm
    | cons c cs' =>
      simp only [List.map_cons, List.cons.injEq] at hm
      obtain ⟨rfl, rfl⟩ := hm
      rcases c with ⟨s⟩ | _ | _ <;> try rfl
      cases s <;> rfl

/-! ## The state of a work-item on a path -/

/-- The only frame runs `cs` of block `cur` (terminator `term`) of `D`; the machine has no other
function; the memory is `mem`. -/
structure CSt (D : Definition) (dl : DataLayout) (l : Nat) (st : MachineState) (fr : CallFrame)
    (cur : BlockId) (term : Terminator) (cs : List CInstr) (mem : MemoryState) : Prop where
  frames : st.frames = [fr]
  code : fr.remainingCode = cs.map CInstr.enc
  cur : fr.curBlock = cur
  term : fr.terminator.2 = term
  defn : fr.defn = D
  allocas : fr.frameAllocas = []
  fns : st.functions = ∅
  decls : st.declarations = ∅
  cfg : st.config = laneCfg l
  dl : st.dataLayout = dl
  mem : st.memory = mem

theorem CSt.step {D : Definition} {dl : DataLayout} {l : Nat} {st : MachineState}
    {fr : CallFrame} {cur : BlockId} {term : Terminator} {c : CInstr} {cs : List CInstr}
    {mem : MemoryState} (h : CSt D dl l st fr cur term (c :: cs) mem)
    (regs : AssocMap Identifier RegisterValue) {mem' mem'' : MemoryState} (hm : mem'' = mem') :
    CSt D dl l (st.withFramesAndMemory [fr.advance (cs.map CInstr.enc) regs fr.frameAllocas] mem'')
      (fr.advance (cs.map CInstr.enc) regs fr.frameAllocas) cur term cs mem' := by
  subst hm
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := h
  rcases st with ⟨⟩
  rcases fr with ⟨⟩
  exact ⟨rfl, rfl, h3, h4, h5, h6, h7, h8, h9, h10, rfl⟩

/-! ## Registers -/

/-- The `i1` registers agree with their conditions. -/
def DOk (ρ : Env) (Δ : Conds) (regs : AssocMap Identifier RegisterValue) : Prop :=
  ∀ r b, Δ.lookup r = some b → regs.get? (.local_id r) = some (.bv 1 (.value (BitVec.ofBool (b.eval ρ))))

theorem DOk.nil (ρ : Env) (regs : AssocMap Identifier RegisterValue) : DOk ρ [] regs :=
  fun _ _ h => by simp at h

theorem lookup_cons' {β : Type} (Δ : List (RawId × β)) (r r' : RawId) (b : β) :
    ((r, b) :: Δ).lookup r' = if r' = r then some b else Δ.lookup r' := by
  simp only [List.lookup]
  by_cases h : r' = r
  · subst h; simp
  · have h' : (r' == r) = false := by simpa using h
    simp [h, h']

theorem get?_insert_ne {regs : AssocMap Identifier RegisterValue} {r r' : RawId}
    {v : RegisterValue} (h : r' ≠ r) :
    (regs.insert (.local_id r) v).get? (.local_id r') = regs.get? (.local_id r') := by
  rw [AssocMap.get?_insert]
  rw [ite_eq_right (by simpa using Ne.symm h)]

/-- A register that is not an `i1` register. -/
theorem DOk.insert {ρ : Env} {Δ : Conds} {regs : AssocMap Identifier RegisterValue}
    (h : DOk ρ Δ regs) {r : RawId} (hr : Δ.lookup r = none) (v : RegisterValue) :
    DOk ρ Δ (regs.insert (.local_id r) v) := by
  intro r' b hb
  have hne : r' ≠ r := by rintro rfl; rw [hr] at hb; cases hb
  rw [get?_insert_ne hne]
  exact h r' b hb

/-- A new `i1` register. -/
theorem DOk.cons {ρ : Env} {Δ : Conds} {regs : AssocMap Identifier RegisterValue}
    (h : DOk ρ Δ regs) (r : RawId) (b : BExpr) :
    DOk ρ ((r, b) :: Δ) (regs.insert (.local_id r) (.bv 1 (.value (BitVec.ofBool (b.eval ρ))))) := by
  intro r' b' hb
  rw [lookup_cons'] at hb
  by_cases hr : r' = r
  · subst hr
    simp only [ite_true, Option.some.injEq] at hb
    subst hb
    rw [AssocMap.get?_insert]; simp
  · rw [ite_eq_right hr] at hb
    rw [get?_insert_ne hr]
    exact h r' b' hb

/-- A register that is not in `Γ`. -/
theorem _root_.RjLLVM.Gen.Source.CtxOk.insert_fresh {ps : List Param} {ρ : Env} {bases : Nat → BitVec 64} {l : Nat}
    {Γ : Ctx} {regs : AssocMap Identifier RegisterValue} (h : CtxOk ps ρ bases l Γ regs)
    {r : RawId} (hr : look Γ r = none) (v : RegisterValue) :
    CtxOk ps ρ bases l Γ (regs.insert (.local_id r) v) := by
  refine ⟨fun r' a ha => ?_, h.ok⟩
  have hne : r' ≠ r := by rintro rfl; rw [hr] at ha; cases ha
  rw [get?_insert_ne hne]
  exact h.get r' a ha

/-! ## Straight-line shapes -/

theorem absStep_dst {Γ : Ctx} {st : Stored} {s : SInstr} {Γ' : Ctx} {st' : Stored}
    (h : absStep Γ st s = some (Γ', st')) :
    (sdst s = none ∧ Γ' = Γ) ∨ ∃ d a, sdst s = some d ∧ Γ' = (d, a) :: Γ := by
  cases s with
  | wid => simp only [absStep, Option.some.injEq, Prod.mk.injEq] at h; exact Or.inr ⟨_, _, rfl, h.1.symm⟩
  | ext =>
    simp only [absStep] at h; split at h
    · cases h; exact Or.inr ⟨_, _, rfl, rfl⟩
    · cases h
  | gep =>
    simp only [absStep] at h; split at h
    · split at h
      · cases h; exact Or.inr ⟨_, _, rfl, rfl⟩
      · cases h
    · cases h
  | load =>
    simp only [absStep] at h; split at h
    · cases h; exact Or.inr ⟨_, _, rfl, rfl⟩
    · cases h
  | bin =>
    simp only [absStep] at h; split at h
    · split at h
      · cases h; exact Or.inr ⟨_, _, rfl, rfl⟩
      · cases h
    · cases h
  | store =>
    simp only [absStep] at h; split at h
    · cases h; exact Or.inl ⟨rfl, rfl⟩
    · cases h
  | mm | abs =>
    simp only [absStep] at h; split at h
    · cases h; exact Or.inr ⟨_, _, rfl, rfl⟩
    · cases h
  | gepc =>
    simp only [absStep] at h; split at h <;> first
      | (cases h; exact Or.inr ⟨_, _, rfl, rfl⟩)
      | cases h
  | pf =>
    simp only [absStep] at h; split at h
    · cases h; exact Or.inl ⟨rfl, rfl⟩
    · cases h
  | bload =>
    simp only [absStep] at h; split at h
    · split at h
      · cases h; exact Or.inr ⟨_, _, rfl, rfl⟩
      · cases h
    · cases h
  | bstore =>
    simp only [absStep] at h; split at h
    · split at h
      · cases h; exact Or.inl ⟨rfl, rfl⟩
      · cases h
    · cases h

/-- **A straight-line instruction**, the cases of `run_detHalts` with a continuation. -/
theorem base_step {D : Definition} {dl : DataLayout} {sp : EWSpec} {bases : Nat → BitVec 64}
    {bufs : Nat → Fin 32 → BitVec 32} {args : Nat → BitVec 32} {w : Fin 32 → BitVec 32}
    {l : Fin 32} (hphi : D.phisChoiceFree = true) (hdl : DlFacts dl) (hB : SrcBases sp bases)
    (hw : w l = bufs sp.out l) {v : RegisterValue} {M : MemoryState}
    {s : SInstr} {cs : List CInstr} {Γ Γ' : Ctx} {Δ : Conds} {stored stored' : Stored}
    {st : MachineState} {fr : CallFrame} {cur : BlockId} {term : Terminator}
    (hs : absStep Γ stored s = some (Γ', stored'))
    (hfresh : freshS Δ s = true)
    (hobl : ∀ o ∈ oblOf Γ s, o.holds (laneEnv bufs args l) = true)
    (hout : ∀ k e, stored' = some (k, e) → k = sp.out)
    (hS : CSt D dl l.val st fr cur term (.base s :: cs) (memAt sp bases bufs args w l stored))
    (hΓ : CtxOk sp.params (laneEnv bufs args l) bases l.val Γ fr.registers)
    (hΔ : DOk (laneEnv bufs args l) Δ fr.registers)
    (hwf : Config.WellFormed (.running st))
    (K : ∀ st' fr', CSt D dl l.val st' fr' cur term cs (memAt sp bases bufs args w l stored') →
      CtxOk sp.params (laneEnv bufs args l) bases l.val Γ' fr'.registers →
      DOk (laneEnv bufs args l) Δ fr'.registers → Config.WellFormed (.running st') →
      DetHalts v M (.running st')) :
    DetHalts v M (.running st) := by
  have hphi' : fr.defn.phisChoiceFree = true := by rw [hS.defn]; exact hphi
  have hc : fr.remainingCode = s.enc :: cs.map CInstr.enc := hS.code
  have hfr : ∀ d, sdst s = some d → Δ.lookup d = none := by
    intro d hd; simp only [freshS, Bool.and_eq_true] at hfresh; rw [hd] at hfresh
    simpa [freshIn] using hfresh.2
  cases s with
  | bload => simp [freshS, SInstr.isBuf] at hfresh
  | bstore => simp [freshS, SInstr.isBuf] at hfresh
  | wid dst fmf nr site =>
    simp only [absStep, Option.some.injEq, Prod.mk.injEq] at hs
    obtain ⟨rfl, rfl⟩ := hs
    refine detHalts_exec (ncf_wid hS.frames hc hphi') (fun o => by
      rw [exec_wid o hS.frames hc hS.allocas hS.fns hS.decls (by rw [hS.cfg]; rfl)
        (by omega)]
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
        have hobj : st.memory.resolveObject? (basePtr k (bases k)) =
            some (bufObj (k + 1) (bases k)
              (if k = sp.out then bufOf (outAt bufs args w l stored) else bufOf (bufs k))) := by
          rw [hS.mem]; exact memOf_get bases _ hk
        have hgep := fun (wd : Nat) (x : BitVec wd) hcan =>
          gep_val st.dataLayout (by rw [hS.dl]; exact hdl.idx1) bt
            (by rw [hS.dl]; exact gepTy_size hdl hty) st.memory flags k (bases k) l.val _ wd x
            hcan l.isLt (hB.fits k hk) hobj rfl rfl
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
      have hver := verify_slot st.memory k (bases k)
        (if k = sp.out then bufOf (outAt bufs args w l none) else bufOf (bufs k)) l.val false
        (by rw [hS.mem]; exact memOf_get bases _ hk) (by rw [hS.mem]; rfl) (hB.align k hk)
        (hB.fits k hk) l.isLt
      refine detHalts_load (rv := .bv 32 (.value (bufs k l))) hS.frames hc
        (leaf_reg (hΓ.get q _ hq)) (by rw [hS.dl, hdl.store32]; exact hver) (fun o => ?_)
        (loadValueChecks_i32 _ _ nu _) hwf fun hwf' => ?_
      · rw [show outAt bufs args w l none = w from rfl, hS.dl, hdl.store32,
          read_at sp bases bufs w l hw k]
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
        have hiff := Step.intBinaryOp_leaf_iff hS.frames hc (absOpnd_leaf hΓ ha)
          (absOpnd_leaf hΓ hb)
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
      have hver := verify_slot st.memory sp.out (bases sp.out)
        (if sp.out = sp.out then bufOf (outAt bufs args w l none) else bufOf (bufs sp.out))
        l.val true (by rw [hS.mem]; exact memOf_get bases _ hk) (by rw [hS.mem]; rfl)
        (hB.align _ hk) (hB.fits _ hk) l.isLt
      refine detHalts_store hS.frames hc (absOpnd_leaf hΓ hv) (leaf_reg (hΓ.get q _ hq))
        (by rw [hS.dl, hdl.store32]; exact hver) hwf fun hwf' => ?_
      refine K _ _ (hS.step _ ?_) (by rw [advance_regs]; exact hΓ)
        (by rw [advance_regs]; exact hΔ) hwf'
      simp only [slotP, bufObj]
      rw [hS.mem, bindWildcard_concrete, hS.dl, valueToBytes_i32 hdl, memOf_write]
      apply congrArg (memOf sp bases)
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
      refine detHalts_exec (ncf_mm hS.frames hc hphi') (fun o => by
        rw [exec_mm o hS.frames hc hS.allocas hS.fns hS.decls
          (fun _ _ _ => absOpnd_leaf hΓ ha) (fun _ _ _ => absOpnd_leaf hΓ hb)]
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
      have hx : p = true → ea.eval (laneEnv bufs args l) ≠ BitVec.intMin 32 := by
        intro hp
        have := hobl (.notMin ea) (by simp [oblOf, ha, hp])
        simpa [Obl.holds] using this
      refine detHalts_exec (ncf_abs hS.frames hc hphi') (fun o => by
        rw [exec_abs o hS.frames hc hS.allocas hS.fns hS.decls
          (fun _ _ _ => absOpnd_leaf hΓ ha) hx]
        exact ⟨rfl, rfl⟩) hwf fun hwf' => ?_
      exact K _ _ (hS.step _ hS.mem)
        (by rw [advance_regs]; exact hΓ.cons dst (.val (absE ea)) trivial)
        (by rw [advance_regs]; exact hΔ.insert (hfr dst rfl) _) hwf'
    · cases hs
  | gepc dst p c =>
    simp only [absStep] at hs
    have hdl' : DlFacts st.dataLayout := by rw [hS.dl]; exact hdl
    split at hs
    · rename_i k hp
      simp only [Option.some.injEq, Prod.mk.injEq] at hs
      obtain ⟨rfl, rfl⟩ := hs
      refine detHalts_exec (ncf_gepc hS.frames hc hphi') (fun o => by
        rw [exec_gepc o hS.frames hc (hΓ.get p _ hp) (gepc_ptr hdl' _ _ _ _ _ _)]
        exact ⟨rfl, rfl⟩) hwf fun hwf' => ?_
      exact K _ _ (hS.step _ hS.mem)
        (by rw [advance_regs]
            exact hΓ.cons dst _ (show isPtrAt sp.params k = true from hΓ.ok p _ hp))
        (by rw [advance_regs]; exact hΔ.insert (hfr dst rfl) _) hwf'
    · rename_i k hp
      simp only [Option.some.injEq, Prod.mk.injEq] at hs
      obtain ⟨rfl, rfl⟩ := hs
      refine detHalts_exec (ncf_gepc hS.frames hc hphi') (fun o => by
        rw [exec_gepc o hS.frames hc (hΓ.get p _ hp) (gepc_slot hdl' _ _ _ _ _ _)]
        exact ⟨rfl, rfl⟩) hwf fun hwf' => ?_
      exact K _ _ (hS.step _ hS.mem)
        (by rw [advance_regs]
            exact hΓ.cons dst _ (show isPtrAt sp.params k = true from hΓ.ok p _ hp))
        (by rw [advance_regs]; exact hΔ.insert (hfr dst rfl) _) hwf'
    · rename_i k ln c0 hp
      simp only [Option.some.injEq, Prod.mk.injEq] at hs
      obtain ⟨rfl, rfl⟩ := hs
      refine detHalts_exec (ncf_gepc hS.frames hc hphi') (fun o => by
        rw [exec_gepc o hS.frames hc (hΓ.get p _ hp) (gepc_poff hdl' _ _ _ _ _ _ _ _)]
        exact ⟨rfl, rfl⟩) hwf fun hwf' => ?_
      exact K _ _ (hS.step _ hS.mem)
        (by rw [advance_regs]
            exact hΓ.cons dst _ (show isPtrAt sp.params k = true from hΓ.ok p _ hp))
        (by rw [advance_regs]; exact hΔ.insert (hfr dst rfl) _) hwf'
    · cases hs
  | pf iid f fmf q xs nr site =>
    simp only [absStep] at hs
    split at hs
    · rename_i hcnd
      simp only [Option.some.injEq, Prod.mk.injEq] at hs
      obtain ⟨rfl, rfl⟩ := hs
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hcnd
      obtain ⟨⟨hn, hq⟩, hx⟩ := hcnd
      obtain ⟨a, Q, ha, hQ⟩ := ptrOk_conc hq (laneEnv bufs args l) bases l.val
      have hgq := hΓ.get q _ ha
      rw [hQ] at hgq
      let ev : Opnd → BitVec 32 := fun x =>
        match absOpnd Γ x with
        | some e => e.eval (laneEnv bufs args l)
        | none => 0
      have hx' : ∀ x ∈ xs, ∀ dl cfg mem, evalPureLeafExp? dl cfg fr.registers mem (.int 32)
          x.exp = some (.ok (.bv 32 (.value (ev x)))) := by
        intro x hxm dl cfg mem
        cases he : absOpnd Γ x with
        | none => have := hx x hxm; rw [he] at this; cases this
        | some e =>
          have hev : ev x = e.eval (laneEnv bufs args l) := by simp only [ev, he]
          rw [hev]; exact absOpnd_leaf hΓ he
      refine detHalts_exec (ncf_pf hn hS.frames hc hphi') (fun o => by
        rw [exec_pf o hS.frames hc hS.allocas hS.fns hS.decls hn hgq ev hx']
        exact ⟨rfl, rfl⟩) hwf fun hwf' => ?_
      exact K _ _ (hS.step _ hS.mem) (by rw [advance_regs]; exact hΓ)
        (by rw [advance_regs]; exact hΔ) hwf'
    · cases hs

/-! ## `icmp` and `select` -/

/-- The predicate of an `icmp` is its `CmpP`. -/
theorem cmpOf_f (p : ICmpPred) (x y : BitVec 32) : evalICmpPred p x y = (cmpOf p).f x y := by
  cases p <;> simp [evalICmpPred, cmpOf, CmpP.f, BitVec.ult, BitVec.lt_def, BitVec.le_def, BitVec.sle, BitVec.slt] <;>
    first | rfl | (rw [← decide_not]; simp [Nat.not_lt, Int.not_lt])

/-- The value of an `icmp` of `i32` values, where `samesign` cannot give poison. -/
theorem icmp_ok (dl : DataLayout) (ss : Bool) (p : ICmpPred) (x y : BitVec 32)
    (h : (!ss || (!x.msb && !y.msb)) = true) :
    liftBinaryPure .i1 (.bv 32 (.value x)) (.bv 32 (.value y)) (evalICmpScalarPure dl ss p) =
      .ok (.bv 1 (.value (BitVec.ofBool ((cmpOf p).f x y)))) := by
  have : (ss && x.msb != y.msb) = false := by
    cases ss <;> cases hx : x.msb <;> cases hy : y.msb <;> simp_all
  simp [liftBinaryPure, evalICmpScalarPure, icmp, bind, this, cmpOf_f]

/-- A `nonneg` operand has a clear sign bit in a work-item below 32. -/
theorem nonneg_msb {e : LExpr} (h : nonneg e = true) (ρ : Env) (hl : ρ.lane.toNat < 32) :
    (e.eval ρ).msb = false := by
  cases e <;> simp [nonneg] at h
  · simp [LExpr.eval, BitVec.msb_eq_decide]; omega
  · simp [LExpr.eval, BitVec.msb_eq_decide]; omega
theorem laneEnv_lane_lt (bufs : Nat → Fin 32 → BitVec 32) (args : Nat → BitVec 32) (l : Fin 32) :
    (laneEnv bufs args l).lane.toNat < 32 := by
  simp only [laneEnv, BitVec.toNat_ofNat]
  have := l.isLt
  omega

theorem select_ok (c : Bool) (tV fV : RegisterValue) :
    evalSelectPure (.bv 1 (.value (BitVec.ofBool c))) tV fV = .ok (if c then tV else fV) := by
  cases c <;> rfl

/-- **`%dst = icmp [samesign] p i32 a, b`**: binds the `i1` register `dst`. -/
theorem icmp_step {D : Definition} {dl : DataLayout} {ps : List Param} {bases : Nat → BitVec 64}
    {bufs : Nat → Fin 32 → BitVec 32} {args : Nat → BitVec 32} {l : Fin 32} {v : RegisterValue}
    {M mem : MemoryState} {dst : RawId} {ss : Bool} {p : ICmpPred} {a b : Opnd} {ea eb : LExpr}
    {cs : List CInstr} {Γ : Ctx} {Δ : Conds} {st : MachineState} {fr : CallFrame}
    {cur : BlockId} {term : Terminator}
    (ha : absOpnd Γ a = some ea) (hb : absOpnd Γ b = some eb) (hfr : look Γ dst = none)
    (hss : (!ss || (nonneg ea && nonneg eb)) = true)
    (hS : CSt D dl l.val st fr cur term (.icmp dst ss p a b :: cs) mem)
    (hΓ : CtxOk ps (laneEnv bufs args l) bases l.val Γ fr.registers)
    (hΔ : DOk (laneEnv bufs args l) Δ fr.registers)
    (hwf : Config.WellFormed (.running st))
    (K : ∀ st' fr', CSt D dl l.val st' fr' cur term cs mem →
      CtxOk ps (laneEnv bufs args l) bases l.val Γ fr'.registers →
      DOk (laneEnv bufs args l) ((dst, .cmp (cmpOf p) ea eb) :: Δ) fr'.registers →
      Config.WellFormed (.running st') → DetHalts v M (.running st')) :
    DetHalts v M (.running st) := by
  have hc : fr.remainingCode = (.id dst, .icmp ss p (.int 32) a.exp b.exp) :: cs.map CInstr.enc :=
    hS.code
  have hiff := Step.icmp_leaf_iff hS.frames hc (absOpnd_leaf hΓ ha) (absOpnd_leaf hΓ hb)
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

/-- **`%dst = select i1 %c, i32 a, i32 b`**: binds `dst` to the alternative that the lane's
condition selects. -/
theorem sel_step {D : Definition} {dl : DataLayout} {ps : List Param} {bases : Nat → BitVec 64}
    {bufs : Nat → Fin 32 → BitVec 32} {args : Nat → BitVec 32} {l : Fin 32} {v : RegisterValue}
    {M mem : MemoryState} {dst c : RawId} {a b : Opnd} {bc : BExpr} {ea eb : LExpr}
    {cs : List CInstr} {Γ : Ctx} {Δ : Conds} {st : MachineState} {fr : CallFrame}
    {cur : BlockId} {term : Terminator}
    (hcnd : Δ.lookup c = some bc) (ha : absOpnd Γ a = some ea) (hb : absOpnd Γ b = some eb)
    (hfr : Δ.lookup dst = none)
    (hS : CSt D dl l.val st fr cur term (.sel dst c a b :: cs) mem)
    (hΓ : CtxOk ps (laneEnv bufs args l) bases l.val Γ fr.registers)
    (hΔ : DOk (laneEnv bufs args l) Δ fr.registers)
    (hwf : Config.WellFormed (.running st))
    (K : ∀ st' fr', CSt D dl l.val st' fr' cur term cs mem →
      CtxOk ps (laneEnv bufs args l) bases l.val
        ((dst, .val (if bc.eval (laneEnv bufs args l) then ea else eb)) :: Γ) fr'.registers →
      DOk (laneEnv bufs args l) Δ fr'.registers →
      Config.WellFormed (.running st') → DetHalts v M (.running st')) :
    DetHalts v M (.running st) := by
  have hc : fr.remainingCode = (.id dst, .select {} (.int 1) (.identifier (.local_id c)) (.int 32)
      a.exp b.exp) :: cs.map CInstr.enc := hS.code
  have hiff := Step.select_leaf_iff hS.frames hc (leaf_reg (hΔ c bc hcnd)) (absOpnd_leaf hΓ ha)
    (absOpnd_leaf hΓ hb)
  have hsel : evalSelectPure (.bv 1 (.value (BitVec.ofBool (bc.eval (laneEnv bufs args l)))))
      (.bv 32 (.value (ea.eval (laneEnv bufs args l))))
      (.bv 32 (.value (eb.eval (laneEnv bufs args l)))) =
      .ok ((AVal.val (if bc.eval (laneEnv bufs args l) then ea else eb)).conc
        (laneEnv bufs args l) bases l.val) := by
    rw [select_ok]; cases bc.eval (laneEnv bufs args l) <;> rfl
  rw [hsel] at hiff
  refine detHalts_next hiff hwf fun hwf' => ?_
  exact K _ _ (hS.step _ hS.mem) (by rw [advance_regs]; exact hΓ.cons dst _ trivial)
    (by rw [advance_regs]; exact hΔ.insert hfr _) hwf'

end RjLLVM.Gen.CFG
