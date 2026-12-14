-- SPDX-License-Identifier: MIT
import RjLLVM.Gen.CFG.Source.Steps

/-!
# The paths of a work-item

`code_ok`: from a state at the instructions `cs` of a block (`CSt`, with registers that agree
with `Γ` and `Δ`), if the paths from that point (`runCode J …`) store the value `v` to `out`,
then the run of the work-item is the call's only behaviour and ends with word `l` of `out` set
to `v` evaluated in the lane (`CExpr.eval`). The proof is an induction over `cs`, one step lemma
per instruction (`RjLLVM.Gen.CFG.Source.Steps`); at a `select` and at a `br i1` the lane takes
one alternative, and the join `CExpr.mkIte c v₁ v₂` evaluates to the value of that alternative.
At a jump, `code_ok` takes the property `JumpOk J` of the continuation.

`walk_ok`: `walk D n` has the property `JumpOk`, by induction over the fuel `n`: a jump finds
the block (`findBlock?`), evaluates its phis with the registers before the jump (`phiUps_sound`,
`EvalPhis`), binds them (`pushUps_ok`, `commitPhiUpdates`), and continues with `code_ok` for
`walk D n` in the new block.

`runCode_k`: once a path has stored to parameter `k`, every result of that path stores to `k`;
so the store of a path whose result stores to `out` writes `out`.
-/

set_option linter.unusedSimpArgs false

namespace RjLLVM.Gen.CFG

open LeanNanoLlvm LeanNanoLlvm.AST LeanNanoLlvm.Semantics RjLLVM.LLVM RjLLVM.Gen RjLLVM.Gen.Source
open RjLLVM.LLVM.Fill (valByte valBytes wrBytes laneCfg)
open RjLLVM.LLVM.Add3K (bufOf bufObj)

/-! ## Joins -/

theorem joinRes_some {c : BExpr} {r₁ r₂ : PRes} {k : Nat} {v : CExpr}
    (h : joinRes c r₁ r₂ = some (k, v)) :
    ∃ v₁ v₂, r₁ = some (k, v₁) ∧ r₂ = some (k, v₂) ∧ v = CExpr.mkIte c v₁ v₂ := by
  unfold joinRes at h
  split at h
  · rename_i k₁ v₁ k₂ v₂
    split at h
    · rename_i hk
      subst hk
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨v₁, v₂, rfl, rfl, rfl⟩
    · cases h
  · cases h

theorem joinRes_k {c : BExpr} {r₁ r₂ : PRes} {r : Nat × CExpr} {k : Nat}
    (h1 : ∀ r', r₁ = some r' → r'.1 = k) (h : joinRes c r₁ r₂ = some r) : r.1 = k := by
  obtain ⟨k', v⟩ := r
  obtain ⟨v₁, v₂, h₁, -, -⟩ := joinRes_some h
  exact h1 (k', v₁) h₁

theorem CExpr.eval_mkIte (ρ : Env) (c : BExpr) (a b : CExpr) :
    (CExpr.mkIte c a b).eval ρ = if c.eval ρ then a.eval ρ else b.eval ρ := by
  simp only [CExpr.eval, CExpr.evalP_mkIte, CExpr.evalP]
  split <;> rfl

/-! ## The stored parameter of a path -/

/-- After a store to `k`, every result stores to `k`. -/
def KOk (J : Jump) : Prop :=
  ∀ pred dest Γ Δ k e r, J pred dest Γ Δ (some (k, e)) = some r → r.1 = k

theorem runTerm_k {J : Jump} (hJ : KOk J) {cur : BlockId} {term : Terminator} {Γ : Ctx}
    {Δ : Conds} {k : Nat} {e : LExpr} {r : Nat × CExpr}
    (h : runTerm J cur term Γ Δ (some (k, e)) = some r) : r.1 = k := by
  unfold runTerm at h
  split at h
  · rename_i k' e' hst
    simp only [Option.some.injEq, Prod.mk.injEq] at hst h
    obtain ⟨rfl, rfl⟩ := hst
    rw [← h]
  · exact hJ _ _ _ _ _ _ _ h
  · split at h
    · split at h
      · exact hJ _ _ _ _ _ _ _ h
      · exact hJ _ _ _ _ _ _ _ h
      · exact joinRes_k (fun r' h' => hJ _ _ _ _ _ _ _ h') h
    · cases h
  · cases h

theorem runCode_k {J : Jump} (hJ : KOk J) {cur : BlockId} {term : Terminator} :
    ∀ (cs : List CInstr) (Γ : Ctx) (Δ : Conds) (k : Nat) (e : LExpr) (r : Nat × CExpr),
      runCode J cur term cs Γ Δ (some (k, e)) = some r → r.1 = k
  | [], _, _, _, _, _, h => runTerm_k hJ h
  | .base s :: cs, Γ, Δ, k, e, r, h => by
    simp only [runCode] at h
    split at h
    · split at h
      · rename_i Γ' st' hs
        rw [absStep_some hs] at h
        exact runCode_k hJ cs _ _ _ _ _ h
      · cases h
    · cases h
  | .icmp dst ss p a b :: cs, Γ, Δ, k, e, r, h => by
    simp only [runCode] at h
    split at h
    · split at h
      · exact runCode_k hJ cs _ _ _ _ _ h
      · cases h
    · cases h
  | .sel dst c a b :: cs, Γ, Δ, k, e, r, h => by
    simp only [runCode] at h
    split at h
    · split at h
      · exact joinRes_k (fun r' h' => runCode_k hJ cs _ _ _ _ _ h') h
      · cases h
    · cases h

theorem walk_k (D : Definition) : ∀ n, KOk (walk D n)
  | 0 => fun _ _ _ _ _ _ _ h => by simp [walk] at h
  | n + 1 => fun pred dest Γ Δ k e r h => by
    simp only [walk] at h
    split at h
    · split at h
      · exact runCode_k (walk_k D n) _ _ _ _ _ _ h
      · cases h
    · cases h

/-! ## Phis -/

theorem decodePhi_sound {x : InstructionId × Instruction} {rid : RawId}
    {incs : List (Exp × BlockId)} (h : decodePhi x = some (rid, incs)) :
    x = (.id rid, .phi (.int 32) {} incs []) := by
  unfold decodePhi at h
  split at h
  · split at h
    · rename_i hc
      obtain ⟨rfl, rfl⟩ := hc
      cases h
      rfl
    · cases h
  · cases h

/-- The concrete phi updates. -/
def upsConc (ρ : Env) (bases : Nat → BitVec 64) (l : Nat) (ups : List (RawId × LExpr)) :
    List (RawId × RegisterValue) :=
  ups.map fun u => (u.1, (AVal.val u.2).conc ρ bases l)

theorem phiUps_sound {ps : List Param} {ρ : Env} {bases : Nat → BitVec 64} {l : Nat} {Γ : Ctx}
    {Δ : Conds} {pred : BlockId} {regs : AssocMap Identifier RegisterValue}
    (hΓ : CtxOk ps ρ bases l Γ regs) {dl : DataLayout} {cfg : SemanticsConfig} {mem : MemoryState} :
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
              obtain ⟨ih1, ih2⟩ := phiUps_sound hΓ rest ups' hrest
              refine ⟨fun res => ?_, ?_⟩
              · have hl := absOpnd_leaf (dl := dl) (cfg := cfg) (mem := mem) hΓ he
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

theorem pushUps_ok {ps : List Param} {ρ : Env} {bases : Nat → BitVec 64} {l : Nat} :
    ∀ (ups : List (RawId × LExpr)) (Γ : Ctx) (regs : AssocMap Identifier RegisterValue),
      CtxOk ps ρ bases l Γ regs →
      CtxOk ps ρ bases l (pushUps Γ ups) (commitPhiUpdates regs (upsConc ρ bases l ups))
  | [], _, _, h => h
  | (r, e) :: ups, _, _, h => pushUps_ok ups _ _ (h.cons r (.val e) trivial)

theorem commit_DOk {ρ : Env} {Δ : Conds} {bases : Nat → BitVec 64} {l : Nat} :
    ∀ (ups : List (RawId × LExpr)) (regs : AssocMap Identifier RegisterValue), DOk ρ Δ regs →
      (∀ u ∈ ups, Δ.lookup u.1 = none) → DOk ρ Δ (commitPhiUpdates regs (upsConc ρ bases l ups))
  | [], _, h, _ => h
  | (r, e) :: ups, _, h, hf =>
    commit_DOk ups _ (h.insert (hf (r, e) List.mem_cons_self) _)
      (fun u hu => hf u (List.mem_cons_of_mem _ hu))

/-! ## The paths -/

section Paths

variable {D : Definition} {dl : DataLayout} {sp : EWSpec} {bases : Nat → BitVec 64}
  {bufs : Nat → Fin 32 → BitVec 32} {args : Nat → BitVec 32} {w : Fin 32 → BitVec 32}
  {l : Fin 32}

/-- The final memory of a work-item that stores `x`. -/
abbrev memFin (sp : EWSpec) (bases : Nat → BitVec 64) (bufs : Nat → Fin 32 → BitVec 32)
    (w : Fin 32 → BitVec 32) (l : Fin 32) (x : BitVec 32) : MemoryState :=
  memD sp bases bufs (bufOf (setW w l x))

/-- **The continuation at a jump** to `dest` from a state at the end of block `pred`: the block
exists, its phis evaluate to `ups`, and the run from the new block ends with `v` stored. -/
def JumpOk (D : Definition) (dl : DataLayout) (sp : EWSpec) (bases : Nat → BitVec 64)
    (bufs : Nat → Fin 32 → BitVec 32) (args : Nat → BitVec 32) (w : Fin 32 → BitVec 32)
    (l : Fin 32) (J : Jump) : Prop :=
  ∀ pred dest Γ Δ stored v, J pred dest Γ Δ stored = some (sp.out, v) →
  ∀ st fr term, CSt D dl l.val st fr pred term [] (memAt sp bases bufs args w l stored) →
    CtxOk sp.params (laneEnv bufs args l) bases l.val Γ fr.registers →
    DOk (laneEnv bufs args l) Δ fr.registers →
    ∃ blk ups, D.findBlock? dest = some blk ∧
      (∀ res, EvalPhis st.dataLayout st.config fr.registers fr.curBlock st.memory
        (splitPhis blk.code).1 res ↔ res = .ok (ups, st.memory)) ∧
      (Config.WellFormed (.running (st.withFramesAndMemory
          [fr.jumpTo blk.id (splitPhis blk.code).2 blk.terminator
            (commitPhiUpdates fr.registers ups)] st.memory)) →
        DetHalts .void (memFin sp bases bufs w l (v.eval (laneEnv bufs args l)))
          (.running (st.withFramesAndMemory
            [fr.jumpTo blk.id (splitPhis blk.code).2 blk.terminator
              (commitPhiUpdates fr.registers ups)] st.memory)))

theorem term_eq {fr : CallFrame} {t : Terminator} (h : fr.terminator.2 = t) :
    fr.terminator = (fr.terminator.1, t) := by
  rw [← h]

/-- **A terminator.** -/
theorem term_ok (hnr : D.prototype.isNoReturn = false) (hret : D.retType? = some .void)
    {J : Jump} (hJ : JumpOk D dl sp bases bufs args w l J) {cur : BlockId} {term : Terminator}
    {Γ : Ctx} {Δ : Conds} {stored : Stored} {st : MachineState} {fr : CallFrame} {v : CExpr}
    (h : runTerm J cur term Γ Δ stored = some (sp.out, v))
    (hS : CSt D dl l.val st fr cur term [] (memAt sp bases bufs args w l stored))
    (hΓ : CtxOk sp.params (laneEnv bufs args l) bases l.val Γ fr.registers)
    (hΔ : DOk (laneEnv bufs args l) Δ fr.registers)
    (hwf : Config.WellFormed (.running st)) :
    DetHalts .void (memFin sp bases bufs w l (v.eval (laneEnv bufs args l))) (.running st) := by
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

theorem CSt.jump {D : Definition} {dl : DataLayout} {l : Nat} {st : MachineState}
    {fr : CallFrame} {pred : BlockId} {term : Terminator} {mem : MemoryState}
    (hS : CSt D dl l st fr pred term [] mem) (blk : Block) {cs : List CInstr}
    (hcs : cs.map CInstr.enc = (splitPhis blk.code).2) (regs : AssocMap Identifier RegisterValue) :
    CSt D dl l (st.withFramesAndMemory
        [fr.jumpTo blk.id (splitPhis blk.code).2 blk.terminator regs] st.memory)
      (fr.jumpTo blk.id (splitPhis blk.code).2 blk.terminator regs) blk.id blk.terminator.2 cs
      mem ∧
    (fr.jumpTo blk.id (splitPhis blk.code).2 blk.terminator regs).registers = regs := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := hS
  rcases st with ⟨⟩
  rcases fr with ⟨⟩
  exact ⟨⟨rfl, hcs.symm, rfl, rfl, h5, h6, h7, h8, h9, h10, h11⟩, rfl⟩

/-- **The paths from a point of a block.** -/
theorem code_ok (hphi : D.phisChoiceFree = true) (hnr : D.prototype.isNoReturn = false)
    (hret : D.retType? = some .void) (hdl : DlFacts dl) (hB : SrcBases sp bases)
    (hw : w l = bufs sp.out l) {J : Jump} (hJ : JumpOk D dl sp bases bufs args w l J)
    (hJk : KOk J) {cur : BlockId} {term : Terminator} :
    ∀ (cs : List CInstr) (Γ : Ctx) (Δ : Conds) (stored : Stored) (st : MachineState)
      (fr : CallFrame) (v : CExpr),
      runCode J cur term cs Γ Δ stored = some (sp.out, v) →
      CSt D dl l.val st fr cur term cs (memAt sp bases bufs args w l stored) →
      CtxOk sp.params (laneEnv bufs args l) bases l.val Γ fr.registers →
      DOk (laneEnv bufs args l) Δ fr.registers →
      Config.WellFormed (.running st) →
      DetHalts .void (memFin sp bases bufs w l (v.eval (laneEnv bufs args l))) (.running st)
  | [], _, _, _, _, _, _, h, hS, hΓ, hΔ, hwf => term_ok hnr hret hJ h hS hΓ hΔ hwf
  | .base s :: cs, Γ, Δ, stored, st, fr, v, h, hS, hΓ, hΔ, hwf => by
    simp only [runCode] at h
    split at h
    · rename_i hfo
      simp only [Bool.and_eq_true, List.all_eq_true] at hfo
      split at h
      · rename_i Γ' st' hs
        refine base_step hphi hdl hB hw hs hfo.1
          (fun o ho => Obl.holds_of_groundOk (hfo.2 o ho) _) (fun k e he => ?_) hS hΓ hΔ hwf
          (fun st'' fr'' hS' hΓ' hΔ' hwf' =>
            code_ok hphi hnr hret hdl hB hw hJ hJk cs Γ' Δ st' st'' fr'' v h hS' hΓ' hΔ' hwf')
        subst he
        exact (runCode_k hJk cs _ _ _ _ _ h).symm
      · cases h
    · cases h
  | .icmp dst ss p a b :: cs, Γ, Δ, stored, st, fr, v, h, hS, hΓ, hΔ, hwf => by
    simp only [runCode] at h
    split at h
    · rename_i ea eb ha hb
      split at h
      · rename_i hc
        simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at hc
        exact icmp_step ha hb hc.1 hc.2 hS hΓ hΔ hwf (fun st' fr' hS' hΓ' hΔ' hwf' =>
          code_ok hphi hnr hret hdl hB hw hJ hJk cs Γ _ stored st' fr' v h hS' hΓ' hΔ' hwf')
      · cases h
    · cases h
  | .sel dst c a b :: cs, Γ, Δ, stored, st, fr, v, h, hS, hΓ, hΔ, hwf => by
    simp only [runCode] at h
    split at h
    · rename_i bc ea eb hbc ha hb
      split at h
      · rename_i hfr
        simp only [Option.isNone_iff_eq_none] at hfr
        obtain ⟨v₁, v₂, h₁, h₂, rfl⟩ := joinRes_some h
        rw [CExpr.eval_mkIte]
        refine sel_step hbc ha hb hfr hS hΓ hΔ hwf (fun st' fr' hS' hΓ' hΔ' hwf' => ?_)
        cases hcv : bc.eval (laneEnv bufs args l)
        · simp only [hcv, Bool.false_eq_true, ite_false] at hΓ' ⊢
          exact code_ok hphi hnr hret hdl hB hw hJ hJk cs _ Δ stored st' fr' v₂ h₂ hS' hΓ' hΔ' hwf'
        · simp only [hcv, ite_true] at hΓ' ⊢
          exact code_ok hphi hnr hret hdl hB hw hJ hJk cs _ Δ stored st' fr' v₁ h₁ hS' hΓ' hΔ' hwf'
      · cases h
    · cases h

/-- **The jumps with fuel `n`.** -/
theorem walk_ok (hphi : D.phisChoiceFree = true) (hnr : D.prototype.isNoReturn = false)
    (hret : D.retType? = some .void) (hdl : DlFacts dl) (hB : SrcBases sp bases)
    (hw : w l = bufs sp.out l) : ∀ n, JumpOk D dl sp bases bufs args w l (walk D n)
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
        obtain ⟨hphis, hfr⟩ := phiUps_sound (dl := st.dataLayout) (cfg := st.config)
          (mem := st.memory) hΓ _ ups hups
        refine ⟨blk, upsConc (laneEnv bufs args l) bases l.val ups, hfind, ?_, fun hwf => ?_⟩
        · rw [hS.cur]; exact hphis
        · obtain ⟨hS', hregs⟩ := hS.jump blk (decodeAllC_sound hcs)
            (commitPhiUpdates fr.registers (upsConc (laneEnv bufs args l) bases l.val ups))
          exact code_ok hphi hnr hret hdl hB hw (walk_ok hphi hnr hret hdl hB hw n) (walk_k D n)
            cs _ Δ stored _ _ v h hS' (by rw [hregs]; exact pushUps_ok ups Γ _ hΓ)
            (by rw [hregs]; exact commit_DOk ups _ hΔ hfr) hwf
      · cases h
    · cases h

end Paths

end RjLLVM.Gen.CFG
