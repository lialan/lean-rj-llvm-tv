-- SPDX-License-Identifier: MIT
import RjLLVM.Gen.CFG.Target.LoopSound

/-!
# Control flow, target side: uniform branches and loops are sound

`CRelU ps M s0 E A t Mt`: `CRel`, the path condition `A.pc` holds on every lane, and the abstract
SCC (when known) is the machine's SCC on every lane.

* `crelU_merge_left`, `crelU_merge_right`: a wave that meets one of two states whose path
  conditions exclude each other (`exclOk`) meets their join (`CState.merge`);
* `mergeAt_spec`: the joins of the pending states at a word;
* `takenC_sound`: a SOPP branch is taken exactly when its abstract condition holds;
* `runF_le`: every state of the analysis extends to the final state (`CLe`);
* `runF_reach`: from the run invariant at the word of the current state, or of a pending state,
  whose relation holds, the machine region reaches its exit, where `MInv` and `CRel` of the final
  abstract state hold. The proof is by induction on the analysis' steps: a step at a word where
  the wave is not does not move the machine; a step at the wave's word runs one instruction
  (`item_sound`, or `minv_brc` for a branch).
-/

set_option maxRecDepth 100000
set_option linter.unusedSectionVars false

namespace RjLLVM.Gen.CFG.Target

open RjIsa RjIsa.Machine RjIsa.Exec RjIsa.Mem RjIsa.Logic RjIsa.Logic.Cdna5
  RjIsa.Logic.Examples.Cdna5 RjIsa.Logic.Cdna5.Auto
open RjIsa.Logic.Cdna5.MemLift hiding cfg
open RjLLVM.ISA
open RjIsa.Logic.Cdna5.Lift
open RjLLVM.Gen.Target (SVOk argPtr tgtEnv)

attribute [local instance high] RjLLVM.ISA.fillRegs
set_option hygiene false in
local notation "cfg" => @WaveConfig.gfx1250R RjLLVM.ISA.fillRegs

variable {inp : Inputs}

/-- The relation with the path condition and SCC. -/
structure CRelU (ps : List Param) (M : Bytes) (s0 : WaveState cfg) (E : Nat → Env) (A : CState)
    (t : WaveState cfg) (Mt : Bytes) : Prop where
  rel : CRel ps M s0 E A t Mt
  pc : ∀ l < 32, A.pc.eval (E l) = true
  scc : ∀ x, A.scc = some x → ∀ l < 32, sccOf t = x.eval (E l)

section
variable {ps : List Param} {M : Bytes} {s0 : WaveState cfg} {E : Nat → Env}
  [hE : EnvOkC ps M s0 E]

/-! ## Joins -/

theorem exclOk_sound {A B : CState} (h : exclOk A B = true) (ρ : Env) (hB : B.pc.eval ρ = true) :
    A.pc.eval ρ = false := by
  have := taut_sound h (fun _ hx => hx) ρ
  simp only [BExpr.eval, hB, Bool.and_true, Bool.not_eq_true'] at this
  exact this

theorem merge_le {A B C : CState} (h : A.merge B = some C) : CLe A C ∧ CLe B C := by
  unfold CState.merge at h
  split at h
  · rename_i heq
    cases h
    exact ⟨⟨Nat.le_max_left _ _, fun _ hp => List.mem_append_left _ hp, fun _ hx => hx⟩,
      ⟨Nat.le_max_right _ _, fun _ hp => List.mem_append_right _ hp,
        fun _ hx => by show A.out = _; rw [heq]; exact hx⟩⟩
  · cases h

/-- The join, on a wave that meets the state selected by `A.pc` (`q`), and the out of `X`. -/
theorem crelU_merge {A B C X : CState} {t : WaveState cfg} {Mt : Bytes} (h : A.merge B = some C)
    (q : Bool) (hX : X = if q then A else B)
    (hq : ∀ l < 32, A.pc.eval (E l) = q) (hR : CRelU ps M s0 E X t Mt) :
    CRelU ps M s0 E C t Mt := by
  unfold CState.merge at h
  split at h
  · rename_i heq
    cases h
    have hsel : ∀ {α : Type} (x y : α), ∀ l < 32,
        (if A.pc.eval (E l) then x else y) = if q then x else y := by
      intro α x y l hl; rw [hq l hl]
    have hXout : X.out = A.out := by subst hX; cases q <;> simp [heq]
    have hR' := hR.rel
    refine ⟨⟨fun l hl => ?_, hR'.wm, fun j hj => ?_, fun j hj b hb l hl => ?_,
      fun r l hl v hv => ?_, fun ho => hR'.mem0 (by rw [hXout]; exact ho),
      fun p e ho => hR'.mem1 p e (by rw [hXout]; exact ho), fun b hb l hl => ?_⟩,
      fun l hl => ?_, fun x hx l hl => ?_⟩
    · show _ = (BExpr.bite A.pc A.g B.g).eval _
      rw [BExpr.eval_bite, hsel _ _ l hl, hR'.exec l hl, hX]
      cases q <;> rfl
    · show SVOkE M s0 E (if A.sg j = B.sg j then A.sg j else .unk) _
      split
      · rename_i he
        have := hR'.sg j hj
        subst hX; cases q
        · simp only [Bool.false_eq_true, ↓reduceIte] at this; rw [he]; exact this
        · exact this
      · trivial
    · simp only at hb
      split at hb
      · rename_i x y hx hy
        cases hb
        rw [BExpr.eval_bite, hsel _ _ l hl]
        subst hX; cases q
        · exact hR'.sm j hj y hy l hl
        · exact hR'.sm j hj x hx l hl
      · cases hb
    · simp only at hv
      rw [CExpr.evalP_mkIte] at hv
      simp only [CExpr.evalP] at hv
      rw [hsel _ _ l hl] at hv
      subst hX; cases q
      · exact hR'.vg r l hl v hv
      · exact hR'.vg r l hl v hv
    · simp only at hb
      split at hb
      · rename_i x y hx hy
        cases hb
        rw [BExpr.eval_bite, hsel _ _ l hl]
        subst hX; cases q
        · exact hR'.vcc y hy l hl
        · exact hR'.vcc x hx l hl
      · cases hb
    · show (BExpr.or A.pc B.pc).eval _ = true
      simp only [BExpr.eval]
      have := hR.pc l hl
      subst hX; cases q <;> simp_all
    · simp only at hx
      split at hx
      · rename_i x y hx' hy'
        cases hx
        rw [BExpr.eval_bite, hsel _ _ l hl]
        subst hX; cases q
        · exact hR.scc y hy' l hl
        · exact hR.scc x hx' l hl
      · cases hx
  · cases h

theorem crelU_merge_left {A B C : CState} {t : WaveState cfg} {Mt : Bytes}
    (h : A.merge B = some C) (hR : CRelU ps M s0 E A t Mt) : CRelU ps M s0 E C t Mt :=
  crelU_merge h true rfl hR.pc hR

theorem crelU_merge_right {A B C : CState} {t : WaveState cfg} {Mt : Bytes}
    (h : A.merge B = some C) (hx : exclOk A B = true) (hR : CRelU ps M s0 E B t Mt) :
    CRelU ps M s0 E C t Mt :=
  crelU_merge h false rfl (fun l hl => exclOk_sound hx _ (hR.pc l hl)) hR

end

/-- **The joins at word `k`**: the pending states that stay, and the joined state, which
extends and is met by each state it joins. -/
theorem mergeAt_spec (k : Nat) : ∀ (pend : List (Nat × CState)) (cur : Option CState)
    {cur' : Option CState} {pend' : List (Nat × CState)},
    mergeAt k cur pend = some (cur', pend') →
    (∀ e ∈ pend', e ∈ pend ∧ e.1 ≠ k) ∧ (∀ e ∈ pend, e.1 ≠ k → e ∈ pend') ∧
    ∀ X, (cur = some X ∨ (k, X) ∈ pend) → ∃ C, cur' = some C ∧ CLe X C ∧
      ∀ {ps : List Param} {M : Bytes} {s0 t : WaveState cfg} {Mt : Bytes} {E : Nat → Env} [EnvOkC ps M s0 E],
        CRelU ps M s0 E X t Mt → CRelU ps M s0 E C t Mt
  | [], cur, cur', pend', h => by
    simp only [mergeAt, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨fun e he => by simp at he, fun e he => by simp at he, fun X hX => ?_⟩
    rcases hX with hX | hX
    · exact ⟨X, hX, CLe.refl X, fun h => h⟩
    · simp at hX
  | (w, B) :: rest, cur, cur', pend', h => by
    simp only [mergeAt] at h
    split at h
    · rename_i hw
      subst hw
      split at h
      · obtain ⟨h1, h2, h3⟩ := mergeAt_spec w rest (some B) h
        refine ⟨fun e he => ⟨List.mem_cons_of_mem _ (h1 e he).1, (h1 e he).2⟩,
          fun e he hne => ?_, fun X hX => ?_⟩
        · rcases List.mem_cons.1 he with rfl | he
          · exact absurd rfl hne
          · exact h2 e he hne
        · rcases hX with hX | hX
          · cases hX
          · rcases List.mem_cons.1 hX with hX | hX
            · simp only [Prod.mk.injEq, true_and] at hX
              subst hX
              exact h3 X (.inl rfl)
            · exact h3 X (.inr hX)
      · rename_i A
        split at h
        · rename_i hx
          split at h
          · rename_i C0 hC0
            obtain ⟨h1, h2, h3⟩ := mergeAt_spec w rest (some C0) h
            obtain ⟨C, hC, hle, hR⟩ := h3 C0 (.inl rfl)
            refine ⟨fun e he => ⟨List.mem_cons_of_mem _ (h1 e he).1, (h1 e he).2⟩,
              fun e he hne => ?_, fun X hX => ?_⟩
            · rcases List.mem_cons.1 he with rfl | he
              · exact absurd rfl hne
              · exact h2 e he hne
            · rcases hX with hX | hX
              · simp only [Option.some.injEq] at hX
                subst hX
                exact ⟨C, hC, (merge_le hC0).1.trans hle, fun h => hR (crelU_merge_left hC0 h)⟩
              · rcases List.mem_cons.1 hX with hX | hX
                · simp only [Prod.mk.injEq, true_and] at hX
                  subst hX
                  exact ⟨C, hC, (merge_le hC0).2.trans hle,
                    fun h => hR (crelU_merge_right hC0 hx h)⟩
                · exact h3 X (.inr hX)
          · cases h
        · cases h
    · rename_i hw
      obtain ⟨⟨c1, p1⟩, h1, heq⟩ := Option.map_eq_some_iff.mp h
      simp only [Option.some.injEq, Prod.mk.injEq] at heq
      obtain ⟨rfl, rfl⟩ := heq
      obtain ⟨g1, g2, g3⟩ := mergeAt_spec k rest cur h1
      refine ⟨fun e he => ?_, fun e he hne => ?_, fun X hX => ?_⟩
      · rcases List.mem_cons.1 he with rfl | he
        · exact ⟨List.mem_cons_self .., hw⟩
        · exact ⟨List.mem_cons_of_mem _ (g1 e he).1, (g1 e he).2⟩
      · rcases List.mem_cons.1 he with rfl | he
        · exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem _ (g2 e he hne)
      · rcases hX with hX | hX
        · exact g3 X (.inl hX)
        · rcases List.mem_cons.1 hX with hX | hX
          · simp only [Prod.mk.injEq] at hX
            exact absurd hX.1.symm hw
          · exact g3 X (.inr hX)

/-! ## The steps of the analysis -/

theorem stepF_le {ps : List Param} {A A' : CState} {k : Nat} {P : List CI} {i : CI}
    (h : A.stepF ps k P i = some A') : CLe A A' := by
  obtain ⟨A'', h1, rfl⟩ := Option.map_eq_some_iff.mp h
  exact (step_le h1).trans ⟨Nat.le_refl _, fun _ h => h, fun _ h => h⟩

/-- The end of the analysis. -/
theorem stepR_done {ps : List Param} {Pall : List CI} {k : Nat} {cur : Option CState}
    {pend : List (Nat × CState)} {Af : CState} (h : stepR ps Pall k cur pend = .done (some Af)) :
    ∃ Q, mergeAt k cur pend = some (some Af, []) ∧ skipW Pall k = some (Q, []) := by
  unfold stepR at h
  split at h
  · split at h
    · cases h
    · rename_i cur' pend' hm
      split at h
      · cases h
      · rename_i Q hsk
        split at h
        · rename_i hp
          subst hp
          cases h
          exact ⟨Q, hm, hsk⟩
        · cases h
      · rename_i Q i P hsk
        split at h
        · split at h
          · cases h
          · split at h
            · split at h
              · cases h
              · split at h
                · split at h <;> cases h
                · cases h
                · split at h <;> cases h
            · cases h
            · split at h <;> cases h
        · cases h
  · cases h

/-- A step to the next word: the joins at `k`, the pending states kept, and the current state
extended. -/
theorem stepR_next {ps : List Param} {Pall : List CI} {k : Nat} {cur : Option CState}
    {pend : List (Nat × CState)} {k2 : Nat} {cur2 : Option CState} {pend2 : List (Nat × CState)}
    (h : stepR ps Pall k cur pend = .next k2 cur2 pend2) :
    ∃ cur' pend', mergeAt k cur pend = some (cur', pend') ∧ (∀ e ∈ pend', e ∈ pend2) ∧
      ∀ A, cur' = some A → (∃ Y, cur2 = some Y ∧ CLe A Y) ∨ (∃ e ∈ pend2, CLe A e.2) := by
  unfold stepR at h
  split at h
  · split at h
    · cases h
    · rename_i cur' pend' hm
      refine ⟨cur', pend', hm, ?_⟩
      split at h
      · cases h
      · split at h <;> cases h
      · rename_i Q i P hsk
        split at h
        · split at h
          · cases h
            exact ⟨fun e he => he, fun A hA => by cases hA⟩
          · rename_i A
            split at h
            · split at h
              · cases h
              · split at h
                · split at h
                  · cases h
                    exact ⟨fun e he => he, fun A' hA' => by
                      cases hA'; exact .inl ⟨_, rfl, CLe.refl _⟩⟩
                  · cases h
                    exact ⟨fun e he => List.mem_cons_of_mem _ he, fun A' hA' => by
                      cases hA'; exact .inr ⟨_, List.mem_cons_self .., CLe.refl _⟩⟩
                · cases h
                  exact ⟨fun e he => he, fun A' hA' => by
                    cases hA'; exact .inl ⟨_, rfl, CLe.refl _⟩⟩
                · split at h
                  · cases h
                    exact ⟨fun e he => List.mem_cons_of_mem _ he, fun A' hA' => by
                      cases hA'
                      exact .inl ⟨_, rfl, Nat.le_refl _, fun _ h => h, fun _ h => h⟩⟩
                  · cases h
            · cases h
            · split at h
              · rename_i A' hA'
                cases h
                exact ⟨fun e he => he, fun A'' hA'' => by
                  cases hA''; exact .inl ⟨_, rfl, stepF_le hA'⟩⟩
              · cases h
        · cases h
  · cases h

theorem CFacts.head {b : BitVec 64} {code : Array (BitVec 32)} {k : Nat} {i : CI} {P : List CI}
    (h : CFacts b code k (i :: P)) : i.Ok b code k := by
  cases h with
  | cons hI _ => exact hI

theorem runS_le {ps : List Param} : ∀ {A B : CState} {k : Nat} (Q : List CI),
    runS ps A k Q = some B → CLe A B
  | A, B, k, [], h => by simp only [runS, Option.some.injEq] at h; subst h; exact CLe.refl _
  | A, B, k, i :: Q, h => by
    simp only [runS] at h
    split at h
    · split at h
      · rename_i A' hA'
        exact (stepF_le hA').trans (runS_le Q h)
      · cases h
    · cases h

theorem exitState_le (L : LShape) (bd : LoopBind) (B : CState) : CLe B (exitState L bd B) :=
  ⟨Nat.le_refl _, fun _ h => h, fun _ h => h⟩

theorem invState_le (A0 : CState) (L : LShape) (K : LKeep) : CLe A0 (invState A0 L K) :=
  ⟨Nat.le_refl _, fun _ h => h, fun _ h => h⟩

/-- `loopItem` extends the state. -/
theorem loopItem_le {ps : List Param} {k : Nat} {A0 : CState} {P : List CI} {k' : Nat}
    {AX : CState} (h : loopItem ps k A0 P = some (k', AX)) : CLe A0 AX := by
  obtain ⟨L, K, B, Q, R, cls, n, j, c, E, U, -, -, -, -, -, -, -, hrun, -, -, -, -, -, rfl⟩ :=
    loopItem_spec h
  exact (invState_le A0 L K).trans ((runS_le Q hrun).trans (exitState_le _ _ _))

theorem loopStep_spec {ps : List Param} {Pall : List CI} {k : Nat} {cur : Option CState}
    {pend : List (Nat × CState)} {k' : Nat} {A' : CState} {pend' : List (Nat × CState)}
    (h : loopStep ps Pall k cur pend = some (k', A', pend')) :
    ∃ A Q P, mergeAt k cur pend = some (some A, pend') ∧ skipW Pall k = some (Q, P) ∧
      loopItem ps k A P = some (k', A') := by
  unfold loopStep at h
  split at h
  · split at h
    · rename_i A pend'' hm
      split at h
      · rename_i Q P hsk
        obtain ⟨⟨k2, A2⟩, h1, h2⟩ := Option.map_eq_some_iff.mp h
        simp only [Prod.mk.injEq] at h2
        obtain ⟨rfl, rfl, rfl⟩ := h2
        exact ⟨A, Q, P, hm, hsk, h1⟩
      · cases h
    · cases h
  · cases h

/-- **Every state of the analysis extends to the final state.** -/
theorem runF_le {ps : List Param} {lp : Bool} {Pall : List CI} : ∀ (fuel k : Nat)
    (cur : Option CState) (pend : List (Nat × CState)) {Af : CState},
    runF ps lp Pall fuel k cur pend = some Af →
    (∀ X, cur = some X → CLe X Af) ∧ ∀ e ∈ pend, CLe e.2 Af
  | 0, _, _, _, _, h => by simp [runF] at h
  | fuel + 1, k, cur, pend, Af, h => by
    simp only [runF] at h
    split at h
    · rename_i k' A' pend' hl
      have hl' : loopStep ps Pall k cur pend = some (k', A', pend') := by
        cases lp <;> simp_all
      obtain ⟨g1, g2⟩ := runF_le fuel k' (some A') pend' h
      obtain ⟨A, Q, P, hm, -, hli⟩ := loopStep_spec hl'
      obtain ⟨-, h2, h3⟩ := mergeAt_spec k pend cur hm
      have hC : ∀ X, (cur = some X ∨ (k, X) ∈ pend) → CLe X Af := fun X hX => by
        obtain ⟨C, hC, hle, -⟩ := h3 X hX
        cases hC
        exact hle.trans ((loopItem_le hli).trans (g1 _ rfl))
      refine ⟨fun X hX => hC X (.inl hX), fun e he => ?_⟩
      by_cases hk : e.1 = k
      · exact hC e.2 (.inr (by rw [← hk]; exact he))
      · exact g2 e (h2 e he hk)
    split at h
    · rename_i r hs
      subst h
      obtain ⟨Q, hm, -⟩ := stepR_done hs
      obtain ⟨-, h2, h3⟩ := mergeAt_spec k pend cur hm
      refine ⟨fun X hX => ?_, fun e he => ?_⟩
      · obtain ⟨C, hC, hle, -⟩ := h3 X (.inl hX)
        cases hC; exact hle
      · by_cases hk : e.1 = k
        · obtain ⟨C, hC, hle, -⟩ := h3 e.2 (.inr (by rw [← hk]; exact he))
          cases hC; exact hle
        · cases h2 e he hk
    · rename_i k2 cur2 pend2 hs
      obtain ⟨g1, g2⟩ := runF_le fuel k2 cur2 pend2 h
      obtain ⟨cur', pend', hm, hsub, hA⟩ := stepR_next hs
      obtain ⟨-, h2, h3⟩ := mergeAt_spec k pend cur hm
      have hC : ∀ X, (cur = some X ∨ (k, X) ∈ pend) → CLe X Af := fun X hX => by
        obtain ⟨C, hC, hle, -⟩ := h3 X hX
        rcases hA C hC with ⟨Y, hY, hle'⟩ | ⟨e, he, hle'⟩
        · exact hle.trans (hle'.trans (g1 Y hY))
        · exact hle.trans (hle'.trans (g2 e he))
      refine ⟨fun X hX => hC X (.inl hX), fun e he => ?_⟩
      by_cases hk : e.1 = k
      · exact hC e.2 (.inr (by rw [← hk]; exact he))
      · exact g2 e (hsub e (h2 e he hk))

/-- The cases of a step from the current state `A` at the wave's word. -/
theorem stepR_cases {ps : List Param} {Pall : List CI} {k : Nat} {cur : Option CState}
    {pend pend' : List (Nat × CState)} {A : CState} {k2 : Nat} {cur2 : Option CState}
    {pend2 : List (Nat × CState)} (h : stepR ps Pall k cur pend = .next k2 cur2 pend2)
    (hm : mergeAt k cur pend = some (some A, pend')) :
    ∃ Q i P, skipW Pall k = some (Q, i :: P) ∧ 0 < i.size ∧
      ((i.isBrz = false ∧ ∃ A'', A.step ps k P i = some A'' ∧ k2 = k + i.size ∧
          cur2 = some { A'' with pc := A.pc, scc := if i.keepsScc then A''.scc else none } ∧
          pend2 = pend') ∨
       (∃ cls n j tg c, i = .brc cls n j tg ∧ takenC A cls = some c ∧
         ((c.decide? = some true ∧ tg ≤ k ∧ k2 = tg ∧ cur2 = some A ∧ pend2 = pend') ∨
          (c.decide? = some true ∧ k2 = k + n ∧ cur2 = none ∧ pend2 = (tg, A) :: pend') ∨
          (c.decide? = some false ∧ k2 = k + n ∧ cur2 = some A ∧ pend2 = pend') ∨
          (c.decide? = none ∧ k2 = k + n ∧
            cur2 = some { A with pc := BExpr.mkAnd A.pc (.not c) } ∧
            pend2 = (tg, { A with pc := BExpr.mkAnd A.pc c }) :: pend')))) := by
  unfold stepR at h
  split at h
  · rw [hm] at h
    simp only at h
    split at h
    · cases h
    · split at h <;> cases h
    · rename_i Q i P hsk
      split at h
      · rename_i hsz
        refine ⟨Q, i, P, hsk, hsz, ?_⟩
        split at h
        · rename_i cls n j tg
          split at h
          · cases h
          · rename_i c hc
            refine .inr ⟨cls, n, j, tg, c, rfl, hc, ?_⟩
            split at h
            · rename_i hd
              split at h
              · rename_i hle
                cases h
                exact .inl ⟨hd, hle, rfl, rfl, rfl⟩
              · cases h
                exact .inr (.inl ⟨hd, rfl, rfl, rfl⟩)
            · rename_i hd
              cases h
              exact .inr (.inr (.inl ⟨hd, rfl, rfl, rfl⟩))
            · rename_i hd
              split at h
              · cases h
                exact .inr (.inr (.inr ⟨hd, rfl, rfl, rfl⟩))
              · cases h
        · cases h
        · rename_i hnb hnc
          split at h
          · rename_i A' hA'
            cases h
            obtain ⟨A'', h1, rfl⟩ := Option.map_eq_some_iff.mp hA'
            refine .inl ⟨?_, A'', h1, rfl, rfl, rfl⟩
            cases i <;> simp_all [CI.isBrz]
          · cases h
      · cases h
  · cases h

/-! ## Branches -/

section
variable {ps : List Param} {M : Bytes} {s0 : WaveState cfg} {E : Nat → Env}
  [hE : EnvOkC ps M s0 E]

/-- **A SOPP branch is taken exactly when its abstract condition holds.** -/
theorem takenC_sound {A : CState} {cls : Nat} {c : BExpr} {t : WaveState cfg} {Mt : Bytes}
    (h : takenC A cls = some c) (hR : CRelU ps M s0 E A t Mt) :
    ∀ l < 32, brCond cls t = c.eval (E l) := by
  intro l hl
  unfold takenC at h
  split at h
  · cases h; rfl
  · obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.mp h
    simp only [brCond, BExpr.eval, hR.scc x hx l hl]
  · simp only [brCond, hR.scc c h l hl]
  · cases h

theorem crelU_brPostC {A : CState} {t : WaveState cfg} {Mt : Bytes} (hR : CRelU ps M s0 E A t Mt)
    (c : Bool) (n j : Nat) : CRelU ps M s0 E A (brPostC c t n j) Mt :=
  ⟨crel_keep hR.rel (execOf_brPostC c t n j) (wm_brPostC c t n j)
    (fun _ _ => readCell_brPostC c t n j (by simp) (by simp))
    (fun _ _ => readCell_brPostC c t n j (by simp) (by simp))
    (readCell_brPostC c t n j (by simp) (by simp)), hR.pc,
    fun x hx l hl => by rw [sccOf_brPostC]; exact hR.scc x hx l hl⟩

theorem crelU_withPc {A : CState} {t : WaveState cfg} {Mt : Bytes} (hR : CRelU ps M s0 E A t Mt)
    {p : BExpr} (hp : ∀ l < 32, p.eval (E l) = true) :
    CRelU ps M s0 E { A with pc := p } t Mt :=
  ⟨crel_congr hR.rel rfl rfl rfl rfl rfl rfl, hp, hR.scc⟩

end

/-! ## Loops -/

section
variable {ps : List Param} {M : Bytes} {s0 : WaveState cfg}

/-- **Items without a branch** (`runS`), as continuations: from the run invariant at word `k`
and a wave that meets `A`, the machine reaches word `k + sizeOf Q` with a wave that meets `B`. -/
theorem body_reach (hrel : ∀ k, inp.releases k = []) {E : Nat → Env} [EnvOkC ps M s0 E]
    {b : BitVec 64} {code : Array (BitVec 32)} {L : Layout} (G : Isa.cdna5.State cfg → Prop)
    (hG : ∀ {st u : Isa.cdna5.State cfg} {t : WaveState cfg} {Mt : Bytes} {k : Nat},
      MInv inp b code {} L st t Mt → t.pc = b + BitVec.ofNat 64 (4 * k) → k < code.size →
      (mmachine cfg Table.forms5 inp).step b () st = .next u → G u → G st) :
    ∀ (Q R : List CI) (k : Nat) (A B : CState) (st : Isa.cdna5.State cfg) (t : WaveState cfg)
      (Mt : Bytes), runS ps A k Q = some B → CFacts b code k (Q ++ R) → CBnd ps L M s0 B →
      MInv inp b code {} L st t Mt → t.pc = b + BitVec.ofNat 64 (4 * k) →
      CRelU ps M s0 E A t Mt →
      (∀ u t' Mt', MInv inp b code {} L u t' Mt' →
        t'.pc = b + BitVec.ofNat 64 (4 * (k + sizeOf Q)) → CRelU ps M s0 E B t' Mt' → G u) →
      G st
  | [], R, k, A, B, st, t, Mt, h, _, _, hJ, hpc, hR, K => by
    simp only [runS, Option.some.injEq] at h
    subst h
    exact K st t Mt hJ (by simpa [sizeOf] using hpc) hR
  | i :: Q, R, k, A, B, st, t, Mt, h, hF, hB, hJ, hpc, hR, K => by
    simp only [runS] at h
    split at h
    · rename_i hc
      obtain ⟨hsz, hbr⟩ := hc
      split at h
      · rename_i A' hA'
        obtain ⟨A'', hst, rfl⟩ := Option.map_eq_some_iff.mp hA'
        cases hF with
        | cons hI hP =>
        have hnb : i.isBrz = false := by cases i <;> simp_all [CI.isBr, CI.isBrz]
        have hB'' : CBnd ps L M s0 A'' := hB.of_le
          ((⟨Nat.le_refl _, fun _ h => h, fun _ h => h⟩ : CLe A''
            { A'' with pc := A.pc, scc := if i.keepsScc then A''.scc else none }).trans
            (runS_le Q h))
        obtain ⟨u, t', Mt', h1, hk, hJ', hpc', hR', hscc⟩ :=
          item_sound hrel hI hnb hst hJ hpc hR.rel hB''
        have hRU : CRelU ps M s0 E
            { A'' with pc := A.pc, scc := if i.keepsScc then A''.scc else none } t' Mt' := by
          refine ⟨crel_congr hR' rfl rfl rfl rfl rfl rfl, hR.pc, fun x hx l hl => ?_⟩
          simp only at hx
          split at hx
          · rename_i hks
            exact hscc hks hR.scc x hx l hl
          · cases hx
        refine hG hJ hpc hk h1 (body_reach hrel G hG Q R _ _ B u t' Mt' h hP hB hJ' hpc' hRU ?_)
        intro u2 t2 M2 hJ2 hpc2 hR2
        exact K u2 t2 M2 hJ2 (by simpa [sizeOf, Nat.add_assoc] using hpc2) hR2
      · cases h
    · cases h

/-- **A loop** (`loopItem`), as a continuation: from the run invariant at the header word `k`
and a wave that meets the state on entry `A0`, the machine runs every iteration and reaches
the word `k'` after the loop with a wave that meets the state after the loop `AX`. The proof is
by induction on the iterations left: in iteration `j` the wave meets the invariant in the
environments `itEnv E step init j` (`crel_entry`, `crel_next`); the branch is taken exactly when
`j + 1` is below the trip count of every lane (`cntOf_sound`), and after the last iteration the
wave meets `AX` (`crel_exit`). -/
theorem loop_reach (hrel : ∀ k, inp.releases k = []) {E : Nat → Env} [hE : EnvOkC ps M s0 E]
    {b : BitVec 64} {code : Array (BitVec 32)} {L : Layout} (G : Isa.cdna5.State cfg → Prop)
    (hG : ∀ {st u : Isa.cdna5.State cfg} {t : WaveState cfg} {Mt : Bytes} {k : Nat},
      MInv inp b code {} L st t Mt → t.pc = b + BitVec.ofNat 64 (4 * k) → k < code.size →
      (mmachine cfg Table.forms5 inp).step b () st = .next u → G u → G st)
    {k : Nat} {A0 : CState} {P : List CI} {k' : Nat} {AX : CState}
    (h : loopItem ps k A0 P = some (k', AX)) (hF : CFacts b code k P) (hB : CBnd ps L M s0 AX)
    {st : Isa.cdna5.State cfg} {t : WaveState cfg} {Mt : Bytes}
    (hJ : MInv inp b code {} L st t Mt) (hpc : t.pc = b + BitVec.ofNat 64 (4 * k))
    (hR : CRelU ps M s0 E A0 t Mt)
    (K : ∀ u t' Mt', MInv inp b code {} L u t' Mt' → t'.pc = b + BitVec.ofNat 64 (4 * k') →
      CRelU ps M s0 E AX t' Mt' → G u) : G st := by
  obtain ⟨Ls, Ks, B, Q, R, cls, n, jj, c, cn, U, hlen, hout, hg, hpcf, rfl, hn, rfl, hrun, hchk,
    hra, hrc, hc, hcnt, rfl⟩ := loopItem_spec h
  have hLC := loopCheck_spec hchk
  have hCnt := cntOf_sound hcnt
  have hBB : CBnd ps L M s0 B := hB.of_le (exitState_le _ _ _)
  have hF' : CFacts b code k (Q ++ CI.brc cls n jj k :: R) := hF
  have hFb := cfacts_append Q hF'
  have hI : CI.Ok b code (k + sizeOf Q) (CI.brc cls n jj k) := hFb.head
  have hkb : k + sizeOf Q < code.size := CFacts.lt hFb (by simpa [CI.size] using hn)
  -- the trip count of lane `l`
  let T : Nat → Nat := fun l => eqCount (cn.eval (E l))
  have hpcA0 : ∀ l < 32, A0.pc.eval (E l) = true := hR.pc
  have key : ∀ (m j : Nat) (st : Isa.cdna5.State cfg) (t : WaveState cfg) (Mt : Bytes),
      (∀ l < 32, j < T l) → T 0 ≤ j + m → MInv inp b code {} L st t Mt →
      t.pc = b + BitVec.ofNat 64 (4 * k) →
      CRelU ps M s0 (itEnv E (stepOfB Ls B) Ls.init j) (invState A0 Ls Ks) t Mt → G st := by
    intro m
    induction m with
    | zero =>
      intro j st t Mt hj hm
      have := hj 0 (by decide)
      omega
    | succ m ih =>
      intro j st t Mt hj hm hJ hpc hRj
      haveI := envOkC_it (M := M) (s0 := s0) (E := E) hlen (stepOfB Ls B) Ls.init j
      refine body_reach hrel G hG Q (CI.brc cls n jj k :: R) k _ B st t Mt hrun hF' hBB hJ hpc hRj
        ?_
      intro u t' Mt' hJ' hpc' hRB
      obtain ⟨u', h1, hJ''⟩ := minv_brc hrel hI hJ' hpc'
      have hcond := takenC_sound hc hRB
      have hcv : ∀ l < 32, brCond cls t' = decide (j + 1 < T l) := fun l hl => by
        rw [hcond l hl]
        exact (hCnt.2 (E l)).2 _ j (hj l hl)
      have hRb := crelU_brPostC hRB (brCond cls t') n jj
      have hpcB : ∀ l < 32, A0.pc.eval (itEnv E (stepOfB Ls B) Ls.init j l) = true := fun l hl => by
        have := hRB.pc l hl
        rwa [hLC.pc] at this
      refine hG hJ' hpc' hkb h1 ?_
      cases hbc : brCond cls t' with
      | true =>
        have hj' : ∀ l < 32, j + 1 < T l := fun l hl => by
          have := hcv l hl; rw [hbc] at this
          exact of_decide_eq_true this.symm
        refine ih (j + 1) _ _ Mt' hj' (by omega) hJ'' (brPostC_pc_taken hI hpc' hbc) ?_
        refine ⟨crel_next hRb.rel hout hg hLC, fun l hl => ?_, fun x hx => by
          simp [invState] at hx⟩
        simp only [invState]
        rw [bexpr_move (fun l => (itEnv_agree E (stepOfB Ls B) Ls.init j l).symm.trans
          (itEnv_agree E (stepOfB Ls B) Ls.init (j + 1) l)) hpcf l]
        exact hpcB l hl
      | false =>
        have hj' : ∀ l < 32, j + 1 = T l := fun l hl => by
          have := hcv l hl; rw [hbc] at this
          have h2 := of_decide_eq_false this.symm
          have := hj l hl
          omega
        have hpc2 := brPostC_pc_fall (n := n) (j := jj) b hpc' hbc
        refine K u' _ Mt' hJ'' (by rw [hpc2]) ⟨crel_exit hRb.rel hLC hg hj', fun l hl => ?_,
          fun x hx => by simp [exitState] at hx⟩
        simp only [exitState, hLC.pc]
        exact hpcA0 l hl
  have hT0 : ∀ l < 32, 0 < T l := fun l _ => eqCount_pos _
  haveI := envOkC_it (M := M) (s0 := s0) (E := E) hlen (stepOfB Ls B) Ls.init 0
  refine key (2 ^ 32) 0 st t Mt hT0 (by have := eqCount_le (cn.eval (E 0)); omega) hJ hpc ?_
  refine ⟨crel_entry (stepOfB Ls B) hR.rel hout hg hLC hra hrc, fun l hl => ?_, fun x hx => by
    simp [invState] at hx⟩
  simp only [invState]
  rw [bexpr_move (itEnv_agree E _ _ 0) hpcf l]
  exact hpcA0 l hl

end

/-! ## The run -/

/-- **The machine run of a body with uniform branches.** From the run invariant at word `w`, where
the analysis has the current state or a pending state `X`, a wave and bytes that meet `X`, and
the accesses of the final state allowed, the machine region reaches its exit, where the run
invariant holds with a wave and bytes that meet the final state. -/
theorem runF_reach (hrel : ∀ k, inp.releases k = []) {ps : List Param} {M : Bytes}
    {s0 : WaveState cfg} {E : Nat → Env} [EnvOkC ps M s0 E] {b : BitVec 64} {code : Array (BitVec 32)} {L : Layout}
    (hs : code.size < 2 ^ 32) (Pr : Isa.cdna5.State cfg → Prop) {lp : Bool} {Pall : List CI}
    (hF : CFacts b code 0 Pall) :
    ∀ (fuel k : Nat) (cur : Option CState) (pend : List (Nat × CState)) (Af : CState),
      runF ps lp Pall fuel k cur pend = some Af → CBnd ps L M s0 Af →
      ∀ (w : Nat) (X : CState) (st : Isa.cdna5.State cfg) (t : WaveState cfg) (Mt : Bytes),
        ((w = k ∧ cur = some X) ∨ (w, X) ∈ pend) → MInv inp b code {} L st t Mt →
        t.pc = b + BitVec.ofNat 64 (4 * w) → CRelU ps M s0 E X t Mt →
        ∃ u v Mv, Reach ((mregion b code.size Pr).sys (mmachine cfg Table.forms5 inp))
            ((mregion b code.size Pr).exitTest (mmachine cfg Table.forms5 inp)) st (.exit u) ∧
          MInv inp b code {} L u v Mv ∧ CRel ps M s0 E Af v Mv
  | 0, _, _, _, _, h, _, _, _, _, _, _, _, _, _, _ => by simp [runF] at h
  | fuel + 1, k, cur, pend, Af, h, hB, w, X, st, t, Mt, hpos, hJ, hpc, hR => by
    simp only [runF] at h
    split at h
    · rename_i k' A' pend' hl
      have hl' : loopStep ps Pall k cur pend = some (k', A', pend') := by
        cases lp <;> simp_all
      obtain ⟨A, Q, P, hm, hsk, hli⟩ := loopStep_spec hl'
      obtain ⟨-, h2, h3⟩ := mergeAt_spec k pend cur hm
      by_cases hat : w = k ∧ (cur = some X ∨ (k, X) ∈ pend)
      · obtain ⟨rfl, hX⟩ := hat
        obtain ⟨C, hC, -, hCR⟩ := h3 X hX
        cases hC
        have hRA := hCR hR
        obtain ⟨hPQ, hQ⟩ := skipW_spec Pall w hsk
        have hFe := cfacts_append Q (hPQ ▸ hF : CFacts b code 0 (Q ++ P))
        rw [Nat.zero_add, hQ] at hFe
        have hBX : CBnd ps L M s0 A' := hB.of_le ((runF_le fuel _ _ _ h).1 _ rfl)
        exact loop_reach hrel
          (fun st => ∃ u v Mv, Reach ((mregion b code.size Pr).sys (mmachine cfg Table.forms5 inp))
            ((mregion b code.size Pr).exitTest (mmachine cfg Table.forms5 inp)) st (.exit u) ∧
            MInv inp b code {} L u v Mv ∧ CRel ps M s0 E Af v Mv)
          (fun hJ hpc hk h1 ⟨v, w', Mw, hv, hJv, hRv⟩ =>
            ⟨v, w', Mw, reach_step hJ hpc hk hs h1 hv, hJv, hRv⟩)
          hli hFe hBX hJ hpc hRA (fun u t' Mt' hJ' hpc' hR' =>
            runF_reach hrel hs Pr hF fuel k' (some A') pend' Af h hB k' A' u t' Mt'
              (.inl ⟨rfl, rfl⟩) hJ' hpc' hR')
      · have hp : (w, X) ∈ pend ∧ w ≠ k := by
          rcases hpos with ⟨rfl, hc⟩ | hp
          · exact absurd ⟨rfl, .inl hc⟩ hat
          · refine ⟨hp, fun hw => hat ⟨hw, .inr ?_⟩⟩
            rw [← hw]; exact hp
        exact runF_reach hrel hs Pr hF fuel _ _ _ Af h hB w X st t Mt
          (.inr (h2 _ hp.1 hp.2)) hJ hpc hR
    split at h
    · rename_i r hs'
      subst h
      obtain ⟨Q, hm, hsk⟩ := stepR_done hs'
      obtain ⟨-, h2, h3⟩ := mergeAt_spec k pend cur hm
      have hX : w = k ∧ (cur = some X ∨ (k, X) ∈ pend) := by
        rcases hpos with ⟨rfl, hc⟩ | hp
        · exact ⟨rfl, .inl hc⟩
        · by_cases hw : w = k
          · subst hw; exact ⟨rfl, .inr hp⟩
          · cases h2 _ hp hw
      obtain ⟨rfl, hX⟩ := hX
      obtain ⟨C, hC, -, hCR⟩ := h3 X hX
      cases hC
      obtain ⟨hPQ, hQ⟩ := skipW_spec Pall w hsk
      have hFe := cfacts_append Q (hPQ ▸ hF : CFacts b code 0 (Q ++ []))
      rw [Nat.zero_add, hQ] at hFe
      cases hFe
      exact ⟨st, t, Mt, reach_end hJ hpc hs, hJ, (hCR hR).rel⟩
    · rename_i k2 cur2 pend2 hs'
      obtain ⟨cur', pend', hm, hsub, -⟩ := stepR_next hs'
      obtain ⟨-, h2, h3⟩ := mergeAt_spec k pend cur hm
      by_cases hat : w = k ∧ (cur = some X ∨ (k, X) ∈ pend)
      · obtain ⟨rfl, hX⟩ := hat
        obtain ⟨A, hC, -, hCR⟩ := h3 X hX
        subst hC
        have hRA := hCR hR
        obtain ⟨Q, i, P, hsk, hsz, hcase⟩ := stepR_cases hs' hm
        obtain ⟨hPQ, hQ⟩ := skipW_spec Pall w hsk
        have hFe := cfacts_append Q (hPQ ▸ hF : CFacts b code 0 (Q ++ i :: P))
        rw [Nat.zero_add, hQ] at hFe
        cases hFe with
        | cons hI hP =>
        rcases hcase with ⟨hnb, A'', hst, rfl, rfl, rfl⟩ | ⟨cls, n, j, tg, c, rfl, hc, hcase⟩
        · have hB'' : CBnd ps L M s0 A'' := hB.of_le
            ((⟨Nat.le_refl _, fun _ h => h, fun _ h => h⟩ : CLe A''
              { A'' with pc := A.pc, scc := if i.keepsScc then A''.scc else none }).trans
              ((runF_le fuel _ _ _ h).1 _ rfl))
          obtain ⟨u, t', Mt', h1, hk, hJ', hpc', hR', hscc⟩ :=
            item_sound hrel hI hnb hst hJ hpc hRA.rel hB''
          have hRU : CRelU ps M s0 E
              { A'' with pc := A.pc, scc := if i.keepsScc then A''.scc else none } t' Mt' := by
            refine ⟨crel_congr hR' rfl rfl rfl rfl rfl rfl, hRA.pc, fun x hx l hl => ?_⟩
            simp only at hx
            split at hx
            · rename_i hks
              exact hscc hks hRA.scc x hx l hl
            · cases hx
          obtain ⟨v, w', Mw, hv, hJv, hRv⟩ := runF_reach hrel hs Pr hF fuel _ _ _ Af h hB _ _ u
            t' Mt' (.inl ⟨rfl, rfl⟩) hJ' hpc' hRU
          exact ⟨v, w', Mw, reach_step hJ hpc hk hs h1 hv, hJv, hRv⟩
        · obtain ⟨u, h1, hJ'⟩ := minv_brc hrel hI hJ hpc
          have hk := hI.1
          have hcond := takenC_sound hc hRA
          have hRb := crelU_brPostC hRA (brCond cls t) n j
          have hstep : ∀ {k2 : Nat} {cur2 : Option CState} {pend2 : List (Nat × CState)}
              {w2 : Nat} {Y : CState}, runF ps lp Pall fuel k2 cur2 pend2 = some Af →
              ((w2 = k2 ∧ cur2 = some Y) ∨ (w2, Y) ∈ pend2) →
              (brPostC (brCond cls t) t n j).pc = b + BitVec.ofNat 64 (4 * w2) →
              CRelU ps M s0 E Y (brPostC (brCond cls t) t n j) Mt →
              ∃ u v Mv, Reach ((mregion b code.size Pr).sys (mmachine cfg Table.forms5 inp))
                  ((mregion b code.size Pr).exitTest (mmachine cfg Table.forms5 inp)) st
                  (.exit u) ∧ MInv inp b code {} L u v Mv ∧ CRel ps M s0 E Af v Mv := by
            intro k2 cur2 pend2 w2 Y hr hp hpc2 hRY
            obtain ⟨v, w', Mw, hv, hJv, hRv⟩ := runF_reach hrel hs Pr hF fuel _ _ _ Af hr hB _ _ u
              _ Mt hp hJ' hpc2 hRY
            exact ⟨v, w', Mw, reach_step hJ hpc hk hs h1 hv, hJv, hRv⟩
          have htrue : c.decide? = some true → brCond cls t = true := fun hd => by
            rw [hcond 0 (by decide), BExpr.decide?_sound hd]
          have hfalse : c.decide? = some false → brCond cls t = false := fun hd => by
            rw [hcond 0 (by decide), BExpr.decide?_sound hd]
          rcases hcase with ⟨hd, -, rfl, rfl, rfl⟩ | ⟨hd, rfl, rfl, rfl⟩ | ⟨hd, rfl, rfl, rfl⟩ |
            ⟨hd, rfl, rfl, rfl⟩
          · exact hstep h (.inl ⟨rfl, rfl⟩) (brPostC_pc_taken hI hpc (htrue hd)) hRb
          · exact hstep h (.inr (List.mem_cons_self ..)) (brPostC_pc_taken hI hpc (htrue hd)) hRb
          · exact hstep h (.inl ⟨rfl, rfl⟩) (brPostC_pc_fall b hpc (hfalse hd)) hRb
          · cases hb : brCond cls t
            · refine hstep h (.inl ⟨rfl, rfl⟩) (brPostC_pc_fall b hpc hb) (crelU_withPc hRb ?_)
              intro l hl
              rw [BExpr.eval_mkAnd, hRA.pc l hl]
              simp only [BExpr.eval, ← hcond l hl, hb, Bool.not_false, Bool.and_self]
            · refine hstep h (.inr (List.mem_cons_self ..)) (brPostC_pc_taken hI hpc hb)
                (crelU_withPc hRb ?_)
              intro l hl
              rw [BExpr.eval_mkAnd, hRA.pc l hl, ← hcond l hl, hb, Bool.and_self]
      · have hp : (w, X) ∈ pend ∧ w ≠ k := by
          rcases hpos with ⟨rfl, hc⟩ | hp
          · exact absurd ⟨rfl, .inl hc⟩ hat
          · refine ⟨hp, fun hw => hat ⟨hw, .inr ?_⟩⟩
            rw [← hw]; exact hp
        exact runF_reach hrel hs Pr hF fuel _ _ _ Af h hB w X st t Mt
          (.inr (hsub _ (h2 _ hp.1 hp.2))) hJ hpc hR

end RjLLVM.Gen.CFG.Target
