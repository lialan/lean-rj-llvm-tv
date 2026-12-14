-- SPDX-License-Identifier: MIT
import RjLLVM.Gen.CFG.Target.Sound

/-!
# Control flow, target side: the relation across the iterations of a loop

A loop that `loopItem` accepts runs its body from one abstract state, the invariant
`invState A0 L K`. In iteration `j` the invariant describes the wave in the environment
`itEnv E step init j l`: the environment `E l` of the loop's entry with the placeholder
`arg accIx` set to the accumulator after `j` iterations (`accAt`) and `arg idxIx` set to `j`.

* `loopItem_spec`: what `loopItem` checked;
* `crel_entry`: the state on entry meets the invariant in iteration `0`;
* `crel_next`: the state after the body in iteration `j` meets the invariant in iteration
  `j + 1`;
* `crel_exit`: the state after the body in the last iteration `j` (`j + 1` is the trip count)
  meets the state after the loop (`exitState`) in `E`: the accumulator is the fold.
-/

set_option maxRecDepth 100000
set_option linter.unusedSectionVars false

namespace RjLLVM.Gen.CFG.Target

open RjIsa RjIsa.Machine RjIsa.Exec RjIsa.Mem RjIsa.Logic RjIsa.Logic.Cdna5
  RjIsa.Logic.Examples.Cdna5 RjIsa.Logic.Cdna5.Auto
open RjIsa.Logic.Cdna5.MemLift hiding cfg
open RjLLVM.ISA
open RjLLVM.Gen.Target (SV argPtr tgtEnv sgExpr)

attribute [local instance high] RjLLVM.ISA.fillRegs
set_option hygiene false in
local notation "cfg" => @WaveConfig.gfx1250R RjLLVM.ISA.fillRegs

/-! ## What the analysis checked -/

theorem splitBody_spec : ∀ {P Q : List CI} {cls n j t : Nat},
    splitBody P = some (Q, cls, n, j, t) → ∃ R, P = Q ++ CI.brc cls n j t :: R
  | [], _, _, _, _, _, h => by simp [splitBody] at h
  | .brc cls n j t :: R, Q, _, _, _, _, h => by
    simp only [splitBody, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h
    exact ⟨R, rfl⟩
  | .brz .. :: _, _, _, _, _, _, h => by simp [splitBody] at h
  | .ti _ :: P, Q, _, _, _, _, h | .smask .. :: P, Q, _, _, _, _, h
  | .xe .. :: P, Q, _, _, _, _, h | .vcmp .. :: P, Q, _, _, _, _, h
  | .cnd .. :: P, Q, _, _, _, _, h | .scmp .. :: P, Q, _, _, _, _, h
  | .sarith .. :: P, Q, _, _, _, _, h => by
    simp only [splitBody] at h
    obtain ⟨⟨Q', x⟩, h1, h2⟩ := Option.map_eq_some_iff.mp h
    simp only [Prod.mk.injEq] at h2
    obtain ⟨rfl, rfl⟩ := h2
    obtain ⟨R, hR⟩ := splitBody_spec h1
    exact ⟨R, by rw [hR]; rfl⟩

theorem keepFix_spec {ps : List Param} {A0 : CState} {L : LShape} {k : Nat} {Q : List CI} :
    ∀ (n : Nat) (K : LKeep) {K' : LKeep} {B : CState}, keepFix ps A0 L k Q n K = some (K', B) →
      runS ps (invState A0 L K') k Q = some B
  | 0, _, _, _, h => by simp [keepFix] at h
  | n + 1, K, K', B, h => by
    simp only [keepFix] at h
    split at h
    · cases h
    · rename_i B' hB'
      split at h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact hB'
      · exact keepFix_spec n _ h

theorem loopTry_spec {ps : List Param} {A0 : CState} {k cls : Nat} {Q : List CI} {K0 : LKeep}
    {L : LShape} {AX : CState} (h : loopTry ps A0 k cls Q K0 L = some AX) :
    ∃ K B c E U, runS ps (invState A0 L K) k Q = some B ∧ loopCheck A0 L K B = true ∧
      A0.vg L.ra = .leaf L.init ∧ sgExpr ps (A0.sg L.rc) = some L.e0 ∧
      takenC B cls = some c ∧ cntOf c = some (E, U) ∧
      AX = exitState L ⟨xBase, E, L.init, stepOfB L B⟩ B := by
  unfold loopTry at h
  split at h
  · cases h
  · rename_i K B hK
    split at h
    · rename_i hc
      simp only [Bool.and_eq_true, beq_iff_eq] at hc
      split at h
      · cases h
      · rename_i c hc'
        split at h
        · cases h
        · rename_i E U hE
          split at h
          · cases h
          cases h
          exact ⟨K, B, c, E, U, keepFix_spec 4 K0 hK, hc.1.1, hc.1.2, hc.2, hc', hE, rfl⟩
    · cases h

/-- **What `loopItem` checked.** -/
theorem loopItem_spec {ps : List Param} {k : Nat} {A0 : CState} {P : List CI} {k' : Nat}
    {AX : CState} (h : loopItem ps k A0 P = some (k', AX)) :
    ∃ L K B Q R cls n j c E U,
      ps.length ≤ accIx ∧ A0.out = none ∧ A0.g.argsAll noLV = true ∧
      A0.pc.argsAll noLV = true ∧ P = Q ++ CI.brc cls n j k :: R ∧ 0 < n ∧
      k' = k + sizeOf Q + n ∧ runS ps (invState A0 L K) k Q = some B ∧
      loopCheck A0 L K B = true ∧ A0.vg L.ra = .leaf L.init ∧
      sgExpr ps (A0.sg L.rc) = some L.e0 ∧ takenC B cls = some c ∧ cntOf c = some (E, U) ∧
      AX = exitState L ⟨xBase, E, L.init, stepOfB L B⟩ B := by
  unfold loopItem at h
  split at h
  · rename_i hc
    obtain ⟨h1, h2, h3, h4⟩ := hc
    split at h
    · cases h
    · rename_i Q cls n j t hsp
      obtain ⟨R, hP⟩ := splitBody_spec hsp
      split at h
      · rename_i htk
        obtain ⟨rfl, hn⟩ := htk
        simp only at h
        split at h
        · cases h
        · obtain ⟨AX', h5, h6⟩ := Option.map_eq_some_iff.mp h
          simp only [Prod.mk.injEq] at h6
          obtain ⟨rfl, rfl⟩ := h6
          obtain ⟨L, -, hL⟩ := List.exists_of_findSome?_eq_some h5
          obtain ⟨K, B, c, E, U, a1, a2, a3, a4, a5, a6, a7⟩ := loopTry_spec hL
          exact ⟨L, K, B, Q, R, cls, n, j, c, E, U, h1, h2, h3, h4, hP, hn, rfl, a1, a2, a3, a4, a5,
            a6, a7⟩
      · cases h
  · cases h

/-- The facts `loopCheck` checks. -/
structure LCFacts (A0 : CState) (L : LShape) (K : LKeep) (B : CState) : Prop where
  ra : B.vg L.ra = .leaf (stepOfB L B)
  rc : ∃ eB, B.sg L.rc = .val eB ∧ LExpr.beq (rnormE eB) (rnormE L.next) = true
  init : L.init.argsAll noLV = true
  e0 : L.e0.argsAll noLV = true
  raK : L.ra ∉ K.v
  rcK : L.rc ∉ K.s
  rc101 : L.rc ≤ 101
  v : ∀ r ∈ K.v, B.vg r = A0.vg r ∧ (A0.vg r).argsAll noLV = true
  s : ∀ j ∈ K.s, j ≤ 101 ∧ B.sg j = A0.sg j ∧ svFree (A0.sg j) = true
  m : ∀ j ∈ K.m, j ≤ 101 ∧ B.sm j = A0.sm j ∧ obFree (A0.sm j) = true
  vcc : K.vcc = true → B.vcc = A0.vcc ∧ obFree A0.vcc = true
  g : B.g = A0.g
  out : B.out = none
  pc : B.pc = A0.pc

theorem loopCheck_spec {A0 : CState} {L : LShape} {K : LKeep} {B : CState}
    (h : loopCheck A0 L K B = true) : LCFacts A0 L K B := by
  unfold loopCheck at h
  simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq, decide_eq_true_eq,
    Bool.or_eq_true, Bool.not_eq_true'] at h
  obtain ⟨h, hpc⟩ := h
  obtain ⟨h, ho⟩ := h
  obtain ⟨h, hg⟩ := h
  obtain ⟨h, hvcc⟩ := h
  obtain ⟨h, hm⟩ := h
  obtain ⟨h, hs⟩ := h
  obtain ⟨h, hv⟩ := h
  obtain ⟨h, hrc1⟩ := h
  obtain ⟨h, hrcK⟩ := h
  obtain ⟨h, hraK⟩ := h
  obtain ⟨h, he⟩ := h
  obtain ⟨h, hi⟩ := h
  obtain ⟨hra, hrc⟩ := h
  refine ⟨?_, ?_, hi, he, hraK, hrcK, hrc1, fun r hr => hv r hr, fun j hj => ?_, fun j hj => ?_,
    fun hk => ?_, hg, ho, hpc⟩
  · unfold stepOfB
    revert hra
    cases B.vg L.ra <;> simp
  · revert hrc
    cases B.sg L.rc <;> simp
  · have := hs j hj; exact ⟨this.1.1, this.1.2, this.2⟩
  · have := hm j hj; exact ⟨this.1.1, this.1.2, this.2⟩
  · rcases hvcc with h1 | h1
    · rw [hk] at h1; cases h1
    · exact h1

/-! ## Environments -/

theorem _root_.RjLLVM.Gen.CFG.EnvAgree.mono {f g : Nat → Bool} {ρ ρ' : Env} (h : EnvAgree f ρ ρ')
    (hfg : ∀ i, g i = true → f i = true) : EnvAgree g ρ ρ' :=
  ⟨h.buf, h.lane, fun i hi => h.arg i (hfg i hi)⟩

/-- The environment of iteration `j`: the accumulator after `j` iterations, and `j`. -/
def itEnv (E : Nat → Env) (step init : LExpr) (j : Nat) : Nat → Env :=
  fun l => (E l).iter (accAt step (E l) (init.eval (E l)) j) j

theorem itEnv_agree (E : Nat → Env) (step init : LExpr) (j l : Nat) :
    EnvAgree noLV (E l) (itEnv E step init j l) :=
  agree_iter _ _ _

theorem argLt_noLV {n : Nat} (hn : n ≤ accIx) (i : Nat) (h : argLt n i = true) : noLV i = true := by
  simp only [argLt, decide_eq_true_eq] at h
  simp only [accIx] at hn
  unfold noLV accIx idxIx
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq]
  omega

theorem envOkC_it {ps : List Param} {M : Bytes} {s0 : WaveState cfg} {E : Nat → Env}
    [hE : EnvOkC ps M s0 E] (hn : ps.length ≤ accIx) (step init : LExpr) (j : Nat) :
    EnvOkC ps M s0 (itEnv E step init j) :=
  ⟨fun l => ((itEnv_agree E step init j l).symm.mono (argLt_noLV hn)).trans (hE.out l)⟩

theorem itEnv_acc (E : Nat → Env) (step init : LExpr) (j l : Nat) :
    (itEnv E step init j l).arg accIx = accAt step (E l) (init.eval (E l)) j :=
  iter_acc _ _ _

theorem itEnv_idx (E : Nat → Env) (step init : LExpr) (j l : Nat) :
    (itEnv E step init j l).arg idxIx = BitVec.ofNat 32 j :=
  iter_idx _ _ _

/-- A scalar value without placeholders in two environments that agree. -/
theorem svOk_move {M : Bytes} {s0 : WaveState cfg} {E E' : Nat → Env}
    (hAg : ∀ l, EnvAgree noLV (E l) (E' l)) {sv : SV} (hf : svFree sv = true) {v : BitVec 32}
    (h : SVOkE M s0 E sv v) : SVOkE M s0 E' sv v := by
  cases sv with
  | val e =>
    intro l hl
    rw [h l hl]
    exact LExpr.eval_agree (hAg l) hf
  | _ => exact h

theorem sv_sgExpr {ps : List Param} {M : Bytes} {s0 : WaveState cfg} {E : Nat → Env}
    [hE : EnvOkC ps M s0 E] {sv : SV} {v : BitVec 32} (h : SVOkE M s0 E sv v) {e : LExpr}
    (he : sgExpr ps sv = some e) {l : Nat} (hl : l < 32) : v = e.eval (E l) := by
  rcases sv with _ | _ | o | e' | _ <;> simp [sgExpr] at he
  · obtain ⟨i, hi, rfl⟩ := he
    simp only [SVOkE] at h
    rw [h]
    simp only [LExpr.eval]
    rw [(hE.out l).arg i (by simp [argLt, paramAt_lt hi])]
    simp only [tgtEnv, RjLLVM.Gen.Target.paramAt_spec hi]
  · subst he
    exact h l hl

theorem bexpr_move {E E' : Nat → Env} (hAg : ∀ l, EnvAgree noLV (E l) (E' l)) {b : BExpr}
    (hf : b.argsAll noLV = true) (l : Nat) : b.eval (E' l) = b.eval (E l) :=
  (BExpr.eval_agree (hAg l) hf).symm

theorem cexpr_move {E E' : Nat → Env} (hAg : ∀ l, EnvAgree noLV (E l) (E' l)) {c : CExpr}
    (hf : c.argsAll noLV = true) (l : Nat) : c.evalP (E' l) = c.evalP (E l) :=
  (CExpr.evalP_agree (hAg l) hf).symm

/-! ## The relation in another environment -/

section
variable {ps : List Param} {M : Bytes} {s0 : WaveState cfg}

/-- **The relation for another state in other environments**, cell by cell; no store. -/
theorem crel_move {E E' : Nat → Env} {A A' : CState} {t : WaveState cfg} {Mt : Bytes}
    (hR : CRel ps M s0 E A t Mt) (hout : A.out = none) (hout' : A'.out = none)
    (hg : ∀ l < 32, A'.g.eval (E' l) = A.g.eval (E l))
    (hsg : ∀ j ≤ 101, ∀ v, SVOkE M s0 E (A.sg j) v → SVOkE M s0 E' (A'.sg j) v)
    (hsm : ∀ j ≤ 101, ∀ b, A'.sm j = some b → ∃ b0, A.sm j = some b0 ∧
      ∀ l < 32, b.eval (E' l) = b0.eval (E l))
    (hvcc : ∀ b, A'.vcc = some b → ∃ b0, A.vcc = some b0 ∧ ∀ l < 32, b.eval (E' l) = b0.eval (E l))
    (hvg : ∀ r l, l < 32 → ∀ v, (A'.vg r).evalP (E' l) = some v → (A.vg r).evalP (E l) = some v) :
    CRel ps M s0 E' A' t Mt := by
  refine ⟨fun l hl => ?_, hR.wm, fun j hj => hsg j hj _ (hR.sg j hj), fun j hj b hb l hl => ?_,
    fun r l hl v hv => hR.vg r l hl v (hvg r l hl v hv), fun _ => hR.mem0 hout,
    (fun p e h => by rw [hout'] at h; cases h), fun b hb l hl => ?_⟩
  · rw [hg l hl]; exact hR.exec l hl
  · obtain ⟨b0, h0, he⟩ := hsm j hj b hb
    rw [he l hl]; exact hR.sm j hj b0 h0 l hl
  · obtain ⟨b0, h0, he⟩ := hvcc b hb
    rw [he l hl]; exact hR.vcc b0 h0 l hl

theorem form_eval (L : LShape) (E : Nat → Env) (step init : LExpr) (j l : Nat)
    (he : L.e0.argsAll noLV = true) :
    L.form.eval (itEnv E step init j l) =
      if L.up then L.e0.eval (E l) + BitVec.ofNat 32 j else L.e0.eval (E l) - BitVec.ofNat 32 j := by
  have h0 := LExpr.eval_agree (itEnv_agree E step init j l) he
  unfold LShape.form
  cases L.up <;> simp [LExpr.eval, ACOp.f, h0, itEnv_idx]

theorem next_eval (L : LShape) (E : Nat → Env) (step init : LExpr) (j l : Nat)
    (he : L.e0.argsAll noLV = true) :
    L.next.eval (itEnv E step init j l) = L.form.eval (itEnv E step init (j + 1) l) := by
  rw [form_eval L E step init (j + 1) l he]
  have h0 := LExpr.eval_agree (itEnv_agree E step init j l) he
  have h1 : BitVec.ofNat 32 j + 1#32 = BitVec.ofNat 32 (j + 1) := by
    apply BitVec.eq_of_toNat_eq; simp
  unfold LShape.next
  cases L.up <;> simp [LExpr.eval, ACOp.f, h0, itEnv_idx, ← h1]

theorem eval_of_rnorm {a b : LExpr} (h : LExpr.beq (rnormE a) (rnormE b) = true) (ρ : Env) :
    a.eval ρ = b.eval ρ := by
  rw [← rnormE_sound ρ a, LExpr.eq_of_beq h, rnormE_sound]

/-- **On entry**: the state `A0` meets the invariant in iteration `0`. -/
theorem crel_entry {E : Nat → Env} [EnvOkC ps M s0 E] {A0 B : CState} {L : LShape} {K : LKeep}
    {t : WaveState cfg} {Mt : Bytes} (step : LExpr) (hR : CRel ps M s0 E A0 t Mt)
    (hout : A0.out = none) (hg : A0.g.argsAll noLV = true) (hc : LCFacts A0 L K B)
    (hra : A0.vg L.ra = .leaf L.init) (hrc : sgExpr ps (A0.sg L.rc) = some L.e0) :
    CRel ps M s0 (itEnv E step L.init 0) (invState A0 L K) t Mt := by
  have hAg := itEnv_agree E step L.init 0
  refine crel_move hR hout hout (fun l _ => bexpr_move hAg hg l) (fun j hj v hv => ?_)
    (fun j hj b hb => ?_) (fun b hb => ?_) (fun r l hl v hv => ?_)
  · simp only [invState]
    split
    · rename_i hj'
      subst hj'
      intro l hl
      rw [form_eval L E step L.init 0 l hc.e0]
      have := sv_sgExpr hv hrc hl
      cases L.up <;> simp [this]
    · split
      · rename_i _ hjK
        exact svOk_move hAg (hc.s j hjK).2.2 hv
      · trivial
  · simp only [invState] at hb
    split at hb
    · rename_i hjK
      have hf := (hc.m j hjK).2.2
      rw [hb] at hf
      exact ⟨b, hb, fun l _ => bexpr_move hAg hf l⟩
    · cases hb
  · simp only [invState] at hb
    split at hb
    · rename_i hk
      have := (hc.vcc hk).2
      rw [hb] at this
      exact ⟨b, hb, fun l _ => bexpr_move hAg this l⟩
    · cases hb
  · simp only [invState] at hv
    split at hv
    · rename_i hr
      subst hr
      rw [hra]
      simp only [CExpr.evalP, LExpr.eval, Option.some.injEq] at hv ⊢
      rw [← hv, itEnv_acc]
      rfl
    · split at hv
      · rename_i _ hrK
        rw [← hv, cexpr_move hAg (hc.v r hrK).2 l]
      · simp [CExpr.evalP] at hv

/-- **One iteration**: the state after the body in iteration `j` meets the invariant in
iteration `j + 1`. -/
theorem crel_next {E : Nat → Env} {A0 B : CState} {L : LShape} {K : LKeep} {t : WaveState cfg}
    {Mt : Bytes} {j : Nat} (hR : CRel ps M s0 (itEnv E (stepOfB L B) L.init j) B t Mt)
    (hA0 : A0.out = none) (hg : A0.g.argsAll noLV = true) (hc : LCFacts A0 L K B) :
    CRel ps M s0 (itEnv E (stepOfB L B) L.init (j + 1)) (invState A0 L K) t Mt := by
  have hAg : ∀ l, EnvAgree noLV (itEnv E (stepOfB L B) L.init j l)
      (itEnv E (stepOfB L B) L.init (j + 1) l) := fun l =>
    (itEnv_agree E _ _ j l).symm.trans (itEnv_agree E _ _ (j + 1) l)
  refine crel_move hR hc.out hA0 (fun l _ => ?_) (fun j' hj v hv => ?_)
    (fun j' hj b hb => ?_) (fun b hb => ?_) (fun r l hl v hv => ?_)
  · simp only [invState, hc.g]; exact bexpr_move hAg hg l
  · simp only [invState]
    split
    · rename_i hj'
      subst hj'
      obtain ⟨eB, h1, h2⟩ := hc.rc
      rw [h1] at hv
      intro l hl
      rw [hv l hl, eval_of_rnorm h2, next_eval L E _ _ j l hc.e0]
    · split
      · rename_i _ hjK
        have h := hc.s j' hjK
        rw [h.2.1] at hv
        exact svOk_move hAg h.2.2 hv
      · trivial
  · simp only [invState] at hb
    split at hb
    · rename_i hjK
      have h := hc.m j' hjK
      refine ⟨b, by rw [h.2.1]; exact hb, fun l _ => bexpr_move hAg ?_ l⟩
      have := h.2.2; rw [hb] at this; exact this
    · cases hb
  · simp only [invState] at hb
    split at hb
    · rename_i hk
      have h := hc.vcc hk
      refine ⟨b, by rw [h.1]; exact hb, fun l _ => bexpr_move hAg ?_ l⟩
      have := h.2; rw [hb] at this; exact this
    · cases hb
  · simp only [invState] at hv
    split at hv
    · rename_i hr
      subst hr
      rw [hc.ra]
      simp only [CExpr.evalP, LExpr.eval, Option.some.injEq] at hv ⊢
      rw [← hv, itEnv_acc]
      rfl
    · split at hv
      · rename_i _ hrK
        have h := hc.v r hrK
        rw [h.1, ← hv, cexpr_move hAg h.2 l]
      · simp [CExpr.evalP] at hv

/-- **After the loop**: the state after the body in the last iteration `j` meets the state after
the loop in the entry environments `E`. -/
theorem crel_exit {E : Nat → Env} {A0 B : CState} {L : LShape} {K : LKeep} {t : WaveState cfg}
    {Mt : Bytes} {j : Nat} {cnt : LExpr}
    (hR : CRel ps M s0 (itEnv E (stepOfB L B) L.init j) B t Mt) (hc : LCFacts A0 L K B)
    (hg : A0.g.argsAll noLV = true) (hT : ∀ l < 32, j + 1 = eqCount (cnt.eval (E l))) :
    CRel ps M s0 E (exitState L ⟨xBase, cnt, L.init, stepOfB L B⟩ B) t Mt := by
  have hAg : ∀ l, EnvAgree noLV (itEnv E (stepOfB L B) L.init j l) (E l) := fun l =>
    (itEnv_agree E _ _ j l).symm
  refine crel_move hR hc.out hc.out (fun l _ => ?_) (fun j' hj v hv => ?_)
    (fun j' hj b hb => ?_) (fun b hb => ?_) (fun r l hl v hv => ?_)
  · simp only [exitState, hc.g]; exact bexpr_move hAg hg l
  · simp only [exitState]
    split
    · trivial
    · split
      · rename_i _ hf
        exact svOk_move hAg hf hv
      · trivial
  · simp only [exitState] at hb
    split at hb
    · rename_i hf
      rw [hb] at hf
      exact ⟨b, hb, fun l _ => bexpr_move hAg hf l⟩
    · cases hb
  · simp only [exitState] at hb
    split at hb
    · rename_i hf
      rw [hb] at hf
      exact ⟨b, hb, fun l _ => bexpr_move hAg hf l⟩
    · cases hb
  · simp only [exitState] at hv
    split at hv
    · rename_i hr
      subst hr
      rw [hc.ra]
      simp only [CExpr.evalP, LExpr.eval, Env.setArg, ite_true, Option.some.injEq] at hv ⊢
      rw [← hv, LoopBind.val, ← hT l hl]
      rfl
    · split at hv
      · rename_i _ hf
        rw [← hv, cexpr_move hAg hf l]
      · simp [CExpr.evalP] at hv

end

end RjLLVM.Gen.CFG.Target
