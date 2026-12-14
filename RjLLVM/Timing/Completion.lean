-- SPDX-License-Identifier: MIT
import RjLLVM.Timing.IsaAsync

/-!
# Progress and completion of the asynchronous machine (plan §4 C3; PR 06)

* `step_measure`: every step other than `idle` makes the measure `(instructions left, 2 ×
  outstanding + uncaptured)` smaller in the lexicographic order (`LexLt`): an issue makes the
  first component smaller, a capture or a completion the second. `idle` changes nothing.
* `no_deadlock`: a reachable state that has not halted has a step that changes it. A request
  that is not captured can capture, a captured one can complete (`can_capture`,
  `can_complete`); with nothing outstanding the next instruction is enabled (`enabled_nil`):
  so **a wait that blocks always has an outstanding request** (`wait_blocked`) that can make a
  step.
* `fair_run_halts` (**AllFairRunsComplete**): every run that is `Fair` reaches `Halted`.
  Fairness is the named hypothesis `Fair`: every outstanding request eventually completes and a
  wave with nothing in flight is eventually scheduled. Safety (`async_safe`,
  `async_refines_sync`) does not use it.
* `can_halt`: some run reaches `Halted` (the target has a complete asynchronous run).

`asyncOkB text k0 P` is the Boolean of a text and its body: the timing check (`timingOk`), the
effects of the decoded text, the body and the end (`WProg.okB`), the prefix (`prefixOkB`) and
the decoded operations of the body (`bodyOpsB`: the operation at each body index is the body
instruction, or `s_wait_xcnt` for a `nop` of class 173), and the fit of the lean-rj-isa
operations of the body to their effects (`isaOkB`, `RjLLVM.Timing.IsaAsync`). `async_of_text`
gives the facts the theorems of `Async`, `Simulation` and `IsaAsync` take. `asyncAssumptions`
lists the named assumptions of `WStep` (`RjLLVM.Timing.assumptions`); `isaCovered` lists the ones
that are theorems about the lean-rj-isa mode, `isaAssumptions` the ones that stay
(`isa_assumptions_split`).
-/

set_option maxRecDepth 100000

namespace RjLLVM.Timing.Async

open RjIsa RjIsa.Machine RjIsa.Exec RjIsa.Mem RjIsa.Logic RjIsa.Logic.Cdna5
  RjIsa.Logic.Examples.Cdna5 RjIsa.Logic.Cdna5.Auto
open RjIsa.Logic.Cdna5.MemLift hiding cfg
open RjIsa.Logic.Cdna5.Lift
open RjLLVM.Gen.Target
open RjLLVM.Timing
open RjIsa.Operand (Write writeSet readLoc applyWrites)

attribute [local instance high] RjLLVM.ISA.fillRegs
set_option hygiene false in
local notation "cfg" => @WaveConfig.gfx1250R RjLLVM.ISA.fillRegs

/-! ## The measure -/

/-- The lexicographic order on `Nat × Nat`. -/
def LexLt (a b : Nat × Nat) : Prop := a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2 < b.2)

def LexLe (a b : Nat × Nat) : Prop := LexLt a b ∨ a = b

theorem LexLt.trans_le {a b c : Nat × Nat} (h1 : LexLt a b) (h2 : LexLe b c) : LexLt a c := by
  rcases h2 with h2 | rfl
  · rcases h1 with h1 | ⟨h1, h1'⟩ <;> rcases h2 with h2 | ⟨h2, h2'⟩
    · exact .inl (Nat.lt_trans h1 h2)
    · exact .inl (by omega)
    · exact .inl (by omega)
    · exact .inr ⟨by omega, by omega⟩
  · exact h1

theorem LexLe.trans {a b c : Nat × Nat} (h1 : LexLe a b) (h2 : LexLe b c) : LexLe a c := by
  rcases h1 with h1 | rfl
  · exact .inl (h1.trans_le h2)
  · exact h2

/-- **No infinite descent** in the lexicographic order. -/
theorem no_descent (g : Nat → Nat × Nat) (h : ∀ n, ∃ m, LexLt (g m) (g n)) : False := by
  have key : ∀ a b n, g n = (a, b) → False := by
    intro a
    induction a using Nat.strongRecOn with
    | ind a iha =>
      intro b
      induction b using Nat.strongRecOn with
      | ind b ihb =>
        intro n hn
        obtain ⟨m, hm⟩ := h n
        rw [hn] at hm
        rcases hm with h1 | ⟨h1, h2⟩
        · exact iha _ h1 _ m rfl
        · exact ihb _ h2 m (Prod.ext h1 rfl)
  exact key _ _ 0 rfl

/-- The number of outstanding requests that are not captured. -/
def uncap (out : List WPend) : Nat := (out.filter fun p => p.cap.isNone).length

/-- The measure of a state: the instructions left (with `s_endpgm`), and twice the outstanding
requests plus the ones not captured. -/
def measure (A : WProg) (st : WState) : Nat × Nat :=
  (A.P.length + 1 - (st.k + if st.ended then 1 else 0), 2 * st.out.length + uncap st.out)

/-- **Every step other than `idle` makes the measure smaller.** -/
theorem step_measure {A : WProg} {st st' : WState} (h : WStep A st st') :
    st' = st ∨ LexLt (measure A st') (measure A st) := by
  cases h with
  | alu ht _ _ _ =>
    have := (List.getElem?_eq_some_iff.1 ht).1
    right; left
    simp only [measure, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
    omega
  | req ht _ _ _ =>
    have := (List.getElem?_eq_some_iff.1 ht).1
    right; left
    simp only [measure, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
    omega
  | endp _ _ _ =>
    right; left
    simp only [measure, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
    omega
  | capture l₁ l₂ p hp =>
    right; right
    refine ⟨rfl, ?_⟩
    simp only [measure, uncap, List.filter_append, List.filter_cons, hp, Option.isNone_none,
      Option.isNone_some, ↓reduceIte, List.length_append, List.length_cons]
    simp only [Bool.false_eq_true, ↓reduceIte]
    omega
  | complete l₁ l₂ p sc hp =>
    right; right
    refine ⟨rfl, ?_⟩
    simp only [measure, uncap, List.filter_append, List.filter_cons, hp, Option.isNone_some,
      Bool.false_eq_true, ↓reduceIte, List.length_append, List.length_cons]
    omega
  | idle => left; rfl

/-! ## No deadlock -/

/-- With nothing outstanding every instruction is enabled. -/
theorem enabled_nil (e : Eff) : e.Enabled [] := by
  unfold Eff.Enabled
  split
  · show tokens [] _ ≤ _; exact Nat.zero_le _
  · show uncapturedX [] ≤ _; exact Nat.zero_le _
  · trivial

/-- **A wait that blocks has an outstanding request.** -/
theorem wait_blocked {k0 : Nat} {st : WState} {e : Eff} (h : ¬ e.Enabled (st.pends k0)) :
    st.out ≠ [] := by
  intro hn
  apply h
  simp only [WState.pends, hn, List.map_nil]
  exact enabled_nil e

/-- An outstanding request that is not captured can capture. -/
theorem can_capture {A : WProg} {st : WState} {p : WPend} (hp : p ∈ st.out) (hc : p.cap = none) :
    ∃ st', WStep A st st' ∧ st'.k = st.k ∧ st'.out.length = st.out.length ∧
      uncap st'.out < uncap st.out := by
  obtain ⟨l₁, l₂, hl⟩ := List.append_of_mem hp
  obtain ⟨k, s, M, out, ended⟩ := st
  simp only at hl
  subst hl
  refine ⟨_, .capture l₁ l₂ p hc, rfl, by simp, ?_⟩
  simp only [uncap, List.filter_append, List.filter_cons, hc, Option.isNone_none,
    Option.isNone_some, ↓reduceIte, List.length_append, List.length_cons]
  simp only [Bool.false_eq_true, ↓reduceIte]
  omega

/-- An outstanding captured request can complete. -/
theorem can_complete {A : WProg} {st : WState} {p : WPend} {sc : WaveState cfg}
    (hp : p ∈ st.out) (hc : p.cap = some sc) :
    ∃ st', WStep A st st' ∧ st'.k = st.k ∧ st'.out.length + 1 = st.out.length := by
  obtain ⟨l₁, l₂, hl⟩ := List.append_of_mem hp
  obtain ⟨k, s, M, out, ended⟩ := st
  simp only at hl
  subst hl
  refine ⟨_, .complete l₁ l₂ p sc hc, rfl, by simp; omega⟩

/-- **No deadlock.** A reachable state that has not halted has a step that changes it. -/
theorem no_deadlock {A : WProg} (hA : A.Ok) {σ0 : WaveState cfg × Bytes} {st : WState}
    (h : WReach A σ0 st) (hH : ¬ st.Halted) : ∃ st', WStep A st st' ∧ st' ≠ st := by
  have hB := bounds_reach h
  cases hout : st.out with
  | cons p rest =>
    have hp : p ∈ st.out := by rw [hout]; exact List.mem_cons_self
    cases hc : p.cap with
    | none =>
      obtain ⟨st', hs, -, -, hu⟩ := can_capture (A := A) hp hc
      exact ⟨st', hs, fun he => by rw [he] at hu; exact Nat.lt_irrefl _ hu⟩
    | some sc =>
      obtain ⟨st', hs, -, hl⟩ := can_complete (A := A) hp hc
      exact ⟨st', hs, fun he => by rw [he] at hl; omega⟩
  | nil =>
    obtain ⟨k, s, M, out, ended⟩ := st
    simp only at hout
    subst hout
    cases ended with
    | true => exact absurd ⟨rfl, rfl⟩ hH
    | false =>
      have hk : k ≤ A.P.length := hB.kle
      rcases Nat.lt_or_eq_of_le hk with hk | rfl
      · obtain ⟨t, e, ht, he⟩ := hA.body k hk
        by_cases hkd : t.kind = .alu
        · exact ⟨_, .alu ht he hkd (enabled_nil e), fun h' => by
            have := congrArg WState.k h'; simp at this⟩
        · exact ⟨_, .req ht he hkd (enabled_nil e), fun h' => by
            have := congrArg WState.k h'; simp at this⟩
      · obtain ⟨e, he, hend, -, -⟩ := hA.endE
        exact ⟨_, .endp he hend (enabled_nil e), fun h' => by
          have := congrArg WState.ended h'; simp at this⟩

/-- **The machine can complete**: some run from the initial state reaches `Halted`. -/
theorem can_halt {A : WProg} (hA : A.Ok) (σ0 : WaveState cfg × Bytes) :
    ∃ st, WReach A σ0 st ∧ st.Halted := by
  have key : ∀ a b st, measure A st = (a, b) → WReach A σ0 st → ∃ st', WReach A σ0 st' ∧ st'.Halted := by
    intro a
    induction a using Nat.strongRecOn with
    | ind a iha =>
      intro b
      induction b using Nat.strongRecOn with
      | ind b ihb =>
        intro st hm hr
        by_cases hH : st.Halted
        · exact ⟨st, hr, hH⟩
        obtain ⟨st', hs, hne⟩ := no_deadlock hA hr hH
        rcases step_measure hs with h | h
        · exact absurd h hne
        · rw [hm] at h
          rcases h with h1 | ⟨h1, h2⟩
          · exact iha _ h1 _ st' rfl (.step hr hs)
          · exact ihb _ h2 st' (Prod.ext h1 rfl) (.step hr hs)
  exact key _ _ _ rfl .init

/-! ## Fair runs -/

theorem measure_mono {A : WProg} {σ0 : WaveState cfg × Bytes} {f : Nat → WState}
    (hrun : WRun A σ0 f) (n : Nat) : ∀ m, n ≤ m → LexLe (measure A (f m)) (measure A (f n)) := by
  intro m hm
  induction m with
  | zero =>
    have : n = 0 := by omega
    subst this
    exact .inr rfl
  | succ m ih =>
    rcases Nat.lt_or_eq_of_le hm with hm | hm
    · have ih' := ih (by omega)
      rcases step_measure (hrun.2 m) with h | h
      · rw [h]; exact ih'
      · exact .inl (h.trans_le ih')
    · subst hm; exact .inr rfl

theorem exists_change {f : Nat → WState} {n : Nat} : ∀ m, n ≤ m → f m ≠ f n →
    ∃ i, n ≤ i ∧ f (i + 1) ≠ f i := by
  intro m
  induction m with
  | zero =>
    intro hm hne
    have : n = 0 := by omega
    subst this
    exact absurd rfl hne
  | succ m ih =>
    intro hm hne
    by_cases hnm : n = m + 1
    · subst hnm; exact absurd rfl hne
    by_cases hf : f (m + 1) = f m
    · exact ih (by omega) (by rw [← hf]; exact hne)
    · exact ⟨m, by omega, hf⟩

/-- **`AllFairRunsComplete`.** Every fair run of the machine reaches `Halted`. -/
theorem fair_run_halts {A : WProg} {σ0 : WaveState cfg × Bytes} {f : Nat → WState}
    (hrun : WRun A σ0 f) (hfair : Fair f) : ∃ n, (f n).Halted := by
  apply Classical.byContradiction
  intro hno
  have hno' : ∀ n, ¬ (f n).Halted := fun n hn => hno ⟨n, hn⟩
  apply no_descent (fun n => measure A (f n))
  intro n
  -- a later step changes the state
  have hch : ∃ i, n ≤ i ∧ f (i + 1) ≠ f i := by
    cases hout : (f n).out with
    | nil => exact hfair.sched n (hno' n) hout
    | cons p rest =>
      have hp : p ∈ (f n).out := by rw [hout]; exact List.mem_cons_self
      obtain ⟨m, hm, hgone⟩ := hfair.complete n p hp
      exact exists_change m hm fun he => hgone p (by rw [he]; exact hp) rfl
  obtain ⟨i, hi, hne⟩ := hch
  rcases step_measure (hrun.2 i) with h | h
  · exact absurd h hne
  · exact ⟨i + 1, h.trans_le (measure_mono hrun n i hi)⟩

/-! ## The named assumptions -/

/-- The named assumptions of the asynchronous model (ids of `RjLLVM.Timing.assumptions`). The
results also take the hypothesis `Fair` (progress only) and, for the link to the machine run,
the environment model `NoExternalReleases`. -/
def asyncAssumptions : List String :=
  ["A-ASYNC", "A-CAPTURE", "A-WAIT0", "A-STORE-VIS", "A-PREFETCH", "A-END"]

theorem asyncAssumptions_named :
    ∀ a ∈ asyncAssumptions, a ∈ assumptions.map (·.1) := by decide

/-- The named assumptions that are theorems about the lean-rj-isa asynchronous mode
(`RjIsa.Machine.AsyncMode`) on the body: every run of the mode projects onto a run of `WStep`
(`isa_reach`), and the rules of the mode that give these rules of `WStep` have rocjitsu
citations (`AsyncMode.rules`: R-ISSUE, R-COUNT, R-ORDER for A-ASYNC; R-WAIT, R-COUNT for
A-WAIT0; R-END for A-END). -/
def isaCovered : List String := ["A-ASYNC", "A-WAIT0", "A-END"]

/-- The named assumptions that stay for the runs of the lean-rj-isa mode: A-CAPTURE and
A-STORE-VIS are the assumptions R-CAPTURE and R-DATA of the mode (`AsyncMode.assumed`; rocjitsu
reads the sources and writes back at the issue, the synchronous schedule); A-PREFETCH is about the
prologue, outside the mode's body run. -/
def isaAssumptions : List String := ["A-CAPTURE", "A-STORE-VIS", "A-PREFETCH"]

theorem isa_assumptions_split :
    (∀ a ∈ asyncAssumptions, a ∈ isaCovered ∨ a ∈ isaAssumptions) ∧
      (∀ a ∈ isaAssumptions, a ∈ asyncAssumptions) ∧
      RjIsa.Machine.AsyncMode.assumed = ["R-CAPTURE", "R-DATA"] :=
  ⟨by decide, by decide, RjIsa.Machine.AsyncMode.assumed_eq⟩

/-! ## A text and its body -/

/-- The decoded operation `d` is the body instruction `t` (`s_wait_xcnt` is the `nop` of class
173 of the body), of the same size. -/
def opMatch (d : DI) (t : TI) : Bool :=
  d.n == t.size &&
    match d.op with
    | .ti t' => t' == t
    | .waitX _ => match t with
      | .nop 173 _ => true
      | _ => false
    | _ => false

/-- The decoded operations of the body. -/
def bodyOpsB (ds : List DI) (k0 : Nat) (P : List TI) : Bool :=
  (List.range P.length).all fun j =>
    match ds[k0 + j]?, P[j]? with
    | some d, some t => opMatch d t
    | _, _ => false

/-- **The Boolean of a text and its body** (module docstring). -/
def asyncOkB (text : Array (BitVec 32)) (k0 : Nat) (P : List TI) : Bool :=
  timingOk text &&
    match decodeText text with
    | .ok ds =>
      match effects ds with
      | .ok E => (WProg.mk P E k0).okB && prefixOkB ⟨P, E, k0⟩ && bodyOpsB ds k0 P &&
          isaOkB ⟨P, E, k0⟩
      | .error _ => false
    | .error _ => false

/-- The effects of a text (`[]` when it does not decode). -/
def textEffects (text : Array (BitVec 32)) : List Eff :=
  match decodeText text with
  | .ok ds =>
    match effects ds with
    | .ok E => E
    | .error _ => []
  | .error _ => []

/-- **What the Boolean gives**: the decoded text, its effects `E`, the checker's
`ScoreboardSafe E`, the body and the end, the prefix and its projection, and the fit of the
lean-rj-isa operations of the body (`isaOkB`). -/
theorem async_of_text {text : Array (BitVec 32)} {k0 : Nat} {P : List TI}
    (h : asyncOkB text k0 P = true) :
    ∃ ds, decodeText text = .ok ds ∧ effects ds = .ok (textEffects text) ∧
      bodyOpsB ds k0 P = true ∧ checkOk (textEffects text) = true ∧
      ScoreboardSafe (textEffects text) ∧ (WProg.mk P (textEffects text) k0).Ok ∧
      BaseOk (prefixOut ⟨P, textEffects text, k0⟩) ∧
      Reach (textEffects text) ⟨k0, prefixOut ⟨P, textEffects text, k0⟩, false⟩ ∧
      isaOkB ⟨P, textEffects text, k0⟩ = true := by
  simp only [asyncOkB, Bool.and_eq_true] at h
  obtain ⟨ht, h⟩ := h
  obtain ⟨ds, P', hd, hE, hck, hsafe⟩ := timing_sound ht
  rw [hd] at h
  simp only [hE, Bool.and_eq_true] at h
  obtain ⟨⟨⟨hok, hpre⟩, hops⟩, hisa⟩ := h
  have hT : textEffects text = P' := by simp [textEffects, hd, hE]
  rw [hT]
  exact ⟨ds, hd, hE, hops, hck, hsafe, WProg.ok_of_okB hok, baseOk_prefix hpre, reach_prefix hpre,
    hisa⟩

end RjLLVM.Timing.Async
