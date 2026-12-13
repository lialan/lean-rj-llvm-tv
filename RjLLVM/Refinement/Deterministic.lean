-- SPDX-License-Identifier: MIT
import RjIsa.Logic.Machine
import RjLLVM.LLVM.Run

/-!
# Runs of a step relation, and termination of deterministic runs (plan §3)

Generic over a step relation `step : σ → σ → Prop` and a final-state predicate `final`.

* `StepsN step n s t`: `t` follows `s` after exactly `n` steps. `Reachable`: some `n`.
* `Stuck`: no successor and not final. `InfiniteRun`: an infinite sequence of steps.
  `MaximalRun step s n t`: a finite run of `n` steps from `s` to a state `t` with no successor.
* `Terminates step s`: every run from `s` is finite (well-founded, `Acc` of the converse step).
* `AllRunsComplete step final s`: every run from `s` is finite and every maximal run ends in a
  final state. This is the progress obligation of a target.

`∃ halt ∧ ∀ Done, unique` is not a termination result. Termination follows when the step is a
partial function (`Deterministic`) and final states have no successor (`FinalNoStep`):

* `DetPath step final f n s`: the run from `s` is unique for `n` steps and ends in the final
  state `f`, which has no successor; the states before `f` are not final.
* `DetPath.of_det`: under `Deterministic` and `FinalNoStep`, a run of `n` steps from `s` to a
  final `f` is a `DetPath` (induction on the step count).
* From a `DetPath` (each by induction on the remaining step count): no infinite run
  (`DetPath.not_infiniteRun`), every reachable state is on the path (`DetPath.onPath`), every
  maximal run ends in `f` after exactly `n` steps (`DetPath.maximalRun_end`), no reachable state
  is stuck (`DetPath.not_stuck`), and all runs complete (`DetPath.allRunsComplete`).

## Adapters

* ISA (`RjIsa.Logic`): the step is a function `σ → Logic.Step σ`, hence deterministic with no
  extra fact. `isa_detPath_of_reach_halt`: a no-exit run that reaches `.halt u` is a `DetPath`
  of `nextRel step` to a state whose step halts with `u`. It applies to `mstep` as used in
  `RjLLVM/Gen/TV3.lean` (whose `noExit` is `fun _ => false`).
* LLVM (`RjLLVM.LLVM.DetHalts`): `llvm_detPath_of_detHalts`. `DetHalts` states uniqueness along
  the run, which is the local determinism that `DetPath` uses; no global determinism of the
  LLVM `Step` is needed. `llvmRel` forgets the trace events; `DetHalts` also states that the
  run is silent.
-/

namespace RjLLVM.Refinement

section Generic

variable {σ : Type} (step : σ → σ → Prop) (final : σ → Prop)

/-- `t` follows `s` after exactly `n` steps. -/
inductive StepsN : Nat → σ → σ → Prop
  | refl (s : σ) : StepsN 0 s s
  | cons {n : Nat} {s u t : σ} : step s u → StepsN n u t → StepsN (n + 1) s t

/-- `t` follows `s` after some number of steps. -/
def Reachable (s t : σ) : Prop := ∃ n, StepsN step n s t

/-- `s` has no successor and is not final. -/
def Stuck (s : σ) : Prop := ¬ final s ∧ ∀ t, ¬ step s t

/-- An infinite run from `s`. -/
def InfiniteRun (s : σ) : Prop := ∃ g : Nat → σ, g 0 = s ∧ ∀ k, step (g k) (g (k + 1))

/-- A maximal finite run of `n` steps from `s`: it ends in `t`, which has no successor. -/
def MaximalRun (s : σ) (n : Nat) (t : σ) : Prop := StepsN step n s t ∧ ∀ u, ¬ step t u

/-- Every run from `s` is finite. -/
def Terminates (s : σ) : Prop := Acc (fun t u => step u t) s

/-- Every run from `s` is finite, and every state reachable from `s` with no successor is
final: every maximal run ends in a final state. -/
def AllRunsComplete (s : σ) : Prop :=
  Terminates step s ∧ ∀ u, Reachable step s u → (∀ v, ¬ step u v) → final u

/-- The step is a partial function. -/
def Deterministic : Prop := ∀ s t t', step s t → step s t' → t = t'

/-- Final states have no successor. -/
def FinalNoStep : Prop := ∀ s, final s → ∀ t, ¬ step s t

/-- The run from `s` is unique for `n` steps and ends in the final state `f`, which has no
successor. The states before `f` are not final. -/
def DetPath (f : σ) : Nat → σ → Prop
  | 0, s => s = f ∧ final f ∧ ∀ t, ¬ step f t
  | n + 1, s => ¬ final s ∧ ∃ t, step s t ∧ (∀ t', step s t' → t' = t) ∧ DetPath f n t

variable {step final}

theorem Reachable.refl (s : σ) : Reachable step s s := ⟨0, .refl s⟩

theorem Reachable.head {s t u : σ} (h : step s t) (hr : Reachable step t u) :
    Reachable step s u := by
  obtain ⟨n, hn⟩ := hr
  exact ⟨n + 1, .cons h hn⟩

/-- A terminating state has no infinite run. -/
theorem Terminates.not_infiniteRun {s : σ} (h : Terminates step s) : ¬ InfiniteRun step s := by
  induction h with
  | intro s _ ih =>
    rintro ⟨g, hg0, hg⟩
    have h1 := hg 0
    rw [hg0] at h1
    exact ih _ h1 ⟨fun k => g (k + 1), rfl, fun k => hg (k + 1)⟩

theorem AllRunsComplete.not_infiniteRun {s : σ} (h : AllRunsComplete step final s) :
    ¬ InfiniteRun step s :=
  h.1.not_infiniteRun

theorem AllRunsComplete.not_stuck {s u : σ} (h : AllRunsComplete step final s)
    (hr : Reachable step s u) : ¬ Stuck step final u :=
  fun ⟨hnf, hns⟩ => hnf (h.2 u hr hns)

/-- If all runs complete, some run reaches a final state. -/
theorem AllRunsComplete.exists_final {s : σ} (h : AllRunsComplete step final s) :
    ∃ f, Reachable step s f ∧ final f := by
  obtain ⟨hacc, hcomp⟩ := h
  induction hacc with
  | intro s _ ih =>
    by_cases hs : ∃ t, step s t
    · obtain ⟨t, ht⟩ := hs
      obtain ⟨f, hrf, hf⟩ := ih t ht (fun u hu hns => hcomp u (Reachable.head ht hu) hns)
      exact ⟨f, Reachable.head ht hrf, hf⟩
    · exact ⟨s, Reachable.refl s, hcomp s (Reachable.refl s) (fun v hv => hs ⟨v, hv⟩)⟩

namespace DetPath

variable {f : σ}

theorem final_f : ∀ {n : Nat} {s : σ}, DetPath step final f n s → final f
  | 0, _, h => h.2.1
  | _ + 1, _, ⟨_, _, _, _, h⟩ => final_f h

theorem steps : ∀ {n : Nat} {s : σ}, DetPath step final f n s → StepsN step n s f
  | 0, _, ⟨rfl, _, _⟩ => .refl _
  | _ + 1, _, ⟨_, _, hst, _, h⟩ => .cons hst (steps h)

/-- **No infinite run.** Induction on the remaining step count. -/
theorem not_infiniteRun : ∀ {n : Nat} {s : σ}, DetPath step final f n s → ¬ InfiniteRun step s
  | 0, _, ⟨rfl, _, hns⟩, ⟨g, hg0, hg⟩ => by
    have h1 := hg 0
    rw [hg0] at h1
    exact hns _ h1
  | _ + 1, _, ⟨_, _, _, huniq, h⟩, ⟨g, hg0, hg⟩ => by
    have h1 := hg 0
    rw [hg0] at h1
    have he := huniq _ h1
    exact not_infiniteRun h ⟨fun k => g (k + 1), he, fun k => hg (k + 1)⟩

/-- **Every reachable state is on the path.** A state `k` steps after `s` is the `k`-th state of
the path (`k ≤ n`), and the path continues from it for the remaining `n - k` steps. -/
theorem onPath : ∀ {n k : Nat} {s u : σ}, DetPath step final f n s → StepsN step k s u →
    k ≤ n ∧ DetPath step final f (n - k) u
  | n, 0, _, _, h, .refl _ => ⟨Nat.zero_le n, by simpa using h⟩
  | 0, _ + 1, _, _, ⟨rfl, _, hns⟩, .cons hsu _ => absurd hsu (hns _)
  | n + 1, k + 1, _, _, ⟨_, _, _, huniq, h⟩, .cons hsu hrest => by
    have he := huniq _ hsu
    subst he
    obtain ⟨hk, hp⟩ := onPath h hrest
    exact ⟨Nat.succ_le_succ hk, by simpa [Nat.add_sub_add_right] using hp⟩

/-- The run from `s` is unique: every reachable state is on the path to `f`. -/
theorem onPath_steps {n k : Nat} {s u : σ} (h : DetPath step final f n s)
    (hk : StepsN step k s u) : k ≤ n ∧ StepsN step (n - k) u f :=
  let ⟨hle, hp⟩ := onPath h hk
  ⟨hle, hp.steps⟩

/-- A state on the path either is `f` at the end or has a successor and is not final. -/
theorem cases_at : ∀ {m : Nat} {u : σ}, DetPath step final f m u →
    (m = 0 ∧ u = f) ∨ (¬ final u ∧ ∃ v, step u v)
  | 0, _, ⟨hu, _, _⟩ => Or.inl ⟨rfl, hu⟩
  | _ + 1, _, ⟨hnf, t, ht, _, _⟩ => Or.inr ⟨hnf, t, ht⟩

/-- **Every maximal run ends in `f`, after exactly `n` steps** (no early stuck state, no other
exit). -/
theorem maximalRun_end {n k : Nat} {s u : σ} (h : DetPath step final f n s)
    (hm : MaximalRun step s k u) : u = f ∧ k = n := by
  obtain ⟨hk, hp⟩ := onPath h hm.1
  rcases cases_at hp with ⟨h0, rfl⟩ | ⟨_, v, hv⟩
  · exact ⟨rfl, by omega⟩
  · exact absurd hv (hm.2 v)

/-- No state reachable from `s` is stuck. -/
theorem not_stuck {n : Nat} {s u : σ} (h : DetPath step final f n s)
    (hr : Reachable step s u) : ¬ Stuck step final u := by
  obtain ⟨k, hk⟩ := hr
  rintro ⟨hnf, hns⟩
  rcases cases_at (onPath h hk).2 with ⟨_, rfl⟩ | ⟨_, v, hv⟩
  · exact hnf h.final_f
  · exact hns v hv

/-- The only final state reachable from `s` is `f`. -/
theorem reachable_final_eq {n : Nat} {s u : σ} (h : DetPath step final f n s)
    (hr : Reachable step s u) (hu : final u) : u = f := by
  obtain ⟨k, hk⟩ := hr
  rcases cases_at (onPath h hk).2 with ⟨_, rfl⟩ | ⟨hnf, _⟩
  · rfl
  · exact absurd hu hnf

theorem terminates : ∀ {n : Nat} {s : σ}, DetPath step final f n s → Terminates step s
  | 0, _, ⟨rfl, _, hns⟩ => Acc.intro _ fun t ht => absurd ht (hns t)
  | _ + 1, _, ⟨_, _, _, huniq, h⟩ => Acc.intro _ fun t ht => by
    have he := huniq _ ht
    subst he
    exact terminates h

/-- **All runs complete.** -/
theorem allRunsComplete {n : Nat} {s : σ} (h : DetPath step final f n s) :
    AllRunsComplete step final s := by
  refine ⟨h.terminates, fun u hr hns => ?_⟩
  obtain ⟨k, hk⟩ := hr
  rcases cases_at (onPath h hk).2 with ⟨_, rfl⟩ | ⟨_, v, hv⟩
  · exact h.final_f
  · exact absurd hv (hns v)

/-- **From determinism.** If the step is a partial function and final states have no successor,
a run of `n` steps from `s` to a final state `f` is a `DetPath`. Induction on the step count. -/
theorem of_det (hdet : Deterministic step) (hfin : FinalNoStep step final) :
    ∀ {n : Nat} {s : σ}, StepsN step n s f → final f → DetPath step final f n s
  | 0, _, .refl _, hf => ⟨rfl, hf, hfin _ hf⟩
  | _ + 1, _, .cons hsu hrest, hf =>
    ⟨fun hs => hfin _ hs _ hsu, _, hsu, fun _ ht' => hdet _ _ _ ht' hsu, of_det hdet hfin hrest hf⟩

end DetPath

/-! ### The three conclusions under global determinism -/

section Det

variable {n : Nat} {s f : σ} (hdet : Deterministic step) (hfin : FinalNoStep step final)
  (h : StepsN step n s f) (hf : final f)
include hdet hfin h hf

/-- (a) No infinite run from `s`. -/
theorem no_infiniteRun_of_det : ¬ InfiniteRun step s :=
  (DetPath.of_det hdet hfin h hf).not_infiniteRun

/-- (b) Every state reachable from `s` is on the path to `f`. -/
theorem reachable_on_path_of_det {k : Nat} {u : σ} (hk : StepsN step k s u) :
    k ≤ n ∧ StepsN step (n - k) u f :=
  (DetPath.of_det hdet hfin h hf).onPath_steps hk

/-- (c) Every maximal finite run from `s` ends in `f` after `n` steps. -/
theorem maximalRun_end_of_det {k : Nat} {u : σ} (hm : MaximalRun step s k u) : u = f ∧ k = n :=
  (DetPath.of_det hdet hfin h hf).maximalRun_end hm

/-- All runs from `s` complete. -/
theorem allRunsComplete_of_det : AllRunsComplete step final s :=
  (DetPath.of_det hdet hfin h hf).allRunsComplete

end Det

end Generic

/-! ## Adapter: the ISA machine (`RjIsa.Logic`) -/

section Isa

variable {σ : Type} (step : σ → RjIsa.Logic.Step σ)

/-- One `next` step of an ISA step function. -/
def nextRel (s t : σ) : Prop := step s = .next t

/-- The step of `s` halts with the state `u`. -/
def haltsTo (u : σ) (s : σ) : Prop := step s = .halt u

variable {step}

/-- An ISA step function is deterministic. -/
theorem nextRel_det : Deterministic (nextRel step) := by
  intro s t t' h h'
  unfold nextRel at h h'
  rw [h] at h'
  cases h'
  rfl

/-- A state whose step halts has no `next` step. -/
theorem haltsTo_finalNoStep (u : σ) : FinalNoStep (nextRel step) (haltsTo step u) := by
  intro s hs t ht
  unfold haltsTo at hs
  unfold nextRel at ht
  rw [hs] at ht
  cases ht

/-- A no-exit run that halts with `u` is a run of `next` steps to a state whose step halts with
`u`. -/
theorem steps_of_run_halt : ∀ {n : Nat} {s u : σ},
    RjIsa.Logic.run step (fun _ => false) n s = .halt u →
      ∃ k f, StepsN (nextRel step) k s f ∧ haltsTo step u f
  | 0, s, u, h => by simp [RjIsa.Logic.run] at h
  | n + 1, s, u, h => by
    simp only [RjIsa.Logic.run, Bool.false_eq_true, ↓reduceIte] at h
    cases hs : step s with
    | next t =>
      rw [hs] at h
      obtain ⟨k, f, hk, hf⟩ := steps_of_run_halt (n := n) h
      exact ⟨k + 1, f, .cons hs hk, hf⟩
    | halt t =>
      rw [hs] at h
      cases h
      exact ⟨0, s, .refl s, hs⟩
    | _ t => rw [hs] at h; cases h

/-- **ISA adapter.** A no-exit run from `s` that reaches `.halt u` is a `DetPath`: from `s`
there is no infinite run, no stuck state (no stall, fault, error or gap is reachable), and every
maximal run ends in the state whose step halts with `u`. No hypothesis is needed: the ISA step is
a function. -/
theorem isa_detPath_of_reach_halt {s u : σ}
    (h : RjIsa.Logic.Reach step (fun _ => false) s (.halt u)) :
    ∃ f n, DetPath (nextRel step) (haltsTo step u) f n s := by
  obtain ⟨n, hn⟩ := h
  obtain ⟨k, f, hk, hf⟩ := steps_of_run_halt hn
  exact ⟨f, k, DetPath.of_det nextRel_det (haltsTo_finalNoStep u) hk hf⟩

theorem isa_allRunsComplete_of_reach_halt {s u : σ}
    (h : RjIsa.Logic.Reach step (fun _ => false) s (.halt u)) :
    AllRunsComplete (nextRel step) (haltsTo step u) s :=
  let ⟨_, _, hp⟩ := isa_detPath_of_reach_halt h
  hp.allRunsComplete

end Isa

/-! ## Adapter: deterministic LLVM runs (`RjLLVM.LLVM.DetHalts`) -/

section Llvm

/-- One LLVM step, with any trace event. -/
def llvmRel (c d : LeanNanoLlvm.Semantics.Config) : Prop :=
  ∃ ev, LeanNanoLlvm.Semantics.Step c ev d

/-- **LLVM adapter.** A `DetHalts` configuration is a `DetPath` to `.halted v m` for the step
relation `llvmRel`. No hypothesis is needed: `DetHalts` carries the uniqueness of each step along
the run, and a halted configuration has no step. -/
theorem llvm_detPath_of_detHalts {v : LeanNanoLlvm.Semantics.RegisterValue}
    {m : LeanNanoLlvm.Semantics.MemoryState} {c : LeanNanoLlvm.Semantics.Config}
    (h : RjLLVM.LLVM.DetHalts v m c) :
    ∃ n, DetPath llvmRel (· = .halted v m) (.halted v m) n c := by
  induction h with
  | halted =>
    exact ⟨0, rfl, rfl, fun _ ⟨_, hs⟩ => RjLLVM.LLVM.DetHalts.not_step_halted hs⟩
  | @step c c' hs huniq _ ih =>
    obtain ⟨n, hn⟩ := ih
    refine ⟨n + 1, ?_, c', ⟨none, hs⟩, fun t ⟨ev, ht⟩ => (huniq ev t ht).2, hn⟩
    intro hc
    subst hc
    exact RjLLVM.LLVM.DetHalts.not_step_halted hs

theorem llvm_allRunsComplete_of_detHalts {v : LeanNanoLlvm.Semantics.RegisterValue}
    {m : LeanNanoLlvm.Semantics.MemoryState} {c : LeanNanoLlvm.Semantics.Config}
    (h : RjLLVM.LLVM.DetHalts v m c) :
    AllRunsComplete llvmRel (· = .halted v m) c :=
  let ⟨_, hp⟩ := llvm_detPath_of_detHalts h
  hp.allRunsComplete

end Llvm

end RjLLVM.Refinement
