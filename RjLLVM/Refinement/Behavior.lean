-- SPDX-License-Identifier: MIT
import RjLLVM.Refinement.Observation
import RjLLVM.Refinement.Deterministic

/-!
# Behaviours (plan §1, §3)

`Beh I O := I → O → Prop`: for each input, the set of observations a program allows.

* `Beh.singleton f`: exactly one observation `f i` per input (a deterministic program).
* `Beh.mapObs f B`: the behaviour projected to another observation type by `f`.
* `Beh.ofChecked k`: the source behaviour that a checker reports. A verifier state allows no
  result (`Beh.ofChecked_verifier`): a timeout, a parse gap or an unsupported construct is never a
  reason for the source to allow a result.
* `SourceDefined C S`: on every input of `C` the source has at least one behaviour, and every
  behaviour is a normal completion (no UB, fault, stuck state, divergence or model error).

`Sys I σ O` is a target given as a step system over states `σ`: initial states per input, a step
relation, final states and the observation of a final state. Its behaviour `Sys.beh` collects the
`Result` of every run from an initial state: `done` for a reachable final state, `stuck` for a
reachable stuck state, `diverge` for an infinite run. The progress obligations are separate:
`Sys.HasExecution` (there is an initial state) and `Sys.AllComplete` (every run from every initial
state completes, `AllRunsComplete`).
-/

namespace RjLLVM.Refinement

/-- The observations a program allows, per input. -/
abbrev Beh (I O : Type) := I → O → Prop

namespace Beh

variable {I O P : Type}

/-- Exactly the observation `f i` on input `i`. -/
def singleton (f : I → O) : Beh I O := fun i o => o = f i

/-- Project the observations by `f`. -/
def mapObs (f : O → P) (B : Beh I O) : Beh I P := fun i p => ∃ o, B i o ∧ f o = p

/-- The behaviour that a checker reports: on a verifier state, no observation is allowed. -/
def ofChecked (k : I → Checked (O → Prop)) : Beh I O := fun i o =>
  match k i with
  | .ok S => S o
  | .verifier _ => False

/-- A verifier state allows no observation. -/
theorem ofChecked_verifier {k : I → Checked (O → Prop)} {i : I} {v : VerifierStatus}
    (h : k i = .verifier v) (o : O) : ¬ ofChecked k i o := by
  simp [ofChecked, h]

end Beh

/-- On every input of `C`, the source `S` has a behaviour, and every behaviour is a normal
completion. -/
def SourceDefined {I O : Type} (C : I → Prop) (S : Beh I (Result O)) : Prop :=
  ∀ i, C i → (∃ o, S i (.done o)) ∧ ∀ r, S i r → ∃ o, r = .done o

/-- A target given as a step system. -/
structure Sys (I σ O : Type) where
  /-- The initial states of the target on an input. No initial state: no execution. -/
  init : I → σ → Prop
  step : σ → σ → Prop
  /-- Normal completion. -/
  final : σ → Prop
  /-- The observation of a final state. -/
  obs : σ → O

/-- The results of the runs of a step system from `s`. -/
def runResult {σ O : Type} (step : σ → σ → Prop) (final : σ → Prop) (obs : σ → O) (s : σ) :
    Result O → Prop
  | .done o => ∃ f, Reachable step s f ∧ final f ∧ obs f = o
  | .stuck => ∃ u, Reachable step s u ∧ Stuck step final u
  | .diverge => InfiniteRun step s
  | _ => False

namespace Sys

variable {I σ O : Type} (T : Sys I σ O)

/-- The behaviour of the target: the results of all runs from all initial states. -/
def beh : Beh I (Result O) := fun i r => ∃ s, T.init i s ∧ runResult T.step T.final T.obs s r

/-- **Non-emptiness obligation.** The target has an execution on `i`. -/
def HasExecution (i : I) : Prop := ∃ s, T.init i s

/-- **Progress obligation.** Every run of the target on `i` completes. -/
def AllComplete (i : I) : Prop := ∀ s, T.init i s → AllRunsComplete T.step T.final s

end Sys

/-- On a `DetPath` to `f`, the only run result is `done (obs f)`. -/
theorem DetPath.runResult_iff {σ O : Type} {step : σ → σ → Prop} {final : σ → Prop}
    {obs : σ → O} {f s : σ} {n : Nat} (h : DetPath step final f n s) (r : Result O) :
    runResult step final obs s r ↔ r = .done (obs f) := by
  cases r with
  | done o =>
    constructor
    · rintro ⟨g, hr, hg, rfl⟩
      rw [h.reachable_final_eq hr hg]
    · intro he
      cases he
      exact ⟨f, ⟨n, h.steps⟩, h.final_f, rfl⟩
  | stuck =>
    simp only [runResult, reduceCtorEq, iff_false]
    rintro ⟨u, hr, hs⟩
    exact h.not_stuck hr hs
  | diverge =>
    simp only [runResult, reduceCtorEq, iff_false]
    exact h.not_infiniteRun
  | fault | sourceUB | modelError => simp [runResult]

end RjLLVM.Refinement
