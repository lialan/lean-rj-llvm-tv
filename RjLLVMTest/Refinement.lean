-- SPDX-License-Identifier: MIT
import RjLLVM.Refinement.Refines

/-!
# Abstract regressions of the refinement framework (plan §3)

One theorem per row of the table "必须通过的抽象回归". Positive rows prove `Refines` (or
`Strict`); negative rows prove that `Refines` fails, or that the obligation of the row fails and
therefore `Strict` fails.

| Source allows | Target | Result | Theorems |
|---|---|---|---|
| {0,1} | {0}, {1} | both refine, targets not equivalent | `row1_*` |
| {0} | {0,1} | no refinement (extra 1) | `row2_not_refines` |
| {(0,0),(1,1)} | {(0,1)} | no refinement (correlation broken) | `row3_*` |
| return 0 | no execution | non-empty obligation fails | `row4_*` |
| return 0 | return 0 or loop forever | progress obligation fails | `row5_*` |
| UB / timeout / parse gap | anything | no strict result | `row6_*` |

`row0_strict` is the positive control: the strict predicate holds for a target that returns 0.
-/

namespace RjLLVMTest.Refinement

open RjLLVM RjLLVM.Refinement

/-- All inputs. -/
def all : Unit → Prop := fun _ => True

/-- The contract with all inputs. -/
def allC : Contract Unit := ⟨fun _ => True, (), trivial⟩

/-! ## Row 1: source {0,1}, targets {0} and {1} -/

def S01 : Beh Unit Nat := fun _ o => o = 0 ∨ o = 1
def T0 : Beh Unit Nat := Beh.singleton fun _ => 0
def T1 : Beh Unit Nat := Beh.singleton fun _ => 1

theorem row1_T0_refines : Refines all S01 T0 := fun _ _ _ ho => Or.inl ho

theorem row1_T1_refines : Refines all S01 T1 := fun _ _ _ ho => Or.inr ho

theorem row1_targets_not_equiv : ¬ Equiv all T0 T1 := by
  intro h
  have h10 : (1 : Nat) = 0 := h.1 () trivial 1 rfl
  exact absurd h10 (by decide)

/-! ## Row 2: source {0}, target {0,1} -/

theorem row2_not_refines : ¬ Refines all T0 S01 := by
  intro h
  have h10 : (1 : Nat) = 0 := h () trivial 1 (Or.inr rfl)
  exact absurd h10 (by decide)

/-! ## Row 3: one freeze used twice -/

/-- The source: one freeze of a value in {0,1}, used twice: {(0,0),(1,1)}. -/
def Sfreeze : Beh Unit (Nat × Nat) := fun _ p => p = (0, 0) ∨ p = (1, 1)

/-- The same source written with one choice shared by both uses. -/
theorem Sfreeze_shared_choice (p : Nat × Nat) :
    Sfreeze () p ↔ ∃ x, (x = 0 ∨ x = 1) ∧ p = (x, x) := by
  constructor
  · rintro (rfl | rfl)
    · exact ⟨0, Or.inl rfl, rfl⟩
    · exact ⟨1, Or.inr rfl, rfl⟩
  · rintro ⟨x, (rfl | rfl), rfl⟩
    · exact Or.inl rfl
    · exact Or.inr rfl

/-- The wrong source: a separate choice for each use. -/
def SperUse : Beh Unit (Nat × Nat) := fun _ p => (p.1 = 0 ∨ p.1 = 1) ∧ (p.2 = 0 ∨ p.2 = 1)

/-- The target: (0,1). -/
def Tbroken : Beh Unit (Nat × Nat) := Beh.singleton fun _ => (0, 1)

theorem row3_not_refines : ¬ Refines all Sfreeze Tbroken := by
  intro h
  rcases h () trivial (0, 1) rfl with h' | h' <;> cases h'

/-- Control: with a separate choice per use, the broken target would wrongly pass. -/
theorem row3_perUse_would_accept : Refines all SperUse Tbroken := by
  intro _ _ p hp
  simp only [Tbroken, Beh.singleton] at hp
  subst hp
  exact ⟨Or.inl rfl, Or.inr rfl⟩

/-! ## Targets as step systems, source "normal return 0" -/

/-- The source: normal return with 0. -/
def Sret0 : Beh Unit (Result Nat) := Beh.singleton fun _ => .done 0

theorem Sret0_defined : SourceDefined all Sret0 :=
  fun _ _ => ⟨⟨0, rfl⟩, fun _ hr => ⟨0, hr⟩⟩

/-- Positive control target: 0 steps to 1, which is final with observation 0. -/
def Tret0 : Sys Unit Nat Nat where
  init _ s := s = 0
  step s t := s = 0 ∧ t = 1
  final s := s = 1
  obs _ := 0

theorem row0_strict : Strict allC Sret0 Tret0 := by
  refine Strict.of_detPath Sret0_defined (fun _ _ => ⟨0, rfl⟩) ?_
  intro _ _ s hs
  have hdet : Deterministic Tret0.step := fun _ _ _ ⟨_, h1⟩ ⟨_, h2⟩ => h1.trans h2.symm
  have hfin : FinalNoStep Tret0.step Tret0.final := by
    intro s hs t ht
    have h0 := ht.1
    have h1 : s = 1 := hs
    rw [h1] at h0
    exact absurd h0 (by decide)
  have hsteps : StepsN Tret0.step 1 s 1 := .cons ⟨hs, rfl⟩ (.refl 1)
  exact ⟨1, 1, DetPath.of_det hdet hfin hsteps rfl, rfl⟩

/-! ## Row 4: no execution at all -/

/-- A target with no initial state. -/
def Tnone : Sys Unit Nat Nat where
  init _ _ := False
  step _ _ := False
  final _ := True
  obs _ := 0

/-- Refinement alone holds, vacuously: the non-empty obligation is needed. -/
theorem row4_refines_vacuously : Refines all Sret0 Tnone.beh :=
  fun _ _ _ ⟨_, h, _⟩ => h.elim

theorem row4_no_execution : ¬ Tnone.HasExecution () := fun ⟨_, h⟩ => h

theorem row4_not_strict : ¬ Strict allC Sret0 Tnone :=
  Strict.not_of_no_execution (i := ()) trivial row4_no_execution

/-! ## Row 5: return 0, and also an infinite loop -/

/-- 0 steps to 1 (final, observation 0) or to 2, and 2 steps to itself forever. -/
def Tloop : Sys Unit Nat Nat where
  init _ s := s = 0
  step s t := (s = 0 ∧ (t = 1 ∨ t = 2)) ∨ (s = 2 ∧ t = 2)
  final s := s = 1
  obs _ := 0

theorem row5_returns_zero : Tloop.beh () (.done 0) :=
  ⟨0, rfl, 1, ⟨1, .cons (Or.inl ⟨rfl, Or.inl rfl⟩) (.refl 1)⟩, rfl, rfl⟩

theorem row5_infiniteRun : InfiniteRun Tloop.step 0 := by
  refine ⟨fun k => match k with | 0 => 0 | _ + 1 => 2, rfl, fun k => ?_⟩
  cases k with
  | zero => exact Or.inl ⟨rfl, Or.inr rfl⟩
  | succ k => exact Or.inr ⟨rfl, rfl⟩

theorem row5_not_complete : ¬ Tloop.AllComplete () :=
  fun h => (h 0 rfl).not_infiniteRun row5_infiniteRun

theorem row5_not_strict : ¬ Strict allC Sret0 Tloop :=
  Strict.not_of_incomplete (i := ()) trivial row5_not_complete

/-- The divergence is also a target result that the source does not allow. -/
theorem row5_not_refines : ¬ Refines all Sret0 Tloop.beh := by
  intro h
  cases h () trivial .diverge ⟨0, rfl, row5_infiniteRun⟩

/-! ## Row 6: source UB, verifier timeout, parse gap -/

/-- The source has only immediate UB. -/
def Sub : Beh Unit (Result Nat) := fun _ r => r = .sourceUB

theorem row6_ub_not_defined : ¬ SourceDefined all Sub := by
  intro h
  obtain ⟨o, ho⟩ := (h () trivial).1
  cases ho

theorem row6_ub_not_strict {σ : Type} (T : Sys Unit σ Nat) : ¬ Strict allC Sub T :=
  Strict.not_of_sourceUB fun _ _ _ hr => hr

/-- The source checker timed out. -/
def Stimeout : Beh Unit (Result Nat) := Beh.ofChecked fun _ => .verifier .timeout

theorem row6_timeout_allows_nothing (r : Result Nat) : ¬ Stimeout () r :=
  Beh.ofChecked_verifier (k := fun _ => .verifier .timeout) (i := ()) rfl r

theorem row6_timeout_not_strict {σ : Type} (T : Sys Unit σ Nat) : ¬ Strict allC Stimeout T :=
  Strict.not_of_verifier fun _ _ => ⟨_, rfl⟩

/-- The source front end has a parse gap. -/
def SparseGap : Beh Unit (Result Nat) :=
  Beh.ofChecked fun _ => .verifier (.parseGap "unsupported metadata")

theorem row6_parseGap_allows_nothing (r : Result Nat) : ¬ SparseGap () r :=
  Beh.ofChecked_verifier (k := fun _ => .verifier (.parseGap "unsupported metadata")) (i := ())
    rfl r

theorem row6_parseGap_not_strict {σ : Type} (T : Sys Unit σ Nat) : ¬ Strict allC SparseGap T :=
  Strict.not_of_verifier fun _ _ => ⟨_, rfl⟩

/-! ## Adapter check: an ISA step function -/

/-- A toy ISA step: 0 goes to 1, 1 halts with 7, every other state stalls. -/
def isaStep : Nat → RjIsa.Logic.Step Nat
  | 0 => .next 1
  | 1 => .halt 7
  | s => .stall s

/-- A no-exit run that halts makes all runs complete (no stall is reachable). -/
theorem isa_adapter_complete : AllRunsComplete (nextRel isaStep) (haltsTo isaStep 7) 0 :=
  isa_allRunsComplete_of_reach_halt ⟨2, rfl⟩

/-- Fuel exhaustion of an ISA run is a verifier state, not a run result. -/
theorem row6_isa_fuel_not_result (s : Nat) :
    Result.ofIsaOutcome (O := Nat) id (.fuel s) = .verifier .fuelExhausted := rfl

end RjLLVMTest.Refinement
