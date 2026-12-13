-- SPDX-License-Identifier: MIT
import RjLLVM.Contract
import RjLLVM.Refinement.Behavior

/-!
# Refinement (plan §1, §3)

`Refines C S T`: on every input of the contract `C`, every observation of the target `T` is an
observation of the source `S` (`T ⊆ S`). `Equiv C S T`: refinement in both directions.

* `Refines.refl`, `Refines.trans` (the middle behaviour is the same on both sides),
  `Equiv.toRefines`, `Refines.restrict` (a stronger contract), `singleton_refines_of_eq`
  (inclusion of singletons from an equation).
* `not_refines_both_equiv`: two targets that each refine one source are not in general
  equivalent.
* Different observation types: `RefinesVia C fs ft S T` maps each side to the common observation
  type by its own map; `RefinesVia.trans` composes only when the middle uses one map on both
  sides. `RefinesRel C R S T` relates target to source observations by an explicit relation;
  `RefinesRel.trans` composes with the relation composition `relComp`.

## The strict predicate

`Strict C S T` is the minimal strict top-level predicate for a target step system `T`: the
contract `C` is satisfiable (part of `Contract`), the source is defined (`SourceDefined`), the
target has an execution (`Sys.HasExecution`), all target runs complete (`Sys.AllComplete`), and
the target refines the source. Refinement alone holds for a target with no execution; the
other two obligations are therefore explicit. `Strict.of_detPath` builds it for a target whose
runs are `DetPath`s.
-/

namespace RjLLVM.Refinement

variable {I O : Type}

/-- `T` refines `S` on the inputs of `C`: `T ⊆ S`. -/
def Refines (C : I → Prop) (S T : Beh I O) : Prop :=
  ∀ i, C i → ∀ o, T i o → S i o

/-- `S` and `T` allow the same observations on the inputs of `C`. -/
def Equiv (C : I → Prop) (S T : Beh I O) : Prop :=
  Refines C S T ∧ Refines C T S

variable {C C' : I → Prop} {S T A B D : Beh I O}

theorem Refines.refl (C : I → Prop) (S : Beh I O) : Refines C S S :=
  fun _ _ _ h => h

/-- Transitivity. The middle behaviour `B` is the same in both refinements. -/
theorem Refines.trans (h₁ : Refines C A B) (h₂ : Refines C B D) : Refines C A D :=
  fun i hi o ho => h₁ i hi o (h₂ i hi o ho)

theorem Equiv.toRefines (h : Equiv C S T) : Refines C S T := h.1

theorem Equiv.symm (h : Equiv C S T) : Equiv C T S := ⟨h.2, h.1⟩

/-- A refinement holds on a stronger contract. -/
theorem Refines.restrict (hC : ∀ i, C' i → C i) (h : Refines C S T) : Refines C' S T :=
  fun i hi => h i (hC i hi)

/-- Inclusion of singletons from an equation on the inputs of `C`. -/
theorem singleton_refines_of_eq {f g : I → O} (h : ∀ i, C i → g i = f i) :
    Refines C (Beh.singleton f) (Beh.singleton g) := by
  intro i hi o ho
  simp only [Beh.singleton] at ho ⊢
  rw [ho, h i hi]

/-- Two targets that each refine one source are not in general equivalent. -/
theorem not_refines_both_equiv :
    ¬ ∀ (I O : Type) (C : I → Prop) (S T₁ T₂ : Beh I O),
      Refines C S T₁ → Refines C S T₂ → Equiv C T₁ T₂ := by
  intro h
  have hE := h Unit Nat (fun _ => True) (fun _ o => o = 0 ∨ o = 1) (Beh.singleton fun _ => 0)
    (Beh.singleton fun _ => 1) (fun _ _ _ ho => Or.inl ho) (fun _ _ _ ho => Or.inr ho)
  have h10 : (1 : Nat) = 0 := hE.1 () trivial 1 rfl
  exact absurd h10 (by decide)

/-! ## Observation maps and relations -/

section Maps

variable {Os Ot Om P : Type}

/-- A refinement is kept by an observation map applied to both sides. -/
theorem Refines.mapObs (f : O → P) (h : Refines C S T) :
    Refines C (Beh.mapObs f S) (Beh.mapObs f T) := by
  rintro i hi _ ⟨o, ho, rfl⟩
  exact ⟨o, h i hi o ho, rfl⟩

/-- `T` refines `S` after each side is mapped to the common observation type `P`. -/
def RefinesVia (C : I → Prop) (fs : Os → P) (ft : Ot → P) (S : Beh I Os) (T : Beh I Ot) :
    Prop :=
  Refines C (Beh.mapObs fs S) (Beh.mapObs ft T)

/-- Composition through a common observation type. The middle behaviour is mapped by the same
`fm` in both refinements. -/
theorem RefinesVia.trans {fs : Os → P} {fm : Om → P} {ft : Ot → P} {S : Beh I Os}
    {M : Beh I Om} {T : Beh I Ot} (h₁ : RefinesVia C fs fm S M) (h₂ : RefinesVia C fm ft M T) :
    RefinesVia C fs ft S T :=
  Refines.trans h₁ h₂

/-- `T` refines `S` up to the relation `R`: every target observation is related to a source
observation on the same input. -/
def RefinesRel (C : I → Prop) (R : Ot → Os → Prop) (S : Beh I Os) (T : Beh I Ot) : Prop :=
  ∀ i, C i → ∀ o, T i o → ∃ o', R o o' ∧ S i o'

/-- Composition of relations: `d` is related to `a` through some `b`. -/
def relComp {Oa Ob Od : Type} (R₂ : Od → Ob → Prop) (R₁ : Ob → Oa → Prop) : Od → Oa → Prop :=
  fun d a => ∃ b, R₂ d b ∧ R₁ b a

/-- Composition through explicit relations. -/
theorem RefinesRel.trans {Oa Ob Od : Type} {R₁ : Ob → Oa → Prop} {R₂ : Od → Ob → Prop}
    {A : Beh I Oa} {B' : Beh I Ob} {D' : Beh I Od} (h₁ : RefinesRel C R₁ A B')
    (h₂ : RefinesRel C R₂ B' D') : RefinesRel C (relComp R₂ R₁) A D' := by
  intro i hi d hd
  obtain ⟨b, hdb, hb⟩ := h₂ i hi d hd
  obtain ⟨a, hba, ha⟩ := h₁ i hi b hb
  exact ⟨a, ⟨b, hdb, hba⟩, ha⟩

/-- With equality as the relation, `RefinesRel` is `Refines`. -/
theorem refinesRel_eq_iff : RefinesRel C (fun o o' => o = o') S T ↔ Refines C S T := by
  constructor
  · intro h i hi o ho
    obtain ⟨_, rfl, h'⟩ := h i hi o ho
    exact h'
  · intro h i hi o ho
    exact ⟨o, rfl, h i hi o ho⟩

/-- A refinement through observation maps is a refinement up to the relation "same image". -/
theorem RefinesVia.toRefinesRel {fs : Os → P} {ft : Ot → P} {S : Beh I Os} {T : Beh I Ot}
    (h : RefinesVia C fs ft S T) : RefinesRel C (fun ot os => ft ot = fs os) S T := by
  intro i hi o ho
  obtain ⟨o', ho', he⟩ := h i hi (ft o) ⟨o, ho, rfl⟩
  exact ⟨o', he.symm, ho'⟩

end Maps

/-! ## The strict predicate -/

/-- The minimal strict top-level predicate: source defined, target non-empty, all target runs
complete, and refinement, on the inputs of a satisfiable contract. -/
structure Strict {σ : Type} (C : Contract I) (S : Beh I (Result O)) (T : Sys I σ O) : Prop where
  sourceDefined : SourceDefined C.holds S
  hasExecution : ∀ i, C.holds i → T.HasExecution i
  allComplete : ∀ i, C.holds i → T.AllComplete i
  refines : Refines C.holds S T.beh

namespace Strict

variable {σ : Type} {K : Contract I} {S : Beh I (Result O)} {T : Sys I σ O}

/-- Under `Strict`, every input of the contract has a completed target run, and its observation
is allowed by the source. -/
theorem exists_done (h : Strict K S T) {i : I} (hi : K.holds i) :
    ∃ o, T.beh i (.done o) ∧ S i (.done o) := by
  obtain ⟨s, hs⟩ := h.hasExecution i hi
  obtain ⟨f, hr, hf⟩ := (h.allComplete i hi s hs).exists_final
  exact ⟨T.obs f, ⟨s, hs, f, hr, hf, rfl⟩, h.refines i hi _ ⟨s, hs, f, hr, hf, rfl⟩⟩

/-- A source that is not defined on some input of the contract gives no strict result. -/
theorem not_of_not_defined (hS : ¬ SourceDefined K.holds S) : ¬ Strict K S T :=
  fun h => hS h.sourceDefined

/-- A source with only immediate UB on the contract gives no strict result. -/
theorem not_of_sourceUB (hS : ∀ i, K.holds i → ∀ r, S i r → r = .sourceUB) : ¬ Strict K S T := by
  intro h
  obtain ⟨i, hi⟩ := K.sat
  obtain ⟨o, ho⟩ := (h.sourceDefined i hi).1
  cases hS i hi _ ho

/-- A source that the checker left in a verifier state gives no strict result. -/
theorem not_of_verifier {k : I → Checked (Result O → Prop)}
    (hk : ∀ i, K.holds i → ∃ v, k i = .verifier v) : ¬ Strict K (Beh.ofChecked k) T := by
  intro h
  obtain ⟨i, hi⟩ := K.sat
  obtain ⟨v, hv⟩ := hk i hi
  obtain ⟨o, ho⟩ := (h.sourceDefined i hi).1
  exact Beh.ofChecked_verifier hv _ ho

/-- A target with no execution on some input of the contract gives no strict result. -/
theorem not_of_no_execution {i : I} (hi : K.holds i) (hT : ¬ T.HasExecution i) :
    ¬ Strict K S T :=
  fun h => hT (h.hasExecution i hi)

/-- A target with an incomplete run on some input of the contract gives no strict result. -/
theorem not_of_incomplete {i : I} (hi : K.holds i) (hT : ¬ T.AllComplete i) : ¬ Strict K S T :=
  fun h => hT (h.allComplete i hi)

/-- **Strict result for a deterministic target.** Every initial state on an input of the
contract has a `DetPath` to a final state whose observation the source allows. -/
theorem of_detPath (hS : SourceDefined K.holds S) (hinit : ∀ i, K.holds i → T.HasExecution i)
    (hdet : ∀ i, K.holds i → ∀ s, T.init i s →
      ∃ f n, DetPath T.step T.final f n s ∧ S i (.done (T.obs f))) :
    Strict K S T where
  sourceDefined := hS
  hasExecution := hinit
  allComplete i hi s hs :=
    let ⟨_, _, hp, _⟩ := hdet i hi s hs
    hp.allRunsComplete
  refines i hi r := by
    rintro ⟨s, hs, hr⟩
    obtain ⟨f, n, hp, hf⟩ := hdet i hi s hs
    rw [hp.runResult_iff] at hr
    rw [hr]
    exact hf

end Strict

end RjLLVM.Refinement
