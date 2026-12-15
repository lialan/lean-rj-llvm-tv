-- SPDX-License-Identifier: MIT
import RjLLVM.Gen.CFG.Cond

/-!
# Kernels with control flow: the specification

`CFSpec` is the analogue of `EWSpec` for kernels whose per-lane value depends on per-lane
conditions: the parameter list, the index of the output pointer parameter `out`, and the value
that work-item `l` stores at word `l` of `out`, as a `CExpr` (`ite` for a `select` or for the two
paths of a conditional branch).

`CFSpec.toEW` forgets the value: the launch model of the source side (`memD`, `laneCall`,
`SeqRun`, `SrcBases`) reads only the parameters and `out`, so the control-flow class reuses it
with `toEW`.

A well-formed `CExpr` (`CExpr.wf`) has no `unk` leaf, so its value is defined in every lane
(`CExpr.evalP_of_wf`).
-/

namespace RjLLVM.Gen.CFG

open RjLLVM.Gen

/-- A kernel with control flow. -/
structure CFSpec where
  params : List Param
  /-- The index of the output pointer parameter. -/
  out : Nat
  /-- The value work-item `l` stores at word `l` of `out`. -/
  val : CExpr
  deriving DecidableEq, Repr

/-- A well-formed specification: `out` is a pointer parameter, `val` is well formed. -/
def CFSpec.wf (sp : CFSpec) : Bool :=
  isPtrAt sp.params sp.out && (sp.val.wf sp.params && sp.params.all (!·.isRsrc))

/-- The launch data of the specification (the value is not used: `.const 0`). -/
def CFSpec.toEW (sp : CFSpec) : EWSpec := ⟨sp.params, sp.out, .const 0⟩

@[simp] theorem CFSpec.toEW_params (sp : CFSpec) : sp.toEW.params = sp.params := rfl
@[simp] theorem CFSpec.toEW_out (sp : CFSpec) : sp.toEW.out = sp.out := rfl

/-- The words of `out` after the kernel. -/
def cfOutWords (sp : CFSpec) (bufs : Nat → Fin 32 → BitVec 32) (args : Nat → BitVec 32) :
    Fin 32 → BitVec 32 :=
  fun l => sp.val.eval (laneEnv bufs args l)

theorem CExpr.isSome_of_wfIn {ps : List Param} :
    ∀ (ρ : Env) (bnd : List Nat) {c : CExpr}, c.wfIn ps bnd = true → ∃ x, c.evalP ρ = some x
  | _, _, .leaf _, _ => ⟨_, rfl⟩
  | _, _, .unk, h => by simp [CExpr.wfIn] at h
  | ρ, bnd, .ite c a b, h => by
    simp only [CExpr.wfIn, Bool.and_eq_true] at h
    simp only [CExpr.evalP]
    split
    · exact CExpr.isSome_of_wfIn ρ bnd h.1.2
    · exact CExpr.isSome_of_wfIn ρ bnd h.2
  | ρ, bnd, .fold b body, h => by
    simp only [CExpr.wfIn, Bool.and_eq_true] at h
    simp only [CExpr.evalP]
    exact CExpr.isSome_of_wfIn _ _ h.2

theorem CExpr.isSome_of_wf {ps : List Param} (ρ : Env) {c : CExpr} (h : c.wf ps = true) :
    ∃ x, c.evalP ρ = some x :=
  CExpr.isSome_of_wfIn ρ [] h

/-- **A well-formed selected value is defined.** -/
theorem CExpr.evalP_of_wf {ps : List Param} (ρ : Env) {c : CExpr} (h : c.wf ps = true) :
    c.evalP ρ = some (c.eval ρ) := by
  obtain ⟨x, hx⟩ := CExpr.isSome_of_wf ρ h
  simp [CExpr.eval, hx]

end RjLLVM.Gen.CFG
