-- SPDX-License-Identifier: MIT
import RjLLVM.Gen.CFG.Target.Prog
import RjLLVM.Gen.CFG.Target.Check
import RjLLVM.Gen.CFG.Target.Analyze

set_option maxRecDepth 100000

/-!
# Control flow, target side: the facts of a body by evaluation

`cfg_facts` proves `∀ b, CFacts b body 0 P` for a concrete body and item list `P`
(`RjLLVM.Gen.CFG.Target.Check.cfacts_of_check`): one Boolean check of all items
(`Check.cfactsB`) by `decide +kernel`, and the premises that are equalities of functions by one
`kernel_rfl`. `cfg_fact` does the same for one item (`Check.ciB_sound`). `cfg_check` proves
`cfTgtAnalyze ps body = some r` and the facts together (`Check.cf_tgt_facts_of_check`): one
`decide +kernel` on both Booleans decodes each instruction once.
-/

namespace RjLLVM.Gen.CFG.Target

/-- **The analysis and the facts of a body with control flow from two evaluations**:
`cfTgtAnalyze ps body = some r` and the checks of the items of `r.prog` in one Boolean (one
kernel evaluation decodes each window once for both), and the premises that are equalities of
functions (`Check.cSemL`, `Check.cSemR`). -/
theorem Check.cf_tgt_facts_of_check {ps : List Param} {code : Array (BitVec 32)}
    {r : CTgtResult}
    (h : (decide (cfTgtAnalyze ps code = some r) && Check.cfactsB code 0 r.prog) = true)
    (hs : Check.cSemL code 0 r.prog = Check.cSemR code 0 r.prog) :
    cfTgtAnalyze ps code = some r ∧ ∀ b, CFacts b code 0 r.prog := by
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1, fun _ => Check.cfacts_of_check h.2 hs⟩

/-- The fact of one item `CI.Ok b code k i` by `Check.ciB_sound`: the checks `Check.ciB` by
`decide +kernel` and the premises that are equalities of functions by `kernel_rfl`. -/
macro "cfg_fact" : tactic => `(tactic| (
  refine Check.ciB_sound ?h ?hs _
  case h => decide +kernel
  case hs => kernel_rfl))

/-- **The facts of a body with control flow**: `∀ b, CFacts b body 0 P` for a concrete body and
list `P` (`Check.cfacts_of_check`): the checks of all items (`Check.cfactsB`) by one
`decide +kernel`, the premises that are equalities of functions by one `kernel_rfl`. -/
macro "cfg_facts" : tactic => `(tactic| (
  intro b
  refine Check.cfacts_of_check ?h ?hs
  case h => decide +kernel
  case hs => kernel_rfl))

/-- **The analysis and the facts of a body with control flow**: `cfTgtAnalyze ps body = some r ∧
∀ b, CFacts b body 0 r.prog` (`Check.cf_tgt_facts_of_check`): the analysis and the checks of
the items by one `decide +kernel`, which decodes each instruction once for both, and the premises
that are equalities of functions by one `kernel_rfl`. -/
macro "cfg_check" : tactic => `(tactic| (
  refine Check.cf_tgt_facts_of_check ?h ?hs
  case h => decide +kernel
  case hs => kernel_rfl))

end RjLLVM.Gen.CFG.Target
