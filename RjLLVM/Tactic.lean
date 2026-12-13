-- SPDX-License-Identifier: MIT
import Lean

/-!
# `kernel_rfl`

Close a goal `lhs = rhs` by definitional unfolding in the kernel only. The goal's free variables
are abstracted (`∀ xs, lhs = rhs`), the proof `fun xs => Eq.refl lhs` becomes an auxiliary
lemma (`mkAuxLemma`, as `decide +kernel` does), and the kernel type-checks it when it is added.
The elaborator does not unfold anything, so terms that are slow to unfold in `Meta.whnf` (an
interpreter run on symbolic data) cost only the kernel's evaluation. The kernel ignores
reducibility attributes; it is the same check every `rfl` proof meets at `addDecl`.
-/

namespace RjLLVM

open Lean Elab Tactic Meta

elab "kernel_rfl" : tactic => do
  let g ← getMainGoal
  g.withContext do
    let t ← instantiateMVars (← g.getType)
    let some (ty, lhs, _) := t.eq? | throwError "kernel_rfl: the goal is not an equality"
    if t.hasExprMVar then throwError "kernel_rfl: the goal has metavariables"
    let fvars := (collectFVars {} t).fvarIds
    -- the free variables in dependency order, with the ones their types mention
    let lctx ← getLCtx
    let used ← fvars.foldlM (init := ({} : FVarIdSet)) fun acc f => do
      let ty ← instantiateMVars (← f.getType)
      return (collectFVars {} ty).fvarIds.foldl (·.insert ·) (acc.insert f)
    let xs := lctx.foldl (init := #[]) fun acc d =>
      if used.contains d.fvarId then acc.push (mkFVar d.fvarId) else acc
    let type ← mkForallFVars xs t
    let lvl ← getLevel ty
    let pf ← mkLambdaFVars xs (mkApp2 (mkConst ``Eq.refl [lvl]) ty lhs)
    let levels := (collectLevelParams {} type).params.toList
    let name ← withOptions (Elab.async.set · false) <| mkAuxLemma levels type pf
    g.assign (mkAppN (mkConst name (levels.map Level.param)) xs)
    replaceMainGoal []

end RjLLVM
