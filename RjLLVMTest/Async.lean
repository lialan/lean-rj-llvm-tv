-- SPDX-License-Identifier: MIT
import RjLLVM.Refinement.AsyncExamples
import RjLLVMTest.Timing
import RjLLVM.Timing.Compat

/-!
# Regressions of the asynchronous machine (PR 06)

* A request stays outstanding after its issue: from the body entry of `fill_i32`, the machine
  reaches a state where the `s_load` has issued and nothing is written
  (`fill_load_outstanding`).
* Fairness is needed for progress, not for safety: the run that only takes `idle` steps never
  halts (`idle_run_never_halts`).
* A kernel text that the timing check rejects (the wait mutant `t_no_kmwait`) has no
  asynchronous check, whatever the body and the index (`no_kmwait_no_async`).
* `compatTI` holds for every body without a per-kernel check: the `okB` of `fill_i32` is its
  end check (`fill_okB_end`).
* The checked-async theorems are stated for any full source behaviour and any proof of the PR 03
  bundle.
-/

set_option maxRecDepth 100000

namespace RjLLVMTest.Async

open RjLLVM RjLLVM.Gen RjLLVM.Refinement RjLLVM.Refinement.TV3 RjLLVM.Refinement.Async
open RjLLVM.Timing RjLLVM.Timing.Async

/-- The asynchronous program of `fill_i32`. -/
abbrev fillA : WProg := ewAProg Kernels.FillI32.body Target.Examples.FillI32.result.prog 4

theorem fill_load_outstanding (σ0 : _) :
    ∃ st, WReach fillA σ0 st ∧ st.k = 1 ∧ st.out.length = 1 ∧ st.M = σ0.2 := by
  obtain ⟨e, he⟩ := Option.isSome_iff_exists.1
    (show (fillA.E[fillA.k0 + 0]?).isSome = true by decide +kernel)
  have ht : fillA.P[0]? = some (.sload 268 2 0 3 0 0) := by decide +kernel
  exact ⟨_, .step .init (.req (A := fillA) (k := 0) (s := σ0.1) (M := σ0.2) (out := []) ht he
    (by decide) (enabled_nil e)), rfl, rfl, rfl⟩

theorem idle_run_never_halts (A : WProg) (σ0 : _) :
    WRun A σ0 (fun _ => .init σ0) ∧ ∀ n : Nat, ¬ ((fun _ : Nat => WState.init σ0) n).Halted :=
  ⟨⟨rfl, fun _ => .idle⟩, fun _ h => by cases h.1⟩

theorem no_kmwait_no_async (k0 : Nat) (P : List Gen.Target.TI) :
    asyncOkB RjLLVMTest.Timing.t_no_kmwaitText k0 P = false := by
  simp [asyncOkB, timingOk, RjLLVMTest.Timing.t_no_kmwait]

theorem fill_okB_end {ds : List DI} {E : List Eff}
    (hd : decodeText (ewText Kernels.FillI32.body) = .ok ds) (hE : effects ds = .ok E)
    (hops : bodyOpsB ds 4 Target.Examples.FillI32.result.prog = true) :
    (WProg.mk Target.Examples.FillI32.result.prog E 4).okB =
      match E[4 + Target.Examples.FillI32.result.prog.length]? with
      | some e => e.isEnd && !e.req && e.wait == none
      | none => false :=
  okB_eq_end hd hE hops

example := @Examples.FillI32.checked_async
example := @Examples.Add3I32.checked_async
example := @Examples.Add3I32O0.checked_async

end RjLLVMTest.Async
