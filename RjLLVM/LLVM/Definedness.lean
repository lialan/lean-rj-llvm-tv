-- SPDX-License-Identifier: MIT
import RjLLVM.LLVM.Run

/-!
# Source behaviours

Every way an LLVM run from a configuration can go, kept apart (plan §3.2): normal termination,
immediate undefined behaviour, a static error (a construct outside the executed semantics,
including an intrinsic without semantics), a resource error (stack or memory exhaustion, never
treated as undefined behaviour), and divergence, each after the events it emits.

`DetHalts.behaves_iff`: a configuration in `DetHalts v m` has exactly one behaviour, halting
silently with `v` and `m`. So it is defined (`Defined`): no undefined behaviour, no static or
resource error, no divergence.
-/

namespace RjLLVM.LLVM

open LeanNanoLlvm.Semantics

/-- The behaviours of an LLVM run. -/
inductive Behaviour where
  | halts (tr : List TraceEvent) (v : RegisterValue) (m : MemoryState)
  | ub (tr : List TraceEvent)
  | staticError (tr : List TraceEvent)
  | resourceError (tr : List TraceEvent)
  | diverges (tr : List TraceEvent)

/-- `c` has the behaviour `b`. -/
def Behaves (c : Config) : Behaviour → Prop
  | .halts tr v m => Terminates c tr v m
  | .ub tr => ∃ msg, StarStep c tr (.ub msg)
  | .staticError tr => ∃ msg, StarStep c tr (.staticError msg)
  | .resourceError tr => ∃ e, StarStep c tr (.resourceError e)
  | .diverges tr => DivergesAfter c tr

/-- Every behaviour of `c` halts normally. -/
def Defined (c : Config) : Prop :=
  ∀ b, Behaves c b → ∃ tr v m, b = .halts tr v m

theorem DetHalts.behaves_iff {v : RegisterValue} {m : MemoryState} {c : Config}
    (h : DetHalts v m c) (b : Behaviour) : Behaves c b ↔ b = .halts [] v m := by
  constructor
  · intro hb
    cases b with
    | halts tr v' m' =>
      obtain ⟨rfl, rfl, rfl⟩ := h.terminates_unique hb
      rfl
    | ub tr =>
      obtain ⟨msg, hs⟩ := hb
      exact absurd (Or.inl ⟨msg, hs⟩) (h.not_abortsAfter tr)
    | staticError tr =>
      obtain ⟨msg, hs⟩ := hb
      exact absurd hs (h.not_staticError tr msg)
    | resourceError tr =>
      obtain ⟨e, hs⟩ := hb
      exact absurd (Or.inr ⟨e, hs⟩) (h.not_abortsAfter tr)
    | diverges tr => exact absurd hb.diverges h.not_diverges
  · rintro rfl
    exact h.terminates

theorem DetHalts.defined {v : RegisterValue} {m : MemoryState} {c : Config}
    (h : DetHalts v m c) : Defined c := fun b hb =>
  ⟨[], v, m, (h.behaves_iff b).1 hb⟩

end RjLLVM.LLVM
