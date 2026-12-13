-- SPDX-License-Identifier: MIT
import RjIsa.Logic.Machine
import RjLLVM.Outcome

/-!
# Run results and verifier states (plan §3)

Two different types, so that one can never be used as the other:

* `Result O` is the **semantic** result of one complete run, over a common observation type `O`
  (the contract-visible bytes and events, after the projection of each side to that type):
  normal completion with an observation, fault, stuck, divergence, immediate source UB, and a
  model error (the semantics does not cover a step).
* `VerifierStatus` is a state of the **verifier**: timeout, fuel exhausted, unsupported
  construct, resource error, parse gap. It is not a run result. In particular it never makes the
  source allow a result (`Beh.ofChecked_verifier` in `Behavior.lean`), and its verdict is never
  `verified` (`VerifierStatus.verdict_ne_verified`).

`Checked α` is the answer of a checker: a value, or a verifier state.

`Result.ofIsaOutcome` connects the outcome of a fuelled ISA run (`RjIsa.Logic.Outcome`) to these
types: every finished outcome (`Outcome.Done`) is a `Result`; fuel exhaustion is the verifier
state `fuelExhausted` and not a result (`ofIsaOutcome_ok_iff_done`).
-/

namespace RjLLVM.Refinement

/-- The semantic result of one complete run, over the observation type `O`. -/
inductive Result (O : Type) where
  /-- Normal completion with the observation `o`. -/
  | done (o : O)
  /-- A fault (memory fault, trap, modeled native error). -/
  | fault
  /-- The run cannot continue and has not completed. -/
  | stuck
  /-- The run does not end. -/
  | diverge
  /-- Immediate undefined behaviour of the source program. -/
  | sourceUB
  /-- The semantics does not cover a step of the run. -/
  | modelError
  deriving DecidableEq, Repr

namespace Result

variable {O P : Type}

/-- Map the observation of a normal completion. Every other result is kept. -/
def map (f : O → P) : Result O → Result P
  | done o => done (f o)
  | fault => fault
  | stuck => stuck
  | diverge => diverge
  | sourceUB => sourceUB
  | modelError => modelError

/-- The result is a normal completion. -/
def IsDone : Result O → Prop
  | done _ => True
  | _ => False

@[simp] theorem map_done (f : O → P) (o : O) : (done o).map f = done (f o) := rfl

theorem isDone_iff {r : Result O} : r.IsDone ↔ ∃ o, r = done o := by
  cases r <;> simp [IsDone]

end Result

/-- A state of the verifier. Not a run result: it says nothing about what the program does. -/
inductive VerifierStatus where
  | timeout
  | fuelExhausted
  /-- A construct that the verifier does not support. -/
  | unsupported (what : String)
  /-- A memory or other resource limit of the verifier. -/
  | resourceError (what : String)
  /-- The input could not be parsed into the modeled language. -/
  | parseGap (what : String)
  deriving DecidableEq, Repr

namespace VerifierStatus

/-- The `unknown` reason that a verifier state reports. -/
def toUnknown : VerifierStatus → UnknownReason
  | timeout => .resourceLimit "timeout"
  | fuelExhausted => .resourceLimit "fuel exhausted"
  | unsupported w => .openObligation ("unsupported: " ++ w)
  | resourceError w => .resourceLimit w
  | parseGap w => .unsupportedSource ("parse gap: " ++ w)

/-- The verdict of a run that stopped in a verifier state. -/
def verdict (s : VerifierStatus) : Verdict := .unknown s.toUnknown

/-- A verifier state never gives a `verified` verdict. -/
theorem verdict_ne_verified (s : VerifierStatus) (l : Level) : s.verdict ≠ .verified l := by
  simp [verdict]

end VerifierStatus

/-- The answer of a checker: a value, or a verifier state. -/
inductive Checked (α : Type) where
  | ok (a : α)
  | verifier (s : VerifierStatus)

namespace Result

open RjIsa.Logic in
/-- The result of a fuelled ISA run with the observation `obs` of the last state. A region exit
and a halt are normal completions; a stall is stuck; a fault and a modeled native error are
faults; a model gap is a model error. Fuel exhaustion is the verifier state `fuelExhausted`. -/
def ofIsaOutcome {σ O : Type} (obs : σ → O) : Outcome σ → Checked (Result O)
  | .exit s | .halt s => .ok (done (obs s))
  | .stall _ => .ok stuck
  | .fault _ | .error _ => .ok fault
  | .gap _ => .ok modelError
  | .fuel _ => .verifier .fuelExhausted

open RjIsa.Logic in
/-- An ISA outcome gives a run result exactly when the run finished. -/
theorem ofIsaOutcome_ok_iff_done {σ O : Type} (obs : σ → O) (o : Outcome σ) :
    (∃ r, ofIsaOutcome obs o = .ok r) ↔ o.Done := by
  cases o <;> simp [ofIsaOutcome, Outcome.Done]

end Result

end RjLLVM.Refinement
