-- SPDX-License-Identifier: MIT

/-!
# Validation levels and verdicts

`Level` is the strength of a translation-validation result (plan §1):

* `tv1`: an LLVM function and an ISA region refine each other's values under an explicit
  live-in/live-out register map. Says nothing about the ABI, full memory or kernel termination.
* `tv2`: from the region's entry to its exit, registers, memory, the accessed ranges and the side
  effects meet the contract. Says nothing about loading, reaching the entry, or completion.
* `tv3`: from the code object and the logical launch inputs to kernel completion, for every
  input of the contract. Only a `tv3` result is a kernel certificate.

`Verdict` is the machine-readable result of one validation run (plan §9). A verdict other than
`verified` never carries a level: an incomplete proof is `unknown`, whatever it got through.
-/

namespace RjLLVM

/-- The strength of a translation-validation result. -/
inductive Level where
  | tv1
  | tv2
  | tv3
  deriving DecidableEq, Repr, Ord

/-- Why a run ended in `unknown`. -/
inductive UnknownReason where
  /-- A source construct (instruction, intrinsic, attribute) outside the supported set. -/
  | unsupportedSource (what : String)
  /-- A target instruction or code-object form outside the supported set. -/
  | unsupportedTarget (what : String)
  /-- A precondition of a lifting theorem that the run could not discharge. -/
  | openObligation (what : String)
  /-- Time, memory, heartbeat or fuel limit. Never evidence of a result. -/
  | resourceLimit (what : String)
  /-- The proof attempt failed without a counterexample. -/
  | proofFailed (what : String)
  /-- The source has undefined behaviour under the documented LLVM semantics for every input
  (for example an `"amdgpu-no-workitem-id-x"` function that calls `llvm.amdgcn.workitem.id.x`,
  AMDGPUUsage). No certificate proves `SourceDefined` for it, and no backend counterexample is
  reported from it. -/
  | sourceUndefined (what : String)
  deriving DecidableEq, Repr

/-- Why an input is invalid. -/
inductive InvalidReason where
  /-- The contract has no satisfying input. -/
  | contractUnsat
  /-- A file does not parse or does not have the expected format. -/
  | malformed (what : String)
  /-- The target, kernel symbol or entry does not match the request. -/
  | mismatch (what : String)
  /-- The files differ from the ones the certificate binds. -/
  | certificateMismatch (what : String)
  deriving DecidableEq, Repr

/-- The result of one validation run. -/
inductive Verdict where
  /-- A closed theorem of level `level` passed the kernel, with only the allowed axioms and
  bound to the given input files. -/
  | verified (level : Level)
  /-- A concrete input of the contract on which the source is defined and the target result is
  not one the source allows, or the target has a safety failure. Replayable. -/
  | counterexample (what : String)
  | unknown (why : UnknownReason)
  | invalidInput (why : InvalidReason)
  deriving DecidableEq, Repr

/-- The axioms a `verified` theorem may depend on (Lean's standard axioms). -/
def allowedAxioms : List String := ["propext", "Classical.choice", "Quot.sound"]

end RjLLVM
