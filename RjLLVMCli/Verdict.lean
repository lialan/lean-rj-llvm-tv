-- SPDX-License-Identifier: MIT
import Lean.Data.Json

/-!
# Verdicts of `rjtv`

A copy of `RjLLVM.Verdict` (`RjLLVM/Outcome.lean`) for the command-line tool. The tool does not
import `RjLLVM`: it runs Lean on a generated file instead. Keep the two in step.
-/

open Lean

namespace RjLLVMCli

/-- The axioms a `verified` theorem may depend on. A copy of `RjLLVM.allowedAxioms`. -/
def allowedAxioms : List String := ["propext", "Classical.choice", "Quot.sound"]

inductive Level where
  | tv1
  | tv2
  | tv3
  deriving DecidableEq, Repr

def Level.name : Level → String
  | .tv1 => "tv1"
  | .tv2 => "tv2"
  | .tv3 => "tv3"

inductive UnknownReason where
  | unsupportedSource (what : String)
  | unsupportedTarget (what : String)
  | openObligation (what : String)
  | resourceLimit (what : String)
  | proofFailed (what : String)
  | sourceUndefined (what : String)
  deriving DecidableEq, Repr

inductive InvalidReason where
  | contractUnsat (what : String)
  | malformed (what : String)
  | mismatch (what : String)
  | certificateMismatch (what : String)
  deriving DecidableEq, Repr

inductive Verdict where
  | verified (level : Level)
  | counterexample (what : String)
  | unknown (why : UnknownReason)
  | invalidInput (why : InvalidReason)
  deriving DecidableEq, Repr

namespace Verdict

/-- The process exit code of a verdict. -/
def exitCode : Verdict → UInt32
  | .verified _ => 0
  | .counterexample _ => 1
  | .unknown _ => 2
  | .invalidInput _ => 3

def label : Verdict → String
  | .verified _ => "VERIFIED"
  | .counterexample _ => "COUNTEREXAMPLE"
  | .unknown _ => "UNKNOWN"
  | .invalidInput _ => "INVALID INPUT"

/-- The reason as `(kind, detail)`; `none` for `verified`. -/
def reason : Verdict → Option (String × String)
  | .verified _ => none
  | .counterexample w => some ("counterexample", w)
  | .unknown (.unsupportedSource w) => some ("unsupportedSource", w)
  | .unknown (.unsupportedTarget w) => some ("unsupportedTarget", w)
  | .unknown (.openObligation w) => some ("openObligation", w)
  | .unknown (.resourceLimit w) => some ("resourceLimit", w)
  | .unknown (.proofFailed w) => some ("proofFailed", w)
  | .unknown (.sourceUndefined w) => some ("sourceUndefined", w)
  | .invalidInput (.contractUnsat w) => some ("contractUnsat", w)
  | .invalidInput (.malformed w) => some ("malformed", w)
  | .invalidInput (.mismatch w) => some ("mismatch", w)
  | .invalidInput (.certificateMismatch w) => some ("certificateMismatch", w)

def level? : Verdict → Option Level
  | .verified l => some l
  | _ => none

/-- One line for the terminal. -/
def summary (v : Verdict) : String :=
  match v.level?, v.reason with
  | some l, _ => s!"{v.label} {l.name}"
  | none, some (k, w) => s!"{v.label} ({k}: {w})"
  | none, none => v.label

/-- The `verdict`, `reason` and `level` fields of `result.json`. The `level` field is present
only for `verified`. -/
def jsonFields (v : Verdict) : List (String × Json) :=
  let base : List (String × Json) := [("verdict", Json.str v.label)]
  let lvl := match v.level? with
    | some l => [("level", Json.str l.name)]
    | none => []
  let rsn := match v.reason with
    | some (k, w) => [("reason", Json.mkObj [("kind", Json.str k), ("detail", Json.str w)])]
    | none => []
  base ++ lvl ++ rsn

end Verdict

end RjLLVMCli
