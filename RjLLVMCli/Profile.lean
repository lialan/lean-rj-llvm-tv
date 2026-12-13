-- SPDX-License-Identifier: MIT

/-!
# Semantic profiles of a certificate

The level (`tv1`, `tv2`, `tv3`) says how much code a theorem covers. The profile says what the
theorem guarantees about that code (docs/certificates.md, "Profiles"):

* `legacy-sync`: the result of the theorems of this repository as they are: the parsed IR (the
  parser drops attributes; the source gate of `RjLLVM.SourceGate` is run by `rjtv`), the
  projected source environment (`laneCall` with empty function and declaration tables), and the
  ISA model in which every memory access completes in the step that issues it. A VERIFIED
  result in this profile is shown as `MODEL_ONLY`.
* `checked-sync`: also source checks against the full module, a refinement theorem with
  definedness of the full source, termination of every target run, and access permissions; the
  claim is limited to the synchronous memory model.
* `checked-async`: also safety, progress and refinement for every run of the asynchronous
  memory model. Only this profile meets a strict verification request.

The default is `legacy-sync`. A request for a stronger profile is never downgraded: if a piece
of evidence is missing, the verdict is UNKNOWN (`openObligation`) and `result.json` lists the
open obligations.
-/

namespace RjLLVMCli

inductive Profile where
  | legacySync
  | checkedSync
  | checkedAsync
  deriving DecidableEq, Repr

namespace Profile

def name : Profile → String
  | .legacySync => "legacy-sync"
  | .checkedSync => "checked-sync"
  | .checkedAsync => "checked-async"

def parse? : String → Option Profile
  | "legacy-sync" => some .legacySync
  | "checked-sync" => some .checkedSync
  | "checked-async" => some .checkedAsync
  | _ => none

/-- How a VERIFIED result of this profile is shown. -/
def guarantee : Profile → String
  | .legacySync => "MODEL_ONLY"
  | .checkedSync => "SYNC_MODEL"
  | .checkedAsync => "ASYNC_MODEL"

/-- What a VERIFIED result of the profile may claim. -/
def claim : Profile → String
  | .legacySync => "The theorem holds for the parsed IR without its function attributes, the \
projected source environment, and the ISA model in which memory accesses complete at issue. It \
does not prove that the full LLVM module is defined, that every target run terminates, or \
anything about other memory timings."
  | .checkedSync => "The target refines the full source module for every input of the contract, \
in the synchronous memory model."
  | .checkedAsync => "The target refines the full source module for every input of the contract, \
for every run of the asynchronous memory model."

/-- The evidence `checked-sync` needs (plan(1).md §1, §2, §3). -/
def syncObligations : List String := [
    "source fidelity: the checked module keeps every semantic attribute, declaration and \
metadata, and the projected environment refines the full module (projection_refines_full)",
    "full_source_defined: the full source module is defined for every input of the contract",
    "refinement: the target behaviour refines the source behaviour (Refines), not only an \
equality of the outputs of one run",
    "termination: every target run from the launch halts; no other exit or stuck state",
    "access permissions: every source and target access is within the permission of its \
buffer (read, write, read_write, unused)"]

/-- The evidence `checked-async` needs in addition (plan(1).md §4). -/
def asyncObligations : List String := [
    "timing model: a versioned per-opcode table of issue, completion, counters and wait rules \
for gfx1250",
    "decode_effects_sound: the decoded effects cover every register and memory access",
    "scoreboard: no read of a pending register, no overwrite of a pending destination, no \
reuse of an uncaptured store source",
    "simulation: every asynchronous run refines the synchronous run (AsyncRefinesSync)",
    "completion: every fair asynchronous run completes and its writes are visible at the \
observation point"]

/-- The evidence each strong profile needs. No registry entry and no generated certificate
supplies it yet, so every request for these profiles is UNKNOWN. -/
def obligations : Profile → List String
  | .legacySync => []
  | .checkedSync => syncObligations
  | .checkedAsync => syncObligations ++ asyncObligations

end Profile

end RjLLVMCli
