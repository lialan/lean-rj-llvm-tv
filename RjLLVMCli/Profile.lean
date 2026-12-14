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

`rjtv prove` issues `checked-async` by default, or `checked-sync` on request; it does not issue
`legacy-sync` (only `replay` and `revalidate` accept it, for old certificates). Every profile
issues a theorem of the one type
`RjLLVM.Strict.StrictTV3` with the profile as an index. A request for a profile is never
downgraded: if no theorem of that profile exists for the kernel (for example the timing check
of a generated `checked-async` certificate fails), the verdict is UNKNOWN (`openObligation`) and `result.json` lists the open
obligations.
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
  | .legacySync => "StrictTV3 ... .legacySync: EWTV3 for the parsed IR without its function \
attributes, the projected source environment, and the ISA model in which memory accesses complete \
at issue. It does not prove that the full LLVM module is defined, that every target run \
terminates, or anything about other memory timings."
  | .checkedSync => "StrictTV3 ... .checkedSync: EWCheckedSync (source defined, a target run \
exists, every target run completes, Refines over the common observation, access permissions, \
NoExternalReleases) against the projected source; the per-work-item theorems of PR 03; and \
EWCheckedSync against every full-module behaviour that satisfies the named hypothesis \
`fidelity`. Synchronous memory model only."
  | .checkedAsync => "StrictTV3 ... .checkedAsync: the checked-sync claim and EWCheckedAsync \
(PR 06) against the projected source and under `fidelity`: every reachable state of the \
asynchronous wave machine issues safely, every halted run has the final state and the \
observation of the synchronous run, a halting run exists, and every Fair run halts; under the \
named model assumptions A-ASYNC, A-CAPTURE, A-WAIT0, A-STORE-VIS, A-PREFETCH, A-END."

/-- The Lean constructor of `RjLLVM.Strict.Profile`. -/
def leanCtor : Profile → String
  | .legacySync => ".legacySync"
  | .checkedSync => ".checkedSync"
  | .checkedAsync => ".checkedAsync"

/-- What a `legacy-sync` or `checked-sync` result does not claim about memory timing. -/
def asyncObligation : String :=
  "asynchronous timing (PR 06, EWCheckedAsync): not claimed by this profile; the profile \
checked-async claims it"

/-- The model assumptions and the boundary of a `checked-async` result (PR 06). -/
def asyncBoundaries : List String := [
    "model assumptions of the asynchronous machine: A-ASYNC, A-CAPTURE, A-WAIT0, A-STORE-VIS, \
A-PREFETCH, A-END (EWCheckedAsync.assumptions, RjLLVM.Timing.assumptions)",
    "Fair: completion (EWCheckedAsync.asyncComplete) is proved for fair runs only; an unfair \
scheduler that never completes a request is not covered",
    "the asynchronous machine (RjLLVM.Timing.Async) is defined in this repository over the decoded \
instructions; it is not derived from lean-rj-isa"]

/-- The boundaries of PR 03 that a `checked-sync` theorem keeps as named hypotheses or trusted
checks (`RjLLVM.Strict.SyncEvidence`). -/
def fidelityBoundaries : List String := [
    "fidelity (StrictTV3.claim, SyncEvidence.full): SourceFidelity of the kernel-level full-module \
behaviour Full over EWIn is a hypothesis; PR 03 proves the per-work-item theorems \
(SyncEvidence.lane), not their lift to the 32 work-items",
    "envOk (SyncEvidence.lane): the module's function and declaration tables pass envOk; rjtv and \
ll_source% check this on the text (RjLLVM.CheckedModule.check), the kernel does not",
    "layoutsWf (SyncEvidence.lane): the layouts Lf of the full module's buffers have well-formed \
memories; a hypothesis",
    "parser-trusted: the definition and the DataLayout come from the text through the parser of \
lean-nano-llvm at elaboration time (ll_source%); the kernel does not check the parse"]

/-- What a `legacy-sync` result does not prove (plan(1).md §1, §2, §3). -/
def legacyGaps : List String := [
    "source fidelity: the checked module keeps every semantic attribute, declaration and \
metadata, and the projected environment refines the full module (projection_refines_full)",
    "full_source_defined: the full source module is defined for every input of the contract",
    "refinement: the target behaviour refines the source behaviour (Refines), not only an \
equality of the outputs of one run",
    "termination: every target run from the launch halts; no other exit or stuck state",
    "access permissions: every source and target access is within the permission of its \
buffer (read, write, read_write, unused)"]

/-- The access log: proved outside this certificate type (audit/base), not yet a field of
`StrictTV3`. -/
def accessLogNote : String :=
  "access log: every entry the machine logs from the launch to the halt is EntryPermitted and the \
faults do not change; proved for every EWTV3 kernel by EWTV3.log_permitted / ew_log_permitted \
(RjLLVM.Refinement.TgtLog, audit/base); not yet a field of StrictTV3 in this certificate version"

/-- The open obligations of a result of the profile. -/
def obligations : Profile → List String
  | .legacySync => legacyGaps ++ [asyncObligation, accessLogNote]
  | .checkedSync => fidelityBoundaries ++ [asyncObligation, accessLogNote]
  | .checkedAsync => fidelityBoundaries ++ asyncBoundaries ++ [accessLogNote]

end Profile

end RjLLVMCli
