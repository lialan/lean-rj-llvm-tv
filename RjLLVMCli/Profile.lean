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
  | .checkedSync => "StrictTV3 ... .checkedSync: ModuleEnv (initModuleExec of the parsed module \
gives tables that pass envOk, the entry's definition is the analysed one, no inaccessible object; \
checked by the kernel) and SyncEvidence: EWCheckedSync (source defined, a target run exists, \
every target run completes, Refines over the common observation, access permissions, \
NoExternalReleases) against the projected source; the per-work-item theorems of PR 03; \
SourceFidelity of the full module ewFull (ewFull_fidelity, proved); EWCheckedSync against the \
full module ewFull fns decls for every table with envOk and every layout with LayoutsWf \
(StrictTV3.checkedSync_module: the module's own tables and layout); layout_exists; and the \
access log (EWLogPermitted: every logged entry from the launch to the halt is EntryPermitted, \
the faults do not change). Synchronous memory model only."
  | .checkedAsync => "StrictTV3 ... .checkedAsync: the checked-sync claim and EWCheckedAsync \
(PR 06) against the projected source and against the full module ewFull fns decls for every \
table with envOk and every layout with LayoutsWf (StrictTV3.checkedAsync_module): every \
reachable state of the asynchronous wave machine issues safely, every halted run has the final \
state and the observation of the synchronous run, a halting run exists, and every Fair run \
halts. A-ASYNC, A-WAIT0 and A-END are theorems about the async mode of lean-rj-isa \
(RjIsa.Machine.AsyncMode; EWCheckedAsync.isaProject, isaCovered); the named model assumptions \
A-CAPTURE, A-STORE-VIS, A-PREFETCH stay (isaAssumptions; the mode's R-CAPTURE, R-DATA)."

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
    "model assumptions of the asynchronous machine: A-CAPTURE, A-STORE-VIS, A-PREFETCH \
(RjLLVM.Timing.isaAssumptions; the async mode's R-CAPTURE, R-DATA, RjIsa.Machine.AsyncMode.assumed). \
A-ASYNC, A-WAIT0, A-END are theorems about the async mode of lean-rj-isa \
(RjLLVM.Timing.isaCovered; EWCheckedAsync.isaProject: every reachable state of the mode projects \
onto a reachable state of RjLLVM.Timing.Async)",
    "Fair: completion (EWCheckedAsync.asyncComplete, isaComplete) is proved for fair runs only; \
an unfair scheduler that never completes a request is not covered"]

/-- The boundaries of the source side that a `checked-sync` theorem keeps (`RjLLVM.Strict.Source`,
`RjLLVM.Strict.ModuleEnv`). The full-module fidelity (`SyncEvidence.fidelity`, `ewFull_fidelity`),
`envOk` of the module's tables (`ModuleTables.envOk`, kernel-checked) and the layouts
(`SyncEvidence.layout_exists`, `ModuleTables.layoutsWf`) are proved, not boundaries. -/
def fidelityBoundaries : List String := [
    "parser-trusted (RjLLVM.Strict.Source, ll_source%, RjLLVM.LLVM.Text.parse): the definition \
src.defn, the DataLayout src.dl and the parsed module src.top come from the text through the \
parser of lean-nano-llvm at elaboration time; the kernel does not check the parse. The full \
module (ModuleEnv: initModuleExec src.top, envOk, the entry's definition, ewFull_fidelity) is \
checked by the kernel from src.top",
    "LLVM semantics (LeanNanoLlvm.Semantics.initModuleExec, Step, semantics configuration \
.modern): the meaning of the source is lean-nano-llvm's semantics; the full module ewFull runs \
the 32 work-items one after another in every order (the race-free launches of the contract) and \
observes the buffers and the launch image (srcObsL), not the module's globals"]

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

/-- The access log: a field of the `checked-sync` and `checked-async` evidence
(`SyncEvidence.accessLog`); not part of the `legacy-sync` claim. -/
def accessLogNote : String :=
  "access log: every entry the machine logs from the launch to the halt is EntryPermitted and the \
faults do not change (RjLLVM.Refinement.TV3.EWLogPermitted, EWTV3.log_permitted); a field of \
checked-sync and checked-async (RjLLVM.Strict.SyncEvidence.accessLog), not claimed by legacy-sync"

/-- The open obligations of a result of the profile. -/
def obligations : Profile → List String
  | .legacySync => legacyGaps ++ [asyncObligation, accessLogNote]
  | .checkedSync => fidelityBoundaries ++ [asyncObligation]
  | .checkedAsync => fidelityBoundaries ++ asyncBoundaries

end Profile

end RjLLVMCli
