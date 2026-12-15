-- SPDX-License-Identifier: MIT
import Lean.Data.Json
import RjLLVM.Refinement.StrictModel
import RjLLVMCli.Profile
import RjLLVMCli.Verdict

/-!
# The report of a result

`result.json` and the text output of `rjtv prove`, `replay` and `revalidate` list, for every
verdict:

* `source_fidelity`: the level (`parser-trusted`) and the boundaries of the source side that the
  theorem keeps (`RjLLVMCli.Profile.fidelityBoundaries`);
* `timing_model`: the memory timing model of the claim: synchronous for `legacy-sync` and
  `checked-sync`; for `checked-async` the asynchronous machine of PR 06 with its model
  assumptions (A-CAPTURE, A-STORE-VIS, A-PREFETCH, and `Fair` for completion), the assumptions
  that are theorems about the async mode of lean-rj-isa (A-ASYNC, A-WAIT0, A-END), and the
  timing table version;
* `environment_assumptions`: `NoExternalReleases`, single wave, the contract, no concurrent
  writer (`RjLLVM.Strict.envAssumptions`);
* `trusted`: the trusted components;
* `open_obligations`: what the result does not prove.
-/

open Lean

namespace RjLLVMCli

/-- The source boundaries of the vector class (`RjLLVM.Strict.AsmClaimV`): its claim is not a
full-module claim. -/
def vecFidelityBoundaries : List String := [
    "parser-trusted (RjLLVM.Strict.Source, ll_source%): the definition, the DataLayout and the \
parsed module come from the text through the parser of lean-nano-llvm at elaboration time; the \
kernel does not check the parse",
    "projected environment (vector class): VRefines runs each work-item's call of the entry \
definition with empty function and declaration tables (vLaneCall, initCallConfig ... ∅ ∅) on a \
memory with one object per pointer parameter (vmemOf); ModuleEnv binds that definition to the \
module's entry and checks envOk of the module's tables, but no theorem relates the full module's \
run to it (there is no ewFull_fidelity of the class), and envOk does not cover the vector \
intrinsics (llvm.smax.v3i16 and the like are not in libNames)",
    "LLVM semantics (LeanNanoLlvm.Semantics, configuration .modern with the work-item ID of \
the lane): the meaning of the source is lean-nano-llvm's semantics, the 32 work-items run one \
after another in every order (VSeqRun)"]

/-- The source fidelity of a result: of the profile, or of the vector class (`vec`). -/
def sourceFidelityJson (p : Profile) (vec : Bool := false) : Json :=
  if vec then Json.mkObj [("level", "parser-trusted, projected environment (vector class)"),
      ("boundaries", toJson vecFidelityBoundaries)]
  else sourceFidelityJsonP p
where
  sourceFidelityJsonP : Profile → Json
  | .legacySync => Json.mkObj [("level", "parser-trusted, projected environment"),
      ("boundaries", toJson ["parser-trusted: the parse runs at elaboration time; the kernel \
does not check it",
        "projected environment: each work-item runs with empty function and declaration tables \
(laneCall); the full module is not related to it by this profile",
        "the parser drops argument `nofree writeonly` and function attributes; a source property \
that comes from a dropped attribute is not available to the proof"])]
  | _ => Json.mkObj [("level", "parser-trusted"),
      ("boundaries", toJson Profile.fidelityBoundaries)]

def syncModel : String :=
  "synchronous: every global load and store completes in the machine step that issues it; the \
s_wait instructions are satisfied when they issue; the observation is the memory after s_endpgm"

def asyncModel : String :=
  "asynchronous (RjLLVM.Timing.Async, PR 06): each memory request completes at some step after \
its issue, in any order; the waits, the capture of the sources and the end of the program follow \
the timing table; the observation is the memory after s_endpgm with no pending request"

def timingModelJson (p : Profile) : Json :=
  let asm := Json.arr (RjLLVM.Timing.assumptions.toArray.map fun (k, t) =>
    Json.mkObj [("id", Json.str k), ("text", Json.str t)])
  match p with
  | .checkedAsync => Json.mkObj [("model", Json.str asyncModel),
      ("synchronous", Json.str syncModel),
      ("table", Json.str RjLLVM.Timing.tableVersion),
      ("assumptions", asm),
      -- `RjLLVM.Timing.isaAssumptions` and `RjLLVM.Timing.isaCovered`.
      ("model_assumptions", toJson ["A-CAPTURE", "A-STORE-VIS", "A-PREFETCH",
        "Fair (completion only)"]),
      ("theorems_in_lean_rj_isa_mode", toJson ["A-ASYNC", "A-WAIT0", "A-END"]),
      ("boundary", Json.str "A-ASYNC, A-WAIT0 and A-END are theorems about the async mode of \
lean-rj-isa (RjIsa.Machine.AsyncMode; EWCheckedAsync.isaProject, isaCovered): every reachable \
state of the mode projects onto a reachable state of the machine RjLLVM.Timing.Async. A-CAPTURE, \
A-STORE-VIS, A-PREFETCH stay assumptions (isaAssumptions; the mode's R-CAPTURE, R-DATA)")]
  | _ => Json.mkObj [("model", Json.str syncModel),
      ("table", Json.str RjLLVM.Timing.tableVersion),
      ("assumptions", asm),
      ("asynchronous", Json.str "not claimed by this profile (checked-async claims it)")]

/-- The descriptions of `RjLLVM.Strict.envAssumptions`. -/
def envAssumptionText : List (String × String) := [
  ("NoExternalReleases", "no wait-counter completion from outside the wave, i.e. no other agent \
with memory operations (EWCheckedSync.envModel; the target system ewTgt)"),
  ("single-wave", "one workgroup of 32 work-items, one wave32, the device mi455x (ewInputs)"),
  ("contract", "the buffers of EWLaunchContract: 128 bytes, 4-byte aligned, not null, no overlap \
with the code object, the kernarg segment or another buffer; arbitrary contents and scalars"),
  ("no-concurrent-writer", "no other writer or observer of the buffers; the observation is the \
final memory of the one wave")]

def envAssumptionsJson : Json :=
  Json.arr (RjLLVM.Strict.envAssumptions.toArray.map fun k =>
    Json.mkObj [("id", Json.str k), ("text", Json.str ((envAssumptionText.lookup k).getD ""))])

def trustedComponents : List String := [
  "the Lean 4 kernel and the toolchain in `toolchain`",
  "the LLVM IR parser of lean-nano-llvm: it runs at elaboration time (ll_source%, ll_def_of%) \
and the kernel does not check it again",
  "the raw-text manifest scanner: the source gate (RjLLVM.SourceGate) and the checked module \
(RjLLVM.CheckedModule.check); rjtv and ll_source% run them on the text, the kernel does not \
check them",
  "the gfx1250 ISA model of lean-rj-isa (it mirrors rocjitsu e74d2436)",
  "rjtv: the byte comparisons, the contract checks and the contract descriptor it reads from \
the JSON, the generation of Cert.lean, the reading of the Lean output",
  "rjdiff, for a COUNTEREXAMPLE only: its interpreter runs on the recorded witness",
  "LLVM tools (opt, llc, ld.lld at the pinned LLVM dad0d102e174), for the fixtures only: they \
made the fixture files; a result is about the files, not about the tools"]

/-- The open obligations of a result of profile `p`. -/
def openObligations (p : Profile) (_v : Verdict) (vec : Bool := false) : List String :=
  if vec then vecFidelityBoundaries ++ [Profile.asyncObligation] else p.obligations

/-- The report fields of `result.json`. -/
def reportFields (p : Profile) (v : Verdict) (vec : Bool := false) : List (String × Json) := [
  ("source_fidelity", sourceFidelityJson p vec),
  ("timing_model", timingModelJson p),
  ("environment_assumptions", envAssumptionsJson),
  ("trusted", toJson trustedComponents),
  ("open_obligations", toJson (openObligations p v vec))]

/-- The report as text lines (after the summary line). -/
def reportLines (p : Profile) (v : Verdict) (vec : Bool := false) : List String :=
  let level := match p with
    | .legacySync => "parser-trusted, projected environment"
    | _ => if vec then "parser-trusted, projected environment (vector class: each work-item's \
call of the entry definition with empty function tables; no full-module fidelity theorem)" else "parser-trusted; boundaries: the parser, the LLVM semantics (full-module fidelity, \
envOk and the layouts are proved)"
  let asm := "A-CAPTURE, A-STORE-VIS, A-PREFETCH"
  let obl := openObligations p v vec
  [s!"  source fidelity: {level}",
   (match p with
    | .checkedAsync => s!"  timing model: asynchronous (RjLLVM.Timing.Async; A-ASYNC, A-WAIT0, \
A-END are theorems about the async mode of lean-rj-isa); table {RjLLVM.Timing.tableVersion}; \
model assumptions {asm}, Fair (completion only)"
    | _ => s!"  timing model: synchronous (accesses complete at issue); table \
{RjLLVM.Timing.tableVersion}; asynchronous timing not claimed by this profile"),
   s!"  environment assumptions: {", ".intercalate RjLLVM.Strict.envAssumptions}",
   "  trusted: Lean kernel and toolchain; lean-nano-llvm parser; raw-text manifest scanner \
(source gate, checked module); lean-rj-isa model; rjtv; rjdiff (counterexamples only); LLVM tools \
(fixtures only)",
   s!"  open obligations ({obl.length}):"] ++ obl.map ("    - " ++ ·)

end RjLLVMCli
