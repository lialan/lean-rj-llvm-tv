# Certificates: the `rjtv` tool

`rjtv` makes, replays and revalidates kernel certificates (plan §5.1, §9). A certificate binds
three input files (the LLVM IR source, the code object and the contract) to one closed Lean
theorem of the type `RjLLVM.Strict.StrictTV3`. The type holds the input bytes, the entry, the
contract, the profile and the model version, so the claim is fixed by the type, not by a theorem
name.

```
lake exe rjtv prove --source input.ll --target kernel.hsaco --kernel fill_i32 \
  --contract contracts/fill32.json --out build/fill32 --profile checked-sync
lake exe rjtv replay --strict --certificate build/fill32 --source input.ll --target kernel.hsaco
lake exe rjtv revalidate --certificate build/fill32 --source input.ll --target kernel.hsaco \
  [--out DIR]
```

Options for every command:

* `--root <dir>`: the repository root. The default is the current directory.
* `--timeout <seconds>`: the time limit for each Lean run. The default is 1200.

Other commands:

* `rjtv contract --source input.ll --kernel K`: print the canonical contract of `K` (the
  contract a generated certificate is proved for).
* `rjtv gen --source input.ll --target kernel.hsaco --kernel K --out DIR [--profile P]`: write
  the modules of the generated certificate (below) without the Lean run.

`rjtv` writes Lean files and runs `lean` on them with the repository's `LEAN_PATH`
(`lake env`), with the toolchain of `lean-toolchain`. It does not build the library. Build it
first (`lake build RjLLVM`).

## The certificate type `StrictTV3`

`RjLLVM/Refinement/StrictTV3.lean` (the indices are in `RjLLVM/Refinement/StrictModel.lean`):

```lean
structure Source where
  text : String          -- the IR text, byte for byte the user's file
  defn : Definition      -- the definition of the entry (trusted parser, ll_source%)
  dl : DataLayout
  top : TopLevel         -- the parsed module, the input of initModuleExec

structure StrictTV3 (src : Source) (hsaco : ByteArray) (entry : String) (contract : ContractDesc)
    (profile : Profile) (model : ModelVersion) : Prop where
  model_current : model = ModelVersion.current
  claim : Claim src hsaco entry contract profile

def Claim (src : Source) (B : ByteArray) (entry : String) (c : ContractDesc) : Profile → Prop
  | .legacySync => ∃ sp, Bound src entry c sp ∧
      ∃ body, ∃ F : ObjFacts B entry sp.params body, EWTV3 src.defn src.dl B entry sp F
  | .checkedSync => ∃ sp, Bound src entry c sp ∧ ModuleEnv src entry ∧
      ∃ body, ∃ F : ObjFacts B entry sp.params body, SyncEvidence src.defn src.dl B entry sp F
  | .checkedAsync => ∃ sp, Bound src entry c sp ∧ ModuleEnv src entry ∧
      ∃ body, ∃ F : ObjFacts B entry sp.params body,
        SyncEvidence src.defn src.dl B entry sp F ∧ AsyncEvidence src.defn src.dl B entry sp F
```

The indices:

| Index | Content |
|---|---|
| `src` | `ll_source% userSource "K"`: the user's text, and the definition, the DataLayout and the parsed module (`TopLevel`) that the parser of lean-nano-llvm gives for it. `ll_source%` runs the source gate (`RjLLVM.SourceGate`) and the checked module (`RjLLVM.CheckedModule.check`) at elaboration time and stops with an error if either rejects the text. So a `StrictTV3` type cannot be written for a source with undefined behaviour that the gate finds (for example `input.raw.ll`, with `amdgpu-no-workitem-id-x`). |
| `hsaco` | the code object bytes (`userTarget`). The loader runs on these bytes (`ObjFacts`). |
| `entry` | the kernel symbol. |
| `contract` | `ContractDesc`: the kernel name and, for each parameter, its kind and access permission, read from the user's contract JSON. `Bound` requires it to be the canonical descriptor of the source. The fixed part of the contract (gfx1250, mi455x, one wave32, 128-byte buffers, no overlap) is `EWLaunchContract`. |
| `profile` | `.legacySync`, `.checkedSync` or `.checkedAsync` (next section). |
| `model` | `ModelVersion`: the version of the claim (`claim`, `RjLLVM.Strict.claimVersion`; 2 since the full module `ewFull` and the module check `ModuleEnv`), the timing table version (`RjLLVM.Timing.tableVersion`), the ids of its assumptions, the environment assumptions (`NoExternalReleases`, `single-wave`, `contract`, `no-concurrent-writer`), the Lean toolchain and the dependency pins. It must be `ModelVersion.current`, so a certificate of another model or of an older claim does not check. `scripts/check_deps.sh` checks the pins against `lake-manifest.json` and `lean-toolchain`. |

`ModuleEnv src entry` (checked-sync and checked-async) is the full module of the source, checked
by the kernel (`ModuleTables`; `ModuleEnv.of_checks` from `moduleOkB top dl = true` by
`decide +kernel` and `moduleDef top dl entry = some defn` by `kernel_rfl`, both well under a
second): `initModuleExec` of the parsed module `src.top` (configuration `.modern`, DataLayout
`src.dl`, the module that `rjdiff` loads) gives a memory `mem` and the tables `fns`, `decls`;
`envOk fns decls = true`; the definition of the entry in `fns` is `src.defn`; no object of `mem`
is inaccessible.

`ewFull fns decls D dl sp F Lf` (`RjLLVM/Refinement/FullModule.lean`) is the kernel-level
behaviour of the full module. It has the structure of the projected source `ewSrc`: the 32
work-items in every order (any permutation of `List.range 32`), one after another on one shared
memory, each the call `callE fns decls (Lf bases) …` with the module's tables and the layout
`Lf bases` of the module's memory (buffer `k` at the allocation `ι k + 1`), and the observation of
`ewSrc` read through the layout (`srcObsL`; `srcObsL_memL`: it agrees with `srcObs` of `memD`).
`ewFull_fidelity` proves `SourceFidelity (ewC sp) (ewSrc D dl sp F).beh (ewFull …)` from
`srcAnalyze D dl = some sp`, `envOk fns decls = true` and `LayoutsWf sp Lf` (with
`full_source_defined` and `seqRunE_detPath`); `ewFull_equiv`: the two behaviours are equal on
the contract.

`SyncEvidence` (checked-sync) has six parts:

* `projected`: `EWCheckedSync` against the projected source (PR 02): the contract is
  satisfiable, the loader accepts the bytes, `Strict` (the source is defined, a target run
  exists, every target run completes, `Refines` over the common observation), access
  permissions, and the environment model `NoExternalReleases`.
* `lane : LaneFidelity`: the theorems of PR 03 for this source, per work-item:
  `projection_refines_full` and `full_source_defined`, for every module table with
  `envOk fns decls = true` and every family of layouts `Lf` with `layoutsWf : LayoutsWf sp Lf`.
* `fidelity`: `SourceFidelity` of `ewFull fns decls … Lf` for the same tables and layouts
  (`ewFull_fidelity`).
* `full`: `EWCheckedSync` against `ewFull fns decls src.defn src.dl sp F Lf`, for every
  `fns decls` with `envOk` and every `Lf` with `LayoutsWf`. No hypothesis is left open.
* `layout_exists : ∃ Lf, LayoutsWf sp Lf`: the quantifier over layouts is not empty
  (`moduleLayout`, the layout of `rjdiff` with `rjdiffIds`, over the memory with no object).
* `accessLog : EWLogPermitted F` (`RjLLVM/Refinement/TgtLog.lean`, `EWTV3.log_permitted`): from
  the launch to the halt, every entry the machine logs is `EntryPermitted`, and the faults do not
  change.

`StrictTV3.checkedSync_module` puts `ModuleEnv` and `full` together: the module's own tables, the
layout of the module's own memory (`moduleLayout mem …`, well-formed by `ModuleTables.layoutsWf`),
and `EWCheckedSync` against `ewFull` of them.

`AsyncEvidence` (checked-async) is `EWCheckedAsync` (PR 06, `RjLLVM.Refinement.Async`) against
the projected source and against `ewFull fns decls … Lf` for every `fns decls` with `envOk` and
every `Lf` with `LayoutsWf` (`StrictTV3.checkedAsync_module` for the module's own tables).

The constructors `StrictTV3.legacy_of_checks`, `sync_of_checks` and `async_of_checks` take the
per-kernel checks of `ew_tv3`, `ew_checked_sync` and the timing check `asyncOkB`;
`sync_of_checks` and `async_of_checks` also take the two module checks. The registry theorems
(`RjLLVM.Refinement.StrictExamples`) and the generated certificates use them.

### Boundaries

What the `checked-sync` and `checked-async` claims do not check in the kernel, by Lean name:

* the parser: `ll_source%` (`RjLLVM.Strict.SourceElab`), `RjLLVM.LLVM.Text.parse`: the text to
  `src.defn`, `src.dl` and `src.top` at elaboration time (`RjLLVMCli.Profile.fidelityBoundaries`,
  "parser-trusted"); the source gate (`RjLLVM.SourceGate.findings`) and the checked module
  (`RjLLVM.CheckedModule.check`) also run there;
* the meaning of the programs: the LLVM semantics of lean-nano-llvm
  (`LeanNanoLlvm.Semantics.initModuleExec`, `Step`, configuration `.modern`) and the ISA model of
  lean-rj-isa; `ewFull` runs the work-items one after another and observes the buffers and the
  launch image, not the module's globals;
* the environment assumptions `RjLLVM.Strict.envAssumptions` (`NoExternalReleases`,
  `single-wave`, `contract`, `no-concurrent-writer`);
* for `checked-async`: the model assumptions A-ASYNC, A-CAPTURE, A-WAIT0, A-STORE-VIS,
  A-PREFETCH, A-END (`EWCheckedAsync.assumptions`), `Fair` (`EWCheckedAsync.asyncComplete`), and
  the asynchronous machine `RjLLVM.Timing.Async` (`RjLLVMCli.Profile.asyncBoundaries`).

## Profiles

| Profile | Shown as | Claim |
|---|---|---|
| `legacy-sync` (default) | `MODEL_ONLY` | `EWTV3`: the projected source, the synchronous ISA model, equal outputs, frame. |
| `checked-sync` | `SYNC_MODEL` | `ModuleEnv` and `SyncEvidence`: `EWCheckedSync` against the projected source and against the full module `ewFull`, PR 03 per work-item, `ewFull_fidelity`, `layout_exists`, the access log. Synchronous memory model only. |
| `checked-async` | `ASYNC_MODEL` | `SyncEvidence` and `EWCheckedAsync`: the asynchronous wave machine of PR 06 under the model assumptions A-ASYNC, A-CAPTURE, A-WAIT0, A-STORE-VIS, A-PREFETCH, A-END; completion for `Fair` runs. |

`rjtv prove --profile P` issues exactly profile `P`, or gives UNKNOWN (`openObligation`) and
lists the open obligations. It never issues a weaker profile in place of the requested one. For
example, a generated `checked-async` certificate whose timing check `asyncOkB` fails is UNKNOWN
"profile checked-async: timing check …"; a registry entry without a theorem of the profile is
UNKNOWN "profile P: the registry entry has no … theorem". A kernel that loads from its output
buffer has no `checked-sync` or `checked-async` theorem (the access proof needs every loaded
buffer to be another buffer than the output).

To add an `EWCheckedAsync` theorem for a new registry kernel: prove it in
`RjLLVM/Refinement/AsyncExamples.lean`, add a `StrictTV3 … .checkedAsync …` theorem from
`StrictTV3.async_of` in `RjLLVM/Refinement/StrictExamples.lean`, and add the pair
`(.checkedAsync, "<name>")` to the `strictTheorems` of the entry in `RjLLVMCli/Registry.lean`.

## The proof flow has no manual or agentic step

Every step from the three input files to the verdict is fixed code:

1. `rjtv` checks the inputs (ELF, UTF-8, the contract, the kernel symbol) and runs the source
   gate.
2. If a registry entry binds the two files byte for byte, `rjtv` uses its `StrictTV3` theorem
   of the profile. Otherwise it **generates** the certificate (next section).
3. `rjtv` writes `Cert.lean` (below) and runs Lean on it. The verdict comes from the exit code,
   the error text and the `#print axioms` report (`Verdict rules`).

A generator writes text from templates and from the results of compiled analyses; it does not
search for proofs. A wrong generator or a wrong analysis gives a failed check (UNKNOWN), never a
wrong VERIFIED: the theorems the kernel checks (`ew_tv3`, `ew_checked_sync`,
`ew_checked_async`) are proved once for every kernel of the class, and their premises are facts
about the input files that the kernel evaluates.

## Generated certificates

For a kernel of the elementwise class (`docs/support.md`, "Generated certificates"), `rjtv prove`
writes and builds these modules under `--out`:

| Module | Written by | What the kernel checks |
|---|---|---|
| `gen/RjTV/Gen/Kernel/Hsaco.lean` | `scripts/gen_hsaco.py` | the code object bytes |
| `gen/RjTV/Gen/Kernel/Parse.lean` | `scripts/gen_ew_launch.py` | the ELF parse (`elfCheck`) |
| `gen/RjTV/Gen/Kernel/Note.lean` | `scripts/gen_ew_launch.py` | the metadata note |
| `gen/RjTV/Gen/Kernel/Launch.lean` | `scripts/gen_ew_launch.py` | the metadata entry, `ObjFacts`, `ew_launch` |
| `gen/RjTV/Gen/Src.lean` | `rjtv` (`RjLLVMCli.Gen.srcText`) | `srcAnalyze defn dl = some spec` |
| `gen/RjTV/Gen/Tgt.lean` | `rjtv` (`tgtText`) | `tgtAnalyze params body = some result`, one fact per instruction |
| `gen/RjTV/Gen/TV3.lean` | `rjtv` (`tv3Text`) | `kernel_translation_valid : EWTV3 ...` from `ew_tv3` |
| `gen/RjTV/Gen/Strict.lean` | `rjtv` (`strictText`) | `top := ll_top_of% src`; the module checks (`moduleOkB`, `moduleDef`, for checked-sync and checked-async); `strict : StrictTV3 ⟨src, defn, dl, top⟩ Kernel.hsaco "K" <descriptor> <profile> ModelVersion.current` |
| `Cert.lean` | `rjtv` (`certText`) | the user's files equal the constants; `cert : StrictTV3 …`; `#print axioms` |

The `.olean` files go to `--out/build`. The order of the steps:

1. `srcAnalyze` (compiled) on the source gives the specification `spec`. None: UNKNOWN
   `unsupportedSource`. The contract must be the canonical contract of `spec`
   (`rjtv contract`).
2. `gen_ew_launch.py --generate` reads the code object. Not of the class (one kernel, the common
   prologue, `s_endpgm` at the end): UNKNOWN `unsupportedTarget`.
3. `tgtAnalyze` (compiled) on the body words gives `result`. None: UNKNOWN `unsupportedTarget`.
4. The join checks of `ew_tv3` (`RjLLVMCli.Gen.joinCheck`): the same ring normal form
   (`rnormE`) of the source and machine expressions, the same output parameter, the bounds. A
   failure: UNKNOWN `openObligation`. For `checked-sync` and `checked-async`: no load from the
   output buffer. For `checked-async`: the timing check `asyncOkB` of the kernel text.
5. After a failure in step 3 or 4, `rjdiff` runs on the files (`Counterexamples`).
6. `lean` builds the eight modules in order, then checks `Cert.lean`.

Resources (`xorsub_i32`, 3.3 KB code object): about 4 minutes and 25 GB peak (`Parse`).

## Registry

`RjLLVMCli/Registry.lean` lists the hand-written fixtures. A kernel can have more than one
entry: one for each compile configuration. Each entry gives the kernel name, the
`StrictTV3` theorem of each profile (`strictTheorems`), the constants of the source text and
the code object that the theorems are about, the fixture files and the canonical contract.

| Kernel | Fixture | `StrictTV3` theorems (`RjLLVM.Strict.Examples.*`) | Contract |
|---|---|---|---|
| `fill_i32` | `fixtures/fill_i32` (`-O3`) | `FillI32.legacy`, `.sync`, `.async` | `contracts/fill32.json` |
| `add3_i32` | `fixtures/add3_i32` (`-O3`) | `Add3I32.legacy`, `.sync`, `.async` | `contracts/add3_32.json` |
| `add3_i32` | `fixtures/add3_i32_O0` (`-O0`) | `Add3I32O0.legacy`, `.sync`, `.async` | `contracts/add3_32.json` |

`--kernel` gives the kernel symbol. If the kernel has more than one entry, `rjtv` selects the
entry whose fixture target is byte for byte equal to the `--target` file. The code object
selects the configuration: the `-O3` and `-O0` code objects of `add3_i32` have separate
theorems, each about its own bytes. If no entry binds both files byte for byte, `rjtv`
generates the certificate.

`RjLLVM.Certificates.Add3KernelO0.add3_i32_O3_O0_agree` is the cross-check of the two `add3_i32`
entries: for every input of the contract, the `-O3` and the `-O0` machines halt with the same
bytes in `d`.

## Certificate layout

`prove` writes these files in the `--out` directory:

| File | Content |
|---|---|
| `input.ll`, `kernel.hsaco`, `contract.json` | copies of the inputs |
| `Cert.lean` | the theorem `RjTV.Cert.cert : StrictTV3 …` |
| `gen/`, `build/` | the generated modules and their `.olean` files (generated path) |
| `rjdiff/` | the `rjdiff` run: `input.json` (the witness) and `result.json` |
| `result.json` | the verdict and the data of the run |

`Cert.lean` (format 2):

```lean
import RjLLVM.Refinement.StrictTV3
import <library module>

namespace RjTV.Cert
open RjLLVM.Strict

def userTarget : ByteArray := ⟨#[0x7f, 0x45, ...]⟩     -- the user's code object
def userSource : String := "..."                      -- the user's source text

theorem target_bound : userTarget = <target constant> := rfl
theorem source_bound : userSource = <source constant> := rfl

theorem cert : StrictTV3 (ll_source% userSource "fill_i32") userTarget "fill_i32"
    { kernel := "fill_i32",
      args := [{ kind := .ptr, access := some .write }, { kind := .i32, access := none }] }
    .checkedSync
    { timingTable := "...", timingAssumptions := [...], environment := [...],
      toolchain := "leanprover/lean4:v4.36.0", deps := [...] } := by
  rw [target_bound, source_bound]
  exact <library theorem>

end RjTV.Cert

#print axioms RjTV.Cert.cert
```

The type of `cert` depends only on the inputs, the profile and the model of the checkout
(`RjLLVMCli.StrictText.theoremType`). The kernel checks the library theorem against this type.

`result.json` has these fields:

* `verdict`; `reason` (`kind` and `detail`) if the verdict is not `VERIFIED`; `level` only if
  the verdict is `VERIFIED`; `format` (2);
* `command`, `kernel`, `profile`, `guarantee` (`MODEL_ONLY`, `SYNC_MODEL`, `ASYNC_MODEL`, only
  for VERIFIED), `claim`;
* `theorem` (`RjTV.Cert.cert`), `theorem_type` (the full `StrictTV3` text),
  `library_theorem`, `certificate_module`;
* `inputs`: the path and the sha256 of the source, the target, the contract and `Cert.lean`;
* `counterexample`: for a COUNTEREXAMPLE, the witness `rjdiff/input.json`, its sha256, the
  `rjdiff/result.json` sha256, the difference and `replayed: true`;
* `environment`: `toolchain`, `lean_version` (`lean --version`), `dependencies` (the packages of
  `lake-manifest.json`), `lakefile_pins` (the `rev` of each `[[require]]`), `model` (the
  `ModelVersion` of the checkout); also `dependencies` and `toolchain` at the top level;
* `axioms`, `allowed_axioms`;
* `replay`: the strict replay command; `lean_wall_ms`, `lean_exit_code`; `source_gate`;
* the report (`RjLLVMCli.Report`), for every verdict:
  * `source_fidelity`: the level `parser-trusted` and the boundaries of the source side
    (`RjLLVMCli.Profile.fidelityBoundaries`: the parser, the LLVM semantics); for `legacy-sync`
    the projected environment;
  * `timing_model`: synchronous, the table version and the A-* assumptions; for
    `checked-async` the asynchronous machine, its model assumptions, `Fair` and its boundary
    (defined over the decoded instructions, not derived from lean-rj-isa);
  * `environment_assumptions`: `NoExternalReleases`, `single-wave`, `contract`,
    `no-concurrent-writer`;
  * `trusted`: the Lean kernel and toolchain, the nano parser, the raw-text manifest scanner
    (source gate, checked module), the lean-rj-isa model, `rjtv`, `rjdiff` (counterexamples
    only), the LLVM tools (fixtures only);
  * `open_obligations`: what the result does not prove: the boundaries above; for
    `legacy-sync` and `checked-sync` the asynchronous timing; for `legacy-sync` also the access
    log (every logged entry is `EntryPermitted`, the faults do not change), which is the field
    `SyncEvidence.accessLog` of `checked-sync` and `checked-async`;
* `not_trusted`, `unmodeled`.

The text output repeats the verdict line, the theorem and the report.

## Verdict rules

`prove` does the checks in this order. The first check that fails gives the verdict.

| Check | Verdict | Reason |
|---|---|---|
| A file is missing or cannot be read | INVALID INPUT | `malformed` |
| The target is not ELF64 (magic `7f 45 4c 46`, class 2) | INVALID INPUT | `malformed` |
| The source or the contract is not UTF-8, or the contract is not JSON | INVALID INPUT | `malformed` |
| The contract is not an object, or a field has the wrong form (see `RjLLVMCli/Contract.lean`) | INVALID INPUT | `malformed` |
| The contract is empty or has no satisfying launch | INVALID INPUT | `contractUnsat` |
| `--kernel` is not the kernel of the contract | INVALID INPUT | `mismatch` |
| The target has no symbol `<kernel>` | INVALID INPUT | `mismatch` |
| The source gate finds undefined behaviour (for example `amdgpu-no-workitem-id-x` with a call of `llvm.amdgcn.workitem.id.x`) | UNKNOWN | `sourceUndefined` |
| The checked module rejects the source | UNKNOWN or INVALID INPUT | `unsupportedSource`, `malformed` |
| The contract is not the canonical contract | UNKNOWN | `unsupportedSource` |
| No theorem of the requested profile (registry), or a profile check fails (generated) | UNKNOWN | `openObligation` |

Then `prove` writes the certificate and runs Lean:

| Lean result | Verdict | Reason |
|---|---|---|
| The time limit stops Lean | UNKNOWN | `resourceLimit` |
| Lean fails with a recursion, heartbeat or memory limit | UNKNOWN | `resourceLimit` |
| Lean fails because a module or a constant is unknown | UNKNOWN | `openObligation` |
| Lean fails for another reason | UNKNOWN | `proofFailed` |
| The output has `error` or `sorry` | UNKNOWN | `proofFailed` |
| The axioms of `cert` are not reported, or one is not in `allowed_axioms` | UNKNOWN | `proofFailed` |
| Otherwise | VERIFIED, level tv3, shown with the guarantee of the profile | |

The allowed axioms are `propext`, `Classical.choice` and `Quot.sound` (`RjLLVM.allowedAxioms`).

## `replay` and `replay --strict`

`replay` reads `result.json` and the copies in the certificate directory. It always checks:

* the given source and target are byte for byte equal to the copies;
* the sha256 of each copy, of `Cert.lean` and of the witness files equals the one in
  `result.json`;
* the recorded `theorem_type` is the `StrictTV3` text of the copies, the recorded profile and
  the current model;
* `Cert.lean` and the generated modules are byte for byte the text that `rjtv` writes now for
  the copies, the profile and the model.

A failure of one of these checks is INVALID INPUT (`certificateMismatch`). Then `replay` runs
Lean on `Cert.lean` (the kernel elaborates the `StrictTV3` type and checks the library theorem
against it) and applies the verdict rules, including the axiom check. It does not change the
certificate files (it works in `replay/`).

`replay --strict` also:

* compares the recorded `environment` with the current one: the toolchain, `lean --version`,
  the revision of each dependency in `lake-manifest.json`, the lakefile pins and the model
  (timing table, its assumptions, the environment assumptions, the model's toolchain and pins).
  A difference is INVALID INPUT (`certificateMismatch`) with the list of differences. Without
  `--strict`, the differences are warnings;
* requires the replayed verdict to be the recorded verdict; a different verdict is UNKNOWN
  (`proofFailed`) with both verdicts;
* rejects a certificate of format 1 (before `StrictTV3`) with UNKNOWN (`openObligation`):
  its theorem has no `StrictTV3` type.

## `revalidate`

`rjtv revalidate` checks a certificate in the current environment, for example after a
dependency update. It does the byte and hash checks of `replay`, then derives the verdict again
for the copies with the certificate's profile and the current model (a certificate of format 1
is `legacy-sync`). It never changes the profile: an old certificate is not upgraded. It writes
`--out` (default `<certificate>/revalidate`) with the copies, the new `Cert.lean` and
`revalidation.json`: the verdict, the recorded verdict and whether they match, the new theorem
type, `certificate_environment`, `current_environment`, `environment_differences`, the axioms
and the report. The original certificate is not changed.

## Counterexamples

A COUNTEREXAMPLE needs a witness. After a failed analysis or join, `rjtv` runs `rjdiff`. If
`rjdiff` reports a difference, `rjtv` runs `rjdiff --input rjdiff/input.json` again on the
witness and requires the same difference (the kind, the end of the target run, the first
differing byte, the stray writes and the input). Only then is the verdict COUNTEREXAMPLE, and
`result.json` records the witness, its sha256 and the difference. A non-zero exit code of
`rjdiff` alone is not evidence: without a witness, or if the witness does not show the same
difference, the verdict is UNKNOWN (`proofFailed`).

`replay` of a COUNTEREXAMPLE checks the sha256 of the witness and runs `rjdiff --input` on the
recorded witness. A different difference gives UNKNOWN (`proofFailed`).

## Exit codes

| Code | Verdict |
|---|---|
| 0 | VERIFIED |
| 1 | COUNTEREXAMPLE |
| 2 | UNKNOWN |
| 3 | INVALID INPUT |

A command line error (unknown command, missing option, unknown profile) also gives 3.

## Tests

`scripts/test_rjtv.sh` runs the tool on bad inputs, on the source gate, on the profiles, on the
strict checks and on the registry and generated fixtures. The strict cases use a counterexample
certificate (no Lean run): a changed code object (INVALID INPUT), a changed copy (INVALID
INPUT), a weakened `theorem_type` or profile in `result.json` (INVALID INPUT), a weakened type in
`Cert.lean` (INVALID INPUT, proof mode), a dependency revision mismatch (`--strict`: INVALID
INPUT; without `--strict`: a warning; `revalidate`: both environments recorded), a tampered
witness (INVALID INPUT; with its sha256 updated: UNKNOWN), and a format-1 certificate under
`--strict` (UNKNOWN). `RJTV_TEST_NO_PROOF=1` skips the Lean runs.

`scripts/test_regress.sh` runs `rjtv prove` on every mutant: a wrong mutant gives COUNTEREXAMPLE
or UNKNOWN; the equivalent mutant `swap_ok` is VERIFIED by a generated certificate
(`RJTV_REGRESS_NO_PROOF=1` skips it).

`scripts/matrix.sh` is the regression matrix (`docs/matrix.md`): for each of the six fixtures,
each profile and each of `input.ll` and `input.raw.ll`, `rjtv prove` and then
`rjtv replay --strict`. A row passes only if prove is VERIFIED with the `StrictTV3` type of the
profile and the strict replay gives the same verdict. Unsupported items, UNKNOWN and skipped rows
count as not passed. `RJTV_MATRIX_NO_PROOF=1` runs only the rows without a Lean run.

## `rjdiff`: concrete differential tests

`rjdiff` gives the verdict COUNTEREXAMPLE of plan §9. It runs the source and the target on
concrete inputs that meet the contract and compares the buffers. It never gives VERIFIED: if no
input shows a difference, the verdict is UNKNOWN (`openObligation`, "no counterexample in N
trials; a test is not a proof").

```
lake exe rjdiff --source input.ll --target kernel.hsaco --kernel fill_i32 \
  --contract contracts/fill32.json --out build/diff [--trials 16] [--seed 1] [--fuel 2000] \
  [--source-fuel 100000] [--input build/diff/input.json]
```

`rjdiff` does not import `RjLLVM`. It parses the source at run time
(`LeanNanoLlvm.AST.Parser.parseLlvmModule`) and runs the interpreter (`execStep`) for each
work-item. It runs the target with `RjIsa.Launch.launch` and `Isa.cdna5.run`. The exit codes are
the codes of `rjtv`. `DIR/result.json` has the verdict, the outcome of each trial and, for a
counterexample, the input, the first differing byte, the writes outside the buffers and the replay
command. `DIR/input.json` is the input of the counterexample; `--input` runs that one input
again. See `docs/regression.md` for the rules and the regression suite.
