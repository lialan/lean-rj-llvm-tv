# lean-rj-llvm-tv

Translation validation of AMDGPU kernels in Lean 4.

Given the LLVM IR that went into the backend, the final AMDGPU code object (`.hsaco`), and a
launch contract, `rjtv` produces a Lean theorem that the Lean kernel checks. The theorem says:
for every input that satisfies the contract, the code object loads, runs from the kernel entry
to `s_endpgm`, and leaves memory in a state that the LLVM IR allows.

The proof is about the exact bytes of the two files. The compiler is not trusted and not
instrumented: a new compile, a different optimization level or another compiler gives new
bytes, and `rjtv` checks them again.

Target today: gfx1250, wave32, one workgroup of 32 work-items.

## Verification levels

There are two proof levels and one test mode. Each one answers a different question, has its own
command, and costs a different amount.

| | Level 2: verified with memory timing | Level 1: verified, memory timing not checked | Differential test |
|---|---|---|---|
| Question | Is the code object correct for every valid input, also when loads and stores finish late and in any order? | Is the code object correct for every valid input, on a machine where each memory access finishes when it is issued? | Is there a concrete valid input for which the code object is wrong? |
| Command | `rjtv prove` (the default; `--profile checked-async`) | `rjtv prove --profile checked-sync` | `rjdiff` |
| Possible results | VERIFIED, UNKNOWN, INVALID INPUT | VERIFIED, UNKNOWN, INVALID INPUT | COUNTEREXAMPLE, UNKNOWN, INVALID INPUT; never VERIFIED |
| New kernel (generated proof) | about 4 min, 25 GB | about 4 min, 25 GB | seconds, below 1 GB |
| Kernel already in the registry | replay 1 to 8 s, 2 GB | replay 1 to 8 s, 2 GB | seconds |

In the code, in `result.json` and in the Lean type, the levels have the internal names
`checked-async` (shown as `ASYNC_MODEL`) and `checked-sync` (shown as `SYNC_MODEL`).

### What each level proves

A certificate of either level is one closed Lean theorem of type `RjLLVM.Strict.StrictTV3`
(`RjLLVM/Refinement/StrictTV3.lean`). The type holds the source text `S`, the code object bytes
`B`, the entry name, the contract `C`, the level and the model version (timing table,
assumptions, toolchain, dependency pins). So the claim is fixed by the type, not by a theorem
name. Below, `i` is an input: buffer addresses, buffer contents and scalar arguments.

**Level 1** (`StrictTV3 S B entry C .checkedSync model`) proves all of these:

```text
(∃ i, C i)                                     the contract has at least one valid input
∀ i, C i →
  launch B i = ok                              the loader accepts the bytes and starts the wave
  ∧ SourceDefined S i                          the full LLVM module, with its attributes, has no UB
  ∧ (∃ t, TargetRuns B i t)                    at least one machine run exists
  ∧ (∀ run of B on i: it reaches s_endpgm,     no fault, no stuck state, no infinite run
       with no fault and no stuck state)
  ∧ (∀ t, TargetRuns B i t → SourceAllows S i t)   every visible memory byte is a result the IR allows
  ∧ every memory access is allowed by C        per instruction, and in the machine's own access
                                               log; the fault list does not change
```

The machine model is lean-rj-isa at the pinned revision. In it, a memory access finishes in the
step that issues it.

**Level 2** (`StrictTV3 S B entry C .checkedAsync model`) proves level 1, and also:

```text
timingOk B                                     the wait instructions cover every pending result
∧ ∀ i, C i →
  every prefix of every run of the asynchronous machine is safe
                                               (no read of a pending register, no overwrite of
                                               uncaptured store data, no conflicting access)
  ∧ every run that finishes gives the same registers and memory as the level 1 run
  ∧ a finishing run exists, and every fair run finishes
```

The asynchronous machine lets each load and store finish at any later step and in any order,
under the named timing assumptions A-ASYNC, A-CAPTURE, A-WAIT0, A-STORE-VIS, A-PREFETCH and
A-END (`docs/timing.md`, with the source of each rule).

**What no level proves.** Real silicon, other architectures, more than one wave, other memory
writers (`NoExternalReleases`), or the match between the LLVM subset of lean-nano-llvm and the
LangRef. The IR parser is trusted (`parser-trusted`). After the parse, the kernel checks the
module tables (`initModuleExec`, `envOk`, `ModuleEnv`), and the claim is stated against the full
module (`ewFull`, `ewFull_fidelity`). `result.json` lists every assumption and every open
obligation of a result.

### Why the levels are separate

* **Level 2 is the default.** It is the strongest claim, and it costs only a few seconds more
  than level 1.
* **Level 1 is a fallback that you must request.** The timing check of level 2 is a separate
  condition on the code. It can reject a correct kernel: for example a wait type that the timing
  table does not have, or a wait with a non-zero threshold. Then level 2 gives UNKNOWN, and its
  report says which rule failed. Level 1 can still prove the data result, under one more stated
  assumption (accesses finish at issue). `rjtv` never gives level 1 when you asked for level 2:
  a weaker result must be a deliberate request, so the certificate always shows which
  assumption it depends on.
* **The differential test is not a proof.** It is the only way to get COUNTEREXAMPLE (a
  concrete input that shows a wrong result or an unsafe access), and it also runs on kernels
  outside the class that `rjtv` can prove.

Two earlier levels are not offered any more:
* **`legacy-sync` (MODEL_ONLY).** It ignored the function attributes of the IR. That is how
  the UB from `amdgpu-no-workitem-id-x` was not found (`docs/investigations/amdgpu-no-workitem-id-x.md`). It is weaker
  than level 1 in every part and is only a little cheaper, so `rjtv prove` refuses it. `rjtv
  replay` and `rjtv revalidate` still accept it, for old certificates.
* **TV1 and TV2** (one register region; a region with memory) are internal steps of every
  proof ("How it works"), not results.

### Running each level

```sh
lake build rjtv rjdiff
K=xorsub_i32; F=fixtures/$K

# The contract: the canonical contract for the source (buffer permissions, scalar arguments).
lake exe rjtv contract --source $F/input.ll --kernel $K > $K.json

# Level 2 (default): verified with memory timing.
lake exe rjtv prove --source $F/input.ll --target $F/kernel.hsaco --kernel $K \
  --contract $K.json --out build/$K
# rjtv: VERIFIED tv3 kernel=xorsub_i32 profile=checked-async (ASYNC_MODEL) out=build/xorsub_i32

# Level 1: only if level 2 gave UNKNOWN because of the timing check.
lake exe rjtv prove --source $F/input.ll --target $F/kernel.hsaco --kernel $K \
  --contract $K.json --out build/$K-sync --profile checked-sync
# rjtv: VERIFIED tv3 kernel=xorsub_i32 profile=checked-sync (SYNC_MODEL) out=build/xorsub_i32-sync

# Differential test: concrete trials; COUNTEREXAMPLE with a replayable input, or UNKNOWN.
lake exe rjdiff --source $F/input.ll --target $F/kernel.hsaco --kernel $K \
  --contract $K.json --out build/$K-diff

# Check a certificate again: input hashes, environment, theorem type, axioms, verdict.
lake exe rjtv replay --strict --certificate build/$K --source $F/input.ll --target $F/kernel.hsaco

# Check it in another environment (for example new dependency revisions); keeps the level.
lake exe rjtv revalidate --certificate build/$K --source $F/input.ll --target $F/kernel.hsaco
```

The word `tv3` in the result line is the coverage: the whole kernel, from the code object
bytes to `s_endpgm` ("How it works").

### Cost

Measured on a 32-core machine with 251 GB of memory, with the library already built.

| Step | Time | Peak memory | Paid |
|---|---|---|---|
| Level 2, new kernel (`rjtv prove`, generated proof; `xorsub_i32`) | 242 s | 25 GB | per kernel |
| Level 1, new kernel (`--profile checked-sync`) | 250 s | 25 GB | per kernel |
| The part of the above that is the ELF parse and launch check | 2 to 4 min | 25 GB | per code object |
| Replay of a registry certificate (either level) | 1 to 8 s | 2 GB | per replay |
| `rjdiff`, 16 concrete trials | seconds | below 1 GB | per kernel |
| Library build from scratch (`scripts/build_tiered.sh`): the three registry ELF modules (`fill_i32` 122 s / 42 GB, `add3_i32` 193 s / 62 GB, `add3_i32_O0` 193 s / 63 GB), the level 1 and 2 instances of the registry (157 s / 24 GB), and the generic theorems | 729 s on the CI runner (6 Lean processes, before the tiered build) | 63 GB | once |
| Regression matrix (`scripts/matrix.sh`), one case at a time (before the parallel matrix) | about 70 min | 25 GB | per run |
| CI on the self-hosted runner ([run 49180424617](https://github.com/lialan/lean-rj-llvm-tv/actions/runs/49180424617), before the tiered build) | about 50 min | | per push |

The proof of a new kernel is about 4 minutes on both levels. Where the time goes (`xorsub_i32`,
one module at a time): the ELF parse check 67 s / 25 GB, the metadata note 88 s / 15 GB, the
launch theorem 22 s, the machine body facts 58 s, the LLVM side below 1 s (its theorems are
proved once in the library), the join and the level 1 and 2 instances 5 s. `rjtv prove` checks
the modules that do not import each other at the same time: the LLVM side, the ELF parse, the
metadata note and the machine body facts start together.

A machine with at least 64 GB is necessary for a new kernel. With less memory, the Lean process
is killed (exit 137), and the result is UNKNOWN `resourceLimit`.

## Status

| Kernel | Code | Level 2 and level 1 theorems |
|---|---|---|
| `fill_i32`: `out[i] = v` | `llc -O3` | `RjLLVM.Strict.Examples.FillI32.{async,sync}` |
| `add3_i32`: `d[i] = a[i] + b[i] + c[i]` | `llc -O3` | `RjLLVM.Strict.Examples.Add3I32.{async,sync}` |
| `add3_i32`, the same IR | `llc -O0` | `RjLLVM.Strict.Examples.Add3I32O0.{async,sync}` |
| `xorsub_i32`, `shlor_i32`, `madd_i32` | `llc -O3` | generated by `rjtv prove` (`RjTV.Gen.strict`) |

`docs/matrix.md` is the regression matrix: every fixture and level, `prove` and
`replay --strict`, with the verdict, the theorem type and the hashes. The source that opt
printed with `amdgpu-no-workitem-id-x` (`input.raw.ll`) gets no theorem: UNKNOWN
`sourceUndefined`.

`add3_i32_O3_O0_agree` also proves that the `-O3` and `-O0` code objects write the same
output.

Any kernel in the *elementwise class* gets a generated certificate with no hand-written proof.
In short, the class is:
* one block;
* buffers indexed by `workitem.id.x`;
* 32-bit `load`, `add`, `sub`, `mul`, `and`, `or`, `xor`, and shifts by a constant;
* exactly one `store`.

The exact rules for the source and the machine code are in `docs/support.md`.

## How it works

```text
 input.ll ──► parse in Lean ──► srcAnalyze ──► ew_kernel_source ─┐
                                    (spec)                         │
 kernel.hsaco ──► ELF parse + launch ──► ew_launch ───────────────┤
              └─► decode body ──► tgtAnalyze ──► ew_kernel_ids ───┤
                                    (result)                       ▼
 contract ────────────────────────────────────► ew_tv3: kernel theorem
                                                   │
                       checked module, refinement, ▼ termination, access log
                                              level 1 (EWCheckedSync)
                                                   │
                     timing table, scoreboard,     ▼ asynchronous machine
                                              level 2 (EWCheckedAsync)
```

1. **Input check.** `rjtv` checks the files: ELF64, UTF-8, the contract JSON, and the kernel
   symbol. A bad input gives INVALID INPUT. The source gate and the attribute policy then check
   the full module (`RjLLVM/LLVM/CheckedModule.lean`). A source with undefined behaviour gets
   UNKNOWN `sourceUndefined`.
2. **Source side.** `srcAnalyze` is an analysis written in Lean. It reads the parsed IR
   definition and returns a small spec: the parameters, the output buffer, and the stored
   expression. `ew_kernel_source` is proved once for every kernel. It says that if
   `srcAnalyze` returns a spec, then each work-item halts with no undefined behaviour, and every
   order of the 32 work-items writes that expression to the output buffer.
3. **Launch.** `ew_launch` covers the steps from the `.hsaco` bytes to the first instruction:
   the ELF parse, the code segments, the kernarg bytes, and the initial wave state (PC, EXEC,
   `s[0:1]`, the lane IDs in `v0`). This is the step that needs a lot of memory.
4. **Machine side.** `tgtAnalyze` decodes the body and computes the value that each lane
   stores. `ew_kernel_ids` is proved once for every kernel. It says that if `tgtAnalyze`
   returns a result and each instruction fact holds, then the machine runs from the entry to
   the halt, writes that value to every lane's slot, and changes no other byte. The tactic
   `tgt_facts` proves each instruction fact by evaluation.
5. **Join.** The source and machine expressions are compared in a normal form for 32-bit ring
   arithmetic (`RjLLVM/Gen/Ring.lean`). For example, the machine's `b + a + c` and the source's
   `a + b + c` have the same normal form. `ew_tv3` joins steps 2 to 5 into the kernel theorem.
6. **Level 1.** `ew_checked_sync` lifts the kernel theorem to refinement against the full
   module, termination of every run, and access permissions (`RjLLVM/Refinement/`).
7. **Level 2.** `timingOk` checks the waits of the decoded code against the timing table
   (`RjLLVM/Timing/`), and `ew_checked_async` proves the asynchronous machine safe, equal to
   the level 1 run when it finishes, and finishing under fair scheduling.

Steps 2 and 4 to 7 run inside the Lean kernel, through `decide` and `rfl` on the analysis
results. So a bug in an analysis or in the generator can only make the check fail (UNKNOWN). It
cannot produce a wrong VERIFIED.

The library names the coverage of a theorem TV1, TV2 or TV3. TV1 is one LLVM function against
one register region (`RjLLVM/TV1.lean`). TV2 is a region with memory, from an entry state to the
halt (`ew_kernel_ids`). TV3 is the whole kernel from the code object bytes (`ew_tv3`). Only TV3
gives a certificate; TV1 and TV2 are steps inside it.

### The flow has no agentic or manual step

`rjtv prove` is deterministic. The generator writes Lean modules from fixed templates and from
the outputs of the compiled analyses. Then `lean` checks them. Nothing searches for a proof.
This makes it fit for an automatic verification process.

* If the two files are byte for byte equal to a registry fixture, `rjtv` uses that fixture's
  hand-written certificate.
* Otherwise `rjtv` generates the certificate (`docs/certificates.md`, "Generated
  certificates"). The generated modules that do not import each other are checked at the same
  time.
* If the kernel is outside the class, or the join fails, `rjdiff` runs concrete differential
  tests. A difference gives COUNTEREXAMPLE, with an input that replays. No difference gives
  UNKNOWN: a test is not a proof.

### Verdicts

| Exit code | Verdict | Meaning |
|---|---|---|
| 0 | VERIFIED | The theorem of the requested level passed the kernel check. The axioms are allowed and the files are bound to the theorem. |
| 1 | COUNTEREXAMPLE | A concrete input meets the contract, and the target output is not allowed, or the target makes an unsafe access. |
| 2 | UNKNOWN | Not supported, timeout, resource limit, the proof failed, or the requested level has an open obligation. |
| 3 | INVALID INPUT | Bad file, contract with no valid input, wrong kernel, a refused level, or a certificate that does not match its files. |

To make a new fixture from a `source.ll`, run
`scripts/mk_fixture.sh fixtures/NAME [OPT_LEVEL]`. It runs `opt`, `llc`, `ld.lld` and
`llvm-objdump`, and it records the versions and sha256 hashes in `build.txt`.

## Dependencies

All revisions are pinned in `lakefile.toml` and `lake-manifest.json`. `scripts/check_deps.sh`
checks the pins.

| Dependency | Revision | Role |
|---|---|---|
| Lean 4 | `leanprover/lean4:v4.36.0` (`lean-toolchain`) | prover and kernel; install with [elan](https://github.com/leanprover/elan) |
| [lialan/lean-rj-isa](https://github.com/lialan/lean-rj-isa) | `f82c3897cc0e` | gfx1250 decoder, machine model, ELF loader and `launch`, memory lifting, and the generic per-lane lifting in `RjIsa/Logic/Cdna5/Lift/` |
| [lialan/lean-rj-arith](https://github.com/lialan/lean-rj-arith) | `afb4a5be4ae5` | arithmetic library, through lean-rj-isa (one copy) |
| lean-nano-llvm | `ba95e594864f`, branch `vendor/lean-nano-llvm-v4.36` of this repository | LLVM IR parser and semantics; port of [arco-compilers/lean-nano-llvm](https://github.com/arco-compilers/lean-nano-llvm) `ae86a936` from Lean v4.28 to v4.36, plus the work-item intrinsics (`docs/port.md`) |
| rocjitsu | `e74d2436` | reference semantics that lean-rj-isa follows; not a build dependency |

Lake fetches the dependencies with `git@github.com:` URLs, so the build machine needs SSH access
to the private repositories.

These tools are used only to make fixtures and run differential tests, not to check proofs:
* LLVM `opt`, `llc` and `llvm-objdump` with gfx1250 support (the commit is in each fixture's
  `build.txt`);
* `ld.lld`;
* Python 3.

## Repository layout

| Path | Content |
|---|---|
| `RjLLVM/` | proof library: contracts, outcomes, LLVM-side kernels, ISA-side runs, certificates |
| `RjLLVM/Gen/` | the generic flow: `Source/` (`srcAnalyze`), `Target/` (`tgtAnalyze`), `Launch/`, `Ring.lean`, `TV3.lean` (`ew_tv3`) |
| `RjLLVM/Certificates/` | hand-written TV3 certificates of the registry fixtures |
| `RjLLVMCli/` | `rjtv`: prove, replay, contract, gen, registry, verdict rules |
| `RjLLVMDiff/` | `rjdiff`: concrete differential tests between source and target |
| `RjLLVMLint/` | `tvlint`: axiom, `sorry`, `unsafe` and FFI checks |
| `RjLLVMTest/` | unit tests and negative examples |
| `fixtures/` | IR, code objects, disassembly and `build.txt` for each kernel |
| `contracts/` | the contracts of the registry fixtures |
| `scripts/` | generators, fixture builder, mutation and regression tests, metrics |
| `docs/` | `support.md` (levels, supported forms, assumptions), `certificates.md` (`rjtv`, `StrictTV3`, profiles), `matrix.md` (regression matrix), `regression.md` (`rjdiff`, mutants), `port.md` (lean-nano-llvm port) |

## Tests and CI

```sh
lake exe tvlint                 # lint every theorem of the library
bash scripts/test_rjtv.sh       # rjtv: VERIFIED, INVALID INPUT and UNKNOWN cases, replay
bash scripts/test_regress.sh    # rjdiff and code mutants: each mutant must not give VERIFIED
bash scripts/matrix.sh          # six fixtures x two levels: prove, replay --strict (docs/matrix.md)
python3 scripts/metrics.py --out build/metrics.json   # all of the above, with time and memory
```

To skip the Lean proof runs, set `RJTV_TEST_NO_PROOF=1`, `RJTV_REGRESS_NO_PROOF=1` and
`RJTV_MATRIX_NO_PROOF=1`.

CI (`.github/workflows/ci.yml`) has two jobs:
* `full` runs on the self-hosted runner that the repository variable `RJTV_FULL_RUNNER` names.
  That runner must have at least 64 GB of memory. The job runs the upstream tests and linters,
  the full build, every proof, both test suites, `tvlint`, and then the regression matrix
  (`scripts/matrix.sh`, `RJTV_MATRIX_JOBS` cases at a time). The library is built with
  `scripts/build_tiered.sh`, which sets the parallelism of each module group by its memory.
* `light` is a fallback on a GitHub-hosted runner, for when `RJTV_FULL_RUNNER` is not set. It
  runs no proofs.
