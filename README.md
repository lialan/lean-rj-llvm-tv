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

## What a certificate proves

A VERIFIED certificate at level TV3 is a closed Lean theorem of this form, where `S` is the IR,
`B` is the code object and `C` is the contract:

```text
(∃ i, C i) ∧
∀ i, C i →
  SourceDefined S i ∧ SourceTerminates S i ∧
  LaunchSucceeds B i ∧ TargetHasExecution B i ∧ TargetAllRunsCompleteSafely B i ∧
  ∀ t, TargetOutcome B i t → ∃ s, SourceOutcome S i s ∧ ObsRelated i s t
```

* The source side uses the LLVM IR semantics of lean-nano-llvm. The IR text is parsed inside
  Lean, so the theorem is about the file, not about a hand translation of it.
* The target side uses the gfx1250 machine model of lean-rj-isa. The `.hsaco` bytes are a Lean
  constant. The theorem covers the ELF parse, the kernel descriptor, the kernarg layout, the
  initial registers, every instruction from the entry to `s_endpgm`, and the final memory.
* The output buffer holds the source's result in every slot. Every byte outside the output
  buffer is unchanged.
* The only axioms are `propext`, `Classical.choice` and `Quot.sound`. `tvlint` rejects `sorry`,
  `native_decide`, extra axioms, `unsafe` code and FFI in the proof library.

Every certificate is one theorem of the type `RjLLVM.Strict.StrictTV3`
(`RjLLVM/Refinement/StrictTV3.lean`). The type holds the source text, the code object bytes, the
entry, the contract, the profile and the model version (timing table, assumptions, toolchain,
dependency pins), so the claim is fixed by the type, not by a theorem name. `Cert.lean` states
it:

```lean
theorem cert : StrictTV3 (ll_source% userSource "fill_i32") userTarget "fill_i32"
    { kernel := "fill_i32", args := [...] } .checkedSync { timingTable := "...", ... } := ...
```

The profile says what the theorem guarantees (`docs/certificates.md`, "Profiles"):

| Profile | Shown as | Claim |
|---|---|---|
| `legacy-sync` (default) | `MODEL_ONLY` | the TV3 statement above for the projected source and the synchronous ISA model |
| `checked-sync` | `SYNC_MODEL` | `EWCheckedSync` (defined source, refinement, termination of every target run, access permissions, `NoExternalReleases`), the per-work-item source-fidelity theorems, and the full module under the named hypothesis `fidelity` |
| `checked-async` | `ASYNC_MODEL` | `checked-sync` and `EWCheckedAsync`: the asynchronous wave machine under the named assumptions A-ASYNC, A-CAPTURE, A-WAIT0, A-STORE-VIS, A-PREFETCH, A-END |

`rjtv prove --profile P` issues exactly profile `P` or gives UNKNOWN with the open obligations.
A source that the source gate rejects (for example opt's raw output with
`amdgpu-no-workitem-id-x`) gets no theorem: UNKNOWN `sourceUndefined`. `result.json` lists the
source fidelity level, the timing model, the environment assumptions, the trusted components and
the open obligations of every result.

The weaker levels TV1 (one function against one register region) and TV2 (a region with
memory) are also in the library. The next section compares all levels. See `docs/support.md` for
the assumptions and the supported forms.

## Proof levels: what each gives and what it costs

A result has two independent properties:

* **Coverage** (TV1, TV2, TV3): how much of the program and of the machine the theorem covers.
* **Profile** (`legacy-sync`, `checked-sync`, `checked-async`): how strong the claim about the
  source and about the hardware timing is. A profile applies to a TV3 theorem.

`rjdiff` is not a proof level. It tests concrete inputs and can only find errors.

### Coverage

| Level | The theorem covers | What it gives | What it does not give |
|---|---|---|---|
| TV1 | One LLVM function against one machine-code region. The inputs and the result are named registers. | The arithmetic of the region is correct for every input value and every EXEC mask, for the given register mapping. | Where the registers come from (the ABI), memory, the launch, the kernel end. |
| TV2 | A region with memory: from an entry state to the halt, with registers, memory bytes and access ranges. | Every run from a state that meets the entry conditions halts, writes the correct bytes, and changes no other byte. | That the launch produces the entry state. The entry conditions are hypotheses. |
| TV3 | The whole kernel: the `.hsaco` bytes, the IR text and the contract, from the launch to `s_endpgm`. | The TV3 theorem form in the section above. The entry conditions are proved from the code object, so no machine hypothesis is left. | Only TV3 can give a kernel certificate. |

Examples: `RjLLVM/TV1.lean` (TV1, `add3` against two real regions), `ew_kernel_ids` and
`fill_kernel_ids` (TV2), `ew_tv3` and the `*_translation_valid` certificates (TV3).

### Profiles of a TV3 result

| Profile | Lean statement | What it gives | Assumptions that stay |
|---|---|---|---|
| `legacy-sync` (`MODEL_ONLY`) | `ew_tv3`, `*_translation_valid` | For every input of the contract: the launch succeeds, the machine halts, the output holds the source result, and no other byte changes. | The source is the parsed IR **without** its function attributes, run with empty function tables. Every memory request completes when it is issued. |
| `checked-sync` (`SYNC_MODEL`) | `EWCheckedSync` (`RjLLVM/Refinement/CheckedSync.lean`) | Everything in `legacy-sync`, plus:<br>• the source gate and the attribute policy accept the full module;<br>• the full module is defined for every input (`full_source_defined`);<br>• the projected run refines the full module (`projection_refines_full`);<br>• every target run completes: no infinite run, no stuck state;<br>• every visible byte refines the source (`Strict`);<br>• every memory access is permitted: per instruction, and in the machine's own access log (`EWTV3.log_permitted`), with no new fault. | Every memory request completes when it is issued. No other writer (`NoExternalReleases`). The two PR 03 boundaries (memory layout `Lf`, `envOk`) are named hypotheses. |
| `checked-async` (`ASYNC_MODEL`) | `EWCheckedAsync` (`RjLLVM/Refinement/Async.lean`) | Everything in `checked-sync`, plus, for a machine in which loads and stores complete later and in any order:<br>• the scoreboard check of the waits passes (`timingOk`);<br>• every prefix of every run is safe;<br>• every finished run gives the same registers and memory as the synchronous run;<br>• every fair run halts. | The timing assumptions A-ASYNC, A-CAPTURE, A-WAIT0, A-STORE-VIS, A-PREFETCH and A-END (`docs/timing.md`). Fair scheduling (for progress only). The asynchronous machine is defined over the decoded instructions. It is not derived from lean-rj-isa. |

No profile makes a claim about real silicon, other architectures, more than one wave, other
writers, or the match between the LLVM subset of lean-nano-llvm and the LangRef. The IR parser
is trusted (`parser-trusted`).

Today `rjtv prove` issues `legacy-sync`. If you request `--profile checked-sync` or
`--profile checked-async`, `rjtv` gives UNKNOWN and lists the open obligations. It never
silently gives a weaker profile. The Lean theorems for both stronger profiles exist for
`fill_i32`, `add3_i32` and `add3_i32_O0` (`RjLLVM/Refinement/Examples.lean`,
`RjLLVM/Refinement/AsyncExamples.lean`).

### Cost

Measured on a 32-core machine with 251 GB of memory. The numbers are wall time and peak
memory, with 4 parallel Lean threads and the library already built, unless stated.

| Step | Time | Peak memory | Paid |
|---|---|---|---|
| TV1 check (`RjLLVM/TV1.lean`) | 1 s | 2 GB | per region |
| TV2 body facts (`tgt_facts`) | 50 to 60 s | below 25 GB | per kernel |
| TV3, ELF parse and launch in the kernel check | 2 to 4 min | 25 to 63 GB | per code object |
| TV3 generated certificate, `legacy-sync` (all steps) | 4 min (`xorsub_i32`: 247 s Lean time) | 25 GB | per kernel |
| `checked-sync`, on top of TV3 | about 50 s | 24 GB | per kernel (3 kernels: 157 s) |
| `checked-async`, on top of `checked-sync` | about 4 s | 3 GB | per kernel (3 kernels: 10.5 s) |
| Replay of a registry certificate | 1 to 8 s | 2 GB | per replay |
| `rjdiff`, 16 concrete trials | seconds | small | per kernel |
| Generic theorems (`ew_tv3` 50 s, `TgtTrace` 51 s, `TgtLog` 50 s, timing and async modules a few seconds each) | a few minutes | below 3 GB | once, in the library build |
| ELF parse modules of the registry kernels: `fill_i32` 122 s / 42 GB, `add3_i32` 193 s / 62 GB, `add3_i32_O0` 193 s / 63 GB | about 8 min | 63 GB | once, in the library build |
| CI on the self-hosted runner, 6 Lean processes ([run 49180424617](https://github.com/lialan/lean-rj-llvm-tv/actions/runs/49180424617)): upstream builds and linters 25 min; library build 729 s, proofs, replay, `test_rjtv` 515 s, `test_regress` 249 s | 50 min | 24 GB (registry ELF modules from the cache) | per CI run |

The ELF parse is the costly step at every TV3 level. The stronger profiles add little to it.

## Status

| Kernel | Code | `StrictTV3` theorems (all three profiles) |
|---|---|---|
| `fill_i32`: `out[i] = v` | `llc -O3` | `RjLLVM.Strict.Examples.FillI32.{legacy,sync,async}` |
| `add3_i32`: `d[i] = a[i] + b[i] + c[i]` | `llc -O3` | `RjLLVM.Strict.Examples.Add3I32.{legacy,sync,async}` |
| `add3_i32`, the same IR | `llc -O0` | `RjLLVM.Strict.Examples.Add3I32O0.{legacy,sync,async}` |
| `xorsub_i32`, `shlor_i32`, `madd_i32` | `llc -O3` | generated by `rjtv prove` (`RjTV.Gen.strict`) |

`docs/matrix.md` is the regression matrix: every fixture and profile, `prove` and
`replay --strict`, with the verdict, the theorem type and the hashes.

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
 contract ─────────────────────────────────────────────► ew_tv3: TV3 theorem
```

1. **Input check.** `rjtv` checks the files: ELF64, UTF-8, the contract JSON, and the kernel
   symbol. A bad input gives INVALID INPUT.
2. **Source side.** `srcAnalyze` is an analysis written in Lean. It reads the parsed IR
   definition and returns a small spec: the parameters, the output buffer, and the stored
   expression. `ew_kernel_source` is proved once for every kernel. It says that if
   `srcAnalyze` returns a spec, then each work-item halts with no undefined behaviour, and every
   order of the 32 work-items writes that expression to the output buffer.
3. **Launch.** `ew_launch` covers the steps from the `.hsaco` bytes to the first instruction:
   the ELF parse, the code segments, the kernarg bytes, and the initial wave state (PC, EXEC,
   `s[0:1]`, the lane IDs in `v0`). This is the step that needs a lot of memory (see below).
4. **Machine side.** `tgtAnalyze` decodes the body and computes the value that each lane
   stores. `ew_kernel_ids` is proved once for every kernel. It says that if `tgtAnalyze`
   returns a result and each instruction fact holds, then the machine runs from the entry to
   the halt, writes that value to every lane's slot, and changes no other byte. The tactic
   `tgt_facts` proves each instruction fact by evaluation.
5. **Join.** The source and machine expressions are compared in a normal form for 32-bit ring
   arithmetic (`RjLLVM/Gen/Ring.lean`). For example, the machine's `b + a + c` and the source's
   `a + b + c` have the same normal form. `ew_tv3` joins steps 2 to 5 into the TV3 theorem.

Steps 2, 4 and 5 run inside the Lean kernel, through `decide` and `rfl` on the analysis
results. So a bug in an analysis or in the generator can only make the check fail (UNKNOWN). It
cannot produce a wrong VERIFIED.

### The flow has no agentic or manual step

`rjtv prove` is deterministic. The generator writes Lean modules from fixed templates and from
the outputs of the compiled analyses. Then `lean` checks them. Nothing searches for a proof.
This makes it fit for an automatic verification process.

* If the two files are byte for byte equal to a registry fixture, `rjtv` uses that fixture's
  hand-written certificate.
* Otherwise `rjtv` generates the certificate (`docs/certificates.md`, "Generated
  certificates").
* If the kernel is outside the class, or the join fails, `rjdiff` runs concrete differential
  tests. A difference gives COUNTEREXAMPLE, with an input that replays. No difference gives
  UNKNOWN: a test is not a proof.

### Verdicts

| Exit code | Verdict | Meaning |
|---|---|---|
| 0 | VERIFIED | The theorem passed the kernel check. The axioms are allowed and the files are bound to the theorem. |
| 1 | COUNTEREXAMPLE | A concrete input meets the contract, and the target output is not allowed, or the target makes an unsafe access. |
| 2 | UNKNOWN | Not supported, timeout, resource limit, or the proof failed. |
| 3 | INVALID INPUT | Bad file, contract with no valid input, wrong kernel, or a certificate that does not match its files. |

## Usage

```sh
lake build                                   # proof library, tests, tvlint
lake build rjtv rjdiff

# Print the canonical contract that a generated certificate is proved for.
lake exe rjtv contract --source fixtures/xorsub_i32/input.ll --kernel xorsub_i32 > xorsub.json

# Prove: writes Cert.lean, the generated modules, result.json and copies of the inputs.
lake exe rjtv prove --source fixtures/xorsub_i32/input.ll \
  --target fixtures/xorsub_i32/kernel.hsaco --kernel xorsub_i32 \
  --contract xorsub.json --out build/xorsub --profile checked-sync

# Strict replay: the input hashes, the environment (toolchain, Lean version, dependency
# revisions, model), the theorem type, the axioms and the recorded verdict.
lake exe rjtv replay --strict --certificate build/xorsub \
  --source fixtures/xorsub_i32/input.ll --target fixtures/xorsub_i32/kernel.hsaco

# Revalidate: check the certificate again in another environment (for example new dependency
# revisions); records both environments, keeps the profile.
lake exe rjtv revalidate --certificate build/xorsub \
  --source fixtures/xorsub_i32/input.ll --target fixtures/xorsub_i32/kernel.hsaco
```

To make a new fixture from a `source.ll`, run
`scripts/mk_fixture.sh fixtures/NAME [OPT_LEVEL]`. It runs `opt`, `llc`, `ld.lld` and
`llvm-objdump`, and it records the versions and sha256 hashes in `build.txt`.

### Resources

The "Cost" table above has the measured numbers for each level. The kernel check of the ELF
parse is the costly step:
* generated certificate: about 4 minutes and 25 GB of memory;
* hand-written registry modules: 40 to 63 GB.

A machine with at least 64 GB is necessary. With less memory, the process is killed (exit 137),
and the verdict is UNKNOWN `resourceLimit`.

## Dependencies

All revisions are pinned in `lakefile.toml` and `lake-manifest.json`. `scripts/check_deps.sh`
checks the pins.

| Dependency | Revision | Role |
|---|---|---|
| Lean 4 | `leanprover/lean4:v4.36.0` (`lean-toolchain`) | prover and kernel; install with [elan](https://github.com/leanprover/elan) |
| [lialan/lean-rj-isa](https://github.com/lialan/lean-rj-isa) | `c57c53c33c92` | gfx1250 decoder, machine model, ELF loader and `launch`, memory lifting, and the generic per-lane lifting in `RjIsa/Logic/Cdna5/Lift/` |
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
bash scripts/matrix.sh          # six fixtures x three profiles: prove, replay --strict (docs/matrix.md)
python3 scripts/metrics.py --out build/metrics.json   # all of the above, with time and memory
```

To skip the Lean proof runs, set `RJTV_TEST_NO_PROOF=1`, `RJTV_REGRESS_NO_PROOF=1` and
`RJTV_MATRIX_NO_PROOF=1`.

CI (`.github/workflows/ci.yml`) has two jobs:
* `full` runs on the self-hosted runner that the repository variable `RJTV_FULL_RUNNER` names.
  That runner must have at least 64 GB of memory. The job runs the upstream tests and linters,
  the full build, every proof, both test suites, `tvlint`, and then the regression matrix
  (`scripts/matrix.sh`, one Lean run at a time).
* `light` is a fallback on a GitHub-hosted runner, for when `RJTV_FULL_RUNNER` is not set. It
  runs no proofs.
