# lean-rj-llvm-tv

Translation validation of AMDGPU kernels in Lean 4, from LLVM IR to the instruction sequence.

Given the LLVM IR that went into the backend, the kernel's machine code (`kernel.s`, or the
kernel symbol of a `.hsaco`), and a contract, `rjtv` produces a Lean theorem that the Lean
kernel checks. The theorem says: for every input that satisfies the contract, and for every
machine state that the AMDGPU ABI promises at the kernel entry, the instruction sequence runs
to `s_endpgm` and leaves memory in a state that the LLVM IR allows.

The proof is about the exact source text and the exact instruction words. The compiler is not
trusted and not instrumented: a new compile, a different optimization level or another compiler
gives new words, and `rjtv` checks them again.

Target today: gfx1250, wave32, one workgroup of 32 work-items.

## Scope: LLVM IR to instruction words

The proof stops at the instruction words. The ELF encoding, the loader and the kernel
descriptor are **assumed correct**:

* the machine state at the kernel entry is the named assumption `RjLLVM.Gen.AbiEntry`
  (`RjLLVM/Gen/Entry.lean`): the PC at the code, the code words in memory, the kernarg address in
  `s[0:1]`, the kernarg bytes, `v0[l] = l`, EXEC all ones, the buffers. Every claim holds for
  every state that meets it;
* `abiEntry_sat` proves the assumption satisfiable for every input of the contract, so the
  claim is not vacuous;
* `abiEntry_of_launched` proves that the old ELF launch theorem implies it, so the frozen ELF
  path is a special case;
* with `--asm`, the pinned `llvm-mc` (`scripts/llvm-mc.pin`) assembles `kernel.s`; with
  `--target`, `scripts/asm_words.py` reads the words of the kernel symbol. Both are trusted and
  recorded in `result.json`.

The ELF proofs (parse, metadata note, launch: 2 to 4 min and 25 to 63 GB per code object) are
frozen in the library `RjLLVMElf`. They are not built by default, not run by CI, and not used by
`rjtv prove`. `docs/support.md` ("The trust boundary") has the details.

## Verification levels

There are two proof levels and one test mode. Each one answers a different question, has its own
command, and costs a different amount.

| | Level 2: verified with memory timing | Level 1: verified, memory timing not checked | Differential test |
|---|---|---|---|
| Question | Is the instruction sequence correct for every valid input, also when loads and stores finish late and in any order? | Is the instruction sequence correct for every valid input, on a machine where each memory access finishes when it is issued? | Is there a concrete valid input for which the code is wrong? |
| Command | `rjtv prove` (the default; `--profile checked-async`) | `rjtv prove --profile checked-sync` | `rjdiff` |
| Possible results | VERIFIED, UNKNOWN, INVALID INPUT | VERIFIED, UNKNOWN, INVALID INPUT | COUNTEREXAMPLE, UNKNOWN, INVALID INPUT; never VERIFIED |
| New kernel (generated proof) | about 1 min, 6 GB | about 1 min, 6 GB | seconds, below 1 GB |
| Kernel already in the registry | about 1.5 s, 2 GB | about 1.5 s, 2 GB | seconds |

In the code, in `result.json` and in the Lean type, the levels have the internal names
`checked-async` (shown as `ASYNC_MODEL`) and `checked-sync` (shown as `SYNC_MODEL`).

### What each level proves

A certificate of either level is one closed Lean theorem of type `RjLLVM.Strict.StrictAsm`
(`RjLLVM/Refinement/StrictAsm.lean`). The type holds the source `S` (the text and its parsed
module), the instruction words `W`, the entry name, the contract `C`, the level and the model
version (claim version, timing table, assumptions, toolchain, dependency pins). So the claim is
fixed by the type, not by a theorem name. Below, `i` is an input (buffer addresses, buffer
contents, scalar arguments) and `st` a machine state at the kernel entry.

**Level 1** (`StrictAsm S W entry C .checkedSync model`) proves all of these:

```text
(∃ i, C i)                                     the contract has at least one valid input
(∀ i, C i → ∃ st, AbiEntry W i st)             the entry assumption can be met for every input
∀ i, C i → ∀ st, AbiEntry W i st →
  SourceDefined S i                            the full LLVM module, with its attributes, has no UB
  ∧ (∃ t, TargetRuns W st t)                   at least one machine run exists
  ∧ (∀ run of W from st: it reaches s_endpgm,  no fault, no stuck state, no infinite run
       with no fault and no stuck state)
  ∧ (∀ t, TargetRuns W st t → SourceAllows S i t)   every visible memory byte is a result the IR allows
  ∧ every memory access is allowed by C        per instruction, and in the machine's own access
                                               log; the fault list does not change
```

`SourceAllows` is stated twice: against the analysed source, and against the full module of the
source with its own function tables and memory layout (`ModuleEnv`, `ewFullAt`,
`StrictAsm.checkedSync_module`). No source-fidelity hypothesis is left open. The machine model
is lean-rj-isa at the pinned revision; in it, a memory access finishes in the step that issues
it.

**Level 2** (`StrictAsm S W entry C .checkedAsync model`) proves level 1, and also:

```text
timingOk W                                     the wait instructions cover every pending result
∧ ∀ i, C i → ∀ st, AbiEntry W i st →
  every prefix of every run of the asynchronous machine is safe
                                               (no read of a pending register, no overwrite of
                                               uncaptured store data, no conflicting access)
  ∧ every run that finishes gives the same registers and memory as the level 1 run
  ∧ a finishing run exists, and every fair run finishes
```

The asynchronous machine lets each load and store finish at any later step and in any order.
Every run of the asynchronous mode of lean-rj-isa (`RjIsa.Machine.AsyncMode`) projects onto it
(`isaProject`). So three timing rules are theorems about that mode: A-ASYNC (late, unordered
completion), A-WAIT0 (a wait at 0 means nothing of that counter is pending) and A-END (the wave
halts only when the counters drain). Three stay named assumptions, because rocjitsu has no rule
for them to cite: A-CAPTURE (when a store reads its data), A-STORE-VIS (when store bytes become
visible) and A-PREFETCH (the prologue prefetch). Completion also assumes a fair run.
`docs/timing.md` has every rule with its source.

**What no level proves.** The ELF encoding, the loader and the kernel descriptor (the entry
assumption above); real silicon; other architectures; more than one wave; other memory writers
(`NoExternalReleases`); the match between the LLVM subset of lean-nano-llvm and the LangRef. The
IR parser is trusted (`parser-trusted`). `result.json` lists every assumption and every open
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

Earlier levels that are not offered any more:
* **`legacy-sync` (MODEL_ONLY).** It ignored the function attributes of the IR. That is how
  the UB from `amdgpu-no-workitem-id-x` was not found
  (`docs/investigations/amdgpu-no-workitem-id-x.md`). It is weaker than level 1 in every part
  and is only a little cheaper, so `rjtv prove` refuses it. `rjtv replay` and
  `rjtv revalidate` still accept it, for old certificates.
* **TV1, TV2 and TV3** describe the code covered by a theorem. Both checked profiles
  issue TV2 for the instruction sequence. TV3 includes launch from a code object and
  belongs to the frozen ELF path ("How it works").

### Running each level

```sh
lake build rjtv rjdiff
K=xorsub_i32; F=fixtures/$K

# The contract: the canonical contract for the source (buffer permissions, scalar arguments).
lake exe rjtv contract --source $F/input.ll --kernel $K > $K.json

# Level 2 (default): verified with memory timing.
lake exe rjtv prove --source $F/input.ll --asm $F/kernel.s --kernel $K \
  --contract $K.json --out build/$K
# rjtv: VERIFIED tv2 kernel=xorsub_i32 StrictAsm entry=AbiEntry profile=checked-async (ASYNC_MODEL) out=build/xorsub_i32

# The same from a code object: the words of the kernel symbol (trusted extraction).
lake exe rjtv prove --source $F/input.ll --target $F/kernel.hsaco --kernel $K \
  --contract $K.json --out build/$K-hsaco

# Level 1: only if level 2 gave UNKNOWN because of the timing check.
lake exe rjtv prove --source $F/input.ll --asm $F/kernel.s --kernel $K \
  --contract $K.json --out build/$K-sync --profile checked-sync
# rjtv: VERIFIED tv2 kernel=xorsub_i32 StrictAsm entry=AbiEntry profile=checked-sync (SYNC_MODEL) out=build/xorsub_i32-sync

# Differential test: concrete trials; COUNTEREXAMPLE with a replayable input, or UNKNOWN.
lake exe rjdiff --source $F/input.ll --target $F/kernel.hsaco --kernel $K \
  --contract $K.json --out build/$K-diff

# Check a certificate again: input hashes, environment, theorem type, axioms, verdict.
lake exe rjtv replay --strict --certificate build/$K --source $F/input.ll --asm $F/kernel.s

# Check it in another environment (for example new dependency revisions); keeps the level.
lake exe rjtv revalidate --certificate build/$K --source $F/input.ll --asm $F/kernel.s
```

The result records `level=tv2`, `certificate_type=StrictAsm` and `entry_assumption=AbiEntry`.
The proof starts at kernel entry and ends at `s_endpgm`. Using `--target` still relies on
trusted extraction of the instruction words.

### Cost

Measured on a 32-core machine with 251 GB of memory, with the library already built
(`docs/matrix.md` has every fixture).

| Step | Time | Peak memory | Paid |
|---|---|---|---|
| Level 2, new kernel (`rjtv prove`, generated proof; `relu_i32`, `xorsub_i32`, `bitop3_shared_i32`) | 11 to 16 s | 3 GB | per kernel |
| Level 1, new kernel (`--profile checked-sync`) | 8 to 11 s | 3 GB | per kernel |
| Level 1, new kernel with control flow (`ifelse_i32`, `select_i32`, `uniform_i32`, `sum4_i32`) | 9 to 12 s | 3 to 3.7 GB | per kernel |
| Level 1, new kernel with a loop (`sum_n_i32`, `prod_n_i32`) | 22 to 28 s | 3.4 GB | per kernel |
| Replay of a generated certificate (`replay --strict`) | 11 to 13 s | 3 GB | per replay |
| Prove or replay of a registry certificate (`fill_i32`, `add3_i32`, `add3_i32_O0`) | 1.5 s | 2 GB | per run |
| `rjdiff`, 16 concrete trials | seconds | below 1 GB | per kernel |
| Library build from scratch (`scripts/build_tiered.sh`, 60 GB budget, 14 threads) | about 13 min | 25 GB | once |

The machine body takes about 4 s: one Boolean check decodes the body once and gives the
analysis and every instruction fact (`tgt_check`, evaluation in the kernel). With control flow,
the same holds for every item, the VALU compares and `v_cndmask_b32` included (`cfg_check`):
the machine body takes 5 to 7 s. A kernel with a loop spends most of its time on the source
side: the source analysis and the check of the contract against the source accesses run the
walk of the loop (about 15 s together). At level 2, the timing check `asyncOkB` takes
about 3 s. The LLVM side takes below 1 s, because its theorems are proved once in the library.
`rjtv prove` checks the generated modules that do not import each other at the same time.

Before the ELF freeze, a new kernel took about 4 min and 25 GB, and a library build needed
63 GB. Before the Boolean check of the body facts, a new kernel took 42 s to 2 min and 6 GB.
Before the Boolean check of the VALU compares and `v_cndmask_b32`, a new kernel with control
flow took up to 40 s and 4.5 GB. Now the peak of a new kernel is 3 GB (3.7 GB with control flow)
and of a library build 25 GB.

## Status

`rjtv prove` issues certificates for three kernel classes. The class is the first analysis that
accepts the kernel: straight-line (`srcAnalyze`), then straight-line with obligations
(`srcAnalyzeX`), then control flow (`cfSrcAnalyze`). All three are one theorem type,
`StrictAsm`, with claim version 5. The proof checks every access in the synchronous
machine log against the contract, including loads whose values do not reach the output
(`StrictAsm.log`). Regenerate older certificates to obtain this guarantee.

| Class | Level 2 | Level 1 | Fixtures |
|---|---|---|---|
| Straight-line: one block, buffers indexed by `workitem.id.x`, 32-bit `load`, `add`, `sub`, `mul`, `and`, `or`, `xor`, shifts by a constant, `llvm.smin/smax/umin/umax.i32`, `llvm.abs.i32`, one `store`; uniform computations on the scalar argument (SALU code with SCC writes: `s_add/sub_co`, bitwise, shifts, `s_bfe_u32/i32`, `s_min/max`, `s_lshl{1..4}_add_u32`, `s_not_b32`, `s_abs_i32`) | yes | yes | `fill_i32`, `add3_i32` (`-O3` and `-O0`), `xorsub_i32`, `shlor_i32`, `madd_i32`, `relu_i32`, `minmax_i32`, `not_i32`, `lshrc_i32`, `sbfe_i32`, `smaska_i32`, `sshl_i32`, `smax_i32` (each also `_gi`: `-global-isel=1`); `v_bitop3_b32`: `bitop3_mux_i32` (and `-global-isel=1`: `bitop3_mux_gisel_i32`), `bitop3_orand_i32`, `bitop3_orxor_i32`, `bitop3_andnot_i32`, `bitop3_shared_i32` |
| Straight-line with definedness obligations: `nsw`/`nuw`, `or disjoint`, `exact`, shifts by a register, `llvm.abs` with `is_int_min_poison` | yes | yes | `add_nsw_i32`, `ordisj_i32`, `shlv_i32`, `abs_i32` |
| Control flow: `icmp`, `br i1`, `phi`, `select`; divergent if/else with EXEC masks; uniform branches on SCC; loops with a constant trip count (unrolled) or a trip count that is a kernel argument | no (UNKNOWN) | yes | `ifelse_i32`, `select_i32`, `uniform_i32`, `sum4_i32`, `sum_n_i32`, `prod_n_i32` |

* **Obligations become a contract precondition.** For example, `add nsw` of two buffers needs
  "no signed overflow in any work-item". `rjtv contract` writes it in the `"pre"` field of the
  contract JSON; it is in the certificate type (`ContractDesc.pre`). `rjtv prove` requires the
  list exactly: a dropped, weakened or extra entry gives INVALID INPUT. The certificate also
  proves that some input meets it, so the contract is not empty.
* **Control flow has level 1 only.** The timing model of level 2 is defined over straight-line
  code, so level 2 gives UNKNOWN with that reason. A control-flow kernel takes 9 to 28 s at
  level 1 and at most 3.7 GB (`ifelse_i32`: 10 s; `select_i32`: 9 s; `uniform_i32`: 12 s;
  `sum4_i32`: 9 s; `sum_n_i32`: 22 s; `prod_n_i32`: 28 s; one at a time, on a shared machine).
* **Registry fixtures** (`fill_i32`, `add3_i32`, `add3_i32_O0`) have hand-written certificates
  (`RjLLVM.Strict.AsmExamples.*`); all other kernels get a generated one (`RjTV.Gen.strict`).

`docs/matrix.md` is the regression matrix (`docs/release.md` records the release gate): every fixture and level, `prove` and
`replay --strict`, with the verdict, the theorem type, the hashes, the time and the memory. The
source that opt printed with `amdgpu-no-workitem-id-x` (`input.raw.ll`) gets no theorem: UNKNOWN
`sourceUndefined`. The exact rules for the source and the instruction words are in
`docs/support.md`.

**Coverage.** On a corpus of 588 code objects (`scripts/coverage.py`, `docs/coverage.md`), the
analyses accept 418 objects (71 %) at level 1 and 390 (66 %) at level 2. This counts the native
analyses; real proofs run on the fixtures (`docs/matrix.md`). The corpus also has forms that
stay outside the classes on purpose (struct buffers, fat pointers, flat prefetches, hardware
IDs): they count as rejections.

| | Level 1 | Level 2 |
|---|---|---|
| Straight-line (380 objects) | 330 | 310 |
| With obligations (84 objects) | 80 | 80 |
| Control flow (12 objects) | 8 | 0 |
| No class (112 objects) | 0 | 0 |

* **Loops.** A loop with a constant trip count (`sum4_i32`) is unrolled on both sides. A
  single-block loop whose trip count is a kernel argument (`sum_n_i32`, `prod_n_i32`) is a fold
  on both sides (`CExpr.fold`), joined by `joinF` (`cf_tvF`). Not covered (UNKNOWN): a zero-trip
  guard around the loop, more than one accumulator, nested loops.

## How it works

```text
 input.ll ──► parse in Lean ──► srcAnalyze ──► ew_kernel_source ─┐
                                    (spec)                         │
 kernel.s ──► llvm-mc ──► words ──► tgtAnalyze ──► ew_kernel_ids ─┤
                     AbiEntry (entry state) ──────────────────────┤
                                                                   ▼
 contract ────────────────────────────────────► ew_tv3_entry: instruction-sequence theorem
                                                   │
                       checked module, refinement, ▼ termination, access log
                                              level 1 (AsmSyncEvidence)
                                                   │
                     timing table, scoreboard,     ▼ asynchronous machine
                                              level 2 (AsmAsyncEvidence)
```

1. **Input check.** `rjtv` checks the files: UTF-8, the contract JSON, the kernel symbol. A bad
   input gives INVALID INPUT. The source gate and the attribute policy then check the full
   module (`RjLLVM/LLVM/CheckedModule.lean`). A source with undefined behaviour gets UNKNOWN
   `sourceUndefined`.
2. **Source side.** `srcAnalyze` is an analysis written in Lean. It reads the parsed IR
   definition and returns a small spec: the parameters, the output buffer, and the stored
   expression. `ew_kernel_source` is proved once for every kernel. It says that if
   `srcAnalyze` returns a spec, then each work-item halts with no undefined behaviour, and every
   order of the 32 work-items writes that expression to the output buffer.
3. **Machine side.** `tgtAnalyze` decodes the words and computes the value that each lane
   stores. `ew_kernel_ids` is proved once for every kernel. It says that if `tgtAnalyze`
   returns a result and each instruction fact holds, then the machine runs from a state that
   meets `AbiEntry` to the halt, writes that value to every lane's slot, and changes no other
   byte. The tactic `tgt_facts` proves the instruction facts from one Boolean check of the body
   (`RjLLVM/Gen/Target/Check.lean`), which the kernel evaluates.
4. **Join.** The source and machine expressions are compared in a normal form for 32-bit ring
   arithmetic (`RjLLVM/Gen/Ring.lean`). For example, the machine's `b + a + c` and the source's
   `a + b + c` have the same normal form. `ew_tv3_entry` joins steps 2 to 4.
5. **Level 1.** `AsmSyncEvidence.of_checks` lifts the result to refinement against the full
   module, termination of every run, and access permissions (`RjLLVM/Refinement/`).
6. **Level 2.** `timingOk` checks the waits of the decoded code against the timing table
   (`RjLLVM/Timing/`), and `ew_checked_async_at` proves the asynchronous machine safe, equal to
   the level 1 run when it finishes, and finishing under fair scheduling.

Steps 2 to 6 run inside the Lean kernel, through `decide` and `rfl` on the analysis results. So
a bug in an analysis or in the generator can only make the check fail (UNKNOWN). It cannot
produce a wrong VERIFIED.

The library names the coverage of a theorem TV1, TV2 or TV3. TV1 is one LLVM function against
one register region (`RjLLVM/TV1.lean`). TV2 is a region with memory, from an entry state to the
halt (`ew_kernel_ids`). TV3 is the whole kernel from the code object bytes (`ew_tv3`, frozen ELF
path). The instruction-sequence result of `rjtv` is TV2 for the whole sequence from the entry
assumption.

### The flow has no agentic or manual step

`rjtv prove` is deterministic. The generator writes Lean modules from fixed templates and from
the outputs of the compiled analyses. Then `lean` checks them. Nothing searches for a proof.
This makes it fit for an automatic verification process.

* If the source and the words are equal to a registry fixture, `rjtv` uses that fixture's
  certificate.
* Otherwise `rjtv` generates the certificate (`docs/certificates.md`, "Generated
  certificates").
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
`scripts/mk_fixture.sh fixtures/NAME [OPT_LEVEL]` (`LLC_FLAGS=-global-isel=1` for GlobalISel). It
runs `opt`, `llc`, `ld.lld` and `llvm-objdump`, and it records the versions and sha256 hashes in
`build.txt`.

## Check an LLVM AMDGPU pull request

Run the [verifier](scripts/verify_amdgpu.py) from a checkout with Python 3.9+, Git, elan and
network access. It fetches the LLVM test files and builds the imported Lean modules
from the same ISA and transitive arithmetic revisions as rjtv. It can run from stdin
without a local rjtv build. The output records both model revisions in `revisions.txt`.

```bash
python3 scripts/verify_amdgpu.py --pr 250368
```

For a fixed comparison, use `--base SHA --head SHA` with full LLVM commit IDs. The verifier
checks local properties of FileCheck expectations under `llvm/test/CodeGen/AMDGPU/`.
It compares changed instruction sequences or checks the new sequence against selected IR
operations, including bitfields and high products of signed or unsigned 24-bit inputs.
The extractor and operand mapping are trusted. The verifier reads expected output
without running `llc` or `opt`. It does not check whole functions.

Use `--abi-bin DIR` to probe selected AMDGPU ABI tests with trusted tools
built from the head revision. The verifier runs fixed commands on parsed inputs,
never the test's RUN commands. Tool provenance is trusted. Missing tools or
unexpected diagnostics leave the corresponding cases `UNKNOWN`. This mode
skips PR comment generation.

For wave shuffle InstCombine tests, pass `--opt-output DIR` with trusted
head IR at `DIR/<full SHA>/<test filename>.<RUN line>.txt`. The Wave32 XOR
checks compare the source lane of each i32 or float word under full EXEC.
They cover direct shuffles and guarded i32 byte addresses lowered to
PERMLANE16, PERMLANEX16, PERMLANE_XOR or DPP row XOR. This checks lane
routing only. Missing output leaves these cases `UNKNOWN`.

For incomplete LDS address or EXEC operand checks, pass `--llc-output DIR`.
Save the unfiltered stdout of the corresponding `llc` command at each revision
as `DIR/<full SHA>/<relative test path>.<RUN line>.txt`. Paths are relative to
`llvm/test/CodeGen/AMDGPU/` and line numbers start at one. For example, use
`DIR/<full SHA>/ds-large-offsets.ll.2.txt` for the RUN on line 2. The verifier
trusts the provenance of these files and skips PR comment generation in this
mode. Missing output leaves checks that depend on it `UNKNOWN`.

For `mir_cselect`, `mir_shift_add`, `mir_xcnt`, `mir_xcnt_values`, `mir_add_co`, `mir_add64`, `mir_lo256`,
`mir_cfs`, `mir_ordered`, `mir_wait`, `mir_clause`, `mir_round` and `mir_ovfl`,
`--llc-output` needs only the head revision. It checks the target triple and
compares every emitted instruction with the expectations after resolving
virtual register names. For allocation checks it also matches the emitted CPU
and wave size attributes to the RUN command. MODE checks require matching
bodies for every RUN, including both pass managers where present. For partial
GFX9 checks, the remaining instructions and operands must match the source.
Without this option the checks
use FileCheck expectations alone.

With `--llc-output`, the following checks match both revisions' target
directives and complete instruction sequences, including labels inside the
function and ALU delays. The proofs do not evaluate delay timing.

* `arithmetic_flow`, `division_flow`, `packed_scalar`, `lds_fma`, `bf16_insert`,
  `minmax_flow`, `scheduled` and `lds_pointer`
* `atomic_flow`, `cfs_flow`, `buffer_loop`, `av_load`, `prefetch`,
  `barrier_call` and `cluster_flow`
* `sgpr_rename`, `image_rename` and `shader_words`
* `async_flow`, `async_loop`, `bit_stores`, `branch_index`, `mqsad` and `select_loop`

These comparisons also preserve standalone annotations such as async stage
markers, inline assembly register constraints and lane spills at their positions
in the instruction stream. They compare printed `encoding:` bytes on each
instruction without independently decoding them. They ignore other trailing
comments and the function and entry block descriptions.

For assembly checks that track XCNT, Lean checks both instruction streams
independently with `safeXWait`. An early zero wait is allowed. A wait for
one remaining vector request still protects the newest address. Scalar
requests may capture out of order. Releasing an address does not make the
load result available. Async LDS transfers share the vector capture group
but use ASYNCCNT for completion. Neither LOADCNT(0) nor STORECNT(0)
releases these addresses. A global prefetch contributes only to XCNT.
It stays in the vector queue across all completion waits.
For `async_loop`, the check covers exit after one iteration and after one
taken backedge, carrying pending addresses and vector load results into the
second iteration. The extractor supplies the events and counter classes.

For kernel dataflow, buffer loops and scalar renames, Lean checks reads and
overwrites of pending vector results with `safeLoadWait`. The extractor
records physical register words before normalization, including both halves
of dual instructions. In kernel dataflow checks, a partial LOADCNT wait
retains the newest requested number of global, buffer or typed buffer
tuples in each class, assuming in-order completion within that class.
Raw and formatted buffer loads are tracked separately because GFX13
allows them to complete out of order relative to each other.
Async transfers to LDS do not advance these queues. A flat B32 or B128 load
requires both LOADCNT and DSCNT to reach zero after issue, either
separately or in a combined wait. For single-component CFS image
operations, the load result needs LOADCNT(0) and all four gather words
need SAMPLECNT(0). For DS loads and returning DS atomics, Lean checks
reads and overwrites with `safeDsWait` alongside any XCNT obligations.
This assumes one ordered DSCNT token per result tuple.

The `kind` column identifies the property proved. Each check has a limited scope.

* `abi_roundtrip` isolates each GFX900 function's private segment size and
  optional occupancy. The extractor checks the assembly from `llvm-mc` and
  reads the corresponding object bytes with `llvm-readobj`. Lean checks
  the occupancy tag, length and little-endian value, or absence of the
  field for legacy inputs. This excludes relocations and other attributes.
* `abi_records` assembles the GFX900 function records together. Lean checks
  the full sequence of tags, lengths and payload bytes in `.amdgpu.info`.
  The extractor checks symbol relocations and the shared type ID string
  table against the directives. This excludes linking and runtime occupancy.
* `abi_range` checks `llvm-mc` diagnostics for isolated GFX900 occupancy
  directives. Lean checks the full signed literal against [1, 10] before
  any narrowing to the 32-bit object field.
* `abi_flag` checks individual `amdgpu_abi_waves_per_eu` modules with
  `llvm-as`. Lean checks the observed outcome against the Error merge and
  constant i32 requirements. The IR flag does not impose an occupancy range.
* `mir_descriptor` uses saved GFX1201 MIR after `si-fix-sgpr-copies`.
  It compares all four descriptor words and the offset against per-lane
  source values. Entry broadcasts require a direct scalar use and assume
  that input is uniform. Within a waterfall it proves the representative
  passes the comparisons and every selected lane gets its own operands.
  It checks the EXEC update shape, excluding loop termination and memory.
* `uniform_buffer` requires saved GFX802 assembly. It checks the signed
  index times the 64-bit stride, the carry into the upper address word,
  the 48-bit descriptor base, flags and vector byte offset. It assumes
  the HSA argument layout and a uniform table load across active lanes.
  It excludes memory ordering, aliasing and the loaded data.
* `tensor` requires saved head assembly for the GFX1250 tensor copy tests.
  It tracks kernarg offsets, VMEM addresses, descriptor copies, lane reads
  feeding word 2 and each explicit tensor operand. It checks the output
  base, scaled work-item index and data for the initial store and the
  mixed-use XOR store. For a full multicast mask, it checks that
  workgroup 15 receives mask zero and the others receive 0x7fff, given the
  four-bit workgroup ID from IB_STS2. Other masks must remain unchanged.
  It requires zero KMCNT and LOADCNT waits before using or overwriting
  pending load results. It assumes the HSA argument layout and the same
  VMEM result in the first and current active lanes. It does not establish
  uniformity, multicast delivery, memory ordering or store visibility.
* `av_load` checks GFX1250 and GFX1310 scalar address pairs and four words
  broadcast after a global 128-bit load. GFX1250 must wait for XCNT before
  overwriting either address word. The model assumes identical address-add
  results for identical inputs and shared first-active-lane data. It excludes
  memory behavior, earlier loop execution and the return ABI.
* `prefetch` compares GFX1250 pointer words read from the first active lane
  and checks data prefetch followed by a scalar load in GFX1250 and GFX13
  shaders. It requires XCNT before reusing GFX1250 address words and assumes
  shared load and first-lane results. It excludes cache behavior and timing.
* `buffer_loop` compares GFX1250 buffer load inputs, the accumulated mask and
  EXEC at entry and at an arbitrary step with a shared incoming mask.
  It checks address capture and rejects reads or overwrites of
  pending index and descriptor words before KMCNT(0). For loads inside
  the loop, the extractor checks that the load, packing, dependent flat
  load and mask update preserve the next iteration's address operands.
  It assumes shared results for identical loads and comparisons and
  excludes termination, memory ordering and hardware timing.
* `image_rename` compares single-block GFX13 indexed image sequences for
  an initially active lane. It checks the WQM save and restore when present,
  reads dual moves in parallel, compares coordinate and index inputs, and
  requires zero initialization of every TFE destination. It derives the
  tuple width from the component mask, counting four values for gather
  and MSAA, packing D16 pairs before adding the TFE word. Lean checks
  that each leading output VGPR receives the corresponding image result.
  A separate status store must use the final TFE word and the same address
  in both versions. It assumes shared image and packing results for equal
  inputs and excludes helper lanes, memory timing and the ABI.
* `atomic_flow` checks GFX13 kernel scalar inputs along the fallthrough
  path, including saved EXEC masks and one visit to a compare-exchange loop.
  It also tracks GFX1250 FP64 buffer atomic descriptor and offset words
  until XCNT or load completion, and compares the result store address.
  Buffer atomic return words are protected from reads and overwrites until
  LOADCNT(0), including the low word of a compare-exchange pair.
  It follows copies, lane reads and kernarg loads from the original s[4:5].
  A Lean lemma allows an arbitrary high addend when only the low MAD result
  is stored and the high result and carry are discarded. The check assumes
  invariant kernargs and shared results for matched operations. It excludes
  other paths, subsequent iterations, atomic semantics and memory timing.
* `cfs_flow` checks the GFX13 buffer, image and global atomic cache fill
  sizes against the intrinsic cache policy or `!amdgpu.cfs` metadata.
  It compares scalar operands under the same fallthrough assumptions as
  `atomic_flow` and protects global atomic returns until LOADCNT(0).
  This excludes cache behavior and memory ordering.
* `bf16_insert` compares GFX1250 scalar inputs, half selections and
  dynamic insertion masks. It checks for overwrites of pending kernarg
  and global load addresses. It assumes invariant kernargs and shared
  results for matched operations, excluding IR index semantics and timing.
* `minmax_flow` checks scalar operands in GFX1250 integer and floating-point
  min/max kernels. It tracks descriptor copies, comparison masks and global
  load addresses across XCNT waits. Independent unsigned minima can move
  when SCC is unused. This assumes invariant kernargs and equal results
  for identical operations. It excludes FP semantics and hardware timing.
* `sgpr_rename` checks the scalar words read by matched GFX13 permlane kernels
  and GFX1250 kernels with constant vector loads (up to 512 bits per load)
  or sums of absolute differences. The latter include explicit carry masks
  from vector subtraction. For GFX1250 pixel shaders with indexed scalar
  loads, the check follows base and index words through the final VGPR moves
  before the epilog. Implicit SCC dependencies rely on the same
  instructions executing in the same order.
  Each address is read before updating the load destination, even when they
  overlap. For `s_bfe_i64` with field `0x10000`, a Lean lemma shows that
  only the low word affects the result and SCC. Vector operands, opcodes
  and store layout must match. The model assumes shared instruction results.
  A load destination cannot be read or overwritten before KMCNT(0) for
  scalar loads or LOADCNT(0) for global loads, even after XCNT(0).
  On XCNT-enabled GFX1250 runs, Lean checks immediate scalar writes against
  pending load, store and prefetch addresses. This excludes asynchronous
  writeback timing and allocation legality.
* `mir_xcnt` checks GFX1250 scalar address waits with XNACK. For a sequence
  of scalar loads or a buffer store, it tracks pending address, descriptor and
  offset words across writes and a single successor. It requires `S_WAIT_XCNT 0`
  immediately before each conflicting definition and rejects redundant waits
  in the ISA model. A zero wait entails source capture in AsyncMode. The check
  excludes mixed pipelines, other counters and hardware timing.
* `mir_xcnt_values` compares input words before and after register allocation,
  including load addresses, buffer store data and implicit uses at program
  exit. The extractor checks that physical reads before local definitions
  have live-ins in each block, including the branch successor.
  It assumes shared instruction results (including undefined values),
  the same active lanes and completed loads. This excludes hardware timing.
* `loop_align` checks the GFX950 loop back edge and its alignment metadata.
  For each possible word offset it verifies that the eight-byte multiply
  fits a 32-byte fetch window and that explicit 64- or 128-byte requests
  are honored. With `--llc-output` it checks the full head assembly.
  This assumes standard `.p2align` semantics and excludes object layout.
* `monitor_scope` checks GFX1250 workgroup acquire and seq_cst global
  monitor loads. Only the scope may change. Lean checks SCOPE_SE and
  completion before the store reads the result tuple. Supplied assembly
  must match both revisions. This excludes address calculation, hardware
  cache behavior and memory ordering.
* `zero_wait` checks GFX1200 pixel shader waits with zero thresholds,
  including paired load or store and DS waits. For a valid counter snapshot,
  Lean proves readiness exactly when the requested counters are zero.
  This assumes the opcode-to-counter mapping and excludes hardware timing.
* `bvh_wait` requires deletion of exactly one zero BVHCNT wait on
  GFX1310 with all other checked instructions unchanged, including delays.
  For `V_PERM_PK16` MIR it also checks the entry waits and both instructions
  against the input block. For encoded GFX13 checks the extractor counts
  the listed bytes and checks both function lengths. It trusts the encoding
  of the retained instructions. Lean proves the wait is satisfied for any
  valid counter state with BVHCNT zero. This assumes no outstanding BVH
  work on this target. It does not establish instruction legality or timing.
* `cfs_rmw` checks GFX1310 monotonic global integer adds, flat floating
  adds and agent-scope seq_cst buffer floating adds. Lean checks fill size,
  scope bits and the return hint on the atomic instruction. For expanded
  adds the extractor requires the policy on compare-and-swap and checks
  the subsequent wait. This excludes arithmetic, retries and memory ordering.
* `cfs_intrinsic` checks GFX1310 buffer loads and atomic adds, image loads
  and gathers, and async loads to LDS. Lean checks the fill field and
  return hint against the intrinsic policy or async load metadata. Each
  selector run is matched to its own supplied assembly. This excludes
  addresses, values, waits and memory ordering.
* `cfs_pair` checks GFX1310 flat, global, scratch and buffer i32 copies,
  including monotonic atomic pairs outside scratch, and single-component
  1D image copies using a shared resource descriptor. Lean checks the two
  fill sizes independently. The extractor checks the load wait, the stored
  register and any supplied assembly. This excludes address calculation,
  cache behavior and memory ordering.
* `global_cfs` checks GFX1310 volatile i32 loads and stores and agent-scope
  acquire or seq_cst loads and acquire atomic adds. Lean checks the fill
  size, scope and return hint against the IR. The extractor checks adjacent
  waits and invalidation and compares the full kernel with supplied
  assembly. This excludes addresses, values, cache behavior and memory ordering.
* `mir_cfs` checks GFX1310 volatile global-to-LDS DMA. It requires matching
  fill flags on both memory operands, unchanged addresses and the expected
  XCNT, SAMPLECNT and LOADCNT waits. Lean checks the full policy immediate
  including system scope. Cache behavior and wait sufficiency are excluded.
* `lds_shift` checks GFX950 LDS writes under both selectors. Lean compares
  the computed byte offset with four times the X workitem ID, assuming
  a zero LDS base and the ID in the low ten bits of v0. The extractor checks
  the HSA argument load, wait and store operands. Access validity is excluded.
* `bit_select` checks GFX942 and GFX1100 single-bit tests on two i32
  elements. For defined VGPR arguments it compares both returned words or
  their XOR to the IR select. With `--llc-output` it checks the full head
  assembly. Scheduling and poison semantics are excluded.
* `scalar_bit_select` checks the uniform kernel form on both targets,
  including the HSA argument loads, the signed scalar extracts and the
  XOR word sent to the store. It assumes defined inputs and valid memory
  and excludes scheduling. Saved head assembly is checked when supplied.
* `select_vector` compares a GFX1250 IR vector select with the four scalar
  words passed to inline assembly for an arbitrary loop index. It assumes
  defined inputs and the kernel argument mapping. With `--llc-output` the
  head assembly must also match the checks, including the inline use.
  Loop termination and scheduling are excluded.
* `mir_cselect` follows GFX1250 scalar selects through the implicit end use.
  Lean proves that selecting the first source for every SCC input requires
  and suffices for equal 32- or 64-bit values. The extractor checks register
  copies, immediate moves and the retained select for distinct immediates.
  Encoding and register allocation are excluded.
* `mir_shift_add` checks GFX950 operand folds through the epilog use.
  Lean compares the active-lane `V_LSHL_ADD_U32` and `V_LSHLREV_B32`
  results for any count and proves the addend must be zero. This excludes
  instruction encoding and scheduling.
* `mir_add_co` checks the availability of the selected `V_ADD_CO_U32` encoding
  after operand folding. The model permits e32 on GFX9 and e64 on GFX9–13.
  It excludes operand constraints, carry arithmetic and relocation handling.
* `mir_add64` follows the low carry through `V_ADDC_U32_e64`, the two
  `REG_SEQUENCE` halves and the returned VGPR pair. Lean proves the sum modulo
  2^64 for an active lane, assuming the same resolved global address before
  and after folding. Relocation handling is outside the check.
* `mir_lo256` checks a spill-free GFX1250 copy chain with eight simultaneously
  live 32-register tuples and one result restricted to v0–v255. The tuples
  must be disjoint, avoid the result and fit within v0–v511, with at least
  one starting above v255. Lean models the copies and addition for an active
  lane and checks all 256 live words and the final 32-bit sum. The 512-word
  limit is specific to the allocation check. It excludes spill costs and
  allocator heuristics.
* `wmma_scale` needs both revisions' llc output for the ordinary GFX1250
  run and all three assertions-enabled register allocation runs (including
  stderr). Lean validates physical scale VGPRs with the gfx1250 decoder
  predicate, which restricts them to v0–v255. For both revisions Lean
  compares the multiset of scale operand pairs against the IR, distinguishing
  immediate zero, the literal 0x7f7f7f7f and the low word of a TR8 load.
  Each TR8 scale includes its constant LDS byte address. The extractor
  follows address and scale definitions through dual moves in assembly
  and register copies in the final rewrite dump. It checks EXEC restoration
  around masked LDS flushes and discards the partially written VGPR.
  In ordinary assembly, the ISA model checks both reads and overwrites
  of pending TR8 and DS swizzle results. This uses the same partial wait
  rule as `lds_fma`, assuming ordered completion and one DS token per
  result group. The allocation logs precede wait insertion. The checks allow scheduling changes and do not identify
  individual calls or verify LDS contents. The extractor records contiguous
  groups. The ISA predicate checks the 8-word destination, each 16-word
  matrix input and early-clobber separation from all inputs. Both allocation
  checks pass a 512-word test limit to the ISA model. The gfx1250 model
  supports up to 1024 addressable VGPRs with bank selection.
  The extractor checks the reported zero scratch size and occupancy of one
  in assembly, and whether local reassignment candidates appear in the final
  three runs. It does not prove allocator decisions or hardware occupancy.
* `mir_ordered` checks GFX125x DS and global load dependencies assuming
  same-pipeline completion order and ordered wide XDL writes. For the
  supported integer and compare operations Lean uses the core pipe on
  GFX1250/1250s, DP on GFX1251 and no same-pipe guarantee on the generic
  target. Dual adds contribute one event with both destinations. F64
  WMMA requires GFX1251 and contributes a DP event. It checks
  both paths of supported joins and requires loop bodies to preserve
  the relevant register dependencies. It checks explicit wait positions
  and thresholds even for independent DS stores. For GFX12 and GFX1250
  self-loops it checks the entry and backedge separately, including
  preservation of VM_VSRC and SA_SDST fields in merged waits. For immediate moves
  around VMEM accesses it checks XCNT and VM_VSRC waits before overwriting
  address or data operands and VA_VDST before consuming the move result.
  These checks cover MIR expectations, excluding hardware timing, memory
  ordering and general CFGs. Lean derives pipeline order and tuple widths
  from the opcodes in each access window. When a bound needs a second
  matrix-scale decrement, it checks that the stronger ordering assumption
  suffices and that the ordinary bound is insufficient.
  This includes `VA_VDST(2)` with that successor alone and `VA_VDST(3)`
  with another ordered successor. These rows stay `UNKNOWN` because the
  counter model cannot establish hardware ordering.
* `mir_wait` checks the placement of GFX12 `VA_VDST(0)` immediately before a
  global load or store with a read-after-write, write-after-read or write-after-write
  conflict with inline assembly in expert scheduling mode. It checks absence for
  independent accesses, VALU consumers and runs without expert mode. The model
  trusts the declared operands, treats the asm as opaque and excludes completion
  timing, other counters and general scheduling.
* `mir_clause` checks that flattening GFX12 hard clauses preserves the sequence
  of scratch stores and NOPs. Each encoded length plus one must equal the
  instruction count and fit the configured limit. Scheduling and memory effects
  are outside the proof.
* `mir_exec_output` compares the final EXEC mask against the single-block input
  MIR for a shared predicate. It requires matching compare operands and removal
  of only the EXEC save before the final CMPX. Both revisions must identify
  GFX1030 and attach the Wave64 attribute to each function.
* With `--llc-output`, the GFX950 SelectionDAG and GlobalISel transpose
  read checks require both assemblies and trace addresses from a shared
  input `v0`, including byte offsets omitted from the base computation.
  `lds_output` compares reads in order. Reordered reads use `lds` and compare
  address multisets. Both exclude read values, timing and memory validity.
  For packed i16 XOR kernels, `lds_reduction` also checks the LGKM wait
  before use and compares both words written by the global store. It assumes
  the same output pointer and stable transpose results for matching addresses
  across the wave. It does not model the transpose itself or interference.
* With `--llc-output`, pixel shaders, half-returning BITOP3 tests and
  changed arithmetic slices such as packed i16 OR/XOR reductions require
  the full instruction sequence including delays. Supported targets include
  GFX900, GFX906, GFX942, GFX950, GFX1010, GFX1100, GFX1200 and GFX1250.
  Supported runs use `-global-isel`, `-global-isel=0`, `-global-isel=1`
  or `-O0`, including bare triples ending in `--`, real-true16 toggles and
  `-amdgpu-enable-delay-alu=0`.
  Added functions use the head output. Changed functions require both
  revisions. The proof covers the selected result words and assumes the
  input register layout.
* For added i32 and i64 BFE tests, `--llc-output` checks the full head
  assembly on GFX600 AMD PAL and bare GFX600 and GFX802 targets. A partial
  function check may omit the standard entry wait and return. Both must
  still appear in the output. The proof covers result words only.
* `bfe_width` checks a width-32 witness against both GFX6 FileCheck sequences.
  With `--llc-output`, both revisions must match the full kernel instructions
  and declare GFX600 in both AMD PAL target directives.
  A `MISMATCH` requires both store words to agree and differ from the intrinsic
  under InstCombine's masked-width rule. Kernel argument layout and completed
  loads are assumed. This witness does not establish a new regression.
* `fp64_signs` requires both GFX1251 assembly outputs when base checks are
  unordered. The head must match a complete, ordered instruction sequence.
  It tracks the source and XOR mask of all 64 stored words for one work item,
  assuming in-order global loads and no interference. Lean checks partial
  LOADCNT waits on both instruction streams with `safeLoadWait`, along with sign-bit
  toggles and offsets, excluding floating-point exceptions and NaN behavior.
* `field` compares the result and SCC for a one-bit BFE replacement.
* `load` compares packed words given the same completed 16-bit reads. Addresses, waits
  and memory ordering are outside the proof.
* `dataflow` compares explicit consumer inputs and store data across register
  renamings given matching completed reads. Byte conversions and packed maxima
  use shared functions. Implicit uses, readiness and memory effects are excluded.
* When a GFX900 AMDHSA test splits one llc RUN into SelectionDAG and
  GlobalISel, `--llc-output` uses the original RUN line for the base file
  and each selector's own line for the head file. Changed slices require
  the full emitted instruction sequence to match each applicable check.
* `mulhi_lds` checks the GFX6 LDS address and the nonnegative base bound.
  With `--llc-output`, the head function must match the GFX600 SelectionDAG
  checks including the load wait and return. Read values are out of scope.
* `mir_mulhi` and `mir_minmax` check the listed GlobalISel value tracking
  facts. With `--llc-output`, save the head RUN's combined stdout and stderr
  before FileCheck. The verifier matches the input MIR and all printed facts
  for each changed function.
* `mir_half` checks the defined result bits of GFX8 half conversions.
  With `--llc-output` it requires the head MIR from the GFX8 legalizer RUN,
  matching each virtual register definition and use. The unchanged GFX6
  expectations are outside the proof.
* `mir_field` compares generic bitfield results with MIR checks. It requires
  a nonempty field within the source width. Dynamic offsets carry an explicit
  bound. For out-of-range constant inputs, Lean checks the violated
  precondition, the expected offset modulo the source size and whether
  the resulting field fits. A folded low-bit mask must match the unsigned
  field width. These diagnostics stay `UNKNOWN` for equivalence.
  Target intrinsic count masks do not apply to generic MIR. With
  `--llc-output`, each post-legalizer combiner RUN needs matching head MIR,
  including for the out-of-range diagnostics.
* `offset` compares byte offsets for a common descriptor and selected lane on the listed
  path. The IR arithmetic wraps at 32 bits. The final instruction immediate is added
  without wrapping. Any required IR `nuw` hypotheses appear in the theorem. The check
  excludes access validity and the legality of merging loads.
* `atomic_vote` checks the store mask for two true votes around a buffer
  atomic add. Lean checks the SCC branch and the store mask, including
  the single-vote lowering. For the constant add of five, the extractor also
  checks the count, rank, election and broadcast instructions through the store.
  Modeling BCNT as population and MBCNT as separate low and high prefix counts,
  Lean proves that rank zero selects the first active lane and that the wave
  delta and each active lane's stored word agree with serialized lane order.
  For both combined paths, Lean derives the election mask from the U32
  comparison with zero. CMPX and CMP followed by AND_SAVEEXEC select
  the same first active lane on nonempty EXEC. Lean uses that mask
  to check EXEC restoration and proves that the election mask is empty
  exactly when the input EXEC is empty. Given the prior word at the
  elected lane, the pinned `readFirstLane` model returns it regardless
  of the other lanes' contents.
  This assumes a shared atomic address and a returning atomic add.
  For varying addends combined by DPP, the extractor checks the complete
  instruction sequence apart from delays and NOPs. Lean proves that
  OR_SAVEEXEC enables all lanes and saves the original mask. CNDMASK
  uses that mask to zero inactive inputs regardless of the previous
  destination words. Lean tracks ordered lists of input lanes through
  the four row shifts and cross-row broadcasts.
  It checks the total and each exclusive prefix for both the whole-wave shift
  and the row shift with boundary repairs. The pinned CNDMASK and wrapping
  add models give the same total and per-lane old words as a serial fold
  over active lanes in ascending order. Lean checks the four row-shift
  adds against `Dpp.dpp16Source` for every lane of a fully enabled
  32-lane half, including zero fill at row boundaries. Cross-row
  broadcasts use the ISA DPP plan, PERMLANEX16 selectors and the
  READLANE model. Lean checks the final DPP move from a zero destination
  using lane tags, including READLANE and WRITELANE repairs at lanes
  16, 32 and 48 where present.
  On the uncombined GFX6 path, given each lane's atomic return word,
  Lean checks that the single vote guards exactly the source lanes and
  that v0 carries their returned words while inactive lanes retain their inputs.
  All paths require a zero-count wait
  before the first use of the atomic result, including the direct store on
  GFX6. Python checks wait placement against the target sequence.
  Memory ordering, the final contents
  of the output buffer and scheduling are outside these proofs.
  With `--llc-output`, supply head assembly.
* `mir_vote` checks the GFX803 vote input and result after register bank legalization.
  Lean proves that each active lane sees the OR of the active predicates
  in its aligned group of four lanes.
  For vector inputs, Lean derives VCC from the two U32 words in each lane.
  For scalar inputs, it checks truncation and U32 inequality separately.
  The legalized comparison uses bit zero for the predicate and permits
  arbitrary upper bits. The SCC copy models a broadcast to active lanes.
  With `--llc-output`, supply the head MIR.
* `wqm_vote` checks Wave32 and Wave64 pixel shader votes against the head IR.
  Lean proves that each lane reads only the four active-masked predicates in
  its aligned quad. It derives U32 equality and inequality masks from the
  lane inputs using the pinned lane comparison and integer predicate model.
  For straight-line votes, including nested votes and SCC selects,
  it checks the exact 0.0 or 1.0 return word on each active lane.
  For conditional votes it checks the participating lanes in each arm and
  the restored EXEC. It checks each active lane's merged word, including
  the value retained on a bypass path or selected by the other arm.
  When a multiply follows the merge, the proof stops at its input.
  For `kill` it checks surviving lanes and the SCC branch on an empty wave.
  On the return path it proves that the masked move writes positive zero
  to each surviving lane and leaves all other words of v0 unchanged.
  For a vote on a merged predicate it derives the phi mask from each lane's
  integer input and shared, defined conversion result. Lean checks that
  testing the low bit of their OR for one selects the complement of the
  IR's zero test before reconvergence. It also checks which survivors
  enter the atomic swap branch and the EXEC mask at the epilogue. The test
  uses a poison pointer. Address validity, memory effects and exports are
  outside the proof.
  With `--llc-output`, supply the head assembly for each RUN.
  Scheduling and floating-point arithmetic are outside the proof.
* `ballot` checks the Wave32 mask at a zero branch given shared comparison predicates.
  For `liveness`, Python extracts explicit SGPR reads before overwrite or exit from
  the listed instructions on both branch paths. Lean checks that the EXEC save
  preserves those bits. `mir_exec` compares EXEC and any retained, unmodified
  saved mask for a shared predicate. Both checks use the ISA active-lane
  mask and observe only the wave width. The MIR proof distinguishes
  AND_SAVEEXEC from a copy followed by AND. It rejects later reads of a removed
  predicate or AND result. With `--llc-output`, each RUN needs head MIR with the
  matching target, wave size and complete body, including successor blocks.
  This excludes other flags and unlisted register uses.
* `wave` proves the net change and any returned old values for serialized atomic
  decrements in active lane order. It assumes a common address, correct active
  count, prefix rank, election and broadcast. Concurrent interference and
  memory-model refinement are outside the proof.
* `mode` compares MODE bits 3:2 given round-to-nearest-even at entry.
  `mir_round` checks preservation across a denormal write or checks rounding
  and overflow at the listed consumers. In a self-loop the checked window
  must select RNE at F64 and RTZ at F16 interpolation for any incoming MODE,
  including the value carried around the back edge. These and the overflow traces use
  `RjIsa.Machine.Mode` for successful SETREG writes and VFP field reads.
  Register access permissions and FP results are outside these checks.
* `bf16` checks
  lane routing and packing given shared converted values. `fma_inputs` compares
  four operand triples before packed FMA.
* `low16` checks the low 16 bits of a BITOP3 replacement. `lds` compares multisets
  of read addresses relative to a shared base. This excludes the order, values and
  uses of the reads.
* `fdot2` proves that the GFX950 and GFX11 exact FP16 DOT2 models never
  produce a signaling FP32 NaN, for arbitrary factors and accumulator. With
  denormals preserved, removing `max(x, x)` on this result preserves its bits
  and those of the subsequent minimum with `max(y, y)` under every modeled
  FP32 selection rule, including both legacy NaN choices. The verifier checks
  the contracted input shape and the accumulator and consumer registers in the
  canonicalize and minnum cases. It does not prove contraction legality, minnum
  semantics, exceptions or hardware behavior. GFX906 remains unknown.
* `clamp` checks selection and reuse assuming the same clamp and addition on both
  sides, including their behavior on NaNs, signed zeros and denormals.
* `fp8_inf` checks both infinity selections in GFX1250 software FP8 and
  BF8 conversions and GFX1310 strict software expansion against saturated
  OCP conversion. For the GFX1250 call it checks the zero-extended argument
  at the call site, assuming GOT resolution. Around a multiply it checks
  each conversion separately, treating the product as a fresh input.
  Callee behavior, multiplication semantics and strict FP
  exceptions are outside the proof. On the same software paths,
  `fp8_nan` checks the class of the byte selected for any quiet NaN
  and, for BF8, any signaling NaN. E4M3FN has no signaling encoding.
  The checks exclude NaN sign and payload. In particular, selecting
  BF8 `0x7e` preserves the quiet class but quiets signaling inputs.
  `fp8_zero` checks that both signed zeros retain the input sign
  through the zero, infinity and NaN selections and result packing.
  `bf8_constant` checks
  GFX900 return bytes for positive infinity or a packed positive/negative
  pair with the IR saturation flag. These checks exclude finite rounding.
  With `--llc-output`, these checks use the emitted head instructions in place of
  FileCheck expectations. The output must have exactly one matching target
  directive, `.amd_amdgpu_isa` for bare triples or `.amdgcn_target` for HSA.
  A proved disagreement is reported as `MISMATCH`.
* `fp8` checks the GFX13 saturation mode bracket and packed result bytes.
  Lean widens half inputs with `Half.f16ToF32` and compares saturated OCP
  round-to-nearest-even with `Narrow.narrowFp8` controlled by MODE bit 23.
  This assumes the hardware implements that policy. For BF8, `bf8_snan`
  separately checks a signaling NaN in the low lane. The OCP model
  returns quiet NaN `0x7f` for f16 `0x7c01` and f32 `0x7f800001`.
  Hardware preservation remains `UNKNOWN` even if the pack proof passes.
  `fp8_product` follows
  both return bytes through the low-16 mask, unsigned conversion, multiply
  and second FP8 pack. It assumes a common FP32 multiply for equal operands.
  `fp8_argument` checks the zero-extended argument in v0 at the call and
  the callee's GOT load and wait. It assumes GOT resolution and excludes
  callee behavior. `ovfl` and `mir_ovfl` check MODE bit 23 at selected instructions,
  excluding data results.
  With `--llc-output`, GFX1310 `fp8`, `fp8_product`, `fp8_argument` and
  `ovfl` require the full head
  instruction sequence to match contiguous checks, including ALU delays.
  The same target directive checks apply here.
  These checks assume a clear bit at entry. Calls may leave either value. MIR
  checks omit the return requirement for explicit mode writes and kernel exits.
  For an explicit set followed by a builtin and a saturating conversion,
  `MISMATCH` identifies a changed bit at the builtin. LLVM marks this mix
  unsupported, so the observation alone does not establish a compiler bug.
* `contract` compares exact sums for contracted legacy FMA and MAD. `magnitude`
  compares absolute products and any following subtraction. Both assume normal
  inputs and exclude rounding, flushing and exceptional values.

The printed directory contains `results.tsv` by function and RUN line (zero for
MIR checks grouped by function and for file diagnostics), `slices.diff`,
`Check.lean` and `revisions.txt`. Only `PROVED` counts. `NATIVE` requires additional native
evaluation assumptions and `UNKNOWN` includes unsupported files or unproved goals. Exit 0
requires at least one case and every reported row proved. With at least one proof and a
committed verifier, the tool writes a local [PR comment](docs/PR-comment-template.md) with
pinned reproduction commands. It never posts to GitHub.

## Dependencies

Both rjtv and the standalone PR verifier use the same dependency chain.

```text
lean-rj-llvm-tv ──► lean-rj-isa ──► lean-rj-arith
       └─────────► lean-nano-llvm (rjtv only)
```

For subsequent changes, put each rule in its owning repository once.

* **lean-rj-arith** defines reusable bit-vector and floating-point operations, including
  rounding, saturation and special values.
* **lean-rj-isa** defines AMDGPU instruction behavior, register effects, encoding
  restrictions, pipelines and wait rules. Record the source of each rule and expose
  unconfirmed hardware assumptions as hypotheses.
* **lean-rj-llvm-tv** extracts LLVM IR, MIR, FileCheck and compiler output, maps LLVM
  operands and opcodes, analyzes control flow and register allocation, and proves
  properties of the extracted program. Keep instruction semantics out of Python.
  Unresolved assumptions must leave the affected result `UNKNOWN`.
  [lean-gmir](https://github.com/lialan/lean-gmir) handles generic Machine IR rewrites
  separately and can reuse the same ISA rules.

Land and test a shared rule upstream first. Update the Lake pin and manifest, the
certificate model and the standalone script together, then replay positive and
negative cases and remove the superseded local rule. CI runs `scripts/check_deps.sh`
to reject divergent model pins.

| Dependency | Revision | Role |
|---|---|---|
| Lean 4 | `leanprover/lean4:v4.36.0` (`lean-toolchain`) | prover and kernel; install with [elan](https://github.com/leanprover/elan) |
| [lialan/lean-rj-isa](https://github.com/lialan/lean-rj-isa) | `3a76af10706c` | gfx1250 decoder, machine model and its asynchronous mode, memory lifting, the generic per-lane lifting in `RjIsa/Logic/Cdna5/Lift/`, and (frozen) the ELF loader |
| [lialan/lean-rj-arith](https://github.com/lialan/lean-rj-arith) | `afb4a5be4ae5` | arithmetic library, through lean-rj-isa (one copy) |
| lean-nano-llvm | `67c0badcc046`, branch `vendor/lean-nano-llvm-fork` of this repository | LLVM IR parser and semantics; port of [arco-compilers/lean-nano-llvm](https://github.com/arco-compilers/lean-nano-llvm) `ae86a936` from Lean v4.28 to v4.36, plus the work-item intrinsics, the prefetch intrinsics and the AMDGPU raw buffer intrinsics (`docs/port.md`) |
| rocjitsu | `e74d2436` | reference semantics that lean-rj-isa follows; not a build dependency |

Lake uses `git@github.com:` URLs. To build the public dependencies without SSH credentials,
use a command-scoped HTTPS rewrite.

```sh
GIT_CONFIG_COUNT=1 GIT_CONFIG_KEY_0=url.https://github.com/.insteadOf \
  GIT_CONFIG_VALUE_0=git@github.com: lake build
```

These tools are trusted components or used only to make fixtures and run differential tests:
* the pinned `llvm-mc` (`scripts/llvm-mc.pin`) for `rjtv --asm` (trusted, recorded in
  `result.json`);
* LLVM `opt`, `llc` and `llvm-objdump` with gfx1250 support (the commit is in each fixture's
  `build.txt`);
* `ld.lld`;
* Python 3.

## Repository layout

| Path | Content |
|---|---|
| `RjLLVM/` | proof library: contracts, outcomes, LLVM-side kernels, ISA-side runs, refinement, timing |
| `RjLLVM/Gen/` | the generic flow: `Source/` (`srcAnalyze`), `Target/` (`tgtAnalyze`), `Entry.lean` (`AbiEntry`), `CFG/` (control flow), `Ring.lean`, `TV3.lean` |
| `RjLLVM/Refinement/` | `StrictAsm`, the level 1 and level 2 evidence, the full module, access log |
| `RjLLVM/Timing/` | timing table, scoreboard check, asynchronous machine, projection from lean-rj-isa's mode |
| `RjLLVMElf` (library) | frozen ELF path: code objects, launch, `StrictTV3` certificates |
| `RjLLVMCli/` | `rjtv`: prove, replay, revalidate, contract, gen, scan, registry, verdict rules |
| `RjLLVMDiff/` | `rjdiff`: concrete differential tests between source and target |
| `RjLLVMLint/` | `tvlint`: axiom, `sorry`, `unsafe` and FFI checks |
| `RjLLVMTest/` | unit tests and negative examples |
| `fixtures/` | IR, assembly, code objects, disassembly and `build.txt` for each kernel |
| `contracts/` | the contracts of the registry fixtures |
| `scripts/` | generators, fixture builder, coverage corpus, mutation and regression tests, metrics |
| `docs/` | `support.md` (trust boundary, supported forms, assumptions), `certificates.md` (`rjtv`, `StrictAsm`, profiles), `timing.md` (timing rules), `matrix.md` (regression matrix), `release.md` (release gate record), `regression.md` (`rjdiff`, mutants), `port.md` (lean-nano-llvm port) |

## Tests and CI

```sh
python3 -I scripts/test_verify_amdgpu.py  # requires the built lean-rj-arith dependency
lake exe tvlint                 # lint every theorem of the library
bash scripts/test_rjtv.sh       # rjtv: VERIFIED, INVALID INPUT and UNKNOWN cases, replay
bash scripts/test_regress.sh    # rjdiff and code mutants: each mutant must not give VERIFIED
bash scripts/test_timing.sh     # wait mutants: each must be rejected by the expected rule
bash scripts/matrix.sh          # every fixture x two levels: prove, replay --strict (docs/matrix.md)
python3 scripts/metrics.py --out build/metrics.json   # all of the above, with time and memory
```

To skip the Lean proof runs, set `RJTV_TEST_NO_PROOF=1`, `RJTV_REGRESS_NO_PROOF=1` and
`RJTV_MATRIX_NO_PROOF=1`.

CI (`.github/workflows/ci.yml`) has two jobs:
* `full` runs on the self-hosted runner that the repository variable `RJTV_FULL_RUNNER` names.
  The job runs the upstream tests and linters, the library build, every proof, the test suites,
  `tvlint`, and the regression matrix (`scripts/matrix.sh`, `RJTV_MATRIX_JOBS` cases at a time).
  The library is built with `scripts/build_tiered.sh`, which sets the parallelism of each module
  group by its memory. The frozen ELF library is not built.
* `light` is a fallback on a GitHub-hosted runner, for when `RJTV_FULL_RUNNER` is not set. It
  runs no proofs.
