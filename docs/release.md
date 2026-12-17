# Release record

## Claim version 5 local validation

The 2026-12-15 local run used Lean 4.36.0 on
`96e48a4d05456f9a13f1aec11d68a609af59e0a2` with the audit fixes applied.
The source and script diff has SHA-256
`f5e30a8d376bf1f97e2e8b5a3d4aeba781134cdb76a70030d423d414cc73d9e9`.
This digest covers the Lean sources, scripts, toolchain and manifest changes
before integration with `9c0d3c3`. The matrix records that run. The separate
[coverage report](coverage.md) retains the newer VOPD scan from `5171069`.

| Check | Result |
|---|---|
| Dependency pins, source text synchronization and Lean build | Passed |
| `tvlint` | 4,237 definitions and 12,405 theorems checked. All four deliberate violations detected. |
| CLI, regression and timing suites | 222, 159 and 29 checks passed, respectively. Proofs enabled. |
| [Matrix](matrix.md) and [machine-readable results](matrix.json) | 100/100 outcomes as expected. 20 sync and 14 async proofs verified and matched strict replay. |
| Remaining matrix rows | 40 raw inputs returned `sourceUndefined`, six async control-flow cases returned `openObligation` and 20 legacy requests were refused. |
| Analysis coverage on the audit base | 147 kernels in four configurations, zero scan errors. Level 1 accepted 418/588 and level 2 accepted 390/588. These counts measure analysis only. |

### Audit reproductions

| Input | Result |
|---|---|
| Raw `fill_i32` with a space before the work-item ID argument list | Both profiles returned UNKNOWN (`sourceUndefined`) on prove and strict replay. The compact call with undefined group `#99` gave INVALID INPUT. |
| `add3_i32` with a discarded load from unused parameter 3 | Both profiles returned UNKNOWN (`openObligation`) on prove and strict replay. |
| `fill_i32` with `add nuw` restricting the scalar to zero | UNKNOWN on prove and strict replay. Differential testing compared one valid input and skipped 15 outside the domain. |
| `add_nsw_i32` with two buffers named `b` | INVALID INPUT (`contractUnsat`) before interpretation. |

Strict replay rejected all five old audit certificates for claim version mismatch.
Regenerate certificates with claim version 5. A verified result covers the supplied
IR and the TV2 instruction sequence from `AbiEntry` to halt. The log theorem applies
to the synchronous machine in both profiles. The run did not test hardware, validate
upstream semantics independently or prove the optimization pipeline from raw IR.

## Historical claim version 4 CI run

The remaining sections record the earlier release gate at `a9e2daf`. The matrix
files for that run are available at that revision.

| Item | Value |
|---|---|
| Commit | `a9e2daf6341d4446abd000ec5c89eafc953e7078` (`main`) |
| CI run | [49450922170](https://github.com/lialan/lean-rj-llvm-tv/actions/runs/49450922170), job `full`, self-hosted runner `nod-rjtv`, result: success |
| Lean | v4.36.0 |
| lean-nano-llvm | `67c0badcc046` (branch `vendor/lean-nano-llvm-fork`: port `ba95e59`, prefetch `4950c7c`, buffer `67c0bad`) |
| lean-rj-isa | `c28da16afd5c` |
| lean-rj-arith | `afb4a5be4ae5` |
| Semantic reference | rocjitsu `e74d2436`, LLVM `dad0d102e174` |
| Timing table | `timing-table-5` (`docs/timing.md`) |
| Allowed axioms | `propext`, `Classical.choice`, `Quot.sound` |

## Gate

Every step ran in the CI run above, from a clean checkout, except `test_timing.sh`, which ran in
the local gate on the same Lean tree. The counts and times are from the local gate.

| Step | Result |
|---|---|
| `bash scripts/check_deps.sh` | pass |
| Tiered build of RjLLVM, RjLLVMTest, rjtv, rjdiff, tvlint | pass |
| `lake exe tvlint` | pass: 4147 definitions, 12318 theorems; no `sorry`, `native_decide`, `partial` or `unsafe` in proofs |
| `scripts/test_rjtv.sh` with proofs | all passed, 220 cases (549 s with 12 parallel jobs) |
| `scripts/test_regress.sh` with proofs | all passed, 149 cases (83 s with 12 parallel jobs) |
| `scripts/test_timing.sh` | 29 passed, 0 failed |
| `scripts/matrix.sh` | 100 of 100 rows as expected; release gate of the matrix MET (`docs/matrix.md`) |
| `scripts/sync_src_texts.py --check` | pass |

`docs/matrix.md` and `docs/matrix.json` give, for each fixture, input and profile: the result of
`prove` and of `replay --strict`, the theorem type, the sha256 of the source, `kernel.s`, contract and
`Cert.lean`, the wall time and the peak memory.

## Negative cases

`test_regress.sh` checks that no mutant gives VERIFIED. The reasons of the 149 cases, counted
from the log of the gate run:

| Reason | Cases |
|---|---|
| UNKNOWN (openObligation): the two sides differ in normal form, or a test found no counterexample | 80 |
| UNKNOWN (unsupportedTarget) | 25 |
| COUNTEREXAMPLE from `rjdiff`, with a replayed witness | 12 |
| INVALID INPUT (contract or profile) | 12 |
| UNKNOWN (unsupportedSource) | 9 |
| UNKNOWN (sourceUndefined) | 4 |
| UNKNOWN (resourceLimit) | 4 |

Each `input.raw.ll` row of the matrix (opt output with `amdgpu-no-workitem-id-x`) gives UNKNOWN
(sourceUndefined) and does not count as passed.

## Change from the plan

The plan asks for a `StrictTV3` theorem from the bytes of the code object. ELF work is frozen
(user decision, 2026-12-13). The single issuance path is `StrictAsm`
(`RjLLVM/Refinement/StrictAsm.lean`, claim version 4): the source text and the instruction words of
`kernel.s` (assembled by the pinned `llvm-mc`) are bound in the theorem type. The ELF encoding and
the code-object loader are the named assumption `AbiEntry`. The large ELF proofs are not run.
`RjLLVMElf` is not built by default (`RJTV_ELF=1` builds it).

## Final criterion of the plan

The plan allows a claim of end-to-end correctness only when one top-level theorem connects the
refinement edges Async ⊆ Sync ⊆ Projected ⊆ Full.

| Class | Top-level theorem | Edges |
|---|---|---|
| straight-line, obligations | `StrictAsm.checkedAsync_module` (`RjLLVM/Refinement/StrictAsm.lean`) | the async machine (`RjLLVM.Timing.Async`) against the full module (`ewFullAt`): Async ⊆ Sync ⊆ Projected ⊆ Full |
| straight-line, obligations, control flow | `StrictAsm.checkedSync_module` | Sync ⊆ Projected ⊆ Full |

The control-flow class has no level-2 claim (`AsmClaimCF.not_async`), so its claim does not
include the Async edge. Buffer kernels also stop at level 1.

### Decisions on the open criteria (user, 2026-12-15)

- **Section 5.1 is met in its assembly form.** The proof binds the assembly file: the source
  text and the instruction words of `kernel.s` (assembled by the pinned `llvm-mc`) are in the
  type of `StrictAsm`. The ELF code object is out of scope, and its encoding is the assumption
  `AbiEntry`. `RjLLVMElf` is not developed. `scripts/pr_check.py` proves with `--asm kernel.s`;
  only `rjdiff`, which is a test and not a proof, runs the code object.
- **Independent audit: assigned to a separate agent.** The audit checks the LLVM subset against
  the LLVM specification and the gfx1250 model and timing rules against real hardware. The
  trusted components and assumptions that it must cover are in "Scope that is not proved" below
  and in `docs/support.md` and `docs/timing.md`. The result of the audit is not recorded here
  yet.

## Scope that is not proved

- Level 2 (`checked-async`) for the control-flow class and for buffer loads and stores: UNKNOWN by
  design.
- Control flow: nested loops, loops with a zero-trip guard, loops with more than one accumulated
  value, and a divergent branch inside a uniform region.
- Workgroup and other hardware IDs: the source semantics define only the work-item IDs.
- `v_dual_*`, `v_lshl_add_u64`, `v_bfi_b32`, `v_xnor_b32`, `s_cselect_b32`, 64-bit SALU, i64, i16,
  i8 and floating point.
- Timing assumptions A-CAPTURE, A-STORE-VIS and A-PREFETCH (`docs/timing.md`).
- Trusted: the LLVM IR parser, `llvm-mc`, the ELF encoding, lean-nano-llvm as the meaning of LLVM IR,
  and lean-rj-isa as the meaning of gfx1250.
- The plan's final note still applies: the match of the LLVM subset to the LLVM specification, and
  of the gfx1250 model and timing rules to real hardware, needs its own audit.

`docs/support.md` lists the supported forms; `docs/coverage.md` gives the coverage of the
588-object corpus (level 1: 418, level 2: 390).
