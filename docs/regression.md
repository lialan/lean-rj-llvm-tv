# Regression suite: `rjdiff` and mutants

The suite checks that wrong code objects do not get VERIFIED. Each one must give a replayable
COUNTEREXAMPLE, a clear safety failure, or UNKNOWN (plan §9).

Run it from any directory:

```
bash scripts/test_regress.sh
```

The script builds `rjdiff` and `rjtv`, makes the mutants in a temporary directory
(`scripts/mutate.py`), runs the cases, and prints one line for each case. The exit code is not 0
if a case fails. The run takes a few seconds after the build. CI runs it after `tvlint`.

## `rjdiff`

```
lake exe rjdiff --source input.ll --target kernel.hsaco --kernel K --contract C.json --out DIR
  [--trials N (16)] [--seed S (1)] [--fuel F (2000)] [--source-fuel F (100000)] [--input FILE]
```

Inputs. `rjdiff` checks candidate inputs before running either interpreter.

* each `global_buffer` is at a fixed address: from `0x1000000`, page-aligned (and aligned to
  `align`), 64 KiB between buffers. The addresses are away from the code object (`0x10000`) and
  the kernarg segment (`0x400000`);
* trial 0: all buffer bytes and all scalars are 0. Trial 1: all buffer bytes are `0xff` and all
  scalars are all ones. Later trials: random bytes and scalars from `--seed` (splitmix64);
* `--input FILE` runs one recorded input (the `input.json` of a counterexample). The input must
  supply exactly one value per argument and meet the contract (sizes, alignment, non-null,
  disjoint, away from the code object and the kernarg segment). Otherwise the verdict is
  INVALID INPUT (`contractUnsat`).

The obligations in `pre` must match the source obligations in order. For a nonempty `pre`,
`rjdiff` supports one workgroup of 32 work-items with at least 128 bytes per buffer. It checks
every obligation on the initial scalar values and little-endian buffer words for all 32
work-items. A failing generated trial is skipped. A failing recorded input gives INVALID INPUT
(`contractUnsat`). Neither can produce a counterexample.

Source. The work-items run one after another, in the order of their IDs, on one memory. Each one
is a call of the kernel under the interpreter with the default oracle and
`workItemId? := some (x, y, z)`. Each buffer is a global object at the input address. Its bytes
are the input bytes, eight concrete bits each. A pointer argument has the provenance of its
buffer.

Target. `launch` of the code object (the kernarg segment from the explicit arguments by the
metadata; the buffers as memory segments), then `Isa.cdna5.run` with `--fuel` steps. Only the
segments of the launch are mapped (`Launch.memSys (legacy := false)`). An access to another page
is a memory fault.

Safety. A write outside the buffers that the contract lets the kernel write (`access` `write` or
`readwrite`) is a safety failure. `rjdiff` finds such writes in two ways:

* each address in the write set of the backing store (every byte that the run wrote, also with
  the same value) that is outside those buffers;
* a byte comparison, initial against final, of the 64 guard bytes before and after each buffer and
  of the first 4 KiB of the kernarg segment.

Verdict rules, for each trial, in this order:

| Result | Trial outcome |
|---|---|
| The source has a static error (an unsupported intrinsic, for example) | stop: UNKNOWN (`unsupportedSource`) |
| The source has UB, takes a choice that the default oracle does not cover, or does not finish | skipped: the input gives no counterexample |
| The launch is refused | stop: UNKNOWN (`unsupportedTarget`) |
| The target wrote outside the writable buffers | COUNTEREXAMPLE (safety) |
| The target had a memory or fetch fault | COUNTEREXAMPLE (safety) |
| The target halted and a concrete source bit of a buffer differs from the target bit | COUNTEREXAMPLE (mismatch) |
| The target halted and all buffers agree (a poison or undef source bit allows any target bit) | no difference |
| The target was cancelled (execution error, decode failure) or reached a model gap | UNKNOWN (`unsupportedTarget`) |
| The target did not halt in the fuel | UNKNOWN (`resourceLimit`) |

The first counterexample stops the run. Without a counterexample, the verdict is the first trial
UNKNOWN, else UNKNOWN (`openObligation`): "no counterexample in N trials; a test is not a proof".
`rjdiff` never gives VERIFIED.

`DIR/result.json`: `verdict`, `reason`, `inputs` (paths and sha256), `trials`, `seed`, `fuel`,
`counterexample` (the trial, `kind` `safety` or `mismatch`, how the target ended, the first
differing byte as `buffer`, `offset`, `address`, `source_byte`, `target_byte`, the first 16 writes
outside the buffers, the input), `replay` (the command with `--input DIR/input.json`) and
`trial_results`. A source byte with a poison or undef bit is written as eight characters, MSB
first, with `p` for those bits.

## Mutants

`scripts/mutate.py <fixture dir> <out dir> [--check] [name ...]` writes `<out dir>/<name>.hsaco`.
It finds each instruction in `kernel.dis`, checks its mnemonic and encoding, computes the file
offset from the ELF program headers (address − `p_vaddr` + `p_offset` of the PT_LOAD that holds
it) and checks the file bytes before the patch. With `--check`, it disassembles each mutant with
`llvm-objdump -d --mcpu=gfx1250` (`LLVM_OBJDUMP`, default
`$HOME/llvm-project/build/bin/llvm-objdump`) and checks the new text. The new encodings were made
with `llvm-mc -mcpu=gfx1250 -show-encoding`.

| Fixture | Mutant | Address | Change |
|---|---|---|---|
| `fill_i32` | `store_off4` | `0x152c` | `global_store_b32 v0, v1, s[0:1] offset:4 scale_offset` |
| `fill_i32` | `last_lane` | `0x150c` | `v_nop` → `s_bitset0_b32 exec_lo, 31` (lane 31 does not store) |
| `fill_i32` | `kernarg_off` | `0x151c` | `s_load_b96 s[0:2], s[0:1], 0x4 nv` (kernarg read at offset 4) |
| `fill_i32` | `no_endpgm` | `0x1538` | `s_endpgm` → `s_nop 0` (the wave runs into `s_code_end`) |
| `fill_i32` | `no_endpgm_loop` | `0x1538` | `s_endpgm` → `s_branch -1` (the wave never ends) |
| `fill_i32` | `no_store` | `0x152c` | the 12-byte store → three `s_nop 0` |
| `fill_i32` | `bad_opcode` | `0x150c` | `v_nop` → word `0xbfff0000` (the decoder rejects it; `llvm-objdump` shows `.long`) |
| `add3_i32` | `swap_src` | `0x1654` | `v_add3_u32 v1, v2, v2, v3` (b + b + c) |
| `add3_i32` | `swap_ok` | `0x1654` | `v_add3_u32 v1, v1, v2, v3` (the same sum) |

## Cases and expected verdicts

| Case | Expected | Why |
|---|---|---|
| `orig_fill_i32`, `orig_add3_i32` | UNKNOWN (`openObligation`), exit 2 | no counterexample; a test is not a proof |
| `store_off4` | COUNTEREXAMPLE (safety), exit 1 | 4 bytes written after `out` (`out+128..131`) |
| `last_lane` | COUNTEREXAMPLE (mismatch), exit 1 | lane 31's slot (bytes 124..127) keeps its initial bytes |
| `kernarg_off` | COUNTEREXAMPLE (safety), exit 1 | the store address comes from the wrong kernarg bytes: memory fault |
| `no_endpgm` | UNKNOWN (`unsupportedTarget`), exit 2 | the wave is cancelled at `s_code_end`; never VERIFIED |
| `no_endpgm_loop` | UNKNOWN (`resourceLimit`), exit 2 | out of fuel; never VERIFIED |
| `no_store` | COUNTEREXAMPLE (mismatch), exit 1 | trials 0 and 1 pass (the initial output is the stored value); trial 2 differs |
| `no_store_2trials` | UNKNOWN (`openObligation`), exit 2 | only the two trials where the output already has the value: both pass, and the verdict is still not VERIFIED |
| `bad_opcode` | UNKNOWN (`unsupportedTarget`), exit 2 | decode failure |
| `fuel_short` | UNKNOWN (`resourceLimit`), exit 2 | the unmodified `fill_i32` with `--fuel 5` |
| `swap_src` | COUNTEREXAMPLE (mismatch), exit 1 | b + b + c ≠ b + a + c |
| `swap_src_abc` | COUNTEREXAMPLE, source `0x03`, target `0x04` | `--input` with a = 0, b = 1, c = 2 in every lane |
| `orig_add3_abc` | UNKNOWN (`openObligation`), exit 2 | the same input on the unmodified `add3_i32` |
| `swap_ok` | UNKNOWN (`openObligation`), exit 2 | the operand order of an add does not change the sum: no counterexample |
| `unsupported_intrinsic` | UNKNOWN (`unsupportedSource`), exit 2 | `fill_i32/input.ll` with a call of `@llvm.amdgcn.s.memtime` |
| `misaligned_input` | INVALID INPUT (`contractUnsat`), exit 3 | `--input` with `out` at `0x1000002` |
| `rjtv_prove_{store_off4,last_lane,kernarg_off,no_store,swap_src}` | COUNTEREXAMPLE, exit 1 | `rjtv prove --target` on the mutant (the words of its kernel symbol): no hand-written certificate binds it, the generated path fails in the body analysis or the join, and `rjdiff` finds the counterexample |
| `rjtv_prove_{no_endpgm,no_endpgm_loop,bad_opcode}` | UNKNOWN (`unsupportedTarget`), exit 2 | the words are outside the class (no `s_endpgm` at the end, or the prologue changed) and `rjdiff` finds no counterexample |
| `rjtv_prove_swap_ok` | VERIFIED tv2, exit 0 | the equivalent mutant: the generated `StrictAsm` certificate of its words proves it (about 6 GB; `RJTV_REGRESS_NO_PROOF=1` skips it) |
| `rjtv_prove_asm_{store_off4,kernarg_off,no_store,no_endpgm,value_reg,swap_src}` | UNKNOWN, exit 2 | `rjtv prove --asm` on `kernel.s` with one line changed (a store offset, a kernarg offset, no store, no `s_endpgm`, the value from `s1`, `v_add3_u32 v1, v2, v2, v3`): the body analysis or the join fails; there is no code object for `rjdiff` |
| `rjtv_prove_asm_swap_ok` | VERIFIED tv2, exit 0 | `v_add3_u32 v1, v1, v2, v3`: the generated certificate proves it (`RJTV_REGRESS_NO_PROOF=1` skips it) |
| `<mutant>_replay` | COUNTEREXAMPLE, exit 1 | the replay command of each counterexample gives the same difference (kind, target end, first differing byte, first stray write, input) |

Every `rjdiff` case also fails if the output has the word VERIFIED.
