# Certificates: the `rjtv` tool

`rjtv` makes and replays kernel certificates (plan §9). A certificate binds three input files
(the LLVM IR source, the code object and the contract) to a closed Lean theorem.

```
lake exe rjtv prove --source input.ll --target kernel.hsaco --kernel fill_i32 \
  --contract contracts/fill32.json --out build/fill32
lake exe rjtv replay --certificate build/fill32 --source input.ll --target kernel.hsaco
```

Options for both commands:

* `--root <dir>`: the repository root. The default is the current directory.
* `--timeout <seconds>`: the time limit for the Lean run. The default is 1200.

Other commands:

* `rjtv contract --source input.ll --kernel K`: print the canonical contract of `K` (the
  contract a generated certificate is proved for).
* `rjtv gen --source input.ll --target kernel.hsaco --kernel K --out DIR`: write the modules of
  the generated certificate (below) without the Lean run.

`rjtv` writes Lean files and runs `lean` on them with the repository's `LEAN_PATH`
(`lake env`). It does not build the hand-written certificate modules. Build them first, for
example `lake build RjLLVM.Certificates.Fill`.

## The proof flow has no manual or agentic step

Every step from the three input files to the verdict is fixed code:

1. `rjtv` checks the inputs (ELF, UTF-8, the contract, the kernel symbol).
2. If a registry entry binds the two files byte for byte, `rjtv` uses its hand-written
   certificate module (below). Otherwise it **generates** the certificate (next section).
3. The Lean kernel checks every module. The verdict comes from the exit code, the error text and
   the `#print axioms` report (`Verdict rules`).

A generator writes text from templates and from the results of compiled analyses; it does not
search for proofs. A wrong generator or a wrong analysis gives a failed check (UNKNOWN), never a
wrong VERIFIED: the theorem the kernel checks is `RjLLVM.Gen.ew_tv3`, proved once for every
kernel of the class, and its premises are facts about the input files that the kernel evaluates.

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
| `Cert.lean` | `rjtv` (`certText`) | the user's files equal the constants; `#print axioms` |

The `.olean` files go to `--out/build`. The order of the steps:

1. `srcAnalyze` (compiled) on the source gives the specification `spec`. None: UNKNOWN
   `unsupportedSource`. The contract must be the canonical contract of `spec`
   (`rjtv contract`).
2. `gen_ew_launch.py --generate` reads the code object. Not of the class (one kernel, the common
   prologue, `s_endpgm` at the end): UNKNOWN `unsupportedTarget`.
3. `tgtAnalyze` (compiled) on the body words gives `result`. None: UNKNOWN `unsupportedTarget`.
4. The join checks of `ew_tv3` (`RjLLVMCli.Gen.joinCheck`): the same ring normal form
   (`rnormE`) of the source and machine expressions, the same output parameter, the bounds. A
   failure: UNKNOWN `openObligation`.
5. After a failure in step 3 or 4, `rjdiff` runs on the files. If it finds a counterexample, the
   verdict is COUNTEREXAMPLE (`--out/rjdiff/result.json` has it).
6. `lean` builds the seven modules in order, then checks `Cert.lean`.

`rjtv replay` on a generated certificate writes the modules again from the certificate copies
(in `replay/`), compares them byte for byte with `gen/`, builds them and compares the verdict.

The certificate theorem is `RjTV.Gen.kernel_translation_valid`. Its statement, `EWTV3`
(`RjLLVM/Gen/TV3.lean`), is the TV3 statement of the plan (§3.2): the contract can be met; for
every input of the contract the source runs to its end in every work-item order, the launch
succeeds, the machine halts (and every finished run reaches the same halt), the output bytes
are the source's and no other byte changes.

Resources (`xorsub_i32`, 3.3 KB code object): about 4 minutes and 25 GB peak (`Parse`).

## Registry

`RjLLVMCli/Registry.lean` lists the supported kernels. A kernel can have more than one entry:
one for each compile configuration with a certificate. Each entry gives:

* the kernel name;
* the certificate module and its top theorem;
* the level of the theorem (`tv3`);
* the `String` constant that holds the source text, and the `ByteArray` constant that holds the
  code object;
* the fixture files that these constants were made from (`fixtures/<fixture>/input.ll` and
  `fixtures/<fixture>/kernel.hsaco`);
* the canonical contract. `contracts/fill32.json` and `contracts/add3_32.json` are copies of it.

| Kernel | Fixture | Certificate module | Contract |
|---|---|---|---|
| `fill_i32` | `fixtures/fill_i32` (`-O3`) | `RjLLVM.Certificates.Fill` | `contracts/fill32.json` |
| `add3_i32` | `fixtures/add3_i32` (`-O3`) | `RjLLVM.Certificates.Add3Kernel` | `contracts/add3_32.json` |
| `add3_i32` | `fixtures/add3_i32_O0` (`-O0`) | `RjLLVM.Certificates.Add3KernelO0` | `contracts/add3_32.json` |

`--kernel` gives the kernel symbol. If the kernel has more than one entry, `rjtv` selects the
entry whose fixture target is byte for byte equal to the `--target` file. There is no option for
the configuration: the code object selects it, and `replay` selects the same entry from the
certificate copy of the code object. If no entry binds both files byte for byte, `rjtv`
generates the certificate (`Generated certificates`). For example:

```
lake exe rjtv prove --source fixtures/add3_i32_O0/input.ll \
  --target fixtures/add3_i32_O0/kernel.hsaco --kernel add3_i32 \
  --contract contracts/add3_32.json --out build/add3_O0
```

`RjLLVM.Certificates.Add3KernelO0.add3_i32_O3_O0_agree` is the cross-check of the two `add3_i32`
entries: for every input of the contract, the `-O3` and the `-O0` machines halt with the same
bytes in `d`.

## Certificate layout

`prove` writes these files in the `--out` directory:

| File | Content |
|---|---|
| `input.ll` | a copy of the source file |
| `kernel.hsaco` | a copy of the code object |
| `contract.json` | a copy of the contract |
| `Cert.lean` | the Lean file that binds the files to the theorem |
| `result.json` | the verdict and the data of the run |

`prove` always writes `result.json`. It writes the other files only if the input checks pass
(see "Verdict rules").

`Cert.lean` does these steps:

1. It imports the certificate module.
2. It holds the code object as a `ByteArray` literal (`userTarget`) and the source as a `String`
   literal (`userSource`).
3. It proves `target_bound : userTarget = <target constant>` and
   `source_bound : userSource = <source constant>` by `rfl`. The Lean kernel compares the
   literals with the constants that the theorem is about.
4. It prints the axioms of the top theorem, of `target_bound` and of `source_bound`.

`result.json` has these fields:

* `verdict`; `reason` (`kind` and `detail`) if the verdict is not `VERIFIED`; `level` only if
  the verdict is `VERIFIED`;
* `kernel`, `theorem`, `certificate_module`;
* `inputs`: the path and the sha256 of the source, the target and the contract;
* `dependencies`: the name, URL and revision of each package in `lake-manifest.json`;
* `toolchain`: the content of `lean-toolchain`;
* `axioms`: the axioms that Lean printed for each theorem; `allowed_axioms`;
* `replay`: the command that replays the certificate;
* `lean_wall_ms`, `lean_exit_code`: the wall time and the exit code of the Lean run;
* `trusted`, `not_trusted`: the trusted components. `opt`, `llc` and `ld.lld` are not trusted;
* `unmodeled`: the boundaries that no result covers (from `docs/support.md`).

## Verdict rules

`prove` does the checks in this order. The first check that fails gives the verdict. The two contract
checks are one step: the first contract problem found gives the reason.

| Check | Verdict | Reason |
|---|---|---|
| A file is missing or cannot be read | INVALID INPUT | `malformed` |
| The target is not ELF64 (magic `7f 45 4c 46`, class 2) | INVALID INPUT | `malformed` |
| The source or the contract is not UTF-8, or the contract is not JSON | INVALID INPUT | `malformed` |
| The contract is not an object, or a field has the wrong form (see `RjLLVMCli/Contract.lean`) | INVALID INPUT | `malformed` |
| The contract is empty or has no satisfying launch (zero or absent grid, buffer size 0, workgroup larger than grid, ...) | INVALID INPUT | `contractUnsat` |
| `--kernel` is not the kernel of the contract | INVALID INPUT | `mismatch` |
| The target has no symbol `<kernel>` (byte search for `\0<kernel>\0`) | INVALID INPUT | `mismatch` |
| The kernel is not in the registry | UNKNOWN | `unsupportedSource` |
| The contract is not equal to the canonical contract (after JSON normalization) | UNKNOWN | `unsupportedSource` |
| The source or the target is not byte for byte equal to the fixture file of the selected registry entry | INVALID INPUT | `certificateMismatch` |

Then `prove` writes the certificate and runs `lake env lean Cert.lean`:

| Lean result | Verdict | Reason |
|---|---|---|
| The time limit stops Lean | UNKNOWN | `resourceLimit` |
| Lean fails with a recursion, heartbeat or memory limit | UNKNOWN | `resourceLimit` |
| Lean fails because a module or a constant is unknown | UNKNOWN | `openObligation` |
| Lean fails for another reason | UNKNOWN | `proofFailed` |
| The output has `error` or `sorry` | UNKNOWN | `proofFailed` |
| The axioms of a theorem are not reported, or one is not in `allowed_axioms` | UNKNOWN | `proofFailed` |
| Otherwise | VERIFIED, level of the registry entry | |

The allowed axioms are `propext`, `Classical.choice` and `Quot.sound` (a copy of
`RjLLVM.allowedAxioms`).

`replay` reads `result.json` and the copies in the certificate directory. These conditions give
INVALID INPUT (`certificateMismatch`):

* the given source or target is not byte for byte equal to the copy;
* the sha256 of a copy is not equal to the sha256 in `result.json`;
* `Cert.lean` is not equal to the text that `rjtv` generates for the copies.

Otherwise `replay` does the checks of `prove` on the copies, runs Lean on `Cert.lean`, and gives
the verdict with the same rules. It tells if this verdict is equal to the recorded verdict.
`replay` does not change the certificate directory.

## Exit codes

| Code | Verdict |
|---|---|
| 0 | VERIFIED |
| 1 | COUNTEREXAMPLE |
| 2 | UNKNOWN |
| 3 | INVALID INPUT |

A command line error (unknown command, missing option) also gives 3.

## Tests

`scripts/test_rjtv.sh` runs the tool on bad inputs, on the registry fixtures (VERIFIED) and on
`xorsub_i32` through the generated path (VERIFIED, then replay). `RJTV_TEST_NO_PROOF=1` skips the
generated proof. `scripts/test_regress.sh` runs `rjtv prove` on every mutant: a wrong mutant
gives COUNTEREXAMPLE or UNKNOWN; the equivalent mutant `swap_ok` is VERIFIED by a generated
certificate (`RJTV_REGRESS_NO_PROOF=1` skips it).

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
