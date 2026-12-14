# Support matrix and trust boundary

A result holds relative to the pinned semantics: lean-nano-llvm (`docs/port.md`) for LLVM IR,
lean-rj-isa (which mirrors rocjitsu `e74d2436`) for gfx1250, and the assumptions below. Anything
outside the tables is `UNKNOWN`.

## Levels

| Level | Status |
|---|---|
| TV1 (function against region, register map) | ADD3 corpus, both code sequences, real `llc` output |
| TV2 (region with memory) | `fill_i32` and `add3_i32` bodies (`fill_kernel_ids`, `add3_kernel_ids`, inside the TV3 proofs) |
| TV3 (code object, launch to completion) | `fill_i32` (`RjLLVM.Certificates.Fill.fill_i32_translation_valid`), `add3_i32` at `llc -O3` (`RjLLVM.Certificates.Add3Kernel.add3_i32_translation_valid`) and `-O0` (`RjLLVM.Certificates.Add3KernelO0.add3_i32_O0_translation_valid`); every kernel of the elementwise class through a generated certificate (`RjLLVM.Gen.ew_tv3`, below) |
| `StrictAsm` (the certificate type of `rjtv prove`) | LLVM IR to the instruction words: every kernel of the elementwise class, from the machine state of the trusted entry assumption `RjLLVM.Gen.AbiEntry` to the halt, as one theorem of type `RjLLVM.Strict.StrictAsm` with a profile `checked-sync` or `checked-async` (`RjLLVM.Strict.AsmExamples.*` for `fill_i32`, `add3_i32` and `add3_i32_O0`, `RjTV.Gen.strict` for generated certificates; `docs/certificates.md`, `docs/matrix.md`) |
| `StrictTV3` (frozen ELF path) | the TV3 results above through the code object (ELF parse, metadata note, launch) as theorems of type `RjLLVM.Strict.StrictTV3` (`RjLLVM.Strict.Examples.*`). Frozen: library `RjLLVMElf`, not built by default or by CI; `rjtv prove` does not use it |

## The trust boundary: LLVM IR to assembly

The proof covers LLVM IR to the instruction sequence (the instruction words of the kernel).
The ELF encoding, the loader and the kernel descriptor are **assumed correct**. These are the
trusted components between the words and the machine:

* **The entry assumption** `RjLLVM.Gen.AbiEntry code ps bases bufs args b st`
  (`RjLLVM/Gen/Entry.lean`): the state `st` at the kernel entry that the AMDGPU ABI and the
  loader promise for the words `code` at address `b` (the PC at the code, the code words in
  memory, `s[0:1]` the kernarg address, the kernarg bytes the encoding of the arguments,
  `v0[l] = l`, EXEC all ones, MODE `0xF0`, empty wait counters, `ReadyOn`, `Idle`, `Scripted`,
  the buffer bytes, `DataOk` of the kernarg page and the buffers). The address layout of the
  buffers is the contract `EWLaunchContract`. A `StrictAsm` claim holds for every state that
  meets `AbiEntry`. Two theorems keep the assumption honest: it is satisfiable for every input
  of the contract (`RjLLVM.Gen.abiEntry_sat`, in the claim as `EntrySat`), and the launch of
  every code object with `ObjFacts` meets it (`RjLLVM.Gen.abiEntry_of_launched`,
  `RjLLVM.Gen.ew_launch_abiEntry`): the frozen ELF path is a special case.
* **The words**: with `rjtv prove --asm kernel.s`, the pinned `llvm-mc` (LLVM revision in
  `scripts/llvm-mc.pin`) assembles the file; `result.json` records its path, version, revision
  and sha256. With `--target kernel.hsaco`, `scripts/asm_words.py` reads the bytes of the kernel
  symbol from its section without proof (trusted extraction).

The frozen ELF path (`RjLLVMElf`: `RjLLVM/Gen/Kernels/*`, `RjLLVM/Fill/{Hsaco,Parse,Object,
Launch,...}`, `RjLLVM/Add3Kernel*/`, `RjLLVM/Certificates/*`, `RjLLVM.Refinement.{Examples,
StrictExamples,AsyncExamples}`) stays in the repository. `lake build RjLLVMElf` (or
`RJTV_ELF=1 scripts/build_tiered.sh`) builds it: 25 to 63 GB per ELF parse check.

## Source (LLVM IR)

| Construct | Status | Notes |
|---|---|---|
| integer `add` (no flags) | supported | modular |
| `ret` | supported | |
| `zext nneg`, `getelementptr` on `ptr addrspace(1)` | supported in the interpreter | proof use: `fill_i32` |
| `store i32` to `addrspace(1)` | supported in the interpreter | proof use: `fill_i32` |
| `llvm.amdgcn.workitem.id.{x,y,z}` | supported with `SemanticsConfig.workItemId?` | launch environment |
| `load i32` from `addrspace(1)` | supported in the interpreter | proof use: `add3_i32` (source side) |
| `shl`/`lshr`/`ashr` by at least the width, `lshr exact` losing bits | poison (LangRef) | `RjLLVMTest/Poison.lean` |
| `udiv` by zero, `br` on poison | UB, not `Defined` | `RjLLVMTest/Poison.lean` |
| `freeze` of a non-poison value | the value | `RjLLVMTest/Poison.lean` |
| `freeze` of poison | oracle choice: outside the deterministic proof route | UNKNOWN |
| other `llvm.amdgcn.*` | UNKNOWN | static error in the interpreter |

### Parser fidelity

The parser runs at elaboration time (`ll_def%`); the kernel does not re-check it (its loops are
`partial` in Lean core). It is part of the trusted base. Observed on the `fill_i32` fixture:

* kept: calling convention `amdgpu_kernel`, argument types and address spaces, `captures(none)`,
  the module DataLayout (address-space pointer widths), declaration `noundef range(...)`;
* dropped: argument `nofree writeonly`, function attributes (`memory(...)`, `mustprogress`,
  `amdgpu-no-*`, `target-cpu`). Each dropped attribute only adds undefined behaviour to the
  source, so the source we check is at least as defined as the real one: dropping them cannot
  make a wrong target pass. A source property that the target relies on and that comes from a
  dropped attribute is not available to the proof.

## Target (gfx1250, wave32)

| Item | Decode | Execute | Single-side proof |
|---|---|---|---|
| `v_add_nc_u32`, `v_add3_u32`, `s_delay_alu` | yes | yes | yes (`ProgOk`) |
| `s_setreg_imm32_b32` (MODE), `s_mov_b64` | yes | yes | yes (`FillEdges`, the prologue) |
| `global_prefetch_b8`, `v_nop`, `s_clause` | yes | yes | yes (`instOk_empty`) |
| `s_load_b64`/`b96`/`b256 ... nv`, `s_wait_kmcnt` | yes | yes | yes (MemLift) |
| `global_store_b32 ... scale_offset` | yes | yes | yes (lean-rj-isa `RjIsa/Logic/Cdna5/Lift/LaneStore.lean`, per-lane addresses) |
| `global_load_b32 ... scale_offset` | yes | yes | yes (lean-rj-isa `RjIsa/Logic/Cdna5/Lift/LaneLoad.lean`, per-lane addresses, ascending lanes) |
| `s_wait_loadcnt`, `s_clause` | yes | yes | yes (`Add3Insts`) |
| `s_endpgm` | yes | yes | yes (`FillEdges`: the halt) |
| `s_wait_xcnt` | yes | yes | yes (`instOk_empty`: the generated body is empty; only in `add3_i32_O0`) |

## Generated certificates: the elementwise class

`rjtv prove` generates a TV3 certificate (`docs/certificates.md`) for a kernel when all three
analyses accept it. Outside the class the verdict is UNKNOWN (or COUNTEREXAMPLE, from `rjdiff`).

**Source** (`RjLLVM.Gen.Source.srcAnalyze`):

* `define amdgpu_kernel void @K(...)`: one block ending in `ret void`, no phi, not vararg;
  parameters `ptr addrspace(1)` (a 128-byte buffer) and `i32`.
* Parameter attributes: `noalias`, `readonly`, `captures(none)`/`nocapture`, `noundef`,
  `nonnull`, `align a` with `a` dividing 4, `dereferenceable(n)` and
  `dereferenceable_or_null(n)` with `n ≤ 128`. Any other attribute that the parser keeps
  (`align 16`, `range`, `byval`, `sret`, ...): rejected.
* `[tail] call i32 @llvm.amdgcn.workitem.id.x()`; `zext [nneg]`/`sext` of it to `i64`;
  `getelementptr [flags] [4 x i8]|i32, ptr addrspace(1) %param, i64|i32 %idx`.
* `load i32 ..., align 4` before the store; exactly one `store i32 ..., align 4`.
* `add`, `sub`, `mul`, `and`, `or`, `xor` on `i32` without flags; `shl`/`lshr`/`ashr` by a
  constant below 32; integer constants.
* DataLayout (`dlOk`): little-endian, `i32` 4 bytes, address space 1 with 64-bit pointers and
  null 0.
* Rejected: `nsw`/`nuw`/`exact`/`disjoint`, division and remainder, shifts by a register,
  `icmp`/`select`/`freeze`/phi, other calls, more than one store, a load after the store.

**Target** (`RjLLVM.Gen.Target.tgtAnalyze`, on the words of `scripts/asm_words.py`):

* The words of the kernel symbol are the common prologue, the body, `s_endpgm`
  (`RjLLVM.Gen.ewText body`), at most 16352 words.
* `s_load_b32`..`b256` from the kernarg pointer (also after `s_mov_b64`), `s_wait_kmcnt`,
  `s_wait_loadcnt`, `s_clause`, `s_delay_alu`, `s_wait_xcnt`, `s_mov_b64`.
* `v_mov_b32`, `v_xor_b32`, `v_subrev_nc_u32`, `v_add3_u32`, `v_lshl_or_b32`, `v_mad_u32`; sources
  VGPRs, SGPRs holding an `i32` parameter, inline constants.
* `global_load_b32` and one `global_store_b32`, `scale_offset`, offset 0, lane-indexed address,
  the base a pointer parameter.
* Rejected: literal constants, other opcodes, other address forms, memory access after the store.

**Join**: the source and machine expressions have the same normal form (`rnormE`,
`RjLLVM/Gen/Ring.lean`): polynomials over `ℤ / 2^32` for `+`, `-`, `*`, `not`, `shl` by a
constant and constants; `and`, `or`, `xor`, `lshr`, `ashr` are atoms, `and`/`or`/`xor` up to
commutativity and associativity of each one operation. An equal value with another normal form
gives UNKNOWN.

Fixtures of the class: `fill_i32`, `add3_i32`, `add3_i32_O0`, `xorsub_i32`, `shlor_i32`,
`madd_i32` (`RjLLVM/Gen/Source/Examples.lean`, `RjLLVM/Gen/Target/Examples.lean`).

## Assumptions of every result

* The machine is lean-rj-isa's model; behaviour it does not model is not covered.
* Launch: one workgroup of 32 work-items, one wave32, the device `DeviceConfig.mi455x`.
* The memory system completes every access (the launch's access script).
* No concurrent writer or observer of the buffers.
* Memory timing: in the model a `global_load` or `global_store` of a wave32 request completes in
  the machine step that issues it (the counter goes up and down in that step, the bytes or the
  VGPR lanes change at issue). The `s_wait_*` instructions are therefore already satisfied when
  they issue. A result says nothing about a later completion order; it holds for the model's
  completion rule. The final memory is the memory after the halt, with no pending access.
  This is the timing model of the profiles `legacy-sync` and `checked-sync`. The profile
  `checked-async` adds `EWCheckedAsync` (`docs/timing.md`, PR 06): the asynchronous machine
  refines this model under its named assumptions A-ASYNC, A-CAPTURE, A-WAIT0, A-STORE-VIS,
  A-PREFETCH, A-END, with completion for fair runs only.
* Lane order: the per-lane load and store lemmas cover requests whose lane addresses go up with
  the lane index (`LaneAsc`), as `v0[l] = l` gives. Other coalescer paths are not covered.

## Compile configurations

| Fixture | IR | `llc` | Code |
|---|---|---|---|
| `fill_i32` | `opt -O3` of `source.ll` | `-O3` | `s_load_b96`, one `global_store_b32` |
| `add3_i32` | `opt -O3` of `source.ll` | `-O3` | `s_load_b256`, three `global_load_b32`, `v_add3_u32 v1, v2, v1, v3` |
| `add3_i32_O0` | the `add3_i32` `input.ll`, byte for byte | `-O0` | eight `s_load_b64`, `s_wait_xcnt`, `v_add3_u32 v1, v1, v2, v3` |

`-global-isel`, `-O1` and `+cumode` give the same `add3_i32` code as `-O3` at the pinned LLVM.

## Memory needed to check the proofs

On the assembly path (the default build and `rjtv prove`) there is no ELF parse check. The
largest default modules are the body facts (`RjLLVM/Gen/Target/Examples.lean`, up to about
25 GB). A generated `StrictAsm` certificate (`xorsub_i32`, checked-sync) takes about one minute
and 6 GB.

The frozen ELF library (`RjLLVMElf`, not built by default):

`RjLLVM/Fill/Parse.lean` checks the parse of the 3,304-byte code object in the kernel: about
2 minutes and 40 GB of memory with Lean v4.36.0. `RjLLVM/Add3Kernel/Parse.lean` (3,560 bytes):
about 3 minutes and 62 GB. `RjLLVM/Add3KernelO0/Parse.lean` (3,688 bytes): about 3 minutes and
63 GB. A CI runner with less memory cannot build the
certificate modules.
