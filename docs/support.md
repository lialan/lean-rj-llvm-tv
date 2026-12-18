# Support matrix and trust boundary

A result holds relative to the Lean v4.37.0 environment in `lean-toolchain`, the revisions
in `lake-manifest.json` and the assumptions below. The standalone lean-nano-llvm
(`docs/port.md`) supplies LLVM IR semantics. For gfx1250, lean-rj-isa mirrors rocjitsu
`e74d2436` and pins the single copy of lean-rj-arith. Anything
outside the tables is `UNKNOWN`.

## Levels

| Level | Status |
|---|---|
| TV1 (function against region, register map) | ADD3 corpus, both code sequences, real `llc` output |
| TV2 (region with memory) | `StrictAsm` from `AbiEntry` to halt for both checked profiles. Also the `fill_i32` and `add3_i32` bodies (`fill_kernel_ids`, `add3_kernel_ids`, inside the TV3 proofs) |
| TV3 (frozen code-object path, launch to completion) | `fill_i32` (`RjLLVM.Certificates.Fill.fill_i32_translation_valid`), `add3_i32` at `llc -O3` (`RjLLVM.Certificates.Add3Kernel.add3_i32_translation_valid`) and `-O0` (`RjLLVM.Certificates.Add3KernelO0.add3_i32_O0_translation_valid`); the elementwise library theorem `RjLLVM.Gen.ew_tv3` |
| `StrictAsm` (the certificate type of `rjtv prove`) | LLVM IR to the instruction words: every kernel of the elementwise class, from the machine state of the trusted entry assumption `RjLLVM.Gen.AbiEntry` to the halt, as one theorem of type `RjLLVM.Strict.StrictAsm` with a profile `checked-sync` or `checked-async` (`RjLLVM.Strict.AsmExamples.*` for `fill_i32`, `add3_i32` and `add3_i32_O0`, `RjTV.Gen.strict` for generated certificates; `docs/certificates.md`, `docs/matrix.md`). The claim is against the projected source and against the full module of the source (`ModuleEnv`, `ewFullAt`, `ewFullAt_fidelity`; `StrictAsm.checkedSync_module`, `checkedAsync_module`), with no source-fidelity hypothesis |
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
| `llvm.amdgcn.raw.ptr.buffer.load.i32`, `llvm.amdgcn.raw.ptr.buffer.store.i32` through a `ptr addrspace(8)` | supported with `SemanticsConfig.amdgpuBuffers` (lean-nano-llvm `AmdgpuRsrc`, `amdgpuBufferLoad`, `amdgpuBufferStore`) | the V# fields (base, `num_records`, stride, swizzle, `OOB_SELECT`, type) are decoded from the 128-bit resource; an access with `voffset + soffset + 4 > num_records` (raw buffer, stride 0) loads 0 and drops the store; `aux` other than 0, struct buffers and fat pointers (`ptr addrspace(7)`): static error or UNKNOWN |
| `llvm.amdgcn.workgroup.id.*`, `cluster.id.*`, `cluster.workgroup.id.*`, `dispatch.id` | UNKNOWN | no semantics in the interpreter; see "Hardware IDs" |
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
| `global_prefetch_b8`, `flat_prefetch_b8`, `s_prefetch_data` in the body | yes | yes | yes (`TI.nop`; lean-rj-isa runs each as an ALU-path instruction with an empty body: no register or memory write, no counter; A-PREFETCH for the hardware) |
| `buffer_load_b32 vD, vV, s[R:R+3], null offen offset:c`, `buffer_store_b32 vS, vV, s[R:R+3], null offen offset:c` (classes 1393, 1399) | yes | yes | yes (`RjLLVM/Gen/Target/BLoad.lean`: `machine_step_bload`, `machine_step_bstore`; the lane address `base + c + v[V][l]` and the range rule `c + 4 + v[V][l] ≤ num_records` of lean-rj-isa's `Vbuffer` path, the V# from `decodeResource` of s[R:R+3]) |

## Generated certificates: the elementwise class

`rjtv prove` generates a TV2 `StrictAsm` certificate (`docs/certificates.md`) for a kernel when all three
analyses accept it. Outside the class the verdict is UNKNOWN (or COUNTEREXAMPLE, from `rjdiff`).

The source check expects one complete instruction per line. It compares the positions,
names and retained attributes of direct calls with the parsed definition. A call can
have whitespace before its argument list. Unsupported argument attributes or a
disagreement between the two readings give UNKNOWN.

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
  constant below 32; integer constants; `[tail] call i32 @llvm.smin/smax/umin/umax.i32(a, b)`
  and `@llvm.abs.i32(a, i1 false)` (`RjLLVM.Gen.Source.SInstr.mm`, `.abs`; the step lemmas
  `exec_mm`, `exec_abs`; `smaxV_eq`, `sminV_eq`, `umaxV_eq`, `uminV_eq`, `abs_eq` give LLVM's
  forms). The checked module (`rjtv contract`, `RjLLVM.CheckedModule.check`) accepts these calls
  when the module declares each intrinsic with its type (`i32 (i32, i32)`, `i32 (i32, i1)`), does
  not define the name, and the declaration has no `nobuiltin` and only attributes that the policy
  accepts (`RjLLVM/LLVM/AttrPolicy.lean`: `libFn`, `libParam`; `immarg` on the `i1` operand of
  `llvm.abs.i32`; `nocreateundeforpoison` only on the minimum and maximum).
* Prefetches (`SInstr.pf`, `pfArity`): `[tail] call void @llvm.prefetch.p1(ptr addrspace(1) %q,
  i32, i32, i32)`, `@llvm.amdgcn.global.prefetch(ptr addrspace(1) %q, i32)` and
  `@llvm.amdgcn.s.prefetch.data.p1(ptr addrspace(1) %q, i32)`, with `i32` operands that are
  constants or analysed registers. `%q` is a pointer parameter, a slot, or a byte offset of them,
  `getelementptr i8, ptr addrspace(1) %p, i64 c` without flags (`SInstr.gepc`, `AVal.poff`). The
  semantics (lean-nano-llvm `evalPrefetch`; LangRef: `llvm.prefetch` has no effect on the
  behaviour of the program) runs the call as no effect: no register, no byte, no UB. **Out of
  bounds**: the prefetched address may be outside every buffer (`%q` = `%a[i] + 256` is outside
  the 128-byte buffer): a prefetch is a hint; the operand is not `noundef` and not dereferenced,
  and on gfx1250 the prefetch does not fault (A-PREFETCH). The step lemma `exec_pf` holds for
  every pointer value. A prefetch is not an access of the access list (`srcAccesses`,
  `accOf`): the permission theorems (`access_within_perm`) count only loads and stores. The
  declaration may have the parameter attributes `readonly`, `captures(none)`, `immarg`,
  `range(...)` and the function attributes `nocallback nofree nosync nounwind willreturn
  mustprogress memory(...)` (`AttrPolicy.classifyPfFn`, `classifyLibParam`).
  `llvm.amdgcn.flat.prefetch` (a flat pointer) is not in the source class.
* DataLayout (`dlOk`): little-endian, `i32` 4 bytes, `i8` 1 byte, address space 1 with 64-bit
  pointers and null 0.
* Rejected by `srcAnalyze`: `nsw`/`nuw`/`exact`/`disjoint`, shifts by a register,
  `llvm.abs` with `i1 true`, division and remainder, `icmp`/`select`/`freeze`/phi, other calls,
  more than one store, a load after the store, `i8`/`i16`/`i64` memory.

**Source with definedness obligations** (`RjLLVM.Gen.Source.srcAnalyzeX`, the
instruction-sequence theorem `RjLLVM.Gen.SeqTV.ew_seq_tv`): the class above, and the operations
whose result can be poison, each with an obligation (`Obl`) that the theorem assumes on the
inputs (`OblsHold`); an obligation is never dropped:

* `add`/`sub`/`mul` `nuw`/`nsw`, `or disjoint`, `shl nuw`/`nsw`, `lshr`/`ashr exact` by a
  constant: `Obl.bin op a b` (LLVM's result is not poison, `defOk`);
* `shl`/`lshr`/`ashr` by a register: `Obl.bin` (the amount is below 32); the value is the shift
  modulo 32 (`LExpr.shlv`, `lshrv`, `ashrv`), a mask `& 31` of the amount is dropped;
* `@llvm.abs.i32(a, i1 true)`: `Obl.notMin a`.

`srcAnalyze` is `srcAnalyzeX` with no obligation (`srcAnalyze_X`).

**Target** (`RjLLVM.Gen.Target.tgtAnalyze`, on the words of `scripts/asm_words.py`):

* The words of the kernel symbol are the common prologue, the body, `s_endpgm`
  (`RjLLVM.Gen.ewText body`), at most 16352 words.
* `s_load_b32`..`b256` from the kernarg pointer (also after `s_mov_b64`), `s_wait_kmcnt`,
  `s_wait_loadcnt`, `s_clause`, `s_delay_alu`, `s_wait_xcnt`, `s_mov_b64`.
* `v_mov_b32`, `v_xor_b32`, `v_subrev_nc_u32`, `v_add3_u32`, `v_lshl_or_b32`, `v_mad_u32`; sources
  VGPRs, SGPRs holding an `i32` parameter, inline constants.
* The coverage extension (`RjLLVM.Gen.Target.Prog`: `VBin`, `VUn`, `VTern`, `SOp`; one timing
  row each in `RjLLVM/Timing/Table.lean`): `_e32` and `_e64` of `v_add/sub/subrev_nc_u32`,
  `v_and/or/xor_b32`, `v_lshlrev/lshrrev_b32`, `v_ashrrev_i32`, `v_min/max_i32/u32`,
  `v_not_b32`; `v_mul_lo_u32`, `v_mov_b32_e64`, `v_or3_b32`, `v_xor3_b32`, `v_and_or_b32`,
  `v_lshl_add_u32`, `v_add_lshl_u32`, `v_bfe_u32`, `v_minmax/maxmin_i32/u32`, `v_med3_i32/u32`;
  `s_mov_b32`, `s_mul_i32`; literal constants.
* `v_bitop3_b32 vD, a, b, c bitop3:t` (`VTern.bitop3 t`, class 809) with any 8-bit truth table
  `t` (the decoded fields `omod`, `abs`, `neg`), CLAMP clear; sources VGPRs, SGPRs, inline
  constants and literals, the same source more than once. The step is lean-rj-isa's
  `mirrorT_bitop3_b32` under the modifier word `t` (`VTern.mv`); the value is
  `RjArith.Int.truthTableWords` of the table as an `LExpr` (`VTern.bitop3E`, `eval_bitop3E`).
  In the control-flow class too (`cfTgtAnalyze` uses `classify`). Not supported:
  `v_bitop3_b16`, `v_bfi_b32`, `v_xnor_b32`.
* VOPD pairs `v_dual_X :: v_dual_Y` (class 0, VOPD with a literal and VOPD3; `VOp.dual`,
  `RjLLVM.Gen.Target.DOp`), each half one of `v_dual_mov_b32`, `v_dual_add_nc_u32`,
  `v_dual_sub_nc_u32`, `v_dual_lshlrev_b32`, `v_dual_lshrrev_b32`, `v_dual_ashrrev_i32`,
  `v_dual_max_i32`, `v_dual_min_i32`, `v_dual_bitop2_b32` (any 8-bit table `bitop3:t`, with a zero
  third source); a 32-bit VGPR destination per half; sources VGPRs, SGPRs, inline constants, the
  VOPD literal (one value for both halves), the inline constants of the VOPD3 `srcSimple` fields.
  The step is lean-rj-isa's `Glue.Cdna5.Vopd.pair` (`RjLLVM.Gen.Target.Dual.instOk_dual`, with the
  slot facts `mirrorD_*` of `RjIsa.Logic.Cdna5.Auto.Vopd`): the decode-time operand check
  `invalidOperands` is false, and both halves read their sources on the state before the pair, so
  a Y source that names X's destination reads the old value (`Dual.wDual`; the analysis computes
  both values before it sets the destinations). In the control-flow class too. Not supported:
  `v_dual_cndmask_b32`, the float halves (`v_dual_fma*`, `v_dual_add/mul/sub*_f32`,
  `v_dual_max/minnum_f32`, the `_f64` halves). gfx1250 has no `v_dual_subrev_nc_u32` and no
  `v_dual_and_b32` (LLVM uses `v_dual_bitop2_b32`).
* SALU operations on uniform values (`SOp`, shapes `s1c`/`s2c` of
  `RjIsa.Logic.Cdna5.Auto.Salu`, lean-rj-arith mirrors `rj_arith_s_*`): `s_add_co_u32/i32`
  (`s_add_u32/i32`), `s_sub_co_u32/i32`, `s_and_b32`, `s_or_b32`, `s_xor_b32`, `s_nand_b32`,
  `s_nor_b32`, `s_xnor_b32`, `s_and_not1_b32` (`s_andn2`), `s_or_not1_b32` (`s_orn2`),
  `s_not_b32`, `s_abs_i32`, `s_lshl_b32`, `s_lshr_b32`, `s_ashr_i32`, `s_bfe_u32`, `s_bfe_i32`,
  `s_min/max_i32/u32`, `s_lshl{1,2,3,4}_add_u32`. Sources: SGPRs that hold a value, inline
  constants, 32-bit literals. Each one writes `sD` and SCC in its step (`wSalu` with
  `op.sh.hasScc`); the relation does not describe SCC, and no straight-line operation reads it
  (`SOp.K_indep`). `s_bfe_u32/i32` need a constant field operand (offset `[4:0]`, width
  `[22:16]`): the value is a shift and a mask (`SOp.bfeUE`: 0 for width 0, `lshr` alone when the
  field reaches bit 31, `and` alone at offset 0; `SOp.bfeIE`: `shl` then `ashr`), so
  `s_bfe_u32 s, 0x190000` and `s_and_b32 s, 0x1ffffff` have the same normal form
  (llvm/llvm-project#252368). A field operand in a register: UNKNOWN. `s_and_not1_b32 C, b` with
  a constant `C` is `(C & b) ^ C` (`SOp.andn1E`), the form InstCombine gives to
  `and (xor b, -1), C`; with a register first source it is `a & ~b`. Not covered:
  `s_cselect_b32` (reads SCC), `s_cmp_*` (straight-line class), 64-bit SALU, `s_bfm_b32`,
  `s_mul_hi_*`.
* `global_load_b32` and one `global_store_b32`, `scale_offset`, offset 0, lane-indexed address,
  the base a pointer parameter.
* Rejected: other opcodes (`v_cmp_*`/`v_cndmask_b32`, `v_mul_hi_*`, `v_bfe_i32`, `s_cselect_b32`,
  `s_movk_i32`, `global_load_u8/i8/u16/i16/b64`, `global_store_b8/b16`, ...), other address
  forms, memory access after the store. `docs/coverage.md` counts the causes.

**Join**: the source and machine expressions have the same normal form (`rnormE`,
`RjLLVM/Gen/Ring.lean`): polynomials over `ℤ / 2^32` for `+`, `-`, `*`, `not`, `shl` by a
constant and constants (`xor x, -1` as `not x`); `smin`, `smax`, `umin`, `umax`, `lshr`,
`ashr` and the shifts by a register are atoms, the first four up to commutativity and
associativity of each one operation. A maximal subterm of `and`, `or`, `xor` and `not` (a
bitwise region) with at most six distinct leaves (its operands that are not bitwise nodes, in
normal form; a constant leaf takes part bit by bit) gets the canonical form of its truth table
(`finish`, `finish_sound`): a decision tree on the sorted leaves, so `(x & y) | s`, its
`v_bitop3_b32` form and any other bitwise expression of the same function of the same leaves
have one form (`(x ^ c) & x` and `x & ~c` too). A leaf on which the region does not depend is
dropped; a single leaf and its complement stay in ring form. A region with more than six leaves
is an atom as before. An equal value with another normal form gives UNKNOWN.

**Control flow** (`RjLLVM/Gen/CFG/`, theorems `cf_tv`, `cf_tvF`; fixtures `ifelse_i32`,
`select_i32`, `uniform_i32`, `sum4_i32`, `sum_n_i32`, `prod_n_i32`; on the `rjtv prove` path at
level 1 only, see "Kernel classes" below): a CFG with `icmp`, `select i1`, `br i1` and `phi i32`
on the source side (`cfSrcAnalyze`), divergent `if`/`else` with EXEC masks, `v_cmp*`,
`v_cndmask_b32` and `s_cbranch_execz`, or uniform branches on SCC, constant-count loops
(unrolled) and loops whose trip count is an argument, on the
target side (`cfTgtAnalyze`). The straight-line shapes inside it:

* Source: the shapes of `srcAnalyze` without a definedness obligation, or whose obligations are
  on ground operands and hold (`Obl.groundOk`, as `add nuw nsw %k, 1` with `%k` a constant on
  the path); `llvm.{s,u}{min,max}.i32` and `llvm.abs.i32(a, i1 false)` included. Rejected: the
  other shapes that need an obligation (`nuw`/`nsw`/`exact`/`disjoint`, shifts by a register,
  `llvm.abs` with `i1 true`); the CFG analysis does not carry obligations.
* Source loops: a `br i1` whose condition is ground (`BExpr.decide?`) is followed, not joined,
  so a loop with a constant trip count is walked iteration by iteration (at most
  `blocks + 256` jumps, `cfFuel`).
* Source loops whose trip count is an argument (`Source/Loop.lean`, `loopSum`; tried only when
  the walk above fails): a single-block loop `B` (`br i1 %c, B, X` or `br i1 %c, X, B`) whose
  phis are induction variables `e0 + j` (the back-edge value is `e0 + (j + 1)` in the ring
  normal form) and at most one accumulator; the body is straight-line shapes without a store,
  and `icmp`. The continue test (`%c` or `not %c`) must be `A != B`, `A <s B` or `A <u B` (or
  an equivalent `icmp`) with one side an induction variable and the other side without
  placeholders (`cntOf`); the loop runs `eqCount E` iterations, at least one (`smax(n, 1)` gives
  one iteration for `n <= 0`). The value after the loop is a fold
  `CExpr.fold <x, E, init, step> v` (`accAt`); the registers that read the iteration are
  dropped at the exit, except the accumulator's step, which becomes the fold result. The
  obligations of the body must hold in every iteration `j < U` (`oblLoop`, with `U` a bound of
  the count from `smax(_, c)`): `add nuw nsw %k, c` on an induction variable is discharged from
  the iteration bound (`k + c < 2^31`); no contract precondition is added. The proof
  (`loop_iter`) is by induction on the iterations left.
* Target: every `TI` form of `tgtAnalyze`, `TI.vbin` with each `VOp` (`.bin VBin`, `.un VUn`,
  `.s SOp`). A SALU operation (`.s`) writes an SGPR on every lane, whatever EXEC is: its value
  is the uniform `SV.val`, and it is not *inert*, so `s_cbranch_execz` cannot skip it. The SALU
  operations with an SCC write do not keep SCC (`CI.keepsScc`): a branch on SCC after one of
  them needs an `s_cmp_*` in between.
  `s_mov_b32` in the CFG decoder (`CI.smask .mov`) moves a lane mask and/or a scalar value.
* Target, uniform control flow (`runF`, `Target/SoundU.lean`): `s_cmp_<p>_{i32,u32}` (SCC := the
  compare, `CI.scmp`), `s_add_co_*`, `s_sub_co_*`, `s_{min,max}_{i32,u32}` (`CI.sarith`; a
  ground result is folded to a constant), `s_branch`, `s_cbranch_scc0`, `s_cbranch_scc1`
  (`CI.brc`). A branch whose condition is decided is followed (a backward branch too: a
  constant-count loop is unrolled, at most `2 * size + 256` steps); an undecided branch must be
  forward: the target gets the state with the path condition `pc ∧ c`, the fall-through
  `pc ∧ ¬c`, and the states join at the target (`CState.merge`: registers select on the path
  condition, scalar values that differ become unknown, the stores must be equal). A body is
  analysed by `CState.run` (EXEC branches) or else by `runF`; EXEC branches inside uniform
  control flow give `none`.
* Target loops whose trip count is an argument (`Target/LoopSound.lean`, `loopItem`; tried only
  when the analyses above fail): a header word `k`, branch-free items, then one
  `s_cbranch_scc0/1` back to `k`. The analysis proposes the invariant (one VGPR accumulator
  `arg accIx`, one SGPR counter `e0 ± j`, the registers the body does not change kept, the
  others unknown), runs the body once, and checks that it gives the forms of iteration `j + 1`
  (ring normal form); the SCC test gives the count by `cntOf`, which must read an argument (a
  constant count stays with unrolling). The proof (`loop_reach`) is by induction on the
  iteration, with the distance to the trip count as the measure. The value after the loop is
  the same fold as on the source side; `joinF` compares count, initial value and step in the
  ring normal form (`cf_tvF`). SCC set by `s_cmp_*` survives the waits and the VALU operations
  that write one VGPR (`CI.keepsScc`). Not covered (UNKNOWN): a zero-trip guard around the loop, more
  than one accumulator, nested loops, a second loop that reads the first fold.

**Buffer resources** (`Param.rsrc`; fixtures `bufld_i32`, `bufcopy_i32`, `bufslsr_i32` and
their `_gisel` variants, `llc -O3 -global-isel=0/1`). Inside the straight-line class and the class
with obligations:

* Source: a parameter `ptr addrspace(8)` (attributes `nofree`, `readonly`/`writeonly`,
  `captures(none)`, `noalias`, `noundef`); `[tail] call i32 @llvm.amdgcn.raw.ptr.buffer.load.i32(
  ptr addrspace(8) %r, i32 vo, i32 so, i32 0)` and `[tail] call void
  @llvm.amdgcn.raw.ptr.buffer.store.i32(i32 v, ptr addrspace(8) %r, i32 vo, i32 so, i32 0)`, where
  `vo` evaluates to `4 * l + d` on each work-item `l` (for example `shl nuw nsw i32 %i, 2` and
  `add nuw nsw i32 %off, 16`: the analysis proves these flags itself) and `so` is a constant, with
  `c = d + so` a multiple of 4 below 128. A load gives `LExpr.bld k c`: word `l + c / 4` of the
  buffer when `4 * l + c + 4 ≤ 128`, else `0`. The store is the kernel's one store, at `c = 0`
  (the work-item's own word). A load of the stored buffer must be at `c = 0` (`bldOk`).
* Target: `buffer_load_b32`/`buffer_store_b32` with `offen`, SOFFSET `null`, no `idxen`, the
  immediate offset `c` (the SLSR shape: `voffset = 4 * i + 16` folds into `offset:16`), the V# in
  four SGPRs loaded from the kernarg (`s_load_b128`/`b256`). The SGPR state must hold the V# of the
  same parameter (`rsrcAt`); the VGPR offset must be `4 * lane + d`.
* Rejected (UNKNOWN): an SGPR or inline-constant SOFFSET on the machine (llc puts a nonzero
  constant `soffset` in an SGPR: `k_buf_ld_soff_c` of `scripts/coverage.py`), `idxen`, struct
  buffers, `aux ≠ 0` (glc/slc/dlc/swz), fat pointers (`addrspacecast` to `ptr addrspace(7)`), a
  uniform or non-unit-stride offset, a store at `c ≠ 0`, a load and a store through the same
  resource (the access permission is read or write per buffer), `llc -O0` (the V# goes through
  VGPR copies).
* Level 2 (`checked-async`): UNKNOWN before Lean. The timing table has no row for classes 1393
  and 1399: the asynchronous model of lean-rj-isa (`RjIsa.Logic.Cdna5.AsyncOps`) has no buffer
  operation and no schedule theorem for one (`docs/timing.md`).

**The descriptor contract** (trust boundary of the buffer class). The contract argument of a
buffer resource has `kind: buffer_resource`, `size_bytes = 128` and a `descriptor` object:
`layout: gfx1250`, `num_records = 128`, `stride = 0`, `swizzle = false`, `oob_select = 0`,
`type = 0`, `base`: the buffer's address, below `2^57`. `rjtv prove` gives INVALID INPUT for
`num_records = 0` or a missing descriptor, UNKNOWN for any other contract than the canonical one.
The claim assumes, as part of `AbiEntry` and `EWLaunchContract`: the kernarg holds the 16 bytes
of the V# `rsrcVal (bases k)` (`kargRsrc`), the buffer of 128 bytes at `bases k` with `bases k +
128 ≤ 2^57` (`rsrc57`), disjoint from the other buffers, the code and the kernarg page. Both
sides read the V# from these bytes; the source decodes it with lean-nano-llvm's `AmdgpuRsrc`
(`RjLLVM.Gen.Source.rsrc_ofPtr`), the machine with lean-rj-isa's `decodeResource`. So the
out-of-range rule (a load past `num_records` reads 0, a store past it is dropped) is proved on
both sides, not assumed: in `bufslsr_i32` lanes 28 to 31 read out of range. Not covered: other
descriptors (a `num_records` other than the buffer size, a nonzero stride, swizzle,
`OOB_SELECT ≠ 0`), a V# that the kernel computes, and the cache and coherence bits.

### Kernel classes of `rjtv prove` (claim version 6)

`RjLLVM.CheckedModule.check` (`rjtv contract`, `prove`, `gen`, `replay --strict`, `revalidate`,
`scan`) gives the kernel class: the first analysis that accepts the definition.

| Class (`result.json` `kernel_class`) | Analysis | Claim (`RjLLVM.Strict.AsmClaim`) | Constructor | checked-sync | checked-async |
|---|---|---|---|---|---|
| `straight` | `srcAnalyze` | `AsmClaimEW` | `StrictAsm.sync_of_checks`, `async_of_checks` | yes | yes |
| `obligations` | `srcAnalyzeX`, a nonempty list of obligations | `AsmClaimObl` | `StrictAsm.obl_sync_of_checks`, `obl_async_of_checks` | yes | yes |
| `controlFlow` | `cfSrcAnalyze` | `AsmClaimCF` | `StrictAsm.cf_sync_of_checks` | yes | UNKNOWN |
| `vector` | `Vec.Source.vSrcAnalyze` (tried after the three above) | `AsmClaimV` (`StrictAsmV`) | `StrictAsmV.sync_of_checks` | yes | UNKNOWN |

* An instruction flag is accepted only in the class whose analysis handles it
  (`AttrPolicy.Obligation.flagClass`): `icmp samesign` in the control-flow class
  (`cfSrcAnalyze` accepts it only when both operands are non-negative), `nsw`, `nuw`, `exact`,
  `disjoint` in every class: in the class with obligations and in the control-flow class
  (`cfSrcAnalyze` accepts the obligation of such a flag only on ground operands, and checks that it
  holds:
  `Obl.groundOk`, for example `add nuw nsw` on a loop counter). In the straight-line class
  (`srcAnalyze`: `srcAnalyzeX` with no obligation left) the analysis proves the obligation of the
  flag itself, for example `shl nuw nsw` of the work-item ID by 2 (the byte offset of a buffer
  access); a flag whose obligation it cannot prove puts the kernel in the class with obligations.
* The obligations of the class with obligations are the precondition of the contract
  (`ContractDesc.pre`, `ContractDesc.ofSpecX`). `rjtv contract` writes them in the field `pre`
  (`docs/certificates.md`); `rjtv prove` gives INVALID INPUT if the contract does not state
  exactly the canonical obligations of the source (none dropped, none added, none changed). The
  certificate checks `oblsSatB obls = true` (some input satisfies the obligations); if the check
  fails the verdict is UNKNOWN.
* The control-flow class has no level-2 claim: the timing model of `checked-async`
  (`RjLLVM.Timing.Async`, `asyncOkB`) is about a straight-line instruction list (`List TI`), and
  the body of the class has `s_cbranch_execz` and EXEC masks (`List CI`); `AsmClaimCF …
  .checkedAsync` is `False`. `rjtv prove --profile checked-async` gives UNKNOWN (openObligation,
  "no level-2 claim") before any Lean run.
* The ELF path (no `--asm`, no `--target`) has only the straight-line class: for the other
  classes the verdict is UNKNOWN ("use --asm or --target").

#### The vector class

The class of the two kernels of llvm/llvm-project#252830 (`fixtures/vmax_v3i16`, the PR kernel
`t_max_i16_v_test_imax_sge_v3i16`; `fixtures/vcvt_v7i8`, the kernel
`t_cvt_f32_ubyte_load_v7i8_to_v7f32` adapted to store to `out + 32 * tid`). Both are VERIFIED at
`checked-sync` for the code of the PR head (`kernel.s`) and of the PR base (`kernel.base.s`).

Supported (`RjLLVM/Gen/Vec/Source/Analyze.lean`, `vSrcAnalyze`):

* pointer parameters in address space 1 and `i32` parameters, distinct names, no parameter
  attribute that the class does not check (`align` and `dereferenceable` on a parameter are
  rejected); the work-item ID `llvm.amdgcn.workitem.id.x`, `zext nneg` to `i64`;
* `getelementptr [m x i8]` or `getelementptr <m x i8|i16|i32|float>` of a pointer parameter by
  the zero-extended work-item ID (stride `m` or the allocation size of the vector type,
  `stride * 31 < 2^63`);
* loads of `<n x i8|i16|i32|float>` and exactly one store, to one pointer parameter (the written
  buffer); the load and store `align` is checked against the canonical alignment of the buffer
  (`alignOk`);
* `llvm.{smax,smin,umax,umin}.v{2,3,4}i16` (`vmmName`; the declarations of the
  `v{2,3,4}i{8,16,32}` forms are accepted and covered by `envOk`, an `i8` or `i32` call is
  rejected), `uitofp` of `<n x i8>` to `<n x float>` with no fast-math flags (exact:
  `Source.ofUnsignedBitVec_f32`, any width up to 24);
* `initializes((lo, hi))` on a pointer parameter only if a store of every work-item with stride
  0 covers the range and nothing is read through the parameter (`AttrPolicy`).

The contract (`rjtv contract`, field `class = "vector"`) gives each buffer `access`,
`size_bytes`, `align` and `stride` (`VSrc.contract`); `prove` gives UNKNOWN if the contract is not
the canonical one. Before Lean, `rjtv` runs the checks that the certificate decides and gives a
reason when one fails: `sizesOk`, `footOk` (no two work-items write the same byte; the racy PR
kernel `fixtures/vcvt_v7i8_racy`, which stores to `%out` with no work-item index, is UNKNOWN
"work-items write the same bytes"), `alignOk`, the target analysis `Vec.Target.vTgtAnalyze`, the
step facts `vbodyB`, `accsOk`, the size bounds of the entry assumption and the join `vjoinB`.

The claim (`RjLLVM/Gen/Vec/TV.lean`, `AsmClaimV`) is about the full module, as for the other
classes: `ModuleEnv` (the module's tables pass `envOk`, which covers the work-item intrinsic and
the vector min/max intrinsics), a family of layouts with `VLayoutsWf` exists, `VEntrySat`,
`VContractLog`, and `VRefines`: for every input of the contract and every machine state of the
entry assumption `VAbiEntry`, the run of the words halts, and for every order of the 32
work-items, the full module's sequential run (`VSeqRunE`: every table that passes `envOk`, every
well-formed layout of the buffers in the module memory; `Source.v_kernel_sourceE`) and the
projected run (`VSeqRun`) end with the bytes of the written buffer that the machine holds; every
other byte keeps its entry value.

Not supported: more than one store, stores to two buffers, a scalar or vector value that is not
a function of the loaded bytes and the arguments (control flow, `select`, `icmp`, shuffles,
`extractelement`/`insertelement`), `sitofp`, fast-math flags, other intrinsics, the ELF path,
`rjdiff` counterexamples (the class has no counterexample search).

Level 2 (`checked-async`) is UNKNOWN for the class (`openObligation`, "checked-sync only";
`AsmClaimV … .checkedAsync` is `False`): lean-rj-isa has no asynchronous model of the `u8`/`u16`
global loads or of the `b16`/`b96`/`b128` global stores of these bodies, so the timing check of
level 2 (`RjLLVM/Timing/VecCheck.lean`, table `timing-table-7`) has no theorem to give a claim.

Tests: `scripts/test_rjtv.sh` section (v) (the contracts, the four proofs and their strict
replays, the racy kernel, the profiles, the source mutants: GEP stride, `smin` for `smax`, a wrong
operand, a store offset, `sitofp` for `uitofp`; none is VERIFIED), `RjLLVM/Gen/Vec/JoinExamples.lean`
(the join on the PR bodies and on target mutants), `RjLLVM/Gen/Vec/Target/Examples.lean`.

Fixtures of the class: `fill_i32`, `add3_i32`, `add3_i32_O0`, `xorsub_i32`, `shlor_i32`,
`madd_i32` (`RjLLVM/Gen/Source/Examples.lean`, `RjLLVM/Gen/Target/Examples.lean`). At the
instruction-sequence level (`RjLLVM/Gen/SeqExamples.lean`, generated by
`scripts/gen_seq_examples.py`): `add_nsw_i32`, `relu_i32`, `abs_i32`, `shlv_i32`, `minmax_i32`,
`ordisj_i32`, `not_i32`, `lshrc_i32`; these and `ifelse_i32`, `select_i32`, `uniform_i32`,
`sum4_i32`, `sum_n_i32`, `prod_n_i32` are also on the
`rjtv prove` path (`scripts/matrix.sh`, `scripts/test_rjtv.sh` section n). Negative tests:
`RjLLVMTest/Obligations.lean`, the mutant `ashr_for_lshr` of `lshrc_i32`, the class mutants of
`scripts/test_regress.sh` section 6c (kernel.s, input.ll and the contract's `pre`).

## Hardware IDs

gfx1250 has architected launch IDs: the workgroup IDs are in TTMP6 to TTMP9, not in SGPRs.
`llc` (`dad0d102e174`) compiles `llvm.amdgcn.workgroup.id.x` to `s_getreg_b32
hwreg(HW_REG_IB_STS2, 6, 4)` (the in-cluster flag), `s_bfe_u32`/`s_and_b32` of TTMP6,
`s_mul_i32` of TTMP9, `s_cmp_eq_u32` and `s_cselect_b32`; `llvm.amdgcn.cluster.id.x` to TTMP9;
`llvm.amdgcn.cluster.workgroup.id.x` to `s_and_b32` of TTMP6; `llvm.amdgcn.dispatch.id` to a
user SGPR pair. lean-rj-isa sets TTMP6 to TTMP9 at the launch (`initLaunchIdsGfx1250`,
`DispatchEntry.launchTtmps`, `RjIsa/Launch/Dispatch.lean`) and reads IB_STS2
(`ibSts2Gfx1250Raw`, `RjIsa/State/Hwreg.lean`); for the one unclustered workgroup of the launch
the workgroup ID is 0.

Not supported (UNKNOWN): the source semantics (lean-nano-llvm `ba95e594`) defines only
`llvm.amdgcn.workitem.id.{x,y,z}` (`evalPureDetIntrinsic?`, `SemanticsConfig.workItemId?`); a
call of any other ID intrinsic is a static error of the interpreter, so the source has no
defined run. A workgroup ID of 0 would be an assumption about a semantics that the source model
does not have, not a property of the launch; no assumption is added. The target side also
needs TTMP sources, `s_getreg_b32`, `s_cselect_b32` and TTMP values in the entry assumption
`RjLLVM.Gen.AbiEntry`, and the code does not start with the common prologue.
`scripts/coverage.py` has the kernel `k_wgid_x` (rejection: the source).

## Assumptions of every result

* The machine is lean-rj-isa's model; behaviour it does not model is not covered.
* Launch: one workgroup of 32 work-items, one wave32, the device `DeviceConfig.mi455x`.
* The memory system completes every access (the launch's access script).
* No concurrent writer or observer of the buffers.
* A buffer resource argument is the V# of the contract's descriptor for a 128-byte buffer below
  `2^57` (`kargRsrc`, `rsrc57`; "The descriptor contract" above).
* Memory timing: in the model a `global_load` or `global_store` of a wave32 request completes in
  the machine step that issues it (the counter goes up and down in that step, the bytes or the
  VGPR lanes change at issue). The `s_wait_*` instructions are therefore already satisfied when
  they issue. A result says nothing about a later completion order; it holds for the model's
  completion rule. The final memory is the memory after the halt, with no pending access.
  This is the timing model of the profiles `legacy-sync` and `checked-sync`. The profile
  `checked-async` adds `EWCheckedAsync` (`EWCheckedAsyncAt` on the assembly path;
  `docs/timing.md`, PR 06): the asynchronous machine `RjLLVM.Timing.Async` refines this model,
  with completion for fair runs only. It is related to the asynchronous mode of lean-rj-isa
  (`RjIsa.Machine.AsyncMode`): every reachable state of the mode projects onto a reachable state
  of the machine (`EWCheckedAsync.isaProject`, `EWCheckedAsyncAt.isaProject`). So A-ASYNC,
  A-WAIT0 and A-END are theorems about the mode (`RjLLVM.Timing.isaCovered`). A-CAPTURE,
  A-STORE-VIS and A-PREFETCH stay named model assumptions (`RjLLVM.Timing.isaAssumptions`; the
  mode's own assumptions are R-CAPTURE and R-DATA, `AsyncMode.assumed`).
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
