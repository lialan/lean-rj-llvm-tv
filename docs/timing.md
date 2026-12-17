# Memory timing: asynchronous effects, scoreboard, wait mutants (plan §4 C1, C2, C4)

This file is the readable copy of the timing work of PR 05: what lean-rj-isa already models of
memory timing, the per-opcode timing table, the effect summaries of the decoded instructions, the
asynchronous state, the static scoreboard checker and the wait mutants.

**A passing timing check alone upgrades no certificate.** The certificates
(`docs/certificates.md`) still rest on the synchronous model of `docs/support.md` ("Assumptions of
every result"). PR 06 (§7) adds a concrete asynchronous wave machine over the decoded body,
proves that the checker's verdict makes every run of it safe and every complete run end in the
synchronous final state, and gives the checked-async statement `EWCheckedAsync` for `fill_i32`,
`add3_i32` (`-O3`) and `add3_i32` (`-O0`). §7.5 adds lean-rj-isa's asynchronous memory mode
(`RjIsa.Machine.AsyncMode`, lean-rj-isa `c70fb21861c9`): every run of that mode on the body
projects onto a run of `WStep`, so A-ASYNC, A-WAIT0 and A-END are theorems about the lean-rj-isa
model; A-CAPTURE, A-STORE-VIS and A-PREFETCH stay assumptions (§2, §7.5).

Modules:

| File | Contents |
|---|---|
| `RjLLVM/Timing/Table.lean` | the timing table as data (`table`, `tableVersion`), evidence per cell, the named assumptions, `table_evidenced`, `table_counter_meta`, `wait_targets` |
| `RjLLVM/Timing/DecodeEffects.lean` | `decodeText` (whole text), `Op`, `DI`, `effOf`, `Eff`; the register and memory summaries `TI.rd/wr/mrd/mwr`; `decode_effects_sound`, `machine_step_effects` |
| `RjLLVM/Timing/Check.lean` | `AsyncState`, `AStep`, `Reach`, the abstract state, `pending_sound`, the checker `checkOk`, `check_sound`, `timing`, `timing_sound` |
| `RjLLVM/Timing/Async.lean` | PR 06: the asynchronous machine `WStep` (issue, capture, complete, `s_endpgm`, idle), `Fair`, the projection `proj`, `astep_proj`, `reach_proj`, `async_safe` |
| `RjLLVM/Timing/Simulation.lean` | PR 06: `syncAt`, the simulation relation `Sim`, `sim_step`, `reach_sim`, `sim_step_sync`, `footprint_issue`, `async_refines_sync` |
| `RjLLVM/Timing/IsaAsync.lean` | the lean-rj-isa asynchronous mode on the body: `isaOp`, `isaProg`, `isaOkB`, the projection `toW`, `isa_step`, `isa_reach`, `isa_safe`, `isa_refines_sync`, `isa_fair_halts`, `isa_can_halt` (§7.5) |
| `RjLLVM/Timing/Completion.lean` | PR 06: the measure, `step_measure`, `wait_blocked`, `no_deadlock`, `can_halt`, `fair_run_halts`, `asyncAssumptions`, `isaCovered`, `isaAssumptions`, `isa_assumptions_split`, the text check `asyncOkB`, `async_of_text` |
| `RjLLVM/Timing/Compat.lean` | `tiClasses`, `classify_clsOk`, `table_fits`, `compat_classify`, `compat_needs_class`, `decodeText_wf`, `opMatch_compat`, `body_compat`, `body_ok`, `okB_eq_end` |
| `RjLLVM/Refinement/Async.lean` | PR 06: `ew_trun_halt` (synchronous bytes = machine halt bytes), `EWCheckedAsync`, `ew_checked_async` |
| `RjLLVM/Refinement/AsyncExamples.lean` | PR 06: `checked_async` for `fill_i32`, `add3_i32`, `add3_i32` `-O0` |
| `RjLLVMTest/Timing.lean` | the verdict of every fixture and mutant, by `kernel_rfl` |
| `RjLLVMTest/Async.lean` | PR 06: a request stays outstanding; the idle run never halts; a rejected text has no async check |
| `scripts/test_timing.sh` | builds the mutants (`scripts/mutate.py`), reads their text (`scripts/text_words.py`), runs the checker, checks the rule that fires |

## 1. What lean-rj-isa models (pin `c70fb21861c9`)

Paths are in `.lake/packages/lean-rj-isa`. The bullets below describe the synchronous machine
(unchanged since `f82c3897cc0e`). The asynchronous mode that `e9aa4820db64` adds is the last
bullet and §7.5.

* **Wait counters.** `WaitCounters` (`RjIsa/State/Types.lean:84-95`) has `vmcnt` (LOADcnt),
  `vscnt` (STOREcnt), `kmcnt`, `lgkmcnt`, `dscnt`, `tensorcnt`, `asynccnt`, ... There is **no
  XCNT**. Increments saturate at the storage maxima (`:97-112`; `kmcntMax = 31`, `vmcntMax =
  vscntMax = 63`; `increment`/`decrement` `:127-150`).
* **Wait instructions.** `waitTarget cls simm16` (`RjIsa/Glue/Cdna5/ScalarCtrl.lean:273-296`)
  gives the target of each `s_wait_*` class (171 loadcnt, 172 storecnt, 174 dscnt, 175 kmcnt,
  176/177 combined, 178 asynccnt, 179 tensorcnt; others `waitAll`); `sWaitSopp` (`:298-301`)
  emits `.waitFor`. `Event.apply .waitFor` (`RjIsa/Exec/Event.lean:105-107`) installs the target
  and stalls the wave (`waitcnt`) when `WaitTarget.satisfied` (`RjIsa/State/Types.lean:186-189`)
  fails. **`s_wait_xcnt` is a no-op** (`sWaitXcntSopp`, `RjIsa/Exec/Families/Cdna5/Gen/Sctrl.lean:57-60`).
* **Issue of a memory request.** `Machine.Cdna5.issueRouted1` (`RjIsa/Machine/Cdna5/Mem.lean:47-80`)
  acquires the counter tokens (`Mem.Issue.acquire`, `RjIsa/Mem/Issue.lean:100-101`), initiates the
  request, and on `.complete` completes it **in the same step** and releases the tokens (`:58-63`).
  On `.unavailable` it keeps the request (`Pend`, `:40-42`) with the wave in `vmRetry` (`:54-57`);
  `retryStep` (`:227-243`) completes it later and sets the wave running. So the wave never issues
  again while one of its own requests is outstanding: the model is synchronous per wave.
* **Sources.** The request (addresses, store data, EXEC) is formed from the registers in the issue
  step (`RjIsa/Machine/Cdna5/Mem.lean:142-147`, `RjIsa/Mem/Cdna5/Form.lean:53-57`).
* **Token counts.** `Mem.Issue.tokensOf` (`RjIsa/Mem/Issue.lean:215-223`) and the issue metadata
  `Mem.Cdna5.Gen.Meta.classMeta` (`RjIsa/Mem/Cdna5/Gen/Meta.lean:389-`, rows 390-395, 680, 686).
  The `s_load_b64`..`b256` rows take two KMcnt tokens, `s_load_b32` one, `global_load_b32` one
  LOADcnt, `global_store_b32` one STOREcnt (`table_counter_meta` checks the table against this).
* **External completions.** `Inputs.releases n` (`RjIsa/Machine/State.lean:119-124`) are counter
  completions of operations outside the machine before step `n`; `Machine.step` folds
  `releaseCounter` over them (`RjIsa/Machine/Isa.lean:259`, `RjIsa/Machine/Step.lean:41-45, 218`).
  `releaseCounter` decrements, resumes a `waitcnt` wave whose target holds, and halts an
  `ending` wave whose counters are empty. Every proof assumes `∀ k, inp.releases k = []`
  (e.g. `RjIsa/Verify/MachineCdna5Step.lean:29`).
* **Memory script.** `Vm.script` (`RjIsa/Mem/Vm.lean:221, 243-246`) injects the outcome of each
  data access; `Scripted v := ∀ j, v.script j = .complete` (`RjIsa/Verify/MachineMem.lean:126`).
* **End of program.** `Event.apply .end_` (`RjIsa/Exec/Event.lean:101-104`): the wave halts when
  the counters are empty, else it is `ending` and halts at the last release
  (`RjIsa/Machine/Step.lean:41-45`, rocjitsu `vm/amdgpu/wavefront.cpp:397-405`).
* **Lane lemmas.** `lload_post` (`RjIsa/Logic/Cdna5/Lift/LaneLoad.lean:604`) gives the
  destination lanes of a `global_load_b32` at its issue step; `LaneStore.lean`/`LaneRuns.lean`
  the bytes of a store.
* **In-flight regions.** `RjIsa/Logic/Export/Cdna5/Inflight.lean` (`PreInflight`: any counters,
  in-flight operations only the no-op prefetches) and `Wait.lean` (`PreWait`: the counters
  satisfy every wait target of the region). These are the only places where memory in flight is
  modelled, and only for operations with no register destination.

* **Asynchronous mode** (`RjIsa/Machine/AsyncMode.lean`, `RjIsa/Logic/Cdna5/AsyncOps.lean`,
  branch `async-model`). One wave over a list of operations (`Op`: a wait `Guard` and a body
  `alu`/`req`/`endpgm`). An issue records a pending request (`Pend`: index, request, issue wave
  with EXEC and addresses, capture wave); LOADcnt, STOREcnt, KMcnt are the tokens of the pending
  requests (`count`), XCNT the uncaptured XCNT requests (`xcount`); `capture` and `complete` are
  separate steps, `complete` follows the order classes (`InOrder`); `s_wait_<c>` and
  `s_wait_xcnt` block (`Guard.Holds`); `Halted` needs `s_endpgm` and zero counters. Every rule
  has a rocjitsu citation or is an assumption of the mode (`rules`, `assumed = ["R-CAPTURE",
  "R-DATA"]`). `sync_schedule`: the synchronous run (each request captured and completed right
  after its issue) is a run of the mode that halts; `sload_schedule`, `lload_schedule`,
  `lstore_schedule`, `alu_schedule`: the step of `mmachine` from `MInv` is the synchronous run of
  the operation. Progress: `no_deadlock`, `can_halt`, `fair_run_halts` (`Fair`).

**Conclusion.** The synchronous machine has no outstanding request with a register destination,
no capture point, no XCNT, no reordering. PR 05 therefore built the asynchronous model at the
level of effect summaries (§4), in lean-rj-llvm-tv. The lean-rj-isa asynchronous mode (last
bullet) now gives the body run of that model from a lean-rj-isa definition (§7.5).

## 2. The named assumptions

Each is a rule of the asynchronous model `WStep` that neither lean-rj-isa's synchronous machine
nor rocjitsu implements as written (`assumptions` in `Table.lean`). A cell that cites only an
assumption is evidence by assumption: the assumption is part of every timing result about
`WStep`. The last column gives the status for the runs of lean-rj-isa's asynchronous mode on the
body (§7.5; `isaCovered`, `isaAssumptions`, `isa_assumptions_split`, `EWCheckedAsync.isaModel`).

| Id | Rule | lean-rj-isa asynchronous mode (§7.5) |
|---|---|---|
| A-ASYNC | A request completes at some step after its issue; outstanding requests complete in any order (the hardware order is one of them). | **Theorem.** Rules R-ISSUE, R-COUNT, R-ORDER (cited); `isa_step` (`AsyncMode.Step.complete` with `InOrder` is a `WStep.complete`). |
| A-CAPTURE | A request reads its source registers at one capture point after its issue and no later than its completion; XCNT counts it until then; `s_wait_xcnt n` continues when at most `n` counted requests have uncaptured sources. | **Stays** as the mode's assumption R-CAPTURE (the capture point at any step between issue and completion). The XCNT part is a theorem: R-XCNT (cited), `uncapturedX_proj`, `enabled_of_guard`. |
| A-WAIT0 | `s_wait_<c> 0` continues only when no request of counter `c` is outstanding (every counted issue increments by ≥ 1, no saturation: the checker keeps `c ≤ Ctr.max`). | **Theorem.** Rules R-WAIT, R-COUNT (cited); `tokens_proj`, `enabled_of_guard`; the counter metadata check `isaOkB` (`reqFit`, `guardFit`). |
| A-STORE-VIS | The bytes of a store are visible no later than its completion; before it, a read may see old or new bytes. | **Stays** as the mode's assumption R-DATA (bytes and load results at the completion; rocjitsu writes back at the issue). |
| A-PREFETCH | A prefetch (`global_prefetch_b8`, `flat_prefetch_b8`, `s_prefetch_data`) writes no register or byte, counts on no wait counter, raises no fault for any address (out of bounds or unmapped included), and changes no value that a later load returns; the time at which it reads its address registers does not matter. | **Stays** as the hardware fact. In lean-rj-isa each prefetch is an ALU-path instruction (`PlainAlu`, no issue metadata, `isMemClass` false) with the generated body `done []`: no write, no request, no counter. The checker classifies it as the body instruction `TI.nop` (prologue and body). |
| A-END | Observation at dispatch completion: after `s_endpgm` the wave halts only when every counted request has completed. | **Theorem.** Rule R-END (cited); `isa_halted` with `AsyncMode.halted_out` (`isaProg_counted`). |
| A-NOTEXEC | `s_code_end` after `s_endpgm` is padding; no straight-line run reaches it. | Not used by the mode (`isaProg` ends at `s_endpgm`). |

## 3. The per-opcode timing table (C1.1)

`tableVersion = "timing-table-7 (lean-rj-isa c70fb21861c9, rocjitsu e74d2436, LLVM dad0d102e174)"`.
Version 7 adds the rows of the vector classes and changes the rows 1539 and 1545:

* 1535 `global_load_u8`, 1537 `global_load_u16` (`gloadRow`): VGLOBAL in SADDR mode, with or
  without `scale_offset` and with any offset field; reads `vADDR`, `s[SADDR:SADDR+1]`, EXEC;
  writes the whole destination VGPR at the completion (the element zero-extended to 32 bits);
  LOADcnt +1;
* 1544 `global_store_b16`, 1547 `global_store_b96`, 1548 `global_store_b128` (`gstoreRow`): reads
  the data VGPRs `v[DATA .. DATA+n-1]` (n = 1, 3, 4) and the address; STOREcnt +1;
* 1168 `v_pk_max_i16` (VOP3P), 307-310 `v_cvt_f32_ubyte0..3_e32` (VOP1), 382 `v_cvt_u32_u16_e32`
  with a true16 `.l` source (`vecValuRow`): ALU, writes `vD` on the EXEC lanes in the issue step;
* 1539 `global_load_b32` and 1545 `global_store_b32` are now `gloadRow`/`gstoreRow`: the encoding
  cell no longer assumes `scale_offset` (the vector kernels use SADDR + a 32-bit VGPR offset
  without it, with `offset:`), and the order cell is the new value `inOrder`.

The order `inOrder` (all the global rows): in issue order with the other requests of its counter
in the VMEM completion class, in any order with every other request. Evidence: the issue
metadata of the class (completion class `.vmem`, `RjIsa/Mem/Cdna5/Gen/Meta.lean:676-689`,
`RjIsa/Mem/Meta.lean:26-41`), rule R-ORDER of the asynchronous mode
(`RjIsa/Machine/AsyncMode.lean:188-191, 240-243, 299-301`, cited to rocjitsu
`memory_wait_scoreboard.h:345-347`), the order classes of `lloadOp`/`lstoreOp`
(`RjIsa/Logic/Cdna5/AsyncOps.lean:145-152`), LLVM `AMDGPUUsage.md:14425-14426, 14436-14438` and
`SIInsertWaitcnts.cpp:1377-1399, 1620-1658`. `table_inOrder_meta` proves that every `inOrder` row
has a counter and that its class's issue metadata has only `.vmem` obligations. `Check` does not
use the order column (it allows any order, which includes issue order), so the rows of version 6
keep their meaning there; `RjLLVM.Timing.VecCheck` (§3.1) uses it.

Version 6 adds one row to version 5: class 0, the VOPD instruction (`v_dual_*`, VOPD with a
literal or VOPD3; `valuRow 0`). It reads the sources of both halves and EXEC, writes the
destinations of both halves (`vDX`, `vDY`) on the EXEC lanes in the issue step, has no counter
and no memory. Evidence: the class's form in lean-rj-isa `RjIsa/Exec/Families/Cdna5/Vopd.lean:41-52`
(`Vopd::execute_impl`), `dualPair`/`pair` in `RjIsa/Glue/Cdna5/Vopd.lean` (both slots read their
sources before either commits), `wVopd` in `RjIsa/Logic/Cdna5/Auto/Vopd.lean:400-410`. The register
summary of a VOPD pair (`TI.rd`, `TI.wr` of `TI.vbin (.dual ..)`) is EXEC, the four sources and
the two destinations. The fixtures `vopd_i32`, `vopd_bitop_i32_gisel`, `vopd_lit_i32` and
`pfst_add_i32` pass; the mutant `t_vopd_no_loadwait` (`s_wait_loadcnt 0` removed before the first
pair) is rejected at the pair (`RjLLVMTest/Timing.lean`, `scripts/test_timing.sh`).
Version 3 changed no row; it recorded the new lean-rj-isa pin and the new fields of
`EWCheckedAsync` (§7.5), which the certificate's `ModelVersion.timingTable` names. Two separate
tables had the name version 4 (one with the `v_bitop3_b32` row, one with the SALU rows); version 5
is the one table with all the rows below. Version 5 adds to version 3:

* the body prefetches: the rows of 1507 `flat_prefetch_b8` and 288 `s_prefetch_data`, and the
  new row of 1602 `global_prefetch_b8` (`prefetchRow`, below);
* the row of `v_bitop3_b32` (class 809, `valuRow`; encoding: lean-rj-isa
  `RjIsa/Exec/Families/Cdna5/Gen/VintIndex.lean:318`), with the rows of the coverage extension
  (`RjLLVM/Timing/Table.lean`, not repeated below);
* 27 rows (`saluSccRow`): the 32-bit SALU operations with an SCC write of
  `RjLLVM.Gen.Target.SOp` (classes 189-192 `s_add/sub_co_u32/i32`, 196/198/200
  `s_lshl_b32`/`s_lshr_b32`/`s_ashr_i32`, 202-205 `s_lshl{1..4}_add_u32`, 206-209
  `s_min/max_i32/u32`, 210-224 `s_and/or/xor/nand/nor/xnor/and_not1/or_not1_b32`, 226/227
  `s_bfe_u32/i32`, 30 `s_not_b32`, 21 `s_abs_i32`). Each one: SOP2 or SOP1 (+ literal), reads
  `sA`, `sB` or constants, writes `sD` and SCC (STATUS bit 0) in the issue step, no counter, no
  memory; evidence the class's line in the SALU index and its `Spec` (`outs` with `.scc`) in
  `RjIsa/Exec/Families/Cdna5/Gen/Salu.lean`, `sWrites`/`wSalu` in
  `RjIsa/Logic/Cdna5/Auto/Salu.lean:254-270`, and the ALU-path cells of `evAlu`. The register
  summary (`RjLLVM.Timing.Reg`) has SCC (`.scc`, the STATUS cell) for these writes.
The table covers every opcode of the kernel text of the six fixtures (`fill_i32`, `add3_i32`,
`add3_i32_O0`, `xorsub_i32`, `shlor_i32`, `madd_i32`), the `s_code_end` padding and `s_nop`
(the no-op of the mutants). `table_evidenced` proves that every cell has at least one source;
`effOf` refuses a row with an empty cell. The register lists of the checker come from the decoded
operand fields, not from the text columns. "capture point ≤ completion (XCNT)" means: sources read
at a point between issue and completion, counted by XCNT until then.

Not covered (gives UNKNOWN): any other class, e.g. `s_set_pc_i64` and `s_wait_loadcnt_dscnt`
(176) of `fixtures/add3_fn`; the waits 144, 145, 172, 174, 176-179 are recognised and rejected
as `unknownWait`.

The raw buffer instructions `buffer_load_b32` (1393) and `buffer_store_b32` (1399) of the buffer
class (`docs/support.md`) have no row: `classifyX` refuses them (`classifyX_nobuf`), and
`rjtv prove --profile checked-async` gives UNKNOWN for a body with one, before any Lean run. A row
needs a schedule theorem in the asynchronous mode of lean-rj-isa (`RjIsa.Logic.Cdna5.AsyncOps`),
which models the global and scalar memory requests and no buffer request at the pin. Their
level-1 steps (`RjLLVM/Gen/Target/BLoad.lean`) are proved on the synchronous machine.

| cls | opcode | encoding | reads | writes | capture | counter | writeback | memory | order | wait | end |
|---|---|---|---|---|---|---|---|---|---|---|---|
| 187 | `s_setreg_imm32_b32` | SOPK + literal | none (the literal) | MODE (the HWREG field; bit 25 REPLAY_MODE) | - | - | issue step | - | - | - | - |
| 2 | `s_mov_b64` | SOP1 | s[S:S+1], or none for an inline constant | s[D:D+1] | - | - | issue step | - | - | - | - |
| 291 | `v_nop` | VOP1 | none | none | - | - | issue step | - | - | - | - |
| 1602 | `global_prefetch_b8` | VGLOBAL (3 dwords) | vADDR, s[SADDR:SADDR+1] or vADDR[0:1], EXEC (the values change nothing) | none | - (no request) | - | - | hint (none) | - | - | - |
| 1507 | `flat_prefetch_b8` | VFLAT (3 dwords) | vADDR, s[SADDR:SADDR+1] or vADDR[0:1], EXEC (the values change nothing) | none | - (no request) | - | - | hint (none) | - | - | - |
| 288 | `s_prefetch_data` | SMEM (2 dwords) | s[SBASE:SBASE+1], SOFFSET or M0 (the values change nothing) | none | - (no request) | - | - | hint (none) | - | - | - |
| 263 | `s_load_b32` | SMEM (2 dwords) | s[SBASE:SBASE+1] (address) | s[SDATA:SDATA+0] | capture point ≤ completion (XCNT) | KMcnt +1 | completion | read | any | - | - |
| 264 | `s_load_b64` | SMEM (2 dwords) | s[SBASE:SBASE+1] (address) | s[SDATA:SDATA+1] | capture point ≤ completion (XCNT) | KMcnt +2 | completion | read | any | - | - |
| 268 | `s_load_b96` | SMEM (2 dwords) | s[SBASE:SBASE+1] (address) | s[SDATA:SDATA+2] | capture point ≤ completion (XCNT) | KMcnt +2 | completion | read | any | - | - |
| 265 | `s_load_b128` | SMEM (2 dwords) | s[SBASE:SBASE+1] (address) | s[SDATA:SDATA+3] | capture point ≤ completion (XCNT) | KMcnt +2 | completion | read | any | - | - |
| 266 | `s_load_b256` | SMEM (2 dwords) | s[SBASE:SBASE+1] (address) | s[SDATA:SDATA+7] | capture point ≤ completion (XCNT) | KMcnt +2 | completion | read | any | - | - |
| 175 | `s_wait_kmcnt` | SOPP | none (the counters) | none (installs the wait target) | - | - | - | - | - | KMcnt ≤ simm16&31 | - |
| 171 | `s_wait_loadcnt` | SOPP | none (the counters) | none (installs the wait target) | - | - | - | - | - | LOADcnt ≤ simm16&63 | - |
| 173 | `s_wait_xcnt` | SOPP | none (the counters) | none (installs the wait target) | - | - | - | - | - | uncaptured XCNT ≤ simm16&63 | - |
| 141 | `s_clause` | SOPP | none | none | - | - | - | - | - | - | - |
| 143 | `s_delay_alu` | SOPP | none | none | - | - | - | - | - | - | - |
| 137 | `s_nop` | SOPP | none | none | - | - | - | - | - | - | - |
| 292 | `v_mov_b32_e32` | VOP1 | src0; EXEC (lane mask); MODE (VGPR MSBs) | vD (EXEC lanes) | - | - | issue step | - | - | - | - |
| 589 | `v_xor_b32_e32` | VOP2 | src0, vsrc1; EXEC (lane mask); MODE (VGPR MSBs) | vD (EXEC lanes) | - | - | issue step | - | - | - | - |
| 599 | `v_subrev_nc_u32_e32` | VOP2 | src0, vsrc1; EXEC (lane mask); MODE (VGPR MSBs) | vD (EXEC lanes) | - | - | issue step | - | - | - | - |
| 836 | `v_add3_u32` | VOP3 (2 dwords) | src0, src1, src2; EXEC (lane mask); MODE (VGPR MSBs) | vD (EXEC lanes) | - | - | issue step | - | - | - | - |
| 837 | `v_lshl_or_b32` | VOP3 (2 dwords) | src0, src1, src2; EXEC (lane mask); MODE (VGPR MSBs) | vD (EXEC lanes) | - | - | issue step | - | - | - | - |
| 810 | `v_mad_u32` | VOP3 (2 dwords) | src0, src1, src2; EXEC (lane mask); MODE (VGPR MSBs) | vD (EXEC lanes) | - | - | issue step | - | - | - | - |
| 1535 | `global_load_u8` | VGLOBAL (3 dwords), SADDR (scale_offset or not, any offset) | vADDR (each EXEC lane), s[SADDR:SADDR+1], EXEC; MODE | vDST, the whole VGPR (EXEC lanes; zero-extended byte) | capture point ≤ completion (XCNT) | LOADcnt +1 | completion | read | in order (VMEM, LOADcnt) | - | - |
| 1537 | `global_load_u16` | VGLOBAL (3 dwords), SADDR (scale_offset or not, any offset) | vADDR (each EXEC lane), s[SADDR:SADDR+1], EXEC; MODE | vDST, the whole VGPR (EXEC lanes; zero-extended half) | capture point ≤ completion (XCNT) | LOADcnt +1 | completion | read | in order (VMEM, LOADcnt) | - | - |
| 1539 | `global_load_b32` | VGLOBAL (3 dwords), SADDR (scale_offset or not, any offset) | vADDR (each EXEC lane), s[SADDR:SADDR+1], EXEC; MODE | vDST, the whole VGPR (EXEC lanes) | capture point ≤ completion (XCNT) | LOADcnt +1 | completion | read | in order (VMEM, LOADcnt) | - | - |
| 1544 | `global_store_b16` | VGLOBAL (3 dwords), SADDR (scale_offset or not, any offset) | vADDR, vDATA (each EXEC lane), s[SADDR:SADDR+1], EXEC; MODE | none (memory) | capture point ≤ completion (XCNT) | STOREcnt +1 | completion | write | in order (VMEM, STOREcnt) | - | - |
| 1545 | `global_store_b32` | VGLOBAL (3 dwords), SADDR (scale_offset or not, any offset) | vADDR, vDATA (each EXEC lane), s[SADDR:SADDR+1], EXEC; MODE | none (memory) | capture point ≤ completion (XCNT) | STOREcnt +1 | completion | write | in order (VMEM, STOREcnt) | - | - |
| 1547 | `global_store_b96` | VGLOBAL (3 dwords), SADDR (scale_offset or not, any offset) | vADDR, v[DATA:DATA+2] (each EXEC lane), s[SADDR:SADDR+1], EXEC; MODE | none (memory) | capture point ≤ completion (XCNT) | STOREcnt +1 | completion | write | in order (VMEM, STOREcnt) | - | - |
| 1548 | `global_store_b128` | VGLOBAL (3 dwords), SADDR (scale_offset or not, any offset) | vADDR, v[DATA:DATA+3] (each EXEC lane), s[SADDR:SADDR+1], EXEC; MODE | none (memory) | capture point ≤ completion (XCNT) | STOREcnt +1 | completion | write | in order (VMEM, STOREcnt) | - | - |
| 1168 | `v_pk_max_i16` | VOP3P (2 dwords) | src0, src1; EXEC (lane mask); MODE | vD (EXEC lanes) | - | - | issue step | - | - | - | - |
| 307-310 | `v_cvt_f32_ubyte0..3_e32` | VOP1 | src0; EXEC (lane mask); MODE | vD (EXEC lanes) | - | - | issue step | - | - | - | - |
| 382 | `v_cvt_u32_u16_e32` | VOP1 (true16 source vS.l) | src0 (the low half: v0-v127 .l); EXEC (lane mask); MODE | vD (EXEC lanes) | - | - | issue step | - | - | - | - |
| 159 | `s_endpgm` | SOPP | none | none (run state) | - | - | - | - | - | - | ends (halt after drain) |
| 151 | `s_code_end` | SOPP | none | none (padding after s_endpgm) | - | - | - | - | - | - | - |

### Evidence per cell

`rj` = lean-rj-isa at `c70fb21861c9` (the cited lines are unchanged since `f82c3897cc0e`); `rocjitsu` = the `Upstream:` location lean-rj-isa cites
(`e74d2436`); `LLVM` = the fixtures' compiler (`dad0d102e174`); bold = a named assumption (§2).

**187 `s_setreg_imm32_b32`**: encoding: rj `RjIsa/Exec/Families/Cdna5/Sctrl.lean:139-140`. registers: rj `RjIsa/Exec/Families/Cdna5/Sctrl.lean:34-46`. capture: rj `RjIsa/Machine/Cdna5/Isa.lean:44-48`; rj `RjIsa/Mem/Cdna5/Gen/Meta.lean:389-`; rj `RjIsa/Logic/Cdna5/Wave.lean:183-186`. counter: rj `RjIsa/Machine/Cdna5/Isa.lean:44-48`; rj `RjIsa/Mem/Cdna5/Gen/Meta.lean:389-`; rj `RjIsa/Logic/Cdna5/Wave.lean:183-186`. writeback: rj `RjIsa/Machine/Cdna5/Isa.lean:44-48`; rj `RjIsa/Mem/Cdna5/Gen/Meta.lean:389-`; rj `RjIsa/Logic/Cdna5/Wave.lean:183-186`. memory: rj `RjIsa/Machine/Cdna5/Isa.lean:44-48`; rj `RjIsa/Mem/Cdna5/Gen/Meta.lean:389-`; rj `RjIsa/Logic/Cdna5/Wave.lean:183-186`. order: rj `RjIsa/Machine/Cdna5/Isa.lean:44-48`; rj `RjIsa/Mem/Cdna5/Gen/Meta.lean:389-`; rj `RjIsa/Logic/Cdna5/Wave.lean:183-186`. wait: rj `RjIsa/Glue/Cdna5/ScalarCtrl.lean:276-301`. end: rj `RjIsa/Exec/Families/Cdna5/Sctrl.lean:117`; rj `RjIsa/Exec/Event.lean:101-104`.

**2 `s_mov_b64`**: encoding: rj `RjIsa/Exec/Families/Cdna5/Gen/Salu.lean:2281`. registers: rj `RjIsa/Exec/Families/Cdna5/Gen/Salu.lean:2281`. capture: rj `RjIsa/Machine/Cdna5/Isa.lean:44-48`; rj `RjIsa/Mem/Cdna5/Gen/Meta.lean:389-`; rj `RjIsa/Logic/Cdna5/Wave.lean:183-186`. counter: rj `RjIsa/Machine/Cdna5/Isa.lean:44-48`; rj `RjIsa/Mem/Cdna5/Gen/Meta.lean:389-`; rj `RjIsa/Logic/Cdna5/Wave.lean:183-186`. writeback: rj `RjIsa/Machine/Cdna5/Isa.lean:44-48`; rj `RjIsa/Mem/Cdna5/Gen/Meta.lean:389-`; rj `RjIsa/Logic/Cdna5/Wave.lean:183-186`. memory: rj `RjIsa/Machine/Cdna5/Isa.lean:44-48`; rj `RjIsa/Mem/Cdna5/Gen/Meta.lean:389-`; rj `RjIsa/Logic/Cdna5/Wave.lean:183-186`. order: rj `RjIsa/Machine/Cdna5/Isa.lean:44-48`; rj `RjIsa/Mem/Cdna5/Gen/Meta.lean:389-`; rj `RjIsa/Logic/Cdna5/Wave.lean:183-186`. wait: rj `RjIsa/Glue/Cdna5/ScalarCtrl.lean:276-301`. end: rj `RjIsa/Exec/Families/Cdna5/Sctrl.lean:117`; rj `RjIsa/Exec/Event.lean:101-104`.

**291 `v_nop`**: encoding: rj `RjIsa/Exec/Families/Cdna5/Gen/VintIndex.lean:22`. registers: rj `RjIsa/Logic/Cdna5/Auto/Family.lean:98-117`; rj `RjIsa/Logic/Cdna5/Auto/Ternary.lean:208-210`; rj `RjIsa/Logic/Examples/Cdna5/Bodies.lean:32-34`. capture: rj `RjIsa/Machine/Cdna5/Isa.lean:44-48`; rj `RjIsa/Mem/Cdna5/Gen/Meta.lean:389-`; rj `RjIsa/Logic/Cdna5/Wave.lean:183-186`. counter: rj `RjIsa/Machine/Cdna5/Isa.lean:44-48`; rj `RjIsa/Mem/Cdna5/Gen/Meta.lean:389-`; rj `RjIsa/Logic/Cdna5/Wave.lean:183-186`. writeback: rj `RjIsa/Machine/Cdna5/Isa.lean:44-48`; rj `RjIsa/Mem/Cdna5/Gen/Meta.lean:389-`; rj `RjIsa/Logic/Cdna5/Wave.lean:183-186`. memory: rj `RjIsa/Machine/Cdna5/Isa.lean:44-48`; rj `RjIsa/Mem/Cdna5/Gen/Meta.lean:389-`; rj `RjIsa/Logic/Cdna5/Wave.lean:183-186`. order: rj `RjIsa/Machine/Cdna5/Isa.lean:44-48`; rj `RjIsa/Mem/Cdna5/Gen/Meta.lean:389-`; rj `RjIsa/Logic/Cdna5/Wave.lean:183-186`. wait: rj `RjIsa/Glue/Cdna5/ScalarCtrl.lean:276-301`. end: rj `RjIsa/Exec/Families/Cdna5/Sctrl.lean:117`; rj `RjIsa/Exec/Event.lean:101-104`.

**1602 `global_prefetch_b8`, 1507 `flat_prefetch_b8`, 288 `s_prefetch_data`** (`prefetchRow`): encoding and registers: rj `RjIsa/Exec/Families/Cdna5/Gen/Sctrl.lean:107-110` (1602), `:97-100` (1507), `:82-85` (288), each an ALU-path instruction with the body `done []` (`:113-132`); capture, counter: the ALU path (no issue metadata, `isMemClass` false), **A-PREFETCH**. writeback: none. memory: rj `RjIsa/Logic/Export/Cdna5/Inflight.lean:6-25`; **A-PREFETCH**. order, wait, end: none. In the body each is `TI.nop` (`RjLLVM/Gen/Target/Analyze.lean`, `classify`).

**263 `s_load_b32`**: encoding: rj `RjIsa/Exec/Families/Cdna5/MemSmem.lean:24-30`. registers: rj `RjIsa/Mem/Cdna5/Smem.lean:92-`; rj `RjIsa/Logic/Cdna5/MemLift/Load.lean:129-130`. capture: rj `RjIsa/Machine/Cdna5/Mem.lean:142-147`; rj `RjIsa/Mem/Cdna5/Form.lean:53-57`; LLVM `llvm/lib/Target/AMDGPU/SIInsertWaitcnts.cpp:307`; LLVM `llvm/lib/Target/AMDGPU/SIInsertWaitcnts.cpp:986-997`; LLVM `llvm/lib/Target/AMDGPU/SIInsertWaitcnts.cpp:2608-2609`; **A-CAPTURE**. counter: rj `RjIsa/Mem/Cdna5/Gen/Meta.lean:390`; rj `RjIsa/Mem/Issue.lean:215-223`. writeback: rj `RjIsa/Mem/Pipeline.lean:275-`; rj `RjIsa/Machine/Cdna5/Mem.lean:58-62`; **A-ASYNC**. memory: rj `RjIsa/Mem/Pipeline.lean:229-`; rj `RjIsa/Logic/Cdna5/MemLift/Load.lean:115-130`. order: rj `RjIsa/Mem/Cdna5/Gen/Meta.lean:390`; LLVM `llvm/lib/Target/AMDGPU/SIInsertWaitcnts.cpp:1329-1331`; **A-ASYNC**. wait: rj `RjIsa/Glue/Cdna5/ScalarCtrl.lean:276-301`. end: rj `RjIsa/Exec/Families/Cdna5/Sctrl.lean:117`; rj `RjIsa/Exec/Event.lean:101-104`.

**264 `s_load_b64`**: encoding: rj `RjIsa/Exec/Families/Cdna5/MemSmem.lean:24-30`. registers: rj `RjIsa/Mem/Cdna5/Smem.lean:92-`; rj `RjIsa/Logic/Cdna5/MemLift/Load.lean:129-130`. capture: rj `RjIsa/Machine/Cdna5/Mem.lean:142-147`; rj `RjIsa/Mem/Cdna5/Form.lean:53-57`; LLVM `llvm/lib/Target/AMDGPU/SIInsertWaitcnts.cpp:307`; LLVM `llvm/lib/Target/AMDGPU/SIInsertWaitcnts.cpp:986-997`; LLVM `llvm/lib/Target/AMDGPU/SIInsertWaitcnts.cpp:2608-2609`; **A-CAPTURE**. counter: rj `RjIsa/Mem/Cdna5/Gen/Meta.lean:391`; rj `RjIsa/Mem/Issue.lean:215-223`. writeback: rj `RjIsa/Mem/Pipeline.lean:275-`; rj `RjIsa/Machine/Cdna5/Mem.lean:58-62`; **A-ASYNC**. memory: rj `RjIsa/Mem/Pipeline.lean:229-`; rj `RjIsa/Logic/Cdna5/MemLift/Load.lean:115-130`. order: rj `RjIsa/Mem/Cdna5/Gen/Meta.lean:391`; LLVM `llvm/lib/Target/AMDGPU/SIInsertWaitcnts.cpp:1329-1331`; **A-ASYNC**. wait: rj `RjIsa/Glue/Cdna5/ScalarCtrl.lean:276-301`. end: rj `RjIsa/Exec/Families/Cdna5/Sctrl.lean:117`; rj `RjIsa/Exec/Event.lean:101-104`.

**268 `s_load_b96`**: encoding: rj `RjIsa/Exec/Families/Cdna5/MemSmem.lean:24-30`. registers: rj `RjIsa/Mem/Cdna5/Smem.lean:92-`; rj `RjIsa/Logic/Cdna5/MemLift/Load.lean:129-130`. capture: rj `RjIsa/Machine/Cdna5/Mem.lean:142-147`; rj `RjIsa/Mem/Cdna5/Form.lean:53-57`; LLVM `llvm/lib/Target/AMDGPU/SIInsertWaitcnts.cpp:307`; LLVM `llvm/lib/Target/AMDGPU/SIInsertWaitcnts.cpp:986-997`; LLVM `llvm/lib/Target/AMDGPU/SIInsertWaitcnts.cpp:2608-2609`; **A-CAPTURE**. counter: rj `RjIsa/Mem/Cdna5/Gen/Meta.lean:395`; rj `RjIsa/Mem/Issue.lean:215-223`. writeback: rj `RjIsa/Mem/Pipeline.lean:275-`; rj `RjIsa/Machine/Cdna5/Mem.lean:58-62`; **A-ASYNC**. memory: rj `RjIsa/Mem/Pipeline.lean:229-`; rj `RjIsa/Logic/Cdna5/MemLift/Load.lean:115-130`. order: rj `RjIsa/Mem/Cdna5/Gen/Meta.lean:395`; LLVM `llvm/lib/Target/AMDGPU/SIInsertWaitcnts.cpp:1329-1331`; **A-ASYNC**. wait: rj `RjIsa/Glue/Cdna5/ScalarCtrl.lean:276-301`. end: rj `RjIsa/Exec/Families/Cdna5/Sctrl.lean:117`; rj `RjIsa/Exec/Event.lean:101-104`.

**265 `s_load_b128`**: encoding: rj `RjIsa/Exec/Families/Cdna5/MemSmem.lean:24-30`. registers: rj `RjIsa/Mem/Cdna5/Smem.lean:92-`; rj `RjIsa/Logic/Cdna5/MemLift/Load.lean:129-130`. capture: rj `RjIsa/Machine/Cdna5/Mem.lean:142-147`; rj `RjIsa/Mem/Cdna5/Form.lean:53-57`; LLVM `llvm/lib/Target/AMDGPU/SIInsertWaitcnts.cpp:307`; LLVM `llvm/lib/Target/AMDGPU/SIInsertWaitcnts.cpp:986-997`; LLVM `llvm/lib/Target/AMDGPU/SIInsertWaitcnts.cpp:2608-2609`; **A-CAPTURE**. counter: rj `RjIsa/Mem/Cdna5/Gen/Meta.lean:392`; rj `RjIsa/Mem/Issue.lean:215-223`. writeback: rj `RjIsa/Mem/Pipeline.lean:275-`; rj `RjIsa/Machine/Cdna5/Mem.lean:58-62`; **A-ASYNC**. memory: rj `RjIsa/Mem/Pipeline.lean:229-`; rj `RjIsa/Logic/Cdna5/MemLift/Load.lean:115-130`. order: rj `RjIsa/Mem/Cdna5/Gen/Meta.lean:392`; LLVM `llvm/lib/Target/AMDGPU/SIInsertWaitcnts.cpp:1329-1331`; **A-ASYNC**. wait: rj `RjIsa/Glue/Cdna5/ScalarCtrl.lean:276-301`. end: rj `RjIsa/Exec/Families/Cdna5/Sctrl.lean:117`; rj `RjIsa/Exec/Event.lean:101-104`.

**266 `s_load_b256`**: encoding: rj `RjIsa/Exec/Families/Cdna5/MemSmem.lean:24-30`. registers: rj `RjIsa/Mem/Cdna5/Smem.lean:92-`; rj `RjIsa/Logic/Cdna5/MemLift/Load.lean:129-130`. capture: rj `RjIsa/Machine/Cdna5/Mem.lean:142-147`; rj `RjIsa/Mem/Cdna5/Form.lean:53-57`; LLVM `llvm/lib/Target/AMDGPU/SIInsertWaitcnts.cpp:307`; LLVM `llvm/lib/Target/AMDGPU/SIInsertWaitcnts.cpp:986-997`; LLVM `llvm/lib/Target/AMDGPU/SIInsertWaitcnts.cpp:2608-2609`; **A-CAPTURE**. counter: rj `RjIsa/Mem/Cdna5/Gen/Meta.lean:393`; rj `RjIsa/Mem/Issue.lean:215-223`. writeback: rj `RjIsa/Mem/Pipeline.lean:275-`; rj `RjIsa/Machine/Cdna5/Mem.lean:58-62`; **A-ASYNC**. memory: rj `RjIsa/Mem/Pipeline.lean:229-`; rj `RjIsa/Logic/Cdna5/MemLift/Load.lean:115-130`. order: rj `RjIsa/Mem/Cdna5/Gen/Meta.lean:393`; LLVM `llvm/lib/Target/AMDGPU/SIInsertWaitcnts.cpp:1329-1331`; **A-ASYNC**. wait: rj `RjIsa/Glue/Cdna5/ScalarCtrl.lean:276-301`. end: rj `RjIsa/Exec/Families/Cdna5/Sctrl.lean:117`; rj `RjIsa/Exec/Event.lean:101-104`.

**175 `s_wait_kmcnt`**: encoding: rj `RjIsa/Exec/Families/Cdna5/Sctrl.lean:60-70`. registers: rj `RjIsa/Glue/Cdna5/ScalarCtrl.lean:300-301`; rj `RjIsa/Exec/Families/Cdna5/Gen/Sctrl.lean:57-60`. capture: rj `RjIsa/Machine/Cdna5/Isa.lean:44-48`; rj `RjIsa/Mem/Cdna5/Gen/Meta.lean:389-`; rj `RjIsa/Logic/Cdna5/Wave.lean:183-186`. counter: rj `RjIsa/Machine/Cdna5/Isa.lean:44-48`; rj `RjIsa/Mem/Cdna5/Gen/Meta.lean:389-`; rj `RjIsa/Logic/Cdna5/Wave.lean:183-186`. writeback: rj `RjIsa/Machine/Cdna5/Isa.lean:44-48`; rj `RjIsa/Mem/Cdna5/Gen/Meta.lean:389-`; rj `RjIsa/Logic/Cdna5/Wave.lean:183-186`. memory: rj `RjIsa/Machine/Cdna5/Isa.lean:44-48`; rj `RjIsa/Mem/Cdna5/Gen/Meta.lean:389-`; rj `RjIsa/Logic/Cdna5/Wave.lean:183-186`. order: rj `RjIsa/Machine/Cdna5/Isa.lean:44-48`; rj `RjIsa/Mem/Cdna5/Gen/Meta.lean:389-`; rj `RjIsa/Logic/Cdna5/Wave.lean:183-186`. wait: rj `RjIsa/Glue/Cdna5/ScalarCtrl.lean:273-301`; rj `RjIsa/Exec/Event.lean:105-107`; rj `RjIsa/State/Types.lean:186-189`; **A-WAIT0**. end: rj `RjIsa/Exec/Families/Cdna5/Sctrl.lean:117`; rj `RjIsa/Exec/Event.lean:101-104`.

**171 `s_wait_loadcnt`**: encoding: rj `RjIsa/Exec/Families/Cdna5/Sctrl.lean:60-70`. registers: rj `RjIsa/Glue/Cdna5/ScalarCtrl.lean:300-301`; rj `RjIsa/Exec/Families/Cdna5/Gen/Sctrl.lean:57-60`. capture: rj `RjIsa/Machine/Cdna5/Isa.lean:44-48`; rj `RjIsa/Mem/Cdna5/Gen/Meta.lean:389-`; rj `RjIsa/Logic/Cdna5/Wave.lean:183-186`. counter: rj `RjIsa/Machine/Cdna5/Isa.lean:44-48`; rj `RjIsa/Mem/Cdna5/Gen/Meta.lean:389-`; rj `RjIsa/Logic/Cdna5/Wave.lean:183-186`. writeback: rj `RjIsa/Machine/Cdna5/Isa.lean:44-48`; rj `RjIsa/Mem/Cdna5/Gen/Meta.lean:389-`; rj `RjIsa/Logic/Cdna5/Wave.lean:183-186`. memory: rj `RjIsa/Machine/Cdna5/Isa.lean:44-48`; rj `RjIsa/Mem/Cdna5/Gen/Meta.lean:389-`; rj `RjIsa/Logic/Cdna5/Wave.lean:183-186`. order: rj `RjIsa/Machine/Cdna5/Isa.lean:44-48`; rj `RjIsa/Mem/Cdna5/Gen/Meta.lean:389-`; rj `RjIsa/Logic/Cdna5/Wave.lean:183-186`. wait: rj `RjIsa/Glue/Cdna5/ScalarCtrl.lean:273-301`; rj `RjIsa/Exec/Event.lean:105-107`; rj `RjIsa/State/Types.lean:186-189`; **A-WAIT0**. end: rj `RjIsa/Exec/Families/Cdna5/Sctrl.lean:117`; rj `RjIsa/Exec/Event.lean:101-104`.

**173 `s_wait_xcnt`**: encoding: rj `RjIsa/Exec/Families/Cdna5/Sctrl.lean:60-70`. registers: rj `RjIsa/Glue/Cdna5/ScalarCtrl.lean:300-301`; rj `RjIsa/Exec/Families/Cdna5/Gen/Sctrl.lean:57-60`. capture: rj `RjIsa/Machine/Cdna5/Isa.lean:44-48`; rj `RjIsa/Mem/Cdna5/Gen/Meta.lean:389-`; rj `RjIsa/Logic/Cdna5/Wave.lean:183-186`. counter: rj `RjIsa/Machine/Cdna5/Isa.lean:44-48`; rj `RjIsa/Mem/Cdna5/Gen/Meta.lean:389-`; rj `RjIsa/Logic/Cdna5/Wave.lean:183-186`. writeback: rj `RjIsa/Machine/Cdna5/Isa.lean:44-48`; rj `RjIsa/Mem/Cdna5/Gen/Meta.lean:389-`; rj `RjIsa/Logic/Cdna5/Wave.lean:183-186`. memory: rj `RjIsa/Machine/Cdna5/Isa.lean:44-48`; rj `RjIsa/Mem/Cdna5/Gen/Meta.lean:389-`; rj `RjIsa/Logic/Cdna5/Wave.lean:183-186`. order: rj `RjIsa/Machine/Cdna5/Isa.lean:44-48`; rj `RjIsa/Mem/Cdna5/Gen/Meta.lean:389-`; rj `RjIsa/Logic/Cdna5/Wave.lean:183-186`. wait: rj `RjIsa/Exec/Families/Cdna5/Gen/Sctrl.lean:57-60`; LLVM `llvm/lib/Target/AMDGPU/Utils/AMDGPUBaseInfo.cpp:134-137`; LLVM `llvm/lib/Target/AMDGPU/SIInsertWaitcnts.cpp:2608-2609`; **A-CAPTURE**. end: rj `RjIsa/Exec/Families/Cdna5/Sctrl.lean:117`; rj `RjIsa/Exec/Event.lean:101-104`.

**141 `s_clause`**: encoding: rj `RjIsa/Exec/Families/Cdna5/Sctrl.lean:60-70`. registers: rj `RjIsa/Exec/Families/Cdna5/Gen/Sctrl.lean:27-30`. capture: rj `RjIsa/Machine/Cdna5/Isa.lean:44-48`; rj `RjIsa/Mem/Cdna5/Gen/Meta.lean:389-`; rj `RjIsa/Logic/Cdna5/Wave.lean:183-186`. counter: rj `RjIsa/Machine/Cdna5/Isa.lean:44-48`; rj `RjIsa/Mem/Cdna5/Gen/Meta.lean:389-`; rj `RjIsa/Logic/Cdna5/Wave.lean:183-186`. writeback: rj `RjIsa/Machine/Cdna5/Isa.lean:44-48`; rj `RjIsa/Mem/Cdna5/Gen/Meta.lean:389-`; rj `RjIsa/Logic/Cdna5/Wave.lean:183-186`. memory: rj `RjIsa/Machine/Cdna5/Isa.lean:44-48`; rj `RjIsa/Mem/Cdna5/Gen/Meta.lean:389-`; rj `RjIsa/Logic/Cdna5/Wave.lean:183-186`. order: rj `RjIsa/Machine/Cdna5/Isa.lean:44-48`; rj `RjIsa/Mem/Cdna5/Gen/Meta.lean:389-`; rj `RjIsa/Logic/Cdna5/Wave.lean:183-186`. wait: rj `RjIsa/Glue/Cdna5/ScalarCtrl.lean:276-301`. end: rj `RjIsa/Exec/Families/Cdna5/Sctrl.lean:117`; rj `RjIsa/Exec/Event.lean:101-104`.

**143 `s_delay_alu`**: encoding: rj `RjIsa/Exec/Families/Cdna5/Sctrl.lean:60-70`. registers: rj `RjIsa/Exec/Families/Cdna5/Sctrl.lean:102`. capture: rj `RjIsa/Machine/Cdna5/Isa.lean:44-48`; rj `RjIsa/Mem/Cdna5/Gen/Meta.lean:389-`; rj `RjIsa/Logic/Cdna5/Wave.lean:183-186`. counter: rj `RjIsa/Machine/Cdna5/Isa.lean:44-48`; rj `RjIsa/Mem/Cdna5/Gen/Meta.lean:389-`; rj `RjIsa/Logic/Cdna5/Wave.lean:183-186`. writeback: rj `RjIsa/Machine/Cdna5/Isa.lean:44-48`; rj `RjIsa/Mem/Cdna5/Gen/Meta.lean:389-`; rj `RjIsa/Logic/Cdna5/Wave.lean:183-186`. memory: rj `RjIsa/Machine/Cdna5/Isa.lean:44-48`; rj `RjIsa/Mem/Cdna5/Gen/Meta.lean:389-`; rj `RjIsa/Logic/Cdna5/Wave.lean:183-186`. order: rj `RjIsa/Machine/Cdna5/Isa.lean:44-48`; rj `RjIsa/Mem/Cdna5/Gen/Meta.lean:389-`; rj `RjIsa/Logic/Cdna5/Wave.lean:183-186`. wait: rj `RjIsa/Glue/Cdna5/ScalarCtrl.lean:276-301`. end: rj `RjIsa/Exec/Families/Cdna5/Sctrl.lean:117`; rj `RjIsa/Exec/Event.lean:101-104`.

**137 `s_nop`**: encoding: rj `RjIsa/Exec/Families/Cdna5/Sctrl.lean:60-70`. registers: rj `RjIsa/Exec/Families/Cdna5/Gen/Sctrl.lean:114`. capture: rj `RjIsa/Machine/Cdna5/Isa.lean:44-48`; rj `RjIsa/Mem/Cdna5/Gen/Meta.lean:389-`; rj `RjIsa/Logic/Cdna5/Wave.lean:183-186`. counter: rj `RjIsa/Machine/Cdna5/Isa.lean:44-48`; rj `RjIsa/Mem/Cdna5/Gen/Meta.lean:389-`; rj `RjIsa/Logic/Cdna5/Wave.lean:183-186`. writeback: rj `RjIsa/Machine/Cdna5/Isa.lean:44-48`; rj `RjIsa/Mem/Cdna5/Gen/Meta.lean:389-`; rj `RjIsa/Logic/Cdna5/Wave.lean:183-186`. memory: rj `RjIsa/Machine/Cdna5/Isa.lean:44-48`; rj `RjIsa/Mem/Cdna5/Gen/Meta.lean:389-`; rj `RjIsa/Logic/Cdna5/Wave.lean:183-186`. order: rj `RjIsa/Machine/Cdna5/Isa.lean:44-48`; rj `RjIsa/Mem/Cdna5/Gen/Meta.lean:389-`; rj `RjIsa/Logic/Cdna5/Wave.lean:183-186`. wait: rj `RjIsa/Glue/Cdna5/ScalarCtrl.lean:276-301`. end: rj `RjIsa/Exec/Families/Cdna5/Sctrl.lean:117`; rj `RjIsa/Exec/Event.lean:101-104`.

**292 `v_mov_b32_e32`**: encoding: rj `RjIsa/Exec/Families/Cdna5/Gen/VintIndex.lean:23`. registers: rj `RjIsa/Logic/Cdna5/Auto/Family.lean:98-117`; rj `RjIsa/Logic/Cdna5/Auto/Ternary.lean:208-210`; rj `RjIsa/Logic/Examples/Cdna5/Bodies.lean:32-34`. capture: rj `RjIsa/Machine/Cdna5/Isa.lean:44-48`; rj `RjIsa/Mem/Cdna5/Gen/Meta.lean:389-`; rj `RjIsa/Logic/Cdna5/Wave.lean:183-186`. counter: rj `RjIsa/Machine/Cdna5/Isa.lean:44-48`; rj `RjIsa/Mem/Cdna5/Gen/Meta.lean:389-`; rj `RjIsa/Logic/Cdna5/Wave.lean:183-186`. writeback: rj `RjIsa/Machine/Cdna5/Isa.lean:44-48`; rj `RjIsa/Mem/Cdna5/Gen/Meta.lean:389-`; rj `RjIsa/Logic/Cdna5/Wave.lean:183-186`. memory: rj `RjIsa/Machine/Cdna5/Isa.lean:44-48`; rj `RjIsa/Mem/Cdna5/Gen/Meta.lean:389-`; rj `RjIsa/Logic/Cdna5/Wave.lean:183-186`. order: rj `RjIsa/Machine/Cdna5/Isa.lean:44-48`; rj `RjIsa/Mem/Cdna5/Gen/Meta.lean:389-`; rj `RjIsa/Logic/Cdna5/Wave.lean:183-186`. wait: rj `RjIsa/Glue/Cdna5/ScalarCtrl.lean:276-301`. end: rj `RjIsa/Exec/Families/Cdna5/Sctrl.lean:117`; rj `RjIsa/Exec/Event.lean:101-104`.

**589 `v_xor_b32_e32`**: encoding: rj `RjIsa/Exec/Families/Cdna5/Gen/VintIndex.lean:234`. registers: rj `RjIsa/Logic/Cdna5/Auto/Family.lean:98-117`; rj `RjIsa/Logic/Cdna5/Auto/Ternary.lean:208-210`; rj `RjIsa/Logic/Examples/Cdna5/Bodies.lean:32-34`. capture: rj `RjIsa/Machine/Cdna5/Isa.lean:44-48`; rj `RjIsa/Mem/Cdna5/Gen/Meta.lean:389-`; rj `RjIsa/Logic/Cdna5/Wave.lean:183-186`. counter: rj `RjIsa/Machine/Cdna5/Isa.lean:44-48`; rj `RjIsa/Mem/Cdna5/Gen/Meta.lean:389-`; rj `RjIsa/Logic/Cdna5/Wave.lean:183-186`. writeback: rj `RjIsa/Machine/Cdna5/Isa.lean:44-48`; rj `RjIsa/Mem/Cdna5/Gen/Meta.lean:389-`; rj `RjIsa/Logic/Cdna5/Wave.lean:183-186`. memory: rj `RjIsa/Machine/Cdna5/Isa.lean:44-48`; rj `RjIsa/Mem/Cdna5/Gen/Meta.lean:389-`; rj `RjIsa/Logic/Cdna5/Wave.lean:183-186`. order: rj `RjIsa/Machine/Cdna5/Isa.lean:44-48`; rj `RjIsa/Mem/Cdna5/Gen/Meta.lean:389-`; rj `RjIsa/Logic/Cdna5/Wave.lean:183-186`. wait: rj `RjIsa/Glue/Cdna5/ScalarCtrl.lean:276-301`. end: rj `RjIsa/Exec/Families/Cdna5/Sctrl.lean:117`; rj `RjIsa/Exec/Event.lean:101-104`.

**599 `v_subrev_nc_u32_e32`**: encoding: rj `RjIsa/Exec/Families/Cdna5/Gen/VintIndex.lean:242`. registers: rj `RjIsa/Logic/Cdna5/Auto/Family.lean:98-117`; rj `RjIsa/Logic/Cdna5/Auto/Ternary.lean:208-210`; rj `RjIsa/Logic/Examples/Cdna5/Bodies.lean:32-34`. capture: rj `RjIsa/Machine/Cdna5/Isa.lean:44-48`; rj `RjIsa/Mem/Cdna5/Gen/Meta.lean:389-`; rj `RjIsa/Logic/Cdna5/Wave.lean:183-186`. counter: rj `RjIsa/Machine/Cdna5/Isa.lean:44-48`; rj `RjIsa/Mem/Cdna5/Gen/Meta.lean:389-`; rj `RjIsa/Logic/Cdna5/Wave.lean:183-186`. writeback: rj `RjIsa/Machine/Cdna5/Isa.lean:44-48`; rj `RjIsa/Mem/Cdna5/Gen/Meta.lean:389-`; rj `RjIsa/Logic/Cdna5/Wave.lean:183-186`. memory: rj `RjIsa/Machine/Cdna5/Isa.lean:44-48`; rj `RjIsa/Mem/Cdna5/Gen/Meta.lean:389-`; rj `RjIsa/Logic/Cdna5/Wave.lean:183-186`. order: rj `RjIsa/Machine/Cdna5/Isa.lean:44-48`; rj `RjIsa/Mem/Cdna5/Gen/Meta.lean:389-`; rj `RjIsa/Logic/Cdna5/Wave.lean:183-186`. wait: rj `RjIsa/Glue/Cdna5/ScalarCtrl.lean:276-301`. end: rj `RjIsa/Exec/Families/Cdna5/Sctrl.lean:117`; rj `RjIsa/Exec/Event.lean:101-104`.

**836 `v_add3_u32`**: encoding: rj `RjIsa/Exec/Families/Cdna5/Gen/VintIndex.lean:342`. registers: rj `RjIsa/Logic/Cdna5/Auto/Family.lean:98-117`; rj `RjIsa/Logic/Cdna5/Auto/Ternary.lean:208-210`; rj `RjIsa/Logic/Examples/Cdna5/Bodies.lean:32-34`. capture: rj `RjIsa/Machine/Cdna5/Isa.lean:44-48`; rj `RjIsa/Mem/Cdna5/Gen/Meta.lean:389-`; rj `RjIsa/Logic/Cdna5/Wave.lean:183-186`. counter: rj `RjIsa/Machine/Cdna5/Isa.lean:44-48`; rj `RjIsa/Mem/Cdna5/Gen/Meta.lean:389-`; rj `RjIsa/Logic/Cdna5/Wave.lean:183-186`. writeback: rj `RjIsa/Machine/Cdna5/Isa.lean:44-48`; rj `RjIsa/Mem/Cdna5/Gen/Meta.lean:389-`; rj `RjIsa/Logic/Cdna5/Wave.lean:183-186`. memory: rj `RjIsa/Machine/Cdna5/Isa.lean:44-48`; rj `RjIsa/Mem/Cdna5/Gen/Meta.lean:389-`; rj `RjIsa/Logic/Cdna5/Wave.lean:183-186`. order: rj `RjIsa/Machine/Cdna5/Isa.lean:44-48`; rj `RjIsa/Mem/Cdna5/Gen/Meta.lean:389-`; rj `RjIsa/Logic/Cdna5/Wave.lean:183-186`. wait: rj `RjIsa/Glue/Cdna5/ScalarCtrl.lean:276-301`. end: rj `RjIsa/Exec/Families/Cdna5/Sctrl.lean:117`; rj `RjIsa/Exec/Event.lean:101-104`.

**837 `v_lshl_or_b32`**: encoding: rj `RjIsa/Exec/Families/Cdna5/Gen/VintIndex.lean:343`. registers: rj `RjIsa/Logic/Cdna5/Auto/Family.lean:98-117`; rj `RjIsa/Logic/Cdna5/Auto/Ternary.lean:208-210`; rj `RjIsa/Logic/Examples/Cdna5/Bodies.lean:32-34`. capture: rj `RjIsa/Machine/Cdna5/Isa.lean:44-48`; rj `RjIsa/Mem/Cdna5/Gen/Meta.lean:389-`; rj `RjIsa/Logic/Cdna5/Wave.lean:183-186`. counter: rj `RjIsa/Machine/Cdna5/Isa.lean:44-48`; rj `RjIsa/Mem/Cdna5/Gen/Meta.lean:389-`; rj `RjIsa/Logic/Cdna5/Wave.lean:183-186`. writeback: rj `RjIsa/Machine/Cdna5/Isa.lean:44-48`; rj `RjIsa/Mem/Cdna5/Gen/Meta.lean:389-`; rj `RjIsa/Logic/Cdna5/Wave.lean:183-186`. memory: rj `RjIsa/Machine/Cdna5/Isa.lean:44-48`; rj `RjIsa/Mem/Cdna5/Gen/Meta.lean:389-`; rj `RjIsa/Logic/Cdna5/Wave.lean:183-186`. order: rj `RjIsa/Machine/Cdna5/Isa.lean:44-48`; rj `RjIsa/Mem/Cdna5/Gen/Meta.lean:389-`; rj `RjIsa/Logic/Cdna5/Wave.lean:183-186`. wait: rj `RjIsa/Glue/Cdna5/ScalarCtrl.lean:276-301`. end: rj `RjIsa/Exec/Families/Cdna5/Sctrl.lean:117`; rj `RjIsa/Exec/Event.lean:101-104`.

**810 `v_mad_u32`**: encoding: rj `RjIsa/Exec/Families/Cdna5/Gen/VintIndex.lean:319`. registers: rj `RjIsa/Logic/Cdna5/Auto/Family.lean:98-117`; rj `RjIsa/Logic/Cdna5/Auto/Ternary.lean:208-210`; rj `RjIsa/Logic/Examples/Cdna5/Bodies.lean:32-34`. capture: rj `RjIsa/Machine/Cdna5/Isa.lean:44-48`; rj `RjIsa/Mem/Cdna5/Gen/Meta.lean:389-`; rj `RjIsa/Logic/Cdna5/Wave.lean:183-186`. counter: rj `RjIsa/Machine/Cdna5/Isa.lean:44-48`; rj `RjIsa/Mem/Cdna5/Gen/Meta.lean:389-`; rj `RjIsa/Logic/Cdna5/Wave.lean:183-186`. writeback: rj `RjIsa/Machine/Cdna5/Isa.lean:44-48`; rj `RjIsa/Mem/Cdna5/Gen/Meta.lean:389-`; rj `RjIsa/Logic/Cdna5/Wave.lean:183-186`. memory: rj `RjIsa/Machine/Cdna5/Isa.lean:44-48`; rj `RjIsa/Mem/Cdna5/Gen/Meta.lean:389-`; rj `RjIsa/Logic/Cdna5/Wave.lean:183-186`. order: rj `RjIsa/Machine/Cdna5/Isa.lean:44-48`; rj `RjIsa/Mem/Cdna5/Gen/Meta.lean:389-`; rj `RjIsa/Logic/Cdna5/Wave.lean:183-186`. wait: rj `RjIsa/Glue/Cdna5/ScalarCtrl.lean:276-301`. end: rj `RjIsa/Exec/Families/Cdna5/Sctrl.lean:117`; rj `RjIsa/Exec/Event.lean:101-104`.

**1535, 1537, 1539 `global_load_u8/u16/b32`** (`gloadRow`, version 7): encoding: rj
`RjIsa/Mem/Cdna5/FlatSpec.lean:104-105` (1535), `:109-110` (1537), `:114-115` (1539). registers:
rj `RjIsa/Mem/Cdna5/Flat.lean:195-233, 486-527` (SADDR address, one VGPR offset per lane, with
or without `scale_offset`); rj `RjIsa/Mem/Pipeline.lean:756-786` (the completion writes each
lane's whole VGPR, the element zero-extended). capture: the cells of `s_load_b32`
(`evCaptureRj`, `evXcnt`); **A-CAPTURE**. counter: rj `RjIsa/Mem/Cdna5/Gen/Meta.lean:676`
(1535), `:678` (1537), `:680` (1539); rj `RjIsa/Mem/Issue.lean:215-223`. writeback: rj
`RjIsa/Mem/Pipeline.lean:756-786`; rj `RjIsa/Machine/Cdna5/Mem.lean:58-62`; **A-ASYNC**. memory: rj
`RjIsa/Mem/Cdna5/FlatSpec.lean` (the class's lines); rj `RjIsa/Mem/Pipeline.lean:299-345`. order:
`evInOrder` (above). wait, end: none.

**1544, 1545, 1547, 1548 `global_store_b16/b32/b96/b128`** (`gstoreRow`, version 7): encoding: rj
`RjIsa/Mem/Cdna5/FlatSpec.lean:125-127` (1544), `:128-130` (1545), `:134-136` (1547), `:137-139`
(1548). registers: rj `RjIsa/Mem/Cdna5/Flat.lean:195-233, 486-527` (address); the data: rj
`RjIsa/Glue/MemFlat.lean:167-171` (b16: the low 2 bytes of `vDATA`), rj
`RjIsa/Glue/MemVector.lean:128-132` (b32/b96/b128: `count` VGPRs from `vDATA`), rj
`RjIsa/Logic/Cdna5/Lift/LaneStore.lean:105-118` (b32). capture: as the loads; **A-CAPTURE**.
counter: rj `RjIsa/Mem/Cdna5/Gen/Meta.lean:685` (1544), `:686` (1545), `:688` (1547), `:689`
(1548); rj `RjIsa/Mem/Issue.lean:215-223`. writeback: rj `RjIsa/Mem/Pipeline.lean:299-345`;
**A-STORE-VIS**. memory: the class's FlatSpec lines; rj `RjIsa/Mem/Pipeline.lean:299-345`. order:
`evInOrder`. wait, end: none.

**1168 `v_pk_max_i16`, 307-310 `v_cvt_f32_ubyte0..3_e32`, 382 `v_cvt_u32_u16_e32`**
(`vecValuRow`, version 7): encoding: rj `RjIsa/Exec/Families/Cdna5/Vfp.lean:742-743` (1168),
`:66-73` (307-310), rj `RjIsa/Exec/Families/Cdna5/Gen/VintIndex.lean:48` (382). registers: rj
`RjIsa/Exec/Families/Cdna5/Gen/Vfp9.lean:281-290` (1168), `Gen/Vfp0.lean:220-232, 234-246,
248-260, 262-274` (307-310), `Gen/VintAlu.lean:282-291` (382), with the encoding line. capture,
counter, writeback, memory: the ALU-path cells (`evAlu`). order, wait, end: none.

**159 `s_endpgm`**: encoding: rj `RjIsa/Exec/Families/Cdna5/Sctrl.lean:117`. registers: rj `RjIsa/Glue/Cdna5/ScalarCtrl.lean:221`. capture: rj `RjIsa/Machine/Cdna5/Isa.lean:44-48`; rj `RjIsa/Mem/Cdna5/Gen/Meta.lean:389-`; rj `RjIsa/Logic/Cdna5/Wave.lean:183-186`. counter: rj `RjIsa/Machine/Cdna5/Isa.lean:44-48`; rj `RjIsa/Mem/Cdna5/Gen/Meta.lean:389-`; rj `RjIsa/Logic/Cdna5/Wave.lean:183-186`. writeback: rj `RjIsa/Machine/Cdna5/Isa.lean:44-48`; rj `RjIsa/Mem/Cdna5/Gen/Meta.lean:389-`; rj `RjIsa/Logic/Cdna5/Wave.lean:183-186`. memory: rj `RjIsa/Machine/Cdna5/Isa.lean:44-48`; rj `RjIsa/Mem/Cdna5/Gen/Meta.lean:389-`; rj `RjIsa/Logic/Cdna5/Wave.lean:183-186`. order: rj `RjIsa/Machine/Cdna5/Isa.lean:44-48`; rj `RjIsa/Mem/Cdna5/Gen/Meta.lean:389-`; rj `RjIsa/Logic/Cdna5/Wave.lean:183-186`. wait: rj `RjIsa/Glue/Cdna5/ScalarCtrl.lean:276-301`. end: rj `RjIsa/Exec/Event.lean:101-104`; rj `RjIsa/Machine/Step.lean:39-53`; rocjitsu `vm/amdgpu/wavefront.cpp:397-405`; **A-END**.

**151 `s_code_end`**: encoding: rj `RjIsa/Exec/Families/Cdna5/Sctrl.lean:116`. registers: **A-NOTEXEC**. capture: rj `RjIsa/Machine/Cdna5/Isa.lean:44-48`; rj `RjIsa/Mem/Cdna5/Gen/Meta.lean:389-`; rj `RjIsa/Logic/Cdna5/Wave.lean:183-186`. counter: rj `RjIsa/Machine/Cdna5/Isa.lean:44-48`; rj `RjIsa/Mem/Cdna5/Gen/Meta.lean:389-`; rj `RjIsa/Logic/Cdna5/Wave.lean:183-186`. writeback: rj `RjIsa/Machine/Cdna5/Isa.lean:44-48`; rj `RjIsa/Mem/Cdna5/Gen/Meta.lean:389-`; rj `RjIsa/Logic/Cdna5/Wave.lean:183-186`. memory: rj `RjIsa/Machine/Cdna5/Isa.lean:44-48`; rj `RjIsa/Mem/Cdna5/Gen/Meta.lean:389-`; rj `RjIsa/Logic/Cdna5/Wave.lean:183-186`. order: rj `RjIsa/Machine/Cdna5/Isa.lean:44-48`; rj `RjIsa/Mem/Cdna5/Gen/Meta.lean:389-`; rj `RjIsa/Logic/Cdna5/Wave.lean:183-186`. wait: rj `RjIsa/Glue/Cdna5/ScalarCtrl.lean:276-301`. end: **A-NOTEXEC**.

### 3.1 The ordered checker of the vector classes (`RjLLVM/Timing/VecCheck.lean`)

`Check` lets the outstanding requests complete in any order, so it rejects
`s_wait_loadcnt N` with `N > 0` while a load may be outstanding (`waitNonZero`), and two
outstanding stores (`memConflict`). The vector kernels of llvm/llvm-project#252830 use both.
`vtiming` checks them in the ordered model `VStep`: a request of an `inOrder` row completes only
when no older outstanding request of its counter remains (R-ORDER); the others complete in any
order, as in `Check`.

* Decoder `vDecodeText`: the classes of `vecClasses` take their registers from the decoded fields
  (`vecRegs`: a store reads all its data VGPRs, a load writes its whole destination VGPR; SADDR
  mode only, sources a 32-bit VGPR, a `.l` half of `v0`-`v127`, an SGPR of at most 32 bits or a
  constant). Every other class goes through `classifyX` and `effOf`. A class without a row, or
  an operand outside the set, gives UNKNOWN.
* `s_wait_<c> N`, `N > 0`, when every abstract request of `c` is in order: the request `a` stays
  only if the tokens of the requests of `c` issued at or after `a` are at most `N` (`vAbsWait`).
* Two stores of one in-order class do not conflict (`vMemClash`).
* `vcheck_sound`: `vCheckOk P = true → VScoreboardSafe P` (every issue of every reachable state
  of `VStep` meets `VSafeIssue`); `vtiming_sound` on a text. The invariant `vpending_sound` adds
  to the one of `check_sound` that the outstanding requests of an in-order class are closed
  upwards (every younger abstract request of the class is also outstanding).

Test cases (`scripts/test_timing.sh`, `vcases`; pinned in `RjLLVMTest/Timing.lean`; address =
byte offset from the kernel entry):

| case | body | verdict |
|---|---|---|
| `v_max_base`, `v_max_head` | `t_max_i16_v_test_imax_sge_v3i16` O3-sdag | ok |
| `v_cvt_base`, `v_cvt_head` | `t_cvt_f32_ubyte_load_v7i8_to_v7f32` O3-sdag | ok |
| `v_cvta_base`, `v_cvta_head` | the adapted cvt kernel | ok |
| `t_vmax_nowait` | `v_max_base`, `s_wait_loadcnt 0x3` → `s_nop 0` | reject 0x70 `readPending:v1@0x3c writePending:v1@0x3c` |
| `t_vmax_wait_high` | `v_max_base`, `s_wait_loadcnt 0x2` → `0x3` | reject 0x78 `readPending:v2@0x48 writePending:v2@0x48` |
| `t_vcvt_nowait` | `v_cvt_base`, `s_wait_loadcnt 0x2` → `s_nop 0` | reject 0x5c `readPending:v0@0x34` |
| `t_vcvt_wait_high` | `v_cvt_base`, `s_wait_loadcnt 0x1` → `0x2` | reject 0x64 `readPending:v1@0x40` |
| `t_vcvt_store_src` | `v_cvt_base`, `v_cvt_f32_ubyte0 v0` after `global_store_b128 v[0:3]` | reject 0x90 `overwriteUncaptured:v0@0x84` |

**Level 2 (checked-async) does not cover these classes** (UNKNOWN). `RjLLVM/Timing/IsaAsync.lean`
maps the body type `TI` of `RjLLVM.Gen.Target` to lean-rj-isa operations (`isaOp`, `:70-87`) and
projects every run of the lean-rj-isa mode on `WStep`, the any-order model of `Check`; the vector
bodies need the ordered model (`Check` rejects them). A local extension needs, for each class, the
synchronous step of the operation as a machine step (`*_schedule`). lean-rj-isa at the pin has
them only for `global_load_b32` (`lloadOp`, `RjIsa/Logic/Cdna5/AsyncOps.lean:147-150`;
`lload_schedule`, `:222-238`, through `LLoadAt`, `Lift/LaneLoad.lean:882-885`) and
`global_store_b32/b64` (`lstoreOp`, `:152-154`, `4 * cnt` bytes; `lstore_schedule`, `:240-253`,
through `lstoreAt_of` with `hcnt : cnt = 1 ∨ cnt = 2`, `Lift/LaneProg.lean:174`). Missing: an
operation and a schedule theorem for `global_load_u8/u16` (a zero-extending sub-dword
`lloadW`), `global_store_b16` (a 2-byte `lstoreMem`, not `4 * cnt`) and `global_store_b96/b128`
(`cnt = 3, 4`), and a projection of the mode's R-ORDER completion (`AsyncMode.lean:188-191,
240-243`) on `VStep`.

## 4. Decoded effects (C1.2)

`decodeText text` decodes the whole kernel text with the lean-rj-isa gfx1250 decoder
(`Decode.Cdna5.decodeWindow`, as `RjLLVM/Gen/Target/Analyze.lean`), classifies each instruction
into `Op` (`.ti t` for the body classes of `RjLLVM.Gen.Target.classify`, plus `waitX`, `setreg`,
`smovImm`, `vnop`, `snop`, `endpgm`, `codeEnd`, `waitUnknown`; a prefetch is `.ti (TI.nop ..)`), and fails with the
word offset on a decode failure or an unsupported class. `effOf d : Option Eff` builds the effect
summary from the operand fields and the table row.

```lean
structure Eff where
  rd : List Reg := []        -- read at issue, or at the capture of a request
  wr : List Reg := []        -- written in the issue step
  pw : List Reg := []        -- written at completion (not ready until then)
  req : Bool := false        -- issues a memory request
  ctr : Option Ctr := none
  inc : Nat := 0
  xc : Bool := false         -- XCNT counts it until capture
  mr : Bool := false
  mw : Bool := false
  wait : Option WaitK := none
  isEnd : Bool := false
```

**Proved** (`decode_effects_sound (i : TI) : EffSound i`), for every body operation `TI`
(`sload`, `smov`, `vmov`, `vbin`, `vtern`, `lload`, `lstore`, `wait`, `nop`), on the step
`TI.wave`/`TI.mem` that `RjLLVM.Gen.Target.minv_ti` identifies with the machine step:

1. `frame`: a cell outside every register of `TI.wr` (other than the PC) keeps its value;
2. `dep`: every non-PC cell after the step depends only on its value before, the registers of
   `TI.rd` and the bytes of `TI.mrd`;
3. `memFrame`: a byte outside `TI.mwr` keeps its value;
4. `memDep`: the bytes after the step depend only on the bytes before and the registers of `TI.rd`;
5. `footDep`: `TI.mrd`, `TI.mwr` depend only on the registers of `TI.rd`.

`machine_step_effects` states 1. and 3. for `(mmachine cfg Exec.Table.forms5 inp).step` under
`MInv` and `∀ k, inp.releases k = []`. `TI.rd_sub_op`: `Op.rd` contains `TI.rd`.

**UNKNOWN (table evidence only, `Op.proved = false`)**: `s_setreg_imm32_b32`, `s_mov_b64` of an
inline constant, `v_nop`, `s_nop`, `s_wait_xcnt`, `s_endpgm`,
`s_code_end`. Their summaries rest on the cited code locations, not on a proof.

## 5. The asynchronous state and the checker (C1.3, C2)

The model is over a straight-line program `P : List Eff`.

```lean
structure Req where
  pos : Nat; ctr : Option Ctr; inc : Nat; xc : Bool
  dst : List Reg; src : List Reg; mr : Bool; mw : Bool
structure Pend where
  req : Req
  cap : Bool                       -- sources captured
structure AsyncState where
  k : Nat                          -- next instruction
  out : List Pend                  -- outstanding requests, issue order
  ended : Bool                     -- s_endpgm issued
-- derived: counter c = tokens of out; notReady = dst of out; invisible = stores in out

inductive AStep (P : List Eff) : AsyncState → AsyncState → Prop
  | issue {st : AsyncState} {e : Eff} : st.ended = false → P[st.k]? = some e → e.Enabled st.out →
      AStep P st ⟨st.k + 1, e.issueOut st.k st.out, e.isEnd⟩
  | capture {k : Nat} {ended : Bool} (l₁ l₂ : List Pend) (r : Req) :
      AStep P ⟨k, l₁ ++ ⟨r, false⟩ :: l₂, ended⟩ ⟨k, l₁ ++ ⟨r, true⟩ :: l₂, ended⟩
  | complete {k : Nat} {ended : Bool} (l₁ l₂ : List Pend) (r : Req) :
      AStep P ⟨k, l₁ ++ ⟨r, true⟩ :: l₂, ended⟩ ⟨k, l₁ ++ l₂, ended⟩

def AsyncState.Halted (st : AsyncState) : Prop := st.ended = true ∧ ∀ p ∈ st.out, p.req.ctr = none
```

`Eff.Enabled`: `s_wait_<c> n` issues when `counter c ≤ n`; `s_wait_xcnt n` when at most `n`
XCNT-counted requests are uncaptured. rocjitsu's runs are the runs where every request captures
and completes right after its issue.

**Abstract state** `AbsState := List (Req × Bool)` (request, "maybe uncaptured"). `absStep`:
`s_wait_<c> 0` removes the requests of `c`, `s_wait_xcnt 0` clears the flag of XCNT requests,
nothing else removes or clears (a non-zero threshold clears nothing); a request joins flagged.

```lean
theorem pending_sound {P : List Eff} (hwf : WF P) {st : AsyncState} (h : Reach P st) :
    st.k ≤ P.length ∧ Sim st.out (absAt P st.k) ∧
      ∀ p ∈ st.out, p.req.ctr.isSome = true → 0 < p.req.inc
-- Sim out A: (out.map (·.req)).Sublist (A.map (·.1)) ∧ ∀ p ∈ out, p.cap = false → (p.req, true) ∈ A
theorem notReady_sound  : ∀ r ∈ st.notReady, ∃ a ∈ absAt P st.k, r ∈ a.1.dst
theorem counter_sound   : st.counter c ≤ tokens ((absAt P st.k).map (·.1)) c
```

**Checker rules** (`okAt A e`, one instruction against the abstract state before it):

| Rule | Rejects |
|---|---|
| `readPending` | `e` reads a destination of an abstract request |
| `writePending` | `e` writes (now or at completion) a destination of an abstract request |
| `overwriteUncaptured` | `e` writes a source of a request that may be uncaptured |
| `memConflict` | `e` is a memory request and conflicts with an outstanding one (one writes; all footprints may overlap) |
| `waitNonZero` | a wait with threshold ≠ 0 while a request it would have to cover is abstractly outstanding |
| `unknownWait` | an `s_wait_*` class the table does not cover |
| `counterOverflow`, `xcntOverflow` | a counter could pass its maximum (saturation would break A-WAIT0) |

`checkOk P : Bool := wfB P && endShape P && (checkFrom P 0 []).isNone`.

```lean
structure SafeIssue (e : Eff) (out : List Pend) : Prop   -- the rules above, on concrete `out`
def ScoreboardSafe (P : List Eff) : Prop :=
  ∀ st, Reach P st → st.ended = false → ∀ e, P[st.k]? = some e → SafeIssue e st.out
theorem check_sound {P : List Eff} (h : checkOk P = true) : ScoreboardSafe P
theorem check_end {P : List Eff} (h : checkOk P = true) : endShape P = true
def timing (text : Array (BitVec 32)) : Verdict      -- ok | reject word vs | notCovered word why
theorem timing_sound {text : Array (BitVec 32)} (h : timingOk text = true) :
    ∃ ds P, decodeText text = .ok ds ∧ effects ds = .ok P ∧ checkOk P = true ∧
      ScoreboardSafe P
```

Axioms: `pending_sound` uses `propext, Quot.sound`; `check_sound`, `timing_sound`,
`decode_effects_sound`, `machine_step_effects` and the tests use `propext, Classical.choice,
Quot.sound`; `table_evidenced`, `table_counter_meta` use `propext`.

## 6. The wait mutants (C4)

`scripts/mutate.py` patches `kernel.hsaco`; it checks the objdump text at each address, so the
addresses come from the fixture's disassembly, and the checker decodes the mutated words itself.
`scripts/test_timing.sh` runs every case; `RjLLVMTest/Timing.lean` proves each verdict by
`kernel_rfl`. Rule text: `rule:register@address of the conflicting request`. A `notCovered`
verdict would fail the case (it is not a pass).

| Case | Fixture | Change | Verdict | Rule that fired |
|---|---|---|---|---|
| fixtures (6) | all | none | ok | - |
| t_no_kmwait | add3_i32 | `s_wait_kmcnt 0` @0x1624 → `s_nop 0` | reject 0x162c | readPending:s6@0x161c, readPending:s7@0x161c |
| t_kmwait_load | add3_i32 | `s_wait_kmcnt 0` → `s_wait_loadcnt 0` (wrong counter) | reject 0x162c | readPending:s6@0x161c, readPending:s7@0x161c |
| t_kmwait1 | add3_i32 | `s_wait_kmcnt 0` → `s_wait_kmcnt 1` | reject 0x1624 | waitNonZero@0x161c |
| t_late_loadwait | add3_i32 | `s_wait_loadcnt 0` moved after the ADD3 (ADD3 @0x1650, wait @0x1658) | reject 0x1650 | readPending:v1@0x162c, writePending:v1@0x162c, readPending:v2@0x1638, readPending:v3@0x1644 |
| t_loadwait1 | add3_i32 | `s_wait_loadcnt 0` → `s_wait_loadcnt 1` | reject 0x1650 | waitNonZero@0x162c, @0x1638, @0x1644 |
| t_loadwait_km | add3_i32 | `s_wait_loadcnt 0` → `s_wait_kmcnt 0` (wrong counter) | reject 0x1654 | readPending:v1@0x162c, writePending:v1@0x162c, readPending:v2@0x1638, readPending:v3@0x1644 |
| t_unknown_wait | add3_i32 | `s_wait_loadcnt 0` → `s_wait_dscnt 0` | reject 0x1650 | unknownWait |
| t_store_src | add3_i32 | store before the ADD3 that rewrites its data `v1` | reject 0x1660 | overwriteUncaptured:v1@0x1654 |
| t_mem_conflict | add3_i32 | third load → `global_store_b32 v0, v0, s[4:5]` | reject 0x1644 | memConflict@0x162c, memConflict@0x1638 |
| t_indep_alu | add3_i32 | positive: `v_mov_b32 v4, 0` in place of `s_clause`, waits kept | ok | - |
| t_indep_alu_v0 | add3_i32 | positive: `v_mov_b32 v4, v0` in place of `s_clause`, waits kept | ok | - |
| t_no_xcnt | add3_i32_O0 | `s_wait_xcnt 0` @0x1668 → `s_nop 0` | reject 0x166c | overwriteUncaptured:s2/s3@0x1650, @0x1658, @0x1660 |
| t_xcnt1 | add3_i32_O0 | `s_wait_xcnt 0` → `s_wait_xcnt 1` | reject 0x1668 | waitNonZero@0x1650, @0x1658, @0x1660 |
| t_dup_load | add3_i32_O0 | `s_wait_kmcnt 0` @0x1628 → `s_nop 0` | reject 0x162c | writePending:s0@0x1620, writePending:s1@0x1620 |
| t_overlap_nowait | add3_i32_O0 | `s_wait_kmcnt 0` @0x1674 (after `s_load_b64 s[2:3], s[2:3]`) → `s_nop 0` | reject 0x1678 | readPending:s6@0x1658, readPending:s7@0x1658 |

The unmutated `add3_i32_O0` passes: `s_load_b64 s[2:3], s[2:3]` reads its source at its capture
point, before its own completion writes it (A-CAPTURE), and the preceding `s_wait_xcnt 0` makes
sure the three earlier loads have captured `s[2:3]`. `t_no_xcnt` shows the rule that needs it.

Run: `scripts/test_timing.sh` (`test_timing: 21 passed, 0 failed`).

## 7. The asynchronous machine and checked-async (PR 06)

lean-rj-isa is not changed: its machine still completes every request at issue (§1). PR 06
defines the asynchronous wave machine in this repository, over the decoded body, and connects it
to the actual machine through the synchronous per-instruction run `trun` of PR 04.

### 7.1 The machine (`RjLLVM/Timing/Async.lean`)

The program `WProg` is the body `P : List TI`, the effect list `E` of the whole kernel text and
the index `k0` of the body's first instruction in `E` (4 for the elementwise kernels: the
prologue is `s_setreg_imm32_b32`, `s_mov_b64`, `v_nop`, `global_prefetch_b8`).
`compatTI t e` (checked by `WProg.okB`, proved for every kernel in `RjLLVM/Timing/Compat.lean`) says that `e` over-approximates `t`: `e.rd`
contains `t.rd`; an ALU instruction has no request and writes in `e.wr ++ e.pw`; a load is a
memory read that writes in `e.pw`; a store is a memory write.

```lean
structure WPend where
  j : Nat; t : TI; e : Eff
  si : WaveState cfg                 -- the wave at the issue (EXEC, addresses, footprint)
  cap : Option (WaveState cfg)       -- the wave at the capture point, once captured
structure WState where
  k : Nat; s : WaveState cfg; M : Bytes; out : List WPend; ended : Bool
def WState.Halted (st : WState) : Prop := st.ended = true ∧ st.out = []        -- A-END
inductive WStep (A : WProg) : WState → WState → Prop
  | alu   : P[k]? = some t → E[k0+k]? = some e → t.kind = .alu → e.Enabled (pends out) →
            WStep A ⟨k, s, M, out, false⟩ ⟨k+1, t.wave s M, t.mem s M, out, false⟩
  | req   : P[k]? = some t → E[k0+k]? = some e → t.kind ≠ .alu → e.Enabled (pends out) →
            WStep A ⟨k, s, M, out, false⟩ ⟨k+1, issuePost s [] t.size, M, out ++ [⟨k, t, e, s, none⟩], false⟩
  | endp  : E[k0 + P.length]? = some e → e.isEnd → e.Enabled (pends out) →
            WStep A ⟨P.length, s, M, out, false⟩ ⟨P.length, s, M, out, true⟩
  | capture (l₁ l₂ p) : p.cap = none →
            WStep A ⟨k, s, M, l₁ ++ p :: l₂, en⟩ ⟨k, s, M, l₁ ++ {p with cap := some s} :: l₂, en⟩
  | complete (l₁ l₂ p sc) : p.cap = some sc →
            WStep A ⟨k, s, M, l₁ ++ p :: l₂, en⟩ ⟨k, applyWrites s (p.t.ws sc M), p.t.mem sc M, l₁ ++ l₂, en⟩
  | idle  : WStep A st st
structure Fair (f : Nat → WState) : Prop where
  complete : ∀ n, ∀ p ∈ (f n).out, ∃ m, n ≤ m ∧ ∀ q ∈ (f m).out, q.j ≠ p.j
  sched : ∀ n, ¬ (f n).Halted → (f n).out = [] → ∃ m, n ≤ m ∧ f (m + 1) ≠ f m
```

Where each assumption is in the model:

| Assumption | In the model |
|---|---|
| A-ASYNC | `complete` takes any outstanding captured request (any position `l₁ ++ p :: l₂`), at any later step |
| A-CAPTURE | `capture` at any step after the issue; `complete` needs the capture; the completion uses the captured wave `sc` (store data, addresses, EXEC); `footprint_issue`: the footprint at the capture is the footprint at the issue |
| A-WAIT0 | an issue needs `e.Enabled` on the outstanding requests (`tokens ≤ n`, `uncapturedX ≤ n`) |
| A-STORE-VIS | a store's bytes appear at its completion; an earlier visibility is not observable in the wave, since `SafeIssue.mem` allows no other memory request while a store is outstanding |
| A-PREFETCH | a prefetch (prologue or body) is `TI.nop`: no request, no counter, no register write; the hardware's prefetch changes nothing |
| A-END | `Halted` needs `ended` and no outstanding request |
| A-NOTEXEC | `s_code_end` is not in the body; `WProg.okB` needs `s_endpgm` right after it |

Fairness (`Fair`) is a hypothesis of progress only. The environment model `NoExternalReleases`
is a hypothesis of the link to the machine only. `asyncAssumptions` lists the six ids; they are
entries of `assumptions` (`asyncAssumptions_named`).

### 7.2 Results

```lean
-- (a) projection and safety: no fairness
theorem astep_proj (hA : A.Ok) (hb : BaseOk base) (h : WStep A st st') :
    Check.AStep A.E (proj A base st) (proj A base st') ∨ proj A base st = proj A base st'
theorem async_safe (hA : A.Ok) (hb : BaseOk base) (hbase : Reach A.E ⟨A.k0, base, false⟩)
    (hsafe : ScoreboardSafe A.E) (h : WReach A σ0 st) (hend : st.ended = false)
    (he : A.E[A.k0 + st.k]? = some e) : SafeIssue e (base ++ st.pends A.k0)
-- (b) simulation
structure Sim (A : WProg) (σ0) (st : WState) : Prop   -- ready / dst / src / memNoStore / memStore / memLoad / pair
theorem sim_step (hA : A.Ok) (hS : Sim A σ0 st) (hsafe : …SafeIssue of the next issue…)
    (h : WStep A st st') : Sim A σ0 st'
theorem sim_step_sync (h : WStep A st st') : st'.k = st.k ∨ st'.k = st.k + 1
theorem async_refines_sync (hA : A.Ok) (hb : BaseOk base) (hbase : Reach A.E ⟨A.k0, base, false⟩)
    (hsafe : ScoreboardSafe A.E) (h : WReach A σ0 st) (hH : st.Halted) :
    (∀ x, x ≠ .pcLo → x ≠ .pcHi → st.s.readCell x = (trun A.P σ0).1.readCell x) ∧
      st.M = (trun A.P σ0).2
-- (c) progress
theorem wait_blocked (h : ¬ e.Enabled (st.pends k0)) : st.out ≠ []
theorem no_deadlock (hA : A.Ok) (h : WReach A σ0 st) (hH : ¬ st.Halted) : ∃ st', WStep A st st' ∧ st' ≠ st
theorem can_halt (hA : A.Ok) (σ0) : ∃ st, WReach A σ0 st ∧ st.Halted
theorem fair_run_halts (hrun : WRun A σ0 f) (hfair : Fair f) : ∃ n, (f n).Halted
-- (d) the machine
theorem ew_trun_halt … : ∃ v, Reach (mstep cfg Table.forms5 inp) noExit (stR F bases bufs args) (.halt v) ∧
    (∀ o, Reach … o → o.Done → o = .halt v) ∧
    v.cu.mem.vm.mem.get = (trun r.prog (bodyEntry F bases bufs args inp)).2
```

`Sim A σ0 st` relates `st` to `syncAt A σ0 st.k = trun (P.take st.k) σ0`: a register cell that
no outstanding request writes is equal (`ready`); a destination cell of an outstanding request
`p` still has its value before `p` and the synchronous state has the value `p`'s synchronous
step wrote (`dst`); the sources of `p` at its issue and at its capture point are its synchronous
sources (`src`); with no outstanding store the memories are equal, an outstanding store is the
only request and the synchronous memory is the memory after it, an outstanding load leaves the
synchronous memory unchanged (`memNoStore`, `memStore`, `memLoad`: the pending store is an
overlay); outstanding requests have disjoint destinations and respect each other's sources
(`pair`). The proof uses `TI.dep`, `TI.frame`, `TI.ws_dep`, `TI.mem_dep`, `TI.foot_dep`,
`TI.ws_sub` and the fields `rd`, `wr`, `src`, `mem` of `SafeIssue`.

### 7.3 Checked-async (`RjLLVM/Refinement/Async.lean`)

```lean
structure EWCheckedAsync (D dl B name sp) (F : ObjFacts B name sp.params body) (Full) (P : List TI) (k0 : Nat) : Prop where
  sync : EWCheckedSync D dl B name sp F Full
  code : (∀ b, BodyFacts b body 0 P) ∧ asyncOkB (ewText body) k0 P = true ∧
    (∃ ds, decodeText (ewText body) = .ok ds ∧ effects ds = .ok (ewEffects body) ∧ bodyOpsB ds k0 P = true) ∧
    checkOk (ewEffects body) = true ∧ ScoreboardSafe (ewEffects body)
  asyncSafe : ∀ i inp st, WReach (ewAProg body P k0) (bodyEntry F i.bases i.bufs i.args inp) st →
    st.ended = false → ∀ e, (ewEffects body)[k0 + st.k]? = some e → SafeIssue e (ewBase body P k0 ++ st.pends k0)
  asyncRefinesSync : ∀ i inp st, WReach … st → st.Halted →
    (∀ x, x ≠ .pcLo → x ≠ .pcHi → st.s.readCell x = (trun P (bodyEntry …)).1.readCell x) ∧ st.M = (trun P (bodyEntry …)).2
  asyncObs : ∀ i, ewC sp i → ∀ inp, NoExternalReleases inp → ∀ st, WReach … st → st.Halted →
    ∃ v, Reach (mstep cfg Table.forms5 inp) noExit (stR F i.bases i.bufs i.args) (.halt v) ∧
      (∀ o, Reach … o → o.Done → o = .halt v) ∧ v.cu.mem.vm.mem.get = st.M ∧ tgtObs st.M = ewObs sp F i
  asyncComplete : ∀ i inp f, WRun (ewAProg body P k0) (bodyEntry …) f → Fair f → ∃ n, (f n).Halted
  asyncCanComplete : ∀ i inp, ∃ st, WReach … st ∧ st.Halted
  assumptions : asyncAssumptions = ["A-ASYNC", "A-CAPTURE", "A-WAIT0", "A-STORE-VIS", "A-PREFETCH", "A-END"] ∧
    ∀ a ∈ asyncAssumptions, a ∈ RjLLVM.Timing.assumptions.map (·.1)
  envModel : ∀ i p, (ewTgt F).init i p → NoExternalReleases p.1
  -- the lean-rj-isa asynchronous mode on the body (§7.5); Ri := isaProg (ewAProg body P k0)
  isaProject : ∀ i inp st, AsyncMode.Reach Ri (bodyEntry …) st → WReach (ewAProg body P k0) (bodyEntry …) (toW _ st)
  isaSafe : ∀ i inp st, AsyncMode.Reach Ri (bodyEntry …) st → st.ended = false →
    ∀ e, (ewEffects body)[k0 + st.k]? = some e → SafeIssue e (ewBase body P k0 ++ (toW _ st).pends k0)
  isaRefinesSync : ∀ i inp st, AsyncMode.Reach Ri (bodyEntry …) st → st.Halted →
    (∀ x, x ≠ .pcLo → x ≠ .pcHi → st.s.readCell x = (trun P (bodyEntry …)).1.readCell x) ∧ st.M = (trun P (bodyEntry …)).2
  isaObs : ∀ i, ewC sp i → ∀ inp, NoExternalReleases inp → ∀ st, AsyncMode.Reach Ri (bodyEntry …) st → st.Halted →
    ∃ v, Reach (mstep cfg Table.forms5 inp) noExit (stR F i.bases i.bufs i.args) (.halt v) ∧
      (∀ o, Reach … o → o.Done → o = .halt v) ∧ v.cu.mem.vm.mem.get = st.M ∧ tgtObs st.M = ewObs sp F i
  isaComplete : ∀ i inp f, AsyncMode.Run Ri (bodyEntry …) f → AsyncMode.Fair f → ∃ n, (f n).Halted
  isaCanComplete : ∀ i inp, ∃ st, AsyncMode.Reach Ri (bodyEntry …) st ∧ st.Halted
  isaModel : isaCovered = ["A-ASYNC", "A-WAIT0", "A-END"] ∧
    isaAssumptions = ["A-CAPTURE", "A-STORE-VIS", "A-PREFETCH"] ∧
    (∀ a ∈ asyncAssumptions, a ∈ isaCovered ∨ a ∈ isaAssumptions) ∧
    AsyncMode.assumed = ["R-CAPTURE", "R-DATA"]
```

`asyncObs` with `sync.projected` transfers the PR 04 refinement: the observation of every
complete asynchronous run is the observation `ewObs sp F i` that the source allows.

Instances (`RjLLVM/Refinement/AsyncExamples.lean`), each from the code object bytes, the
`BodyFacts` of PR 04, and `asyncOkB (ewText body) 4 prog = true` by `decide +kernel` (this runs
`timingOk` on the kernel text):

* `RjLLVM.Refinement.Async.Examples.FillI32.checked_async`
* `RjLLVM.Refinement.Async.Examples.Add3I32.checked_async` (`-O3`)
* `RjLLVM.Refinement.Async.Examples.Add3I32O0.checked_async` (`-O0`)

Axioms of all PR 06 results: `propext, Classical.choice, Quot.sound`.

### 7.4 What is not proved

1. `WStep` is still defined in this repository; §7.5 proves that every run of lean-rj-isa's
   asynchronous mode on the body is a run of `WStep`, not the converse, and not that the
   hardware is a run of the mode. The mode's own rules R-CAPTURE and R-DATA are assumptions
   (rocjitsu's executor captures and writes back at the issue, which is the synchronous
   schedule). So "every hardware execution of the body is a run of the lean-rj-isa mode" rests on
   the cited rocjitsu rules, R-CAPTURE and R-DATA.
2. `compatTI` is proved for every kernel (`RjLLVM/Timing/Compat.lean`). The form
   `∀ d t e, d.op = .ti t → effOf d = some e → compatTI t e` is false for an arbitrary `DI`
   value, which can pair any class with any operation (`compat_needs_class`: class 292 with a
   `global_load_b32`). The proved form needs the class: `tiClasses` lists the classes of
   `classify` with the kind of their `TI` (`classify_clsOk`), `table_fits` checks the table row
   of each (by `decide`), and `compat_classify` gives
   `classify dec n = some t → effOf ⟨k, dec.cls, n, imm, .ti t⟩ = some e → compatTI t e`.
   `decodeText` makes only well-formed `DI` values (`decodeText_wf`), and `opMatch_compat`
   covers the class-173 `waitX`. For a text: `body_compat` and `body_ok` give the `compatTI`
   and body parts of `WProg.Ok` from `decodeText`, `effects` and `bodyOpsB`; `okB_eq_end`:
   `WProg.okB` is then its end check only. `timingOk`, `prefixOkB`, `bodyOpsB` and the end
   check stay per-kernel checks: the target analysis does not give them.
3. The prologue and `s_endpgm` run in the synchronous model (`bodyEntry`, `ew_launch_halt`).
   The prologue has no counted request (`prefixOkB`); its prefetch issues none (`TI.nop`,
   A-PREFETCH).
4. One wave; other waves and external wait-counter releases are excluded (`NoExternalReleases`).

### 7.5 The lean-rj-isa asynchronous mode on the body (`RjLLVM/Timing/IsaAsync.lean`)

lean-rj-isa `e9aa4820db64` (branch `async-model`) adds `RjIsa.Machine.AsyncMode` (§1, last
bullet) and the gfx1250 operations `RjIsa.Logic.Cdna5.AsyncOps` (`sloadOp`, `lloadOp`,
`lstoreOp`, `aluOp`, `xwaitOp`, `endOp`). The current pin also requires
`SameXGroup` at issue and `XReady` at capture. The projection into `WStep` forgets these
extra restrictions, so the safety argument still covers every ISA schedule. The synchronous
machine is unchanged. Its rules and
their basis (`AsyncMode.rules`):

| Rule | Basis |
|---|---|
| R-ISSUE: an issue records a pending request and adds its tokens; no stall on a pending result | rocjitsu `memory_wait_scoreboard.cpp:1958-1981`, `:2049-2070`; lean-rj-isa `Mem.Issue.tokensOf` |
| R-COUNT: LOADcnt/STOREcnt/KMcnt = tokens of the pending requests (issued − retired) | rocjitsu `memory_wait_scoreboard.h:280-283` |
| R-XCNT: XCNT counts a pending XCNT request until its capture; completion implies capture | rocjitsu `compute_unit.cpp:2526-2545`, `memory_wait_scoreboard.h:191-193`, `memory_wait_scoreboard.cpp:2327-2354` |
| R-CAPTURE: one capture point between issue and completion | **assumption** (rocjitsu `compute_unit.cpp:2526-2545` keeps sources until XCNT retires; LLVM `SIInsertWaitcnts.cpp:2608-2609`) |
| R-ORDER: a captured request completes when no older pending request of its order class remains; SMEM has no class | rocjitsu `memory_wait_scoreboard.h:345-347`, `memory_wait_scoreboard.cpp:1998-2035` |
| R-DATA: a load reads bytes and writes registers at its completion; store bytes appear at its completion | **assumption** (rocjitsu `memory_wait_scoreboard.h:151` writes back eagerly: the synchronous schedule) |
| R-WAIT: `s_wait_<c>` continues when every counter with a threshold below its maximum is at or below it; `s_wait_xcnt n` when XCNT ≤ n | rocjitsu `memory_wait_scoreboard.cpp:2292-2325`, `wait_counters.h:159-169`, `:190-194`; lean-rj-isa `waitTarget` |
| R-END: `s_endpgm` ends the wave; it halts when every counter is zero | rocjitsu `wavefront.cpp:397-405`, `compute_unit.cpp:2935-2937`; lean-rj-isa `Event.apply .end_` |

lean-rj-isa results (axioms `propext, Classical.choice, Quot.sound`):

```lean
theorem AsyncMode.sync_schedule (σ0) (hb : ∀ i < n, ∀ o, P[i]? = some o → o.body.isEnd = false)
    (hn : n < P.length) (hend : ∃ g, P[n]? = some ⟨g, .endpgm⟩) :
    Reach P σ0 ⟨n, (srun (P.take n) σ0).1, (srun (P.take n) σ0).2, [], true⟩ ∧ State.Halted ⟨…⟩
theorem AsyncMode.no_deadlock (hP : Ends P n) (h : Reach P σ0 st) (hH : ¬ st.Halted) : ∃ st', Step P st st' ∧ st' ≠ st
theorem AsyncMode.can_halt (hP : Ends P n) (σ0) : ∃ st, Reach P σ0 st ∧ st.Halted
theorem AsyncMode.fair_run_halts (hP : Ends P n) (hrun : Run P σ0 f) (hfair : Fair f) : ∃ i, (f i).Halted
theorem AsyncMode.halted_out (hC : Counted P) (h : Reach P σ0 st) (hH : st.Halted) : st.out = []
-- the machine step is the synchronous run of the operation (one per instruction kind)
theorem AsyncOps.sload_schedule … (hJ : MInv inp b code w0 L st s M) (hpc : s.pc = b + 4 * k) :
    ∃ u, (mmachine cfg Table.forms5 inp).step b () st = .next u ∧
      MInv inp b code w0 L u ((sloadOp cls n D cnt S off).sync (s, M)).1 ((sloadOp …).sync (s, M)).2
-- likewise lload_schedule, lstore_schedule, alu_schedule
```

In this repository (`RjLLVM/Timing/IsaAsync.lean`):

* `isaOp t e`: the lean-rj-isa operation of body instruction `t` with effect `e`; `isaProg A`:
  the operations of the body, then `endOp`.
* `isaOkB A` (part of `asyncOkB`, so `decide +kernel` checks it per kernel): each request's
  counter, tokens and XCNT flag are its effect's, every request is counted, and the wait of each
  operation implies the wait of its effect.
* `toW A st`: the `WState` with the same index, wave, bytes, `ended`; each pending request with
  the instruction and the effect of its index.

```lean
theorem isa_step (hA : A.Ok) (hok : isaOkB A = true) (hI : IInv A st)
    (h : AsyncMode.Step (isaProg A) st st') : IInv A st' ∧ WStep A (toW A st) (toW A st')
theorem isa_reach (hA : A.Ok) (hok : isaOkB A = true) (h : AsyncMode.Reach (isaProg A) σ0 st) :
    IInv A st ∧ WReach A σ0 (toW A st)
theorem isa_safe … (h : AsyncMode.Reach (isaProg A) σ0 st) (hend : st.ended = false)
    (he : A.E[A.k0 + st.k]? = some e) : SafeIssue e (base ++ (toW A st).pends A.k0)
theorem isa_refines_sync … (h : AsyncMode.Reach (isaProg A) σ0 st) (hH : st.Halted) :
    (∀ x, x ≠ .pcLo → x ≠ .pcHi → st.s.readCell x = (trun A.P σ0).1.readCell x) ∧ st.M = (trun A.P σ0).2
theorem isa_fair_halts (hA : A.Ok) (hrun : AsyncMode.Run (isaProg A) σ0 f) (hfair : AsyncMode.Fair f) :
    ∃ n, (f n).Halted
theorem isa_can_halt (hA : A.Ok) (σ0) : ∃ st, AsyncMode.Reach (isaProg A) σ0 st ∧ st.Halted
```

`EWCheckedAsync` has the fields `isaProject`, `isaSafe`, `isaRefinesSync`, `isaObs`,
`isaComplete`, `isaCanComplete`, `isaModel` (§7.3); `ew_checked_async` proves them from
`asyncOkB` with no new hypothesis.

What stays an assumption, and why:

* **A-CAPTURE** (as R-CAPTURE): rocjitsu's executor reads the sources at the issue; the capture
  point at a later step is a gfx1250 rule (XNACK replay keeps the sources until XCNT retires)
  that no executable model in the chain runs.
* **A-STORE-VIS** (as R-DATA): rocjitsu writes the results back at the issue; that the bytes
  and the load results appear at the completion is a rule of the mode, not of rocjitsu.
* **A-PREFETCH**: a prefetch, in the prologue or in the body, is `TI.nop` for the checker and an
  ALU-path instruction with an empty body for the mode: no request, no counter, no write. That
  the hardware prefetch is the same no-op for every address is the assumption.
* **Fair**: `isaComplete` takes lean-rj-isa's `AsyncMode.Fair` (a hypothesis of progress only).
* The mode is the body of one wave; the prologue, other waves and external releases
  (`NoExternalReleases`) are outside it.
