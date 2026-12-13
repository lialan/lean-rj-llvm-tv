# Memory timing: asynchronous effects, scoreboard, wait mutants (plan §4 C1, C2, C4)

This file is the readable copy of the timing work of PR 05: what lean-rj-isa already models of
memory timing, the per-opcode timing table, the effect summaries of the decoded instructions, the
asynchronous state, the static scoreboard checker and the wait mutants.

**A passing timing check upgrades no certificate.** The certificates (`docs/certificates.md`)
still rest on the synchronous model of `docs/support.md` ("Assumptions of every result"). The
checker is evidence that the code's waits are sufficient in the asynchronous model below; PR 06
must prove that this model refines the synchronous one before any result may use it.

Modules:

| File | Contents |
|---|---|
| `RjLLVM/Timing/Table.lean` | the timing table as data (`table`, `tableVersion`), evidence per cell, the named assumptions, `table_evidenced`, `table_counter_meta`, `wait_targets` |
| `RjLLVM/Timing/DecodeEffects.lean` | `decodeText` (whole text), `Op`, `DI`, `effOf`, `Eff`; the register and memory summaries `TI.rd/wr/mrd/mwr`; `decode_effects_sound`, `machine_step_effects` |
| `RjLLVM/Timing/Check.lean` | `AsyncState`, `AStep`, `Reach`, the abstract state, `pending_sound`, the checker `checkOk`, `check_sound`, `timing`, `timing_sound` |
| `RjLLVMTest/Timing.lean` | the verdict of every fixture and mutant, by `kernel_rfl` |
| `scripts/test_timing.sh` | builds the mutants (`scripts/mutate.py`), reads their text (`scripts/text_words.py`), runs the checker, checks the rule that fires |

## 1. What lean-rj-isa models today (pin `c57c53c33c92`)

Paths are in `.lake/packages/lean-rj-isa`.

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
* **Lane lemmas.** `lload_post` (`RjIsa/Logic/Cdna5/Lift/LaneLoad.lean:593`) gives the
  destination lanes of a `global_load_b32` at its issue step; `LaneStore.lean`/`LaneRuns.lean`
  the bytes of a store.
* **In-flight regions.** `RjIsa/Logic/Export/Cdna5/Inflight.lean` (`PreInflight`: any counters,
  in-flight operations only the no-op prefetches) and `Wait.lean` (`PreWait`: the counters
  satisfy every wait target of the region). These are the only places where memory in flight is
  modelled, and only for operations with no register destination.

**Conclusion.** No asynchronous model exists: no outstanding request with a register
destination, no capture point, no XCNT, no reordering. PR 05 therefore builds the asynchronous
model at the level of effect summaries (§4), in lean-rj-llvm-tv. No lean-rj-isa change was needed
(the `async-model` branch was not created).

## 2. The named assumptions

Each is a rule of the asynchronous model that neither lean-rj-isa nor rocjitsu implements as
written (`assumptions` in `Table.lean`). A cell that cites only an assumption is evidence by
assumption: the assumption is part of every timing result.

| Id | Rule |
|---|---|
| A-ASYNC | A request completes at some step after its issue; outstanding requests complete in any order (the hardware order is one of them). |
| A-CAPTURE | A request reads its source registers at one capture point after its issue and no later than its completion; XCNT counts it until then; `s_wait_xcnt n` continues when at most `n` counted requests have uncaptured sources. |
| A-WAIT0 | `s_wait_<c> 0` continues only when no request of counter `c` is outstanding (every counted issue increments by ≥ 1, no saturation: the checker keeps `c ≤ Ctr.max`). |
| A-STORE-VIS | The bytes of a store are visible no later than its completion; before it, a read may see old or new bytes. |
| A-PREFETCH | `global_prefetch_b8` writes no register or byte, raises no fault, and no wait is known to cover the read of its sources. |
| A-END | Observation at dispatch completion: after `s_endpgm` the wave halts only when every counted request has completed. |
| A-NOTEXEC | `s_code_end` after `s_endpgm` is padding; no straight-line run reaches it. |

## 3. The per-opcode timing table (C1.1)

`tableVersion = "timing-table-1 (lean-rj-isa c57c53c33c92, rocjitsu e74d2436, LLVM dad0d102e174)"`.
The table covers every opcode of the kernel text of the six fixtures (`fill_i32`, `add3_i32`,
`add3_i32_O0`, `xorsub_i32`, `shlor_i32`, `madd_i32`), the `s_code_end` padding and `s_nop`
(the no-op of the mutants). `table_evidenced` proves that every cell has at least one source;
`effOf` refuses a row with an empty cell. The register lists of the checker come from the decoded
operand fields, not from the text columns. "capture point ≤ completion (XCNT)" means: sources read
at a point between issue and completion, counted by XCNT until then.

Not covered (gives UNKNOWN): any other class, e.g. `s_set_pc_i64` and `s_wait_loadcnt_dscnt`
(176) of `fixtures/add3_fn`; the waits 144, 145, 172, 174, 176-179 are recognised and rejected
as `unknownWait`.

| cls | opcode | encoding | reads | writes | capture | counter | writeback | memory | order | wait | end |
|---|---|---|---|---|---|---|---|---|---|---|---|
| 187 | `s_setreg_imm32_b32` | SOPK + literal | none (the literal) | MODE (the HWREG field; bit 25 REPLAY_MODE) | - | - | issue step | - | - | - | - |
| 2 | `s_mov_b64` | SOP1 | s[S:S+1], or none for an inline constant | s[D:D+1] | - | - | issue step | - | - | - | - |
| 291 | `v_nop` | VOP1 | none | none | - | - | issue step | - | - | - | - |
| 1602 | `global_prefetch_b8` | VGLOBAL (3 dwords) | vADDR, s[SADDR:SADDR+1], EXEC | none | unknown (never waited) | - | - | hint (none) | any | - | - |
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
| 1539 | `global_load_b32` | VGLOBAL (3 dwords), SADDR, scale_offset | vADDR (each EXEC lane), s[SADDR:SADDR+1], EXEC | vDST (EXEC lanes) | capture point ≤ completion (XCNT) | LOADcnt +1 | completion | read | any | - | - |
| 1545 | `global_store_b32` | VGLOBAL (3 dwords), SADDR, scale_offset | vADDR, vDATA (each EXEC lane), s[SADDR:SADDR+1], EXEC | none (memory) | capture point ≤ completion (XCNT) | STOREcnt +1 | completion | write | any | - | - |
| 159 | `s_endpgm` | SOPP | none | none (run state) | - | - | - | - | - | - | ends (halt after drain) |
| 151 | `s_code_end` | SOPP | none | none (padding after s_endpgm) | - | - | - | - | - | - | - |

### Evidence per cell

`rj` = lean-rj-isa at `c57c53c33c92`; `rocjitsu` = the `Upstream:` location lean-rj-isa cites
(`e74d2436`); `LLVM` = the fixtures' compiler (`dad0d102e174`); bold = a named assumption (§2).

**187 `s_setreg_imm32_b32`**: encoding: rj `RjIsa/Exec/Families/Cdna5/Sctrl.lean:139-140`. registers: rj `RjIsa/Exec/Families/Cdna5/Sctrl.lean:34-46`. capture: rj `RjIsa/Machine/Cdna5/Isa.lean:44-48`; rj `RjIsa/Mem/Cdna5/Gen/Meta.lean:389-`; rj `RjIsa/Logic/Cdna5/Wave.lean:183-186`. counter: rj `RjIsa/Machine/Cdna5/Isa.lean:44-48`; rj `RjIsa/Mem/Cdna5/Gen/Meta.lean:389-`; rj `RjIsa/Logic/Cdna5/Wave.lean:183-186`. writeback: rj `RjIsa/Machine/Cdna5/Isa.lean:44-48`; rj `RjIsa/Mem/Cdna5/Gen/Meta.lean:389-`; rj `RjIsa/Logic/Cdna5/Wave.lean:183-186`. memory: rj `RjIsa/Machine/Cdna5/Isa.lean:44-48`; rj `RjIsa/Mem/Cdna5/Gen/Meta.lean:389-`; rj `RjIsa/Logic/Cdna5/Wave.lean:183-186`. order: rj `RjIsa/Machine/Cdna5/Isa.lean:44-48`; rj `RjIsa/Mem/Cdna5/Gen/Meta.lean:389-`; rj `RjIsa/Logic/Cdna5/Wave.lean:183-186`. wait: rj `RjIsa/Glue/Cdna5/ScalarCtrl.lean:276-301`. end: rj `RjIsa/Exec/Families/Cdna5/Sctrl.lean:117`; rj `RjIsa/Exec/Event.lean:101-104`.

**2 `s_mov_b64`**: encoding: rj `RjIsa/Exec/Families/Cdna5/Gen/Salu.lean:2281`. registers: rj `RjIsa/Exec/Families/Cdna5/Gen/Salu.lean:2281`. capture: rj `RjIsa/Machine/Cdna5/Isa.lean:44-48`; rj `RjIsa/Mem/Cdna5/Gen/Meta.lean:389-`; rj `RjIsa/Logic/Cdna5/Wave.lean:183-186`. counter: rj `RjIsa/Machine/Cdna5/Isa.lean:44-48`; rj `RjIsa/Mem/Cdna5/Gen/Meta.lean:389-`; rj `RjIsa/Logic/Cdna5/Wave.lean:183-186`. writeback: rj `RjIsa/Machine/Cdna5/Isa.lean:44-48`; rj `RjIsa/Mem/Cdna5/Gen/Meta.lean:389-`; rj `RjIsa/Logic/Cdna5/Wave.lean:183-186`. memory: rj `RjIsa/Machine/Cdna5/Isa.lean:44-48`; rj `RjIsa/Mem/Cdna5/Gen/Meta.lean:389-`; rj `RjIsa/Logic/Cdna5/Wave.lean:183-186`. order: rj `RjIsa/Machine/Cdna5/Isa.lean:44-48`; rj `RjIsa/Mem/Cdna5/Gen/Meta.lean:389-`; rj `RjIsa/Logic/Cdna5/Wave.lean:183-186`. wait: rj `RjIsa/Glue/Cdna5/ScalarCtrl.lean:276-301`. end: rj `RjIsa/Exec/Families/Cdna5/Sctrl.lean:117`; rj `RjIsa/Exec/Event.lean:101-104`.

**291 `v_nop`**: encoding: rj `RjIsa/Exec/Families/Cdna5/Gen/VintIndex.lean:22`. registers: rj `RjIsa/Logic/Cdna5/Auto/Family.lean:98-117`; rj `RjIsa/Logic/Cdna5/Auto/Ternary.lean:208-210`; rj `RjIsa/Logic/Examples/Cdna5/Bodies.lean:32-34`. capture: rj `RjIsa/Machine/Cdna5/Isa.lean:44-48`; rj `RjIsa/Mem/Cdna5/Gen/Meta.lean:389-`; rj `RjIsa/Logic/Cdna5/Wave.lean:183-186`. counter: rj `RjIsa/Machine/Cdna5/Isa.lean:44-48`; rj `RjIsa/Mem/Cdna5/Gen/Meta.lean:389-`; rj `RjIsa/Logic/Cdna5/Wave.lean:183-186`. writeback: rj `RjIsa/Machine/Cdna5/Isa.lean:44-48`; rj `RjIsa/Mem/Cdna5/Gen/Meta.lean:389-`; rj `RjIsa/Logic/Cdna5/Wave.lean:183-186`. memory: rj `RjIsa/Machine/Cdna5/Isa.lean:44-48`; rj `RjIsa/Mem/Cdna5/Gen/Meta.lean:389-`; rj `RjIsa/Logic/Cdna5/Wave.lean:183-186`. order: rj `RjIsa/Machine/Cdna5/Isa.lean:44-48`; rj `RjIsa/Mem/Cdna5/Gen/Meta.lean:389-`; rj `RjIsa/Logic/Cdna5/Wave.lean:183-186`. wait: rj `RjIsa/Glue/Cdna5/ScalarCtrl.lean:276-301`. end: rj `RjIsa/Exec/Families/Cdna5/Sctrl.lean:117`; rj `RjIsa/Exec/Event.lean:101-104`.

**1602 `global_prefetch_b8`**: encoding: rj `RjIsa/Exec/Families/Cdna5/Gen/Sctrl.lean:107-110`. registers: rj `RjIsa/Exec/Families/Cdna5/Gen/Sctrl.lean:107-110`. capture: **A-PREFETCH**. counter: rj `RjIsa/Mem/Cdna5/Gen/Meta.lean:389-`; rj `RjIsa/Machine/Cdna5/Isa.lean:44-48`; LLVM `llvm/lib/Target/AMDGPU/SIInsertWaitcnts.cpp:3828-3842`. writeback: rj `RjIsa/Exec/Families/Cdna5/Gen/Sctrl.lean:107-110`. memory: rj `RjIsa/Logic/Export/Cdna5/Inflight.lean:6-25`; **A-PREFETCH**. order: **A-ASYNC**. wait: rj `RjIsa/Glue/Cdna5/ScalarCtrl.lean:276-301`. end: rj `RjIsa/Exec/Families/Cdna5/Sctrl.lean:117`; rj `RjIsa/Exec/Event.lean:101-104`.

**263 `s_load_b32`**: encoding: rj `RjIsa/Exec/Families/Cdna5/MemSmem.lean:24-30`. registers: rj `RjIsa/Mem/Cdna5/Smem.lean:92-`; rj `RjIsa/Logic/Cdna5/MemLift/Load.lean:120-121`. capture: rj `RjIsa/Machine/Cdna5/Mem.lean:142-147`; rj `RjIsa/Mem/Cdna5/Form.lean:53-57`; LLVM `llvm/lib/Target/AMDGPU/SIInsertWaitcnts.cpp:307`; LLVM `llvm/lib/Target/AMDGPU/SIInsertWaitcnts.cpp:986-997`; LLVM `llvm/lib/Target/AMDGPU/SIInsertWaitcnts.cpp:2608-2609`; **A-CAPTURE**. counter: rj `RjIsa/Mem/Cdna5/Gen/Meta.lean:390`; rj `RjIsa/Mem/Issue.lean:215-223`. writeback: rj `RjIsa/Mem/Pipeline.lean:275-`; rj `RjIsa/Machine/Cdna5/Mem.lean:58-62`; **A-ASYNC**. memory: rj `RjIsa/Mem/Pipeline.lean:229-`; rj `RjIsa/Logic/Cdna5/MemLift/Load.lean:100-121`. order: rj `RjIsa/Mem/Cdna5/Gen/Meta.lean:390`; LLVM `llvm/lib/Target/AMDGPU/SIInsertWaitcnts.cpp:1329-1331`; **A-ASYNC**. wait: rj `RjIsa/Glue/Cdna5/ScalarCtrl.lean:276-301`. end: rj `RjIsa/Exec/Families/Cdna5/Sctrl.lean:117`; rj `RjIsa/Exec/Event.lean:101-104`.

**264 `s_load_b64`**: encoding: rj `RjIsa/Exec/Families/Cdna5/MemSmem.lean:24-30`. registers: rj `RjIsa/Mem/Cdna5/Smem.lean:92-`; rj `RjIsa/Logic/Cdna5/MemLift/Load.lean:120-121`. capture: rj `RjIsa/Machine/Cdna5/Mem.lean:142-147`; rj `RjIsa/Mem/Cdna5/Form.lean:53-57`; LLVM `llvm/lib/Target/AMDGPU/SIInsertWaitcnts.cpp:307`; LLVM `llvm/lib/Target/AMDGPU/SIInsertWaitcnts.cpp:986-997`; LLVM `llvm/lib/Target/AMDGPU/SIInsertWaitcnts.cpp:2608-2609`; **A-CAPTURE**. counter: rj `RjIsa/Mem/Cdna5/Gen/Meta.lean:391`; rj `RjIsa/Mem/Issue.lean:215-223`. writeback: rj `RjIsa/Mem/Pipeline.lean:275-`; rj `RjIsa/Machine/Cdna5/Mem.lean:58-62`; **A-ASYNC**. memory: rj `RjIsa/Mem/Pipeline.lean:229-`; rj `RjIsa/Logic/Cdna5/MemLift/Load.lean:100-121`. order: rj `RjIsa/Mem/Cdna5/Gen/Meta.lean:391`; LLVM `llvm/lib/Target/AMDGPU/SIInsertWaitcnts.cpp:1329-1331`; **A-ASYNC**. wait: rj `RjIsa/Glue/Cdna5/ScalarCtrl.lean:276-301`. end: rj `RjIsa/Exec/Families/Cdna5/Sctrl.lean:117`; rj `RjIsa/Exec/Event.lean:101-104`.

**268 `s_load_b96`**: encoding: rj `RjIsa/Exec/Families/Cdna5/MemSmem.lean:24-30`. registers: rj `RjIsa/Mem/Cdna5/Smem.lean:92-`; rj `RjIsa/Logic/Cdna5/MemLift/Load.lean:120-121`. capture: rj `RjIsa/Machine/Cdna5/Mem.lean:142-147`; rj `RjIsa/Mem/Cdna5/Form.lean:53-57`; LLVM `llvm/lib/Target/AMDGPU/SIInsertWaitcnts.cpp:307`; LLVM `llvm/lib/Target/AMDGPU/SIInsertWaitcnts.cpp:986-997`; LLVM `llvm/lib/Target/AMDGPU/SIInsertWaitcnts.cpp:2608-2609`; **A-CAPTURE**. counter: rj `RjIsa/Mem/Cdna5/Gen/Meta.lean:395`; rj `RjIsa/Mem/Issue.lean:215-223`. writeback: rj `RjIsa/Mem/Pipeline.lean:275-`; rj `RjIsa/Machine/Cdna5/Mem.lean:58-62`; **A-ASYNC**. memory: rj `RjIsa/Mem/Pipeline.lean:229-`; rj `RjIsa/Logic/Cdna5/MemLift/Load.lean:100-121`. order: rj `RjIsa/Mem/Cdna5/Gen/Meta.lean:395`; LLVM `llvm/lib/Target/AMDGPU/SIInsertWaitcnts.cpp:1329-1331`; **A-ASYNC**. wait: rj `RjIsa/Glue/Cdna5/ScalarCtrl.lean:276-301`. end: rj `RjIsa/Exec/Families/Cdna5/Sctrl.lean:117`; rj `RjIsa/Exec/Event.lean:101-104`.

**265 `s_load_b128`**: encoding: rj `RjIsa/Exec/Families/Cdna5/MemSmem.lean:24-30`. registers: rj `RjIsa/Mem/Cdna5/Smem.lean:92-`; rj `RjIsa/Logic/Cdna5/MemLift/Load.lean:120-121`. capture: rj `RjIsa/Machine/Cdna5/Mem.lean:142-147`; rj `RjIsa/Mem/Cdna5/Form.lean:53-57`; LLVM `llvm/lib/Target/AMDGPU/SIInsertWaitcnts.cpp:307`; LLVM `llvm/lib/Target/AMDGPU/SIInsertWaitcnts.cpp:986-997`; LLVM `llvm/lib/Target/AMDGPU/SIInsertWaitcnts.cpp:2608-2609`; **A-CAPTURE**. counter: rj `RjIsa/Mem/Cdna5/Gen/Meta.lean:392`; rj `RjIsa/Mem/Issue.lean:215-223`. writeback: rj `RjIsa/Mem/Pipeline.lean:275-`; rj `RjIsa/Machine/Cdna5/Mem.lean:58-62`; **A-ASYNC**. memory: rj `RjIsa/Mem/Pipeline.lean:229-`; rj `RjIsa/Logic/Cdna5/MemLift/Load.lean:100-121`. order: rj `RjIsa/Mem/Cdna5/Gen/Meta.lean:392`; LLVM `llvm/lib/Target/AMDGPU/SIInsertWaitcnts.cpp:1329-1331`; **A-ASYNC**. wait: rj `RjIsa/Glue/Cdna5/ScalarCtrl.lean:276-301`. end: rj `RjIsa/Exec/Families/Cdna5/Sctrl.lean:117`; rj `RjIsa/Exec/Event.lean:101-104`.

**266 `s_load_b256`**: encoding: rj `RjIsa/Exec/Families/Cdna5/MemSmem.lean:24-30`. registers: rj `RjIsa/Mem/Cdna5/Smem.lean:92-`; rj `RjIsa/Logic/Cdna5/MemLift/Load.lean:120-121`. capture: rj `RjIsa/Machine/Cdna5/Mem.lean:142-147`; rj `RjIsa/Mem/Cdna5/Form.lean:53-57`; LLVM `llvm/lib/Target/AMDGPU/SIInsertWaitcnts.cpp:307`; LLVM `llvm/lib/Target/AMDGPU/SIInsertWaitcnts.cpp:986-997`; LLVM `llvm/lib/Target/AMDGPU/SIInsertWaitcnts.cpp:2608-2609`; **A-CAPTURE**. counter: rj `RjIsa/Mem/Cdna5/Gen/Meta.lean:393`; rj `RjIsa/Mem/Issue.lean:215-223`. writeback: rj `RjIsa/Mem/Pipeline.lean:275-`; rj `RjIsa/Machine/Cdna5/Mem.lean:58-62`; **A-ASYNC**. memory: rj `RjIsa/Mem/Pipeline.lean:229-`; rj `RjIsa/Logic/Cdna5/MemLift/Load.lean:100-121`. order: rj `RjIsa/Mem/Cdna5/Gen/Meta.lean:393`; LLVM `llvm/lib/Target/AMDGPU/SIInsertWaitcnts.cpp:1329-1331`; **A-ASYNC**. wait: rj `RjIsa/Glue/Cdna5/ScalarCtrl.lean:276-301`. end: rj `RjIsa/Exec/Families/Cdna5/Sctrl.lean:117`; rj `RjIsa/Exec/Event.lean:101-104`.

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

**1539 `global_load_b32`**: encoding: rj `RjIsa/Mem/Cdna5/FlatSpec.lean:114-116`. registers: rj `RjIsa/Logic/Cdna5/Lift/LaneLoad.lean:4-10`; rj `RjIsa/Logic/Cdna5/Lift/LaneLoad.lean:537-538`. capture: rj `RjIsa/Machine/Cdna5/Mem.lean:142-147`; rj `RjIsa/Mem/Cdna5/Form.lean:53-57`; LLVM `llvm/lib/Target/AMDGPU/SIInsertWaitcnts.cpp:307`; LLVM `llvm/lib/Target/AMDGPU/SIInsertWaitcnts.cpp:986-997`; LLVM `llvm/lib/Target/AMDGPU/SIInsertWaitcnts.cpp:2608-2609`; **A-CAPTURE**. counter: rj `RjIsa/Mem/Cdna5/Gen/Meta.lean:680`; rj `RjIsa/Mem/Issue.lean:215-223`. writeback: rj `RjIsa/Mem/Pipeline.lean:836-`; rj `RjIsa/Machine/Cdna5/Mem.lean:58-62`; **A-ASYNC**. memory: rj `RjIsa/Logic/Cdna5/Lift/LaneLoad.lean:185-200`. order: rj `RjIsa/Mem/Cdna5/Gen/Meta.lean:680`; LLVM `llvm/lib/Target/AMDGPU/SIInsertWaitcnts.cpp:1335-1342`; **A-ASYNC**. wait: rj `RjIsa/Glue/Cdna5/ScalarCtrl.lean:276-301`. end: rj `RjIsa/Exec/Families/Cdna5/Sctrl.lean:117`; rj `RjIsa/Exec/Event.lean:101-104`.

**1545 `global_store_b32`**: encoding: rj `RjIsa/Mem/Cdna5/FlatSpec.lean:128-130`. registers: rj `RjIsa/Logic/Cdna5/Lift/LaneStore.lean:105-118`; rj `RjIsa/Logic/Cdna5/MemLift/StoreIssue.lean:35-36`. capture: rj `RjIsa/Machine/Cdna5/Mem.lean:142-147`; rj `RjIsa/Mem/Cdna5/Form.lean:53-57`; LLVM `llvm/lib/Target/AMDGPU/SIInsertWaitcnts.cpp:307`; LLVM `llvm/lib/Target/AMDGPU/SIInsertWaitcnts.cpp:986-997`; LLVM `llvm/lib/Target/AMDGPU/SIInsertWaitcnts.cpp:2608-2609`; **A-CAPTURE**. counter: rj `RjIsa/Mem/Cdna5/Gen/Meta.lean:686`; rj `RjIsa/Mem/Issue.lean:215-223`. writeback: rj `RjIsa/Logic/Cdna5/Lift/LaneRuns.lean:35-45`; **A-STORE-VIS**. memory: rj `RjIsa/Logic/Cdna5/Lift/LaneRuns.lean:35-45`. order: rj `RjIsa/Mem/Cdna5/Gen/Meta.lean:686`; **A-ASYNC**. wait: rj `RjIsa/Glue/Cdna5/ScalarCtrl.lean:276-301`. end: rj `RjIsa/Exec/Families/Cdna5/Sctrl.lean:117`; rj `RjIsa/Exec/Event.lean:101-104`.

**159 `s_endpgm`**: encoding: rj `RjIsa/Exec/Families/Cdna5/Sctrl.lean:117`. registers: rj `RjIsa/Glue/Cdna5/ScalarCtrl.lean:221`. capture: rj `RjIsa/Machine/Cdna5/Isa.lean:44-48`; rj `RjIsa/Mem/Cdna5/Gen/Meta.lean:389-`; rj `RjIsa/Logic/Cdna5/Wave.lean:183-186`. counter: rj `RjIsa/Machine/Cdna5/Isa.lean:44-48`; rj `RjIsa/Mem/Cdna5/Gen/Meta.lean:389-`; rj `RjIsa/Logic/Cdna5/Wave.lean:183-186`. writeback: rj `RjIsa/Machine/Cdna5/Isa.lean:44-48`; rj `RjIsa/Mem/Cdna5/Gen/Meta.lean:389-`; rj `RjIsa/Logic/Cdna5/Wave.lean:183-186`. memory: rj `RjIsa/Machine/Cdna5/Isa.lean:44-48`; rj `RjIsa/Mem/Cdna5/Gen/Meta.lean:389-`; rj `RjIsa/Logic/Cdna5/Wave.lean:183-186`. order: rj `RjIsa/Machine/Cdna5/Isa.lean:44-48`; rj `RjIsa/Mem/Cdna5/Gen/Meta.lean:389-`; rj `RjIsa/Logic/Cdna5/Wave.lean:183-186`. wait: rj `RjIsa/Glue/Cdna5/ScalarCtrl.lean:276-301`. end: rj `RjIsa/Exec/Event.lean:101-104`; rj `RjIsa/Machine/Step.lean:39-53`; rocjitsu `vm/amdgpu/wavefront.cpp:397-405`; **A-END**.

**151 `s_code_end`**: encoding: rj `RjIsa/Exec/Families/Cdna5/Sctrl.lean:116`. registers: **A-NOTEXEC**. capture: rj `RjIsa/Machine/Cdna5/Isa.lean:44-48`; rj `RjIsa/Mem/Cdna5/Gen/Meta.lean:389-`; rj `RjIsa/Logic/Cdna5/Wave.lean:183-186`. counter: rj `RjIsa/Machine/Cdna5/Isa.lean:44-48`; rj `RjIsa/Mem/Cdna5/Gen/Meta.lean:389-`; rj `RjIsa/Logic/Cdna5/Wave.lean:183-186`. writeback: rj `RjIsa/Machine/Cdna5/Isa.lean:44-48`; rj `RjIsa/Mem/Cdna5/Gen/Meta.lean:389-`; rj `RjIsa/Logic/Cdna5/Wave.lean:183-186`. memory: rj `RjIsa/Machine/Cdna5/Isa.lean:44-48`; rj `RjIsa/Mem/Cdna5/Gen/Meta.lean:389-`; rj `RjIsa/Logic/Cdna5/Wave.lean:183-186`. order: rj `RjIsa/Machine/Cdna5/Isa.lean:44-48`; rj `RjIsa/Mem/Cdna5/Gen/Meta.lean:389-`; rj `RjIsa/Logic/Cdna5/Wave.lean:183-186`. wait: rj `RjIsa/Glue/Cdna5/ScalarCtrl.lean:276-301`. end: **A-NOTEXEC**.

## 4. Decoded effects (C1.2)

`decodeText text` decodes the whole kernel text with the lean-rj-isa gfx1250 decoder
(`Decode.Cdna5.decodeWindow`, as `RjLLVM/Gen/Target/Analyze.lean`), classifies each instruction
into `Op` (`.ti t` for the body classes of `RjLLVM.Gen.Target.classify`, plus `waitX`, `setreg`,
`smovImm`, `vnop`, `snop`, `prefetch`, `endpgm`, `codeEnd`, `waitUnknown`), and fails with the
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
inline constant, `v_nop`, `global_prefetch_b8`, `s_nop`, `s_wait_xcnt`, `s_endpgm`,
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

## 7. What PR 06 must prove on top

The definitions above are the interface. PR 06 must:

1. **Concrete asynchronous machine.** Define the wave step with outstanding requests on the
   lean-rj-isa state: issue (acquire tokens, keep the request), capture (form the request from
   the registers), completion (write the destination lanes / bytes, release the tokens), and an
   XCNT; show that its projection on the effects is `AStep` (each concrete transition is an
   `issue`, `capture` or `complete` of `P = effects ds`). This needs `decode_effects_sound` for the
   UNKNOWN classes of §4 too (or a fixture-specific proof), and the split of `TI.wave` into issue,
   capture and completion parts for `sload`, `lload`, `lstore`.
2. **AllPrefixesSafe.** From `check_sound`: every reachable concrete state is scoreboard-safe.
3. **AsyncRefinesSync.** Under `ScoreboardSafe P`, every complete asynchronous run ends in the
   final state (registers, memory) of the synchronous run (`issueRouted1` completing at issue):
   a commutation argument, using `SafeIssue` (no read or write of a not-ready register, no write of
   an uncaptured source, no conflicting memory access) and `decode_effects_sound` (`dep`,
   `frame`, `memDep`, `footDep`) to move each capture and completion back to its issue.
4. **AllFairRunsComplete.** Every fair run (every outstanding request eventually captures and
   completes) reaches `Halted`: `endShape P` (the program ends at its only `s_endpgm`), A-END, and
   the fact that an `Enabled` wait becomes enabled after the completions (A-WAIT0 with
   `counter_sound` and `ctrOk`/`xOk`: no saturation).
5. Replace the assumptions A-ASYNC, A-CAPTURE, A-WAIT0, A-STORE-VIS, A-END by model facts where
   lean-rj-isa gains the mechanism (an XCNT counter, a deferred completion), and bump
   `tableVersion` for any row change.

Only then may the certificates drop the "completes at issue" assumption of `docs/support.md`.
