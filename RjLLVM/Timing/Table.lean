-- SPDX-License-Identifier: MIT
import RjIsa.Mem.Cdna5.Gen.Meta
import RjIsa.Glue.Cdna5.ScalarCtrl

/-!
# The per-opcode timing table (plan §4 C1.1)

One `Row` for each gfx1250 class that the six fixtures' code objects contain (the prologue, the
bodies, `s_endpgm` and the `s_code_end` padding), `s_nop` (the no-op of the wait mutants), the
classes of the coverage extension, and the three prefetches of a body (`prefetchRow`).
`docs/timing.md` has a readable copy of the table.

A row gives, for one decoder class:

* the encoding class and the explicit and implicit register reads and writes (as text: the
  register lists themselves come from the decoded fields, `RjLLVM.Timing.DecodeEffects`);
* `capture`: when the request reads its source registers;
* `counter`: the wait counter that the issue increments, and by how much;
* `writeback`: when the destination registers (or the memory bytes) change;
* `order`: the completion order the model allows;
* `wait`: for an `s_wait_*` instruction, the counter and the threshold field;
* `ends`: the end-of-program rule.

Each of these cells has its evidence (`Ev`): a lean-rj-isa location at the pinned commit
(`676a0ca85bf0`, which mirrors rocjitsu `e74d2436`), a rocjitsu location that lean-rj-isa cites,
an LLVM location (the fixtures' compiler, `dad0d102e174`), or a named assumption of
`assumptions`. `Row.evidenced` is true when every cell has at least one source. The checker
(`RjLLVM.Timing.Check`) takes the counter, capture, writeback, memory and wait columns from the
row, and it uses a row only if `Row.evidenced` is true: a class without a row, or with a cell
without evidence, gives UNKNOWN ("not covered"), never a pass.

`tableVersion` names the table; a change of any row must change it.
-/

namespace RjLLVM.Timing

open RjIsa

/-- The table's version: the table, the lean-rj-isa pin, the rocjitsu commit it mirrors and the
LLVM commit of the fixtures. -/
def tableVersion : String :=
  "timing-table-7 (lean-rj-isa 676a0ca85bf0, rocjitsu e74d2436, LLVM dad0d102e174)"

/-- One source of evidence for a cell. -/
inductive Src where
  /-- A location in lean-rj-isa at the pinned commit: file and lines. -/
  | rj (file lines : String)
  /-- A rocjitsu location (`Upstream:` line of lean-rj-isa): file and lines. -/
  | up (file lines : String)
  /-- A location in the LLVM source of the fixtures' compiler (`dad0d102e174`). -/
  | llvm (file lines : String)
  /-- A named assumption of `assumptions`. -/
  | assume (id : String)
  deriving DecidableEq, Repr

/-- The evidence of a cell: its sources. An empty list is a cell without evidence. -/
abbrev Ev := List Src

/-- The wait counters the table uses. -/
inductive Ctr where
  /-- KMcnt: scalar memory (`s_load_*`). -/
  | km
  /-- LOADcnt (rocjitsu `vmcnt`): vector memory loads. -/
  | load
  /-- STOREcnt (rocjitsu `vscnt`): vector memory stores. -/
  | store
  deriving DecidableEq, Repr

/-- The largest value of a counter (the storage maximum: an issue that would go above it is not
covered, `Check`). KMcnt 31, LOADcnt 63, STOREcnt 63
(`RjIsa/State/Types.lean:103-112`). -/
def Ctr.max : Ctr → Nat
  | .km => 31
  | .load => 63
  | .store => 63

/-- The largest value of XCNT on gfx1250 (`getXcntBitWidth`: 6 bits for version 12.5,
`llvm/lib/Target/AMDGPU/Utils/AMDGPUBaseInfo.cpp:134-137`). -/
def xcntMax : Nat := 63

/-- When a memory request reads its source registers. -/
inductive Capture where
  /-- Not a memory request. -/
  | none
  /-- At one capture point between the issue and the completion; XCNT counts the request until
  then (`s_wait_xcnt 0` waits for it). rocjitsu reads the sources at the issue, a special case. -/
  | xcnt
  /-- At one point after the issue, and no wait is known to cover it: the sources stay
  "maybe not captured" until the end. -/
  | unknown
  deriving DecidableEq, Repr

/-- When the destination registers or the memory bytes change. -/
inductive Writeback where
  /-- No write. -/
  | none
  /-- In the issue step. -/
  | issue
  /-- At the request's completion (a load's registers, a store's bytes). -/
  | completion
  deriving DecidableEq, Repr

/-- The memory effect of a row. -/
inductive MemK where
  | none
  /-- Reads memory (a load). -/
  | read
  /-- Writes memory (a store). -/
  | write
  /-- A hint: no byte read or written (`global_prefetch_b8`, `flat_prefetch_b8`,
  `s_prefetch_data`). -/
  | hint
  deriving DecidableEq, Repr

/-- The completion order the model allows. -/
inductive Order where
  /-- No request. -/
  | na
  /-- Any order with the other outstanding requests (more than the hardware's order). -/
  | any
  /-- In issue order with the other requests of its counter in the VMEM completion class (the
  global loads on LOADcnt, the global stores on STOREcnt); in any order with every other request.
  `RjLLVM.Timing.VecCheck` uses it (rule R-ORDER of lean-rj-isa's asynchronous mode);
  `RjLLVM.Timing.Check` does not (it allows any order, which includes this one). -/
  | inOrder
  deriving DecidableEq, Repr

/-- What a wait instruction waits for: the counter and the mask of the threshold field
(`simm16 &&& mask`). -/
inductive WaitSpec where
  /-- `s_wait_<c> imm`: continue when the counter `c` is at most `imm &&& mask`. -/
  | ctr (c : Ctr) (mask : Nat)
  /-- `s_wait_xcnt imm`: continue when at most `imm &&& mask` requests have sources that are not
  captured. -/
  | xcnt (mask : Nat)
  deriving DecidableEq, Repr

/-- One row of the timing table. -/
structure Row where
  cls : Nat
  mnemonic : String
  /-- The encoding class. -/
  enc : String
  encEv : Ev
  /-- The explicit and implicit register reads, as text. -/
  reads : String
  /-- The explicit and implicit register writes, as text. -/
  writes : String
  regsEv : Ev
  capture : Capture
  captureEv : Ev
  /-- The counter the issue increments and the increment. -/
  counter : Option (Ctr × Nat)
  counterEv : Ev
  writeback : Writeback
  writebackEv : Ev
  mem : MemK
  memEv : Ev
  order : Order
  orderEv : Ev
  wait : Option WaitSpec
  waitEv : Ev
  /-- `s_endpgm`: the wave ends; it halts when every counted request has completed. -/
  ends : Bool
  endEv : Ev
  deriving Repr

/-- Every cell of the row has at least one source of evidence. -/
def Row.evidenced (r : Row) : Bool :=
  [r.encEv, r.regsEv, r.captureEv, r.counterEv, r.writebackEv, r.memEv, r.orderEv, r.waitEv,
    r.endEv].all fun e => !e.isEmpty

/-! ## The assumptions -/

/-- The named assumptions that cells cite. Each is a rule of the asynchronous model `WStep` that
neither lean-rj-isa's synchronous machine nor rocjitsu implements as written (rocjitsu completes a
wave's own request before the wave issues again, `RjIsa/Machine/Cdna5/Mem.lean:48-76`).
lean-rj-isa's asynchronous mode (`RjIsa.Machine.AsyncMode`) implements A-ASYNC, A-WAIT0 and A-END
with cited rules, and A-CAPTURE and A-STORE-VIS as its own assumptions R-CAPTURE and R-DATA
(`RjLLVM.Timing.Async.isaCovered`, `isaAssumptions`, `RjLLVM/Timing/IsaAsync.lean`). -/
def assumptions : List (String × String) :=
  [("A-ASYNC", "A memory request completes at some step after its issue. The completions of \
      the outstanding requests may come in any order. The hardware order (VMEM loads in order, \
      SMEM in any order) is one of the allowed orders."),
   ("A-CAPTURE", "A memory request reads its source registers (address, store data, EXEC) at \
      one capture point after its issue and no later than its completion. Until then XCNT counts \
      it. `s_wait_xcnt 0` continues only when no counted request has sources that are not \
      captured."),
   ("A-WAIT0", "`s_wait_<c> 0` continues only when no request of counter `c` is outstanding: \
      every counted issue increments `c` by at least 1, and `c` never saturates (the checker \
      keeps it at or below `Ctr.max`)."),
   ("A-STORE-VIS", "The bytes of a store are visible no later than its completion. Before the \
      completion a read of a byte the store writes can see the old or the new value."),
   ("A-PREFETCH", "A prefetch (`global_prefetch_b8`, `flat_prefetch_b8`, `s_prefetch_data`) \
      writes no register and no memory byte, counts on no wait counter, raises no fault for any \
      address (out of bounds or unmapped included), and changes no value that a later load \
      returns. The time at which it reads its address registers does not matter: their values \
      change nothing. lean-rj-isa runs each as an ALU-path instruction with an empty body."),
   ("A-END", "The observation point is dispatch completion: after `s_endpgm` the wave halts \
      only when every counted request has completed (the rocjitsu ENDING drain)."),
   ("A-NOTEXEC", "`s_code_end` after the `s_endpgm` is padding: no straight-line run reaches \
      it.")]

/-! ## Common evidence -/

/-- `isMemClass`: a class without issue metadata issues on the ALU path (no request, no counter,
the writes in the issue step). -/
def evAlu : Ev :=
  [.rj "RjIsa/Machine/Cdna5/Isa.lean" "44-48", .rj "RjIsa/Mem/Cdna5/Gen/Meta.lean" "389-",
   .rj "RjIsa/Logic/Cdna5/Wave.lean" "183-186"]

/-- No wait target. -/
def evNoWait : Ev := [.rj "RjIsa/Glue/Cdna5/ScalarCtrl.lean" "276-301"]

/-- Not `s_endpgm` (`end_` is an event of `s_endpgm` only). -/
def evNoEnd : Ev := [.rj "RjIsa/Exec/Families/Cdna5/Sctrl.lean" "117", .rj "RjIsa/Exec/Event.lean" "101-104"]

/-- No request: no completion order. -/
def evNoOrder : Ev := evAlu

/-- The issue of a memory class keeps the counter tokens until the completion; the completion
releases them (`issueRouted1`, `retryStep`). -/
def evIssue : Ev :=
  [.rj "RjIsa/Machine/Cdna5/Mem.lean" "48-76", .rj "RjIsa/Machine/Cdna5/Mem.lean" "227-243",
   .rj "RjIsa/Mem/Issue.lean" "100-107", .up "vm/amdgpu/memory_pipeline.cpp" "199-252"]

/-- The request is formed (its sources read) in the issue step, before the pipeline. -/
def evCaptureRj : Ev :=
  [.rj "RjIsa/Machine/Cdna5/Mem.lean" "142-147", .rj "RjIsa/Mem/Cdna5/Form.lean" "53-57"]

/-- XCNT counts SMEM and VMEM requests until their sources are read; a def of such a source
waits on XCNT. -/
def evXcnt : Ev :=
  [.llvm "llvm/lib/Target/AMDGPU/SIInsertWaitcnts.cpp" "307",
   .llvm "llvm/lib/Target/AMDGPU/SIInsertWaitcnts.cpp" "986-997",
   .llvm "llvm/lib/Target/AMDGPU/SIInsertWaitcnts.cpp" "2608-2609", .assume "A-CAPTURE"]

/-- A prefetch (class `cls`, generated body at `lines` of
`RjIsa/Exec/Families/Cdna5/Gen/Sctrl.lean`): in lean-rj-isa an ALU-path instruction (`PlainAlu`,
no issue metadata, `isMemClass` false) whose body is `done []`. So the step writes no register
and no byte, issues no request and counts on no counter. That the hardware prefetch is the same
no-op for every address is the assumption A-PREFETCH. -/
def prefetchRow (cls : Nat) (name enc reads lines : String) : Row where
  cls := cls
  mnemonic := name
  enc := enc
  encEv := [.rj "RjIsa/Exec/Families/Cdna5/Gen/Sctrl.lean" lines,
    .rj "RjIsa/Exec/Families/Cdna5/Gen/Sctrl.lean" "113-132"]
  reads := reads
  writes := "none"
  regsEv := [.rj "RjIsa/Exec/Families/Cdna5/Gen/Sctrl.lean" lines, .assume "A-PREFETCH"]
  capture := .none
  captureEv := evAlu ++ [.assume "A-PREFETCH"]
  counter := none
  counterEv := evAlu ++ [.assume "A-PREFETCH"]
  writeback := .none
  writebackEv := [.rj "RjIsa/Exec/Families/Cdna5/Gen/Sctrl.lean" lines]
  mem := .hint
  memEv := [.rj "RjIsa/Exec/Families/Cdna5/Gen/Sctrl.lean" lines,
    .rj "RjIsa/Logic/Export/Cdna5/Inflight.lean" "6-25", .assume "A-PREFETCH"]
  order := .na
  orderEv := evNoOrder
  wait := none
  waitEv := evNoWait
  ends := false
  endEv := evNoEnd

/-- A scalar load. -/
def sloadRow (cls cnt inc : Nat) (name metaLines : String) : Row where
  cls := cls
  mnemonic := name
  enc := "SMEM (2 dwords)"
  encEv := [.rj "RjIsa/Exec/Families/Cdna5/MemSmem.lean" "24-30"]
  reads := "s[SBASE:SBASE+1] (address)"
  writes := s!"s[SDATA:SDATA+{cnt - 1}]"
  regsEv := [.rj "RjIsa/Mem/Cdna5/Smem.lean" "92-", .rj "RjIsa/Logic/Cdna5/MemLift/Load.lean" "120-121"]
  capture := .xcnt
  captureEv := evCaptureRj ++ evXcnt
  counter := some (.km, inc)
  counterEv := [.rj "RjIsa/Mem/Cdna5/Gen/Meta.lean" metaLines, .rj "RjIsa/Mem/Issue.lean" "215-223"]
  writeback := .completion
  writebackEv := [.rj "RjIsa/Mem/Pipeline.lean" "275-", .rj "RjIsa/Machine/Cdna5/Mem.lean" "58-62",
    .assume "A-ASYNC"]
  mem := .read
  memEv := [.rj "RjIsa/Mem/Pipeline.lean" "229-", .rj "RjIsa/Logic/Cdna5/MemLift/Load.lean" "100-121"]
  order := .any
  orderEv := [.rj "RjIsa/Mem/Cdna5/Gen/Meta.lean" metaLines,
    .llvm "llvm/lib/Target/AMDGPU/SIInsertWaitcnts.cpp" "1329-1331", .assume "A-ASYNC"]
  wait := none
  waitEv := evNoWait
  ends := false
  endEv := evNoEnd

/-- An `s_wait_*` instruction (SOPP). -/
def waitRow (cls : Nat) (name : String) (w : WaitSpec) (ev : Ev) : Row where
  cls := cls
  mnemonic := name
  enc := "SOPP"
  encEv := [.rj "RjIsa/Exec/Families/Cdna5/Sctrl.lean" "60-70"]
  reads := "none (the counters)"
  writes := "none (installs the wait target)"
  regsEv := [.rj "RjIsa/Glue/Cdna5/ScalarCtrl.lean" "300-301",
    .rj "RjIsa/Exec/Families/Cdna5/Gen/Sctrl.lean" "57-60"]
  capture := .none
  captureEv := evAlu
  counter := none
  counterEv := evAlu
  writeback := .none
  writebackEv := evAlu
  mem := .none
  memEv := evAlu
  order := .na
  orderEv := evNoOrder
  wait := some w
  waitEv := ev
  ends := false
  endEv := evNoEnd

/-- A no-op of the SOPP encoding (no register, no target). -/
def nopRow (cls : Nat) (name : String) (ev : Ev) : Row where
  cls := cls
  mnemonic := name
  enc := "SOPP"
  encEv := [.rj "RjIsa/Exec/Families/Cdna5/Sctrl.lean" "60-70"]
  reads := "none"
  writes := "none"
  regsEv := ev
  capture := .none
  captureEv := evAlu
  counter := none
  counterEv := evAlu
  writeback := .none
  writebackEv := evAlu
  mem := .none
  memEv := evAlu
  order := .na
  orderEv := evNoOrder
  wait := none
  waitEv := evNoWait
  ends := false
  endEv := evNoEnd

/-- A VALU instruction: its writes in the issue step. -/
def valuRow (cls : Nat) (name enc reads lines : String) : Row where
  cls := cls
  mnemonic := name
  enc := enc
  encEv := [.rj "RjIsa/Exec/Families/Cdna5/Gen/VintIndex.lean" lines]
  reads := reads ++ "; EXEC (lane mask); MODE (VGPR MSBs)"
  writes := "vD (EXEC lanes)"
  regsEv := [.rj "RjIsa/Logic/Cdna5/Auto/Family.lean" "98-117",
    .rj "RjIsa/Logic/Cdna5/Auto/Ternary.lean" "208-210", .rj "RjIsa/Logic/Examples/Cdna5/Bodies.lean" "32-34"]
  capture := .none
  captureEv := evAlu
  counter := none
  counterEv := evAlu
  writeback := .issue
  writebackEv := evAlu
  mem := .none
  memEv := evAlu
  order := .na
  orderEv := evNoOrder
  wait := none
  waitEv := evNoWait
  ends := false
  endEv := evNoEnd

/-- A 32-bit SALU instruction that writes `sD` and SCC (shapes `s1c`, `s2c` of
`RjIsa.Logic.Cdna5.Auto.Salu`): its writes in the issue step. `lines` is the class's line in the
SALU index, `spec` the lines of its `Spec` (sources, `outs` with `.scc`). -/
def saluSccRow (cls : Nat) (name enc reads lines spec : String) : Row where
  cls := cls
  mnemonic := name
  enc := enc
  encEv := [.rj "RjIsa/Exec/Families/Cdna5/Gen/Salu.lean" lines]
  reads := reads
  writes := "sD, SCC (STATUS bit 0)"
  regsEv := [.rj "RjIsa/Exec/Families/Cdna5/Gen/Salu.lean" spec,
    .rj "RjIsa/Logic/Cdna5/Auto/Salu.lean" "254-270"]
  capture := .none
  captureEv := evAlu
  counter := none
  counterEv := evAlu
  writeback := .issue
  writebackEv := evAlu
  mem := .none
  memEv := evAlu
  order := .na
  orderEv := evNoOrder
  wait := none
  waitEv := evNoWait
  ends := false
  endEv := evNoEnd

/-! ## The rows of the vector classes (`RjLLVM.Timing.VecCheck`) -/

/-- The completion order of a VMEM request: in issue order within its counter and completion
class `.vmem` (`metaLine`: the class's issue metadata), any order with other requests. lean-rj-isa
models it as the order classes of its asynchronous mode (`InOrder`, `Step.complete`, rule R-ORDER,
cited to rocjitsu `memory_wait_scoreboard.h:345-347`; `lloadOp` order class 0, `lstoreOp` order
class 1); LLVM's gfx125x memory model states it, and `SIInsertWaitcnts` emits a non-zero
threshold (`UB - ScoreToWait`) only for a counter that is not out of order. -/
def evInOrder (metaLine : String) : Ev :=
  [.rj "RjIsa/Mem/Cdna5/Gen/Meta.lean" metaLine, .rj "RjIsa/Mem/Meta.lean" "26-41",
   .rj "RjIsa/Machine/AsyncMode.lean" "188-191, 240-243, 299-301",
   .rj "RjIsa/Logic/Cdna5/AsyncOps.lean" "145-152",
   .llvm "llvm/docs/AMDGPUUsage.md" "14425-14426, 14436-14438",
   .llvm "llvm/lib/Target/AMDGPU/SIInsertWaitcnts.cpp" "1377-1399, 1620-1658"]

/-- The SADDR address of a VGLOBAL request: `s[SADDR:SADDR+1]` (not `NULL`), one VGPR offset
`vADDR` per EXEC lane (with or without `scale_offset`, any offset field), EXEC. -/
def evGlobalAddr : Ev :=
  [.rj "RjIsa/Mem/Cdna5/Flat.lean" "195-228", .rj "RjIsa/Mem/Cdna5/Flat.lean" "486-527"]

/-- A global load in SADDR mode of class `cls` (FlatSpec lines `spec`, metadata line `metaLine`):
one LOADcnt token, the destination VGPR written whole at the completion (a sub-dword element
zero-extended to 32 bits; EXEC lanes outside the result zeroed). -/
def gloadRow (cls : Nat) (name spec metaLine : String) : Row where
  cls := cls
  mnemonic := name
  enc := "VGLOBAL (3 dwords), SADDR (scale_offset or not, any offset)"
  encEv := [.rj "RjIsa/Mem/Cdna5/FlatSpec.lean" spec]
  reads := "vADDR (each EXEC lane), s[SADDR:SADDR+1], EXEC; MODE (VGPR MSBs)"
  writes := "vDST, the whole VGPR (EXEC lanes; zero-extended element)"
  regsEv := evGlobalAddr ++ [.rj "RjIsa/Mem/Pipeline.lean" "756-786"]
  capture := .xcnt
  captureEv := evCaptureRj ++ evXcnt
  counter := some (.load, 1)
  counterEv := [.rj "RjIsa/Mem/Cdna5/Gen/Meta.lean" metaLine, .rj "RjIsa/Mem/Issue.lean" "215-223"]
  writeback := .completion
  writebackEv := [.rj "RjIsa/Mem/Pipeline.lean" "756-786", .rj "RjIsa/Machine/Cdna5/Mem.lean" "58-62",
    .assume "A-ASYNC"]
  mem := .read
  memEv := [.rj "RjIsa/Mem/Cdna5/FlatSpec.lean" spec, .rj "RjIsa/Mem/Pipeline.lean" "299-345"]
  order := .inOrder
  orderEv := evInOrder metaLine
  wait := none
  waitEv := evNoWait
  ends := false
  endEv := evNoEnd

/-- A global store in SADDR mode of class `cls` with `data` data VGPRs `v[DATA .. DATA+data-1]`
(`dataEv`: where the request reads them): one STOREcnt token, the bytes written at the
completion. -/
def gstoreRow (cls data : Nat) (name spec metaLine : String) (dataEv : Ev) : Row where
  cls := cls
  mnemonic := name
  enc := "VGLOBAL (3 dwords), SADDR (scale_offset or not, any offset)"
  encEv := [.rj "RjIsa/Mem/Cdna5/FlatSpec.lean" spec]
  reads := (if data = 1 then "vADDR, vDATA" else s!"vADDR, v[DATA:DATA+{data - 1}]") ++
    " (each EXEC lane), s[SADDR:SADDR+1], EXEC; MODE (VGPR MSBs)"
  writes := "none (memory)"
  regsEv := evGlobalAddr ++ dataEv
  capture := .xcnt
  captureEv := evCaptureRj ++ evXcnt
  counter := some (.store, 1)
  counterEv := [.rj "RjIsa/Mem/Cdna5/Gen/Meta.lean" metaLine, .rj "RjIsa/Mem/Issue.lean" "215-223"]
  writeback := .completion
  writebackEv := [.rj "RjIsa/Mem/Pipeline.lean" "299-345", .assume "A-STORE-VIS"]
  mem := .write
  memEv := [.rj "RjIsa/Mem/Cdna5/FlatSpec.lean" spec, .rj "RjIsa/Mem/Pipeline.lean" "299-345"]
  order := .inOrder
  orderEv := evInOrder metaLine
  wait := none
  waitEv := evNoWait
  ends := false
  endEv := evNoEnd

/-- A VALU instruction of the vector classes: the class's form (`form`) and generated body
(`body`), its writes (`vD` on the EXEC lanes) in the issue step. -/
def vecValuRow (cls : Nat) (name enc reads : String) (form body : Src) : Row where
  cls := cls
  mnemonic := name
  enc := enc
  encEv := [form]
  reads := reads ++ "; EXEC (lane mask); MODE (VGPR MSBs, float mode)"
  writes := "vD (EXEC lanes)"
  regsEv := [body, form]
  capture := .none
  captureEv := evAlu
  counter := none
  counterEv := evAlu
  writeback := .issue
  writebackEv := evAlu
  mem := .none
  memEv := evAlu
  order := .na
  orderEv := evNoOrder
  wait := none
  waitEv := evNoWait
  ends := false
  endEv := evNoEnd

/-! ## The rows -/

def table : List Row :=
  [ { cls := 187, mnemonic := "s_setreg_imm32_b32", enc := "SOPK + literal",
      encEv := [.rj "RjIsa/Exec/Families/Cdna5/Sctrl.lean" "139-140"]
      reads := "none (the literal)", writes := "MODE (the HWREG field; bit 25 REPLAY_MODE)"
      regsEv := [.rj "RjIsa/Exec/Families/Cdna5/Sctrl.lean" "34-46"]
      capture := .none, captureEv := evAlu, counter := none, counterEv := evAlu
      writeback := .issue, writebackEv := evAlu, mem := .none, memEv := evAlu
      order := .na, orderEv := evNoOrder, wait := none, waitEv := evNoWait
      ends := false, endEv := evNoEnd },
    { cls := 2, mnemonic := "s_mov_b64", enc := "SOP1",
      encEv := [.rj "RjIsa/Exec/Families/Cdna5/Gen/Salu.lean" "2281"]
      reads := "s[S:S+1], or none for an inline constant", writes := "s[D:D+1]"
      regsEv := [.rj "RjIsa/Exec/Families/Cdna5/Gen/Salu.lean" "2281"]
      capture := .none, captureEv := evAlu, counter := none, counterEv := evAlu
      writeback := .issue, writebackEv := evAlu, mem := .none, memEv := evAlu
      order := .na, orderEv := evNoOrder, wait := none, waitEv := evNoWait
      ends := false, endEv := evNoEnd },
    { valuRow 291 "v_nop" "VOP1" "none" "22" with reads := "none", writes := "none" },
    prefetchRow 1602 "global_prefetch_b8" "VGLOBAL (3 dwords)"
      "vADDR, s[SADDR:SADDR+1] or vADDR[0:1], EXEC (the values change nothing)" "107-110",
    prefetchRow 1507 "flat_prefetch_b8" "VFLAT (3 dwords)"
      "vADDR, s[SADDR:SADDR+1] or vADDR[0:1], EXEC (the values change nothing)" "97-100",
    prefetchRow 288 "s_prefetch_data" "SMEM (2 dwords)"
      "s[SBASE:SBASE+1], SOFFSET or M0 (the values change nothing)" "82-85",
    sloadRow 263 1 1 "s_load_b32" "390",
    sloadRow 264 2 2 "s_load_b64" "391",
    sloadRow 268 3 2 "s_load_b96" "395",
    sloadRow 265 4 2 "s_load_b128" "392",
    sloadRow 266 8 2 "s_load_b256" "393",
    waitRow 175 "s_wait_kmcnt" (.ctr .km 31)
      [.rj "RjIsa/Glue/Cdna5/ScalarCtrl.lean" "273-301", .rj "RjIsa/Exec/Event.lean" "105-107",
       .rj "RjIsa/State/Types.lean" "186-189", .assume "A-WAIT0"],
    waitRow 171 "s_wait_loadcnt" (.ctr .load 63)
      [.rj "RjIsa/Glue/Cdna5/ScalarCtrl.lean" "273-301", .rj "RjIsa/Exec/Event.lean" "105-107",
       .rj "RjIsa/State/Types.lean" "186-189", .assume "A-WAIT0"],
    waitRow 173 "s_wait_xcnt" (.xcnt 63)
      [.rj "RjIsa/Exec/Families/Cdna5/Gen/Sctrl.lean" "57-60",
       .llvm "llvm/lib/Target/AMDGPU/Utils/AMDGPUBaseInfo.cpp" "134-137",
       .llvm "llvm/lib/Target/AMDGPU/SIInsertWaitcnts.cpp" "2608-2609", .assume "A-CAPTURE"],
    nopRow 141 "s_clause" [.rj "RjIsa/Exec/Families/Cdna5/Gen/Sctrl.lean" "27-30"],
    nopRow 143 "s_delay_alu" [.rj "RjIsa/Exec/Families/Cdna5/Sctrl.lean" "102"],
    nopRow 137 "s_nop" [.rj "RjIsa/Exec/Families/Cdna5/Gen/Sctrl.lean" "114"],
    valuRow 292 "v_mov_b32_e32" "VOP1" "src0" "23",
    valuRow 589 "v_xor_b32_e32" "VOP2" "src0, vsrc1" "234",
    valuRow 599 "v_subrev_nc_u32_e32" "VOP2" "src0, vsrc1" "242",
    valuRow 836 "v_add3_u32" "VOP3 (2 dwords)" "src0, src1, src2" "342",
    valuRow 837 "v_lshl_or_b32" "VOP3 (2 dwords)" "src0, src1, src2" "343",
    valuRow 810 "v_mad_u32" "VOP3 (2 dwords)" "src0, src1, src2" "319",
    -- `global_load_b32` and `global_store_b32`: `gloadRow`/`gstoreRow` (version 7: any SADDR
    -- form, in-order completion within the VMEM class).
    gloadRow 1539 "global_load_b32" "114-115" "680",
    gstoreRow 1545 1 "global_store_b32" "128-130" "686"
      [.rj "RjIsa/Glue/MemVector.lean" "128-132", .rj "RjIsa/Logic/Cdna5/Lift/LaneStore.lean" "105-118"],
    { cls := 159, mnemonic := "s_endpgm", enc := "SOPP",
      encEv := [.rj "RjIsa/Exec/Families/Cdna5/Sctrl.lean" "117"]
      reads := "none", writes := "none (run state)"
      regsEv := [.rj "RjIsa/Glue/Cdna5/ScalarCtrl.lean" "221"]
      capture := .none, captureEv := evAlu, counter := none, counterEv := evAlu
      writeback := .none, writebackEv := evAlu, mem := .none, memEv := evAlu
      order := .na, orderEv := evNoOrder, wait := none, waitEv := evNoWait
      ends := true
      endEv := [.rj "RjIsa/Exec/Event.lean" "101-104", .rj "RjIsa/Machine/Step.lean" "39-53",
        .up "vm/amdgpu/wavefront.cpp" "397-405", .assume "A-END"] },
    { cls := 151, mnemonic := "s_code_end", enc := "SOPP",
      encEv := [.rj "RjIsa/Exec/Families/Cdna5/Sctrl.lean" "116"]
      reads := "none", writes := "none (padding after s_endpgm)"
      regsEv := [.assume "A-NOTEXEC"]
      capture := .none, captureEv := evAlu, counter := none, counterEv := evAlu
      writeback := .none, writebackEv := evAlu, mem := .none, memEv := evAlu
      order := .na, orderEv := evNoOrder, wait := none, waitEv := evNoWait
      ends := false, endEv := [.assume "A-NOTEXEC"] },
    -- Rows of the coverage extension (`RjLLVM.Gen.Target.Prog`: `VBin`, `VUn`, `VTern`, `SOp`).
    valuRow 750 "v_xor_b32_e64" "VOP3 (2 dwords)" "src0, vsrc1" "288",
    valuRow 755 "v_subrev_nc_u32_e64" "VOP3 (2 dwords)" "src0, vsrc1" "293",
    valuRow 597 "v_add_nc_u32_e32" "VOP2" "src0, vsrc1" "240",
    valuRow 753 "v_add_nc_u32_e64" "VOP3 (2 dwords)" "src0, vsrc1" "291",
    valuRow 598 "v_sub_nc_u32_e32" "VOP2" "src0, vsrc1" "241",
    valuRow 754 "v_sub_nc_u32_e64" "VOP3 (2 dwords)" "src0, vsrc1" "292",
    valuRow 587 "v_and_b32_e32" "VOP2" "src0, vsrc1" "232",
    valuRow 748 "v_and_b32_e64" "VOP3 (2 dwords)" "src0, vsrc1" "286",
    valuRow 588 "v_or_b32_e32" "VOP2" "src0, vsrc1" "233",
    valuRow 749 "v_or_b32_e64" "VOP3 (2 dwords)" "src0, vsrc1" "287",
    valuRow 957 "v_mul_lo_u32" "VOP3 (2 dwords)" "src0, vsrc1" "394",
    valuRow 584 "v_lshlrev_b32_e32" "VOP2" "src0, vsrc1" "229",
    valuRow 745 "v_lshlrev_b32_e64" "VOP3 (2 dwords)" "src0, vsrc1" "283",
    valuRow 585 "v_lshrrev_b32_e32" "VOP2" "src0, vsrc1" "230",
    valuRow 746 "v_lshrrev_b32_e64" "VOP3 (2 dwords)" "src0, vsrc1" "284",
    valuRow 586 "v_ashrrev_i32_e32" "VOP2" "src0, vsrc1" "231",
    valuRow 747 "v_ashrrev_i32_e64" "VOP3 (2 dwords)" "src0, vsrc1" "285",
    valuRow 577 "v_min_i32_e32" "VOP2" "src0, vsrc1" "225",
    valuRow 738 "v_min_i32_e64" "VOP3 (2 dwords)" "src0, vsrc1" "279",
    valuRow 578 "v_max_i32_e32" "VOP2" "src0, vsrc1" "226",
    valuRow 739 "v_max_i32_e64" "VOP3 (2 dwords)" "src0, vsrc1" "280",
    valuRow 579 "v_min_u32_e32" "VOP2" "src0, vsrc1" "227",
    valuRow 740 "v_min_u32_e64" "VOP3 (2 dwords)" "src0, vsrc1" "281",
    valuRow 580 "v_max_u32_e32" "VOP2" "src0, vsrc1" "228",
    valuRow 741 "v_max_u32_e64" "VOP3 (2 dwords)" "src0, vsrc1" "282",
    valuRow 338 "v_not_b32_e32" "VOP1" "src0" "29",
    valuRow 665 "v_not_b32_e64" "VOP3 (2 dwords)" "src0" "254",
    valuRow 619 "v_mov_b32_e64" "VOP3 (2 dwords)" "src0" "248",
    valuRow 839 "v_or3_b32" "VOP3 (2 dwords)" "src0, src1, src2" "345",
    valuRow 818 "v_xor3_b32" "VOP3 (2 dwords)" "src0, src1, src2" "325",
    valuRow 838 "v_and_or_b32" "VOP3 (2 dwords)" "src0, src1, src2" "344",
    valuRow 824 "v_lshl_add_u32" "VOP3 (2 dwords)" "src0, src1, src2" "331",
    valuRow 825 "v_add_lshl_u32" "VOP3 (2 dwords)" "src0, src1, src2" "332",
    valuRow 776 "v_bfe_u32" "VOP3 (2 dwords)" "src0, src1, src2" "300",
    valuRow 850 "v_minmax_u32" "VOP3 (2 dwords)" "src0, src1, src2" "356",
    valuRow 849 "v_maxmin_u32" "VOP3 (2 dwords)" "src0, src1, src2" "355",
    valuRow 852 "v_minmax_i32" "VOP3 (2 dwords)" "src0, src1, src2" "358",
    valuRow 851 "v_maxmin_i32" "VOP3 (2 dwords)" "src0, src1, src2" "357",
    valuRow 790 "v_med3_u32" "VOP3 (2 dwords)" "src0, src1, src2" "311",
    valuRow 789 "v_med3_i32" "VOP3 (2 dwords)" "src0, src1, src2" "310",
    valuRow 809 "v_bitop3_b32" "VOP3 (2 dwords)" "src0, src1, src2" "318",
    -- VOPD (`v_dual_*`): two VALU slots in one instruction, both read before either writes.
    { valuRow 0 "v_dual_*" "VOPD (2 dwords + literal) or VOPD3 (3 dwords)" "srcX0, vsrcX1, srcY0, vsrcY1" "" with
      encEv := [.rj "RjIsa/Exec/Families/Cdna5/Vopd.lean" "41-52"]
      writes := "vDX, vDY (EXEC lanes)"
      regsEv := [.rj "RjIsa/Glue/Cdna5/Vopd.lean" "455-479, 556-563",
        .rj "RjIsa/Logic/Cdna5/Auto/Vopd.lean" "400-410"] },
    { cls := 1, mnemonic := "s_mov_b32", enc := "SOP1 (+ literal)",
      encEv := [.rj "RjIsa/Exec/Families/Cdna5/Gen/Salu.lean" "2280"]
      reads := "sS, or none for a constant", writes := "sD"
      regsEv := [.rj "RjIsa/Exec/Families/Cdna5/Gen/Salu.lean" "27-37",
        .rj "RjIsa/Logic/Cdna5/Auto/Salu.lean" "263-270"]
      capture := .none, captureEv := evAlu, counter := none, counterEv := evAlu
      writeback := .issue, writebackEv := evAlu, mem := .none, memEv := evAlu
      order := .na, orderEv := evNoOrder, wait := none, waitEv := evNoWait
      ends := false, endEv := evNoEnd },
    -- SALU with SCC write (`SOp`, shapes `s1c`, `s2c`).
    saluSccRow 189 "s_add_co_u32" "SOP2 (+ literal)" "sA, sB (or constants)" "2400" "1417-1426",
    saluSccRow 190 "s_sub_co_u32" "SOP2 (+ literal)" "sA, sB (or constants)" "2401" "1428-1437",
    saluSccRow 191 "s_add_co_i32" "SOP2 (+ literal)" "sA, sB (or constants)" "2402" "1439-1448",
    saluSccRow 192 "s_sub_co_i32" "SOP2 (+ literal)" "sA, sB (or constants)" "2403" "1450-1459",
    saluSccRow 196 "s_lshl_b32" "SOP2 (+ literal)" "sA, sB (or constants)" "2407" "1494-1503",
    saluSccRow 198 "s_lshr_b32" "SOP2 (+ literal)" "sA, sB (or constants)" "2409" "1516-1525",
    saluSccRow 200 "s_ashr_i32" "SOP2 (+ literal)" "sA, sB (or constants)" "2411" "1538-1547",
    saluSccRow 202 "s_lshl1_add_u32" "SOP2 (+ literal)" "sA, sB (or constants)" "2413" "1560-1569",
    saluSccRow 203 "s_lshl2_add_u32" "SOP2 (+ literal)" "sA, sB (or constants)" "2414" "1571-1580",
    saluSccRow 204 "s_lshl3_add_u32" "SOP2 (+ literal)" "sA, sB (or constants)" "2415" "1582-1591",
    saluSccRow 205 "s_lshl4_add_u32" "SOP2 (+ literal)" "sA, sB (or constants)" "2416" "1593-1602",
    saluSccRow 206 "s_min_i32" "SOP2 (+ literal)" "sA, sB (or constants)" "2417" "1604-1613",
    saluSccRow 207 "s_min_u32" "SOP2 (+ literal)" "sA, sB (or constants)" "2418" "1615-1624",
    saluSccRow 208 "s_max_i32" "SOP2 (+ literal)" "sA, sB (or constants)" "2419" "1626-1635",
    saluSccRow 209 "s_max_u32" "SOP2 (+ literal)" "sA, sB (or constants)" "2420" "1637-1646",
    saluSccRow 210 "s_and_b32" "SOP2 (+ literal)" "sA, sB (or constants)" "2421" "1648-1657",
    saluSccRow 212 "s_or_b32" "SOP2 (+ literal)" "sA, sB (or constants)" "2423" "1670-1679",
    saluSccRow 214 "s_xor_b32" "SOP2 (+ literal)" "sA, sB (or constants)" "2425" "1692-1701",
    saluSccRow 216 "s_nand_b32" "SOP2 (+ literal)" "sA, sB (or constants)" "2427" "1714-1723",
    saluSccRow 218 "s_nor_b32" "SOP2 (+ literal)" "sA, sB (or constants)" "2429" "1736-1745",
    saluSccRow 220 "s_xnor_b32" "SOP2 (+ literal)" "sA, sB (or constants)" "2431" "1758-1767",
    saluSccRow 222 "s_and_not1_b32" "SOP2 (+ literal)" "sA, sB (or constants)" "2433" "1780-1789",
    saluSccRow 224 "s_or_not1_b32" "SOP2 (+ literal)" "sA, sB (or constants)" "2435" "1802-1811",
    saluSccRow 226 "s_bfe_u32" "SOP2 (+ literal)" "sA, sB (or constants)" "2437" "1824-1833",
    saluSccRow 227 "s_bfe_i32" "SOP2 (+ literal)" "sA, sB (or constants)" "2438" "1835-1844",
    saluSccRow 30 "s_not_b32" "SOP1 (+ literal)" "sS (or a constant)" "2308" "333-342",
    saluSccRow 21 "s_abs_i32" "SOP1 (+ literal)" "sS (or a constant)" "2299" "234-243",
    { cls := 232, mnemonic := "s_mul_i32", enc := "SOP2 (+ literal)",
      encEv := [.rj "RjIsa/Exec/Families/Cdna5/Gen/Salu.lean" "2443"]
      reads := "sA, sB (or constants)", writes := "sD"
      regsEv := [.rj "RjIsa/Exec/Families/Cdna5/Gen/Salu.lean" "1894-1904",
        .rj "RjIsa/Logic/Cdna5/Auto/Salu.lean" "263-270"]
      capture := .none, captureEv := evAlu, counter := none, counterEv := evAlu
      writeback := .issue, writebackEv := evAlu, mem := .none, memEv := evAlu
      order := .na, orderEv := evNoOrder, wait := none, waitEv := evNoWait
      ends := false, endEv := evNoEnd },
    -- The vector classes (version 7; `RjLLVM.Timing.VecCheck`).
    gloadRow 1535 "global_load_u8" "104-105" "676",
    gloadRow 1537 "global_load_u16" "109-110" "678",
    gstoreRow 1544 1 "global_store_b16" "125-127" "685"
      [.rj "RjIsa/Glue/MemFlat.lean" "167-171"],
    gstoreRow 1547 3 "global_store_b96" "134-136" "688"
      [.rj "RjIsa/Glue/MemVector.lean" "128-132"],
    gstoreRow 1548 4 "global_store_b128" "137-139" "689"
      [.rj "RjIsa/Glue/MemVector.lean" "128-132"],
    vecValuRow 1168 "v_pk_max_i16" "VOP3P (2 dwords)" "src0, src1"
      (.rj "RjIsa/Exec/Families/Cdna5/Vfp.lean" "742-743")
      (.rj "RjIsa/Exec/Families/Cdna5/Gen/Vfp9.lean" "281-290"),
    vecValuRow 307 "v_cvt_f32_ubyte0_e32" "VOP1" "src0"
      (.rj "RjIsa/Exec/Families/Cdna5/Vfp.lean" "66-67")
      (.rj "RjIsa/Exec/Families/Cdna5/Gen/Vfp0.lean" "220-232"),
    vecValuRow 308 "v_cvt_f32_ubyte1_e32" "VOP1" "src0"
      (.rj "RjIsa/Exec/Families/Cdna5/Vfp.lean" "68-69")
      (.rj "RjIsa/Exec/Families/Cdna5/Gen/Vfp0.lean" "234-246"),
    vecValuRow 309 "v_cvt_f32_ubyte2_e32" "VOP1" "src0"
      (.rj "RjIsa/Exec/Families/Cdna5/Vfp.lean" "70-71")
      (.rj "RjIsa/Exec/Families/Cdna5/Gen/Vfp0.lean" "248-260"),
    vecValuRow 310 "v_cvt_f32_ubyte3_e32" "VOP1" "src0"
      (.rj "RjIsa/Exec/Families/Cdna5/Vfp.lean" "72-73")
      (.rj "RjIsa/Exec/Families/Cdna5/Gen/Vfp0.lean" "262-274"),
    vecValuRow 382 "v_cvt_u32_u16_e32" "VOP1 (true16 source vS.l)" "src0 (the low half: v0-v127 .l)"
      (.rj "RjIsa/Exec/Families/Cdna5/Gen/VintIndex.lean" "48")
      (.rj "RjIsa/Exec/Families/Cdna5/Gen/VintAlu.lean" "282-291") ]

/-- The row of a class. -/
def rowOf (cls : Nat) : Option Row := table.find? (·.cls == cls)

/-- The `s_wait_*` classes that the table does not cover: a wait of these classes is an unknown
wait (`Check`). rocjitsu installs a target for each (`RjIsa/Exec/Families/Cdna5/Sctrl.lean:104,
127-133`); `s_wait_alu` (144) is a no-op body there. -/
def unknownWaitClasses : List Nat := [144, 145, 172, 174, 176, 177, 178, 179]

set_option maxRecDepth 100000

/-! ## Checks of the table against lean-rj-isa -/

/-- Every row has evidence for every cell. -/
theorem table_evidenced : table.all Row.evidenced = true := by decide

/-- The classes of the rows are distinct. -/
theorem table_nodup : (table.map Row.cls).Nodup := by decide

/-- The wait-counter type of a counter. -/
def Ctr.wct : Ctr → WaitCounterType
  | .km => .kmcnt
  | .load => .loadcnt
  | .store => .storecnt

/-- The counter tokens of a row (`counter` as rocjitsu's token list). -/
def Row.tokens (r : Row) : List WaitCounterType :=
  match r.counter with
  | none => []
  | some (c, n) => List.replicate n c.wct

/-- The counter tokens of a class in lean-rj-isa's issue metadata (`issue_counters`). -/
def metaTokens (cls : Nat) : List WaitCounterType :=
  match Mem.Cdna5.Gen.Meta.classMeta cls with
  | none => []
  | some m => (m.variant 0).info.tokens

/-- **The counter column is lean-rj-isa's issue metadata**, row by row (the prefetch row and the
ALU rows have no metadata and no counter). -/
theorem table_counter_meta : table.all (fun r => r.tokens == metaTokens r.cls) = true := by
  decide

/-- The VMEM completion class of a class's issue metadata: every obligation of the class is of
the completion class `.vmem` (in issue order within its counter). -/
def metaVmem (cls : Nat) : Bool :=
  match Mem.Cdna5.Gen.Meta.classMeta cls with
  | none => false
  | some m => !(m.variant 0).info.obligations.isEmpty &&
      (m.variant 0).info.obligations.all (·.cls == .vmem)

/-- **The in-order column is lean-rj-isa's completion class**: a row with `order = .inOrder` has a
counter, and every obligation of its class's issue metadata is of the class `.vmem`. -/
theorem table_inOrder_meta :
    table.all (fun r => r.order != .inOrder || (r.counter.isSome && metaVmem r.cls)) = true := by
  decide

/-- The wait thresholds of the supported waits at 0 are lean-rj-isa's wait targets. -/
theorem wait_targets :
    Glue.Cdna5.ScalarCtrl.waitTarget 175 0 = { kmcnt := 0 } ∧
    Glue.Cdna5.ScalarCtrl.waitTarget 171 0 = { vmcnt := 0 } := ⟨rfl, rfl⟩

end RjLLVM.Timing
