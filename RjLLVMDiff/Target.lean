-- SPDX-License-Identifier: MIT
import RjIsa.Launch
import RjIsa.Machine.Cdna5.Isa
import RjIsa.Machine.Cdna5.Mem
import RjLLVMDiff.Basic

/-!
# `rjdiff`: the target side

`launch` of the code object with the input (the kernarg segment from the explicit arguments by
the metadata, `HiddenArgs.clr`; each buffer as a memory segment), then `Isa.cdna5.run` of the one
wave with the fuel. The address space has only the launch's segments mapped
(`Launch.memSys (legacy := false)`): an access to any other page is a memory fault.

The result:

* `halted`: the wave ended normally (`s_endpgm`); the final bytes of each buffer;
* `fault`: the dispatch was cancelled by a memory or fetch fault;
* `cancelled`: the dispatch was cancelled by an execution error or a decode failure;
* `gap`: the model does not cover a step;
* `fuel`: the wave did not halt in the fuel (or became idle);
* `launchError`: the launch was refused.

Every result except `launchError` carries the writes outside the buffers that the contract lets
the kernel write (`access` `write` or `readwrite`): every byte that the run wrote (the backing
store's write set) at an address outside those buffers. One such write is a safety failure.
-/

namespace RjLLVMDiff

open RjIsa RjIsa.Launch RjIsa.Machine

/-- A byte the target wrote outside the writable buffers: the address, the byte before and
after, and what the address is (a buffer, the kernarg segment, a guard area, other). -/
structure StrayWrite where
  addr : Nat
  before : UInt8
  after : UInt8
  region : String

inductive TargetEnd where
  | halted
  | fault (pc : Nat)
  | cancelled (pc : Nat) (inst : String)
  | gap (pc : Nat) (what : String)
  | fuel (steps : Nat)

def TargetEnd.describe : TargetEnd → String
  | .halted => "halted (s_endpgm)"
  | .fault pc => s!"memory or fetch fault (wave pc {hexNat pc} at the end)"
  | .cancelled pc inst => s!"cancelled at pc {hexNat pc} ({inst}): execution error or decode failure"
  | .gap pc what => s!"model gap at pc {hexNat pc}: {what}"
  | .fuel n => s!"did not halt in {n} steps"

def TargetEnd.tag : TargetEnd → String
  | .halted => "halted"
  | .fault _ => "fault"
  | .cancelled .. => "cancelled"
  | .gap .. => "gap"
  | .fuel _ => "fuel"

inductive TargetResult where
  | launchError (msg : String)
  | ran (e : TargetEnd) (steps : Nat) (bufs : List (String × ByteArray)) (stray : List StrayWrite)

/-- The little-endian bytes of `v`, `n` bytes. -/
def leBytes (n v : Nat) : ByteArray := ⟨(Array.range n).map fun i => (v >>> (8 * i)).toUInt8⟩

/-- The region an address is in, for the report. -/
def regionOf (c : ContractInfo) (inp : InputSpec) (a : Nat) : String := Id.run do
  for b in inp.buffers do
    if b.address ≤ a && a < b.address + b.bytes.size then
      let acc := c.args.findSome? fun
        | .buffer n _ _ acc => if n == b.name then some acc else none
        | _ => none
      return s!"buffer {b.name}+{a - b.address} (access {(acc.map (·.name)).getD "?"})"
    if b.address + b.bytes.size ≤ a && a < b.address + b.bytes.size + 64 then
      return s!"guard after {b.name}, {b.name}+{a - b.address}"
    if a < b.address && b.address ≤ a + 64 then
      return s!"guard before {b.name}, {b.name}-{b.address - a}"
  if kernargBase ≤ a && a < kernargBase + 0x1000 then
    return s!"kernarg+{a - kernargBase}"
  if codeBase ≤ a && a < codeBase + 0x100000 then
    return s!"code object+{hexNat (a - codeBase)}"
  return "unmapped or other memory"

/-- The 32-bit word at `a` (little-endian) and its mnemonic, for the report. -/
def instAt (mem : RjIsa.Mem.Backing) (a : Nat) : String :=
  let w (k : Nat) : BitVec 32 := BitVec.ofNat 32
    ((List.range 4).foldr (fun i acc => acc * 256 + (mem.get (a + 4 * k + i)).toNat) 0)
  let words := #[w 0, w 1, w 2, w 3]
  let hex := hexNat (words[0]!).toNat
  match Machine.Cdna5.decode words with
  | .ok (d, _) => s!"word {hex}: {d.mnemonic}"
  | .error e => s!"word {hex}: decode error: {e}"

/-- Runs the target on `inp` (module docstring). -/
def runTarget (co : ByteArray) (c : ContractInfo) (inp : InputSpec) (fuel : Nat) :
    TargetResult := Id.run do
  let ptrBytes (name : String) : ByteArray :=
    leBytes 8 (((inp.buffers.find? (·.name == name)).map (·.address)).getD 0)
  let kargs : List (Nat × ByteArray) := (c.args.zipIdx).map fun (a, k) =>
    match a with
    | .buffer name .. => (k, ptrBytes name)
    | .scalar name bits =>
      (k, leBytes ((bits + 7) / 8) (((inp.scalars.find? (·.name == name)).map (·.value)).getD 0))
  let g := c.grid
  let w := c.workgroup
  let dims := if g.getD 2 1 > 1 || w.getD 2 1 > 1 then 3
    else if g.getD 1 1 > 1 || w.getD 1 1 > 1 then 2 else 1
  let li : LaunchInputs :=
    { codeObject := co, kernel := c.kernel,
      grid := ⟨g.getD 0 1, g.getD 1 1, g.getD 2 1⟩,
      workgroup := ⟨w.getD 0 1, w.getD 1 1, w.getD 2 1⟩, dims,
      codeBase, kernargAddress := kernargBase,
      kernarg := .build kargs .clr,
      buffers := inp.buffers.map fun b => (b.address, b.bytes),
      device := DeviceConfig.mi455x }
  match launch li with
  | .error e => return .launchError e.describe
  | .ok l =>
    unless l.waves.size == 1 do
      return .launchError s!"the launch has {l.waves.size} waves; rjdiff runs one wave"
    let some (_, s) := l.waves[0]? | return .launchError "no wave"
    let mem0 := l.memSys (legacy := false)
    let st : Isa.cdna5.State l.config := { slot := { wave := s }, cu := { mem := mem0 } }
    let (st', e, recs) := Isa.cdna5.run Isa.cdna5.table {} fuel st #[]
    let m := st'.cu.mem.vm.mem
    let pc := st'.slot.wave.pc.toNat
    let te : TargetEnd := match e with
      | .status .halted => .halted
      | .status (.cancelled true) => .fault pc
      | .status (.cancelled false) => .cancelled pc (instAt m pc)
      | .status (.gap gp) => .gap pc s!"{repr gp}"
      | .status .live => .fuel recs.size
      | .budget => .fuel recs.size
      | .idle => .fuel recs.size
    let writable := inp.buffers.filter fun b =>
      c.args.any fun
        | .buffer n _ _ acc => n == b.name && acc.writable
        | _ => false
    let init := mem0.vm.mem
    let stray := (m.over.toList.filter fun (a, v) =>
        !(writable.any fun b => b.address ≤ a && a < b.address + b.bytes.size) &&
        (!(init.over.contains a) || init.get a != v)).map fun (a, v) =>
      { addr := a, before := (init.get a).toNat.toUInt8, after := v.toNat.toUInt8,
        region := regionOf c inp a : StrayWrite }
    -- A second check, by comparison of bytes: the 64 guard bytes before and after every buffer
    -- and the first 4 KiB of the kernarg segment, initial against final. The write set above
    -- already contains every changed byte; this check does not depend on it.
    let guards : List Nat :=
      (inp.buffers.flatMap fun b =>
        (List.range 64).map (b.address + b.bytes.size + ·) ++
        (List.range 64).filterMap fun k => if k + 1 ≤ b.address then some (b.address - k - 1)
          else none) ++
      (List.range 0x1000).map (kernargBase + ·)
    let guards := guards.filter fun a =>
      !(writable.any fun b => b.address ≤ a && a < b.address + b.bytes.size) &&
      !(stray.any (·.addr == a)) && init.get a != m.get a
    let stray := stray ++ guards.map fun a =>
      { addr := a, before := (init.get a).toNat.toUInt8, after := (m.get a).toNat.toUInt8,
        region := regionOf c inp a }
    let stray := stray.toArray.qsort (fun x y => x.addr < y.addr) |>.toList
    let bufs := inp.buffers.map fun b =>
      (b.name, (⟨(Array.range b.bytes.size).map fun i => (m.get (b.address + i)).toNat.toUInt8⟩ :
        ByteArray))
    return .ran te recs.size bufs stray

end RjLLVMDiff
