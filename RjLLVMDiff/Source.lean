-- SPDX-License-Identifier: MIT
import LeanNanoLlvm.AST.Parser
import LeanNanoLlvm.Semantics.Module
import LeanNanoLlvm.Semantics.Exec
import LeanNanoLlvm.Semantics.DeterminismInstr
import RjLLVMDiff.Basic
import RjLLVM.LLVM.CheckedModule

/-!
# `rjdiff`: the source side

The work-items of the launch run one after another, in the order of their IDs (x fastest), each
a call of the kernel under the interpreter (`execStep`, default oracle) with the launch
environment `workItemId? := some (x, y, z)`, each from the memory the previous one left. This is
the source semantics of the race-free launches of the contract (`no_concurrent_writers`), as in
`RjLLVM.LLVM.Fill` (`SeqRun`).

The memory: the module's globals (`initModuleExec`) and one global object per buffer, at the
input's address, with the input's bytes as eight concrete bits each. A pointer argument has the
provenance of its buffer.

The entry and the parameter layout come from the checked module
(`RjLLVM.CheckedModule.check`), the structure that `rjtv` builds for the same text
(`RjLLVMCli.kernelOf`): the same raw-text attribute policy, the same entry, the same
parameters. `loadSource` also checks, on the function tables of the full module, that the call of
`llvm.amdgcn.workitem.id.x` is the semantics' work-item ID (`envOk`, the hypothesis of
`RjLLVM.LLVM.Projection.projection_refines_full` and `full_source_defined`), and that the
contract's `access` of each buffer allows the kernel's actual accesses (`permsOk`).

A run has one of these results:

* `ok`: every work-item returned; the final bytes of each buffer;
* `ub`: a work-item has immediate UB: the input gives no counterexample;
* `nondet`: a step takes a choice that the default oracle does not cover
  (`Config.nextChoiceFree`): the source has more than one behaviour and this run is only one;
* `fuel`: a work-item did not finish in the fuel;
* `resource`: a work-item ran out of memory or stack;
* `staticError`: the interpreter does not support the program (an unsupported intrinsic, for
  example).
-/

namespace RjLLVMDiff

open LeanNanoLlvm LeanNanoLlvm.AST LeanNanoLlvm.Semantics

/-- A byte of the source: for each bit (least significant first), its value, or `none` when the
bit is poison or undef (any target bit refines it). -/
abbrev SrcByte := Array (Option Bool)

def MemBit.value? : MemBit → Option Bool
  | .concrete b _ => some b
  | _ => none

def srcByteOf (b : MemByte) : SrcByte :=
  #[b.b0, b.b1, b.b2, b.b3, b.b4, b.b5, b.b6, b.b7].map MemBit.value?

/-- The value of a source byte if all eight bits are concrete. -/
def SrcByte.toUInt8? (b : SrcByte) : Option UInt8 :=
  b.foldr (fun bit acc => do
    let v ← acc
    let x ← bit
    pure (v * 2 + if x then 1 else 0)) (some 0) |>.map Nat.toUInt8

/-- The source byte as text: two hex digits, or the eight bits (MSB first) with `p` for poison or
undef. -/
def SrcByte.render (b : SrcByte) : String :=
  match b.toUInt8? with
  | some v => "0x" ++ hexByte v
  | none => String.ofList (b.toList.reverse.map fun
      | some true => '1' | some false => '0' | none => 'p')

/-- The concrete-bit byte of a machine byte. -/
def memByteOf (b : UInt8) : MemByte :=
  let bit (k : Nat) : MemBit := .concrete (b.toNat.testBit k) none
  ⟨bit 0, bit 1, bit 2, bit 3, bit 4, bit 5, bit 6, bit 7⟩

inductive SourceResult where
  | ok (bufs : List (String × Array SrcByte))
  | ub (workItem : Nat) (msg : String)
  | nondet (workItem : Nat)
  | fuel (workItem : Nat)
  | resource (workItem : Nat) (msg : String)
  | staticError (msg : String)

/-- Runs `c` until it is final; `none` if a step is not choice-free, or the fuel ends. -/
def runCall (fuel : Nat) (c0 : Config) : Option Config × Bool := Id.run do
  let mut c := c0
  let mut o : OracleState := default
  for _ in [0:fuel] do
    match c with
    | .running _ =>
      if !c.nextChoiceFree then return (none, true)
      let (_, c', o') := execStep o c
      c := c'
      o := o'
    | _ => return (some c, false)
  match c with
  | .running _ => return (none, false)
  | _ => return (some c, false)

/-- The work-item IDs of the launch in run order. -/
def workItems (grid : List Nat) : List (Nat × Nat × Nat) :=
  let gx := grid.getD 0 1
  let gy := grid.getD 1 1
  let gz := grid.getD 2 1
  (List.range gz).flatMap fun z => (List.range gy).flatMap fun y =>
    (List.range gx).map fun x => (x, y, z)

/-- The kernel's definition and data layout, or why the source cannot run. -/
structure SourceProg where
  dl : DataLayout
  mem : MemoryState
  fns : AssocMap FunctionId Definition
  decls : AssocMap FunctionId Declaration
  defn : Definition
  params : List LlvmType

/-- Why the source cannot run. -/
inductive LoadError where
  /-- The interpreter does not support the module (UNKNOWN, `unsupportedSource`). -/
  | static (msg : String)
  /-- The input does not fit the source (INVALID INPUT, `mismatch`). -/
  | mismatch (msg : String)
  /-- The checked module rejects the source. -/
  | rejected (r : RjLLVM.CheckedModule.Reject)

/-- The permission of a contract access. -/
def Access.perm : Access → RjLLVM.Gen.Source.Perm
  | .read => .read
  | .write => .write
  | .readWrite => .readWrite
  | .unused => .unused

/-- Builds the checked module, parses and loads the module. -/
def loadSource (text : String) (c : ContractInfo) : Except LoadError SourceProg := do
  let cm ← match RjLLVM.CheckedModule.check text c.kernel with
    | .ok cm => pure cm
    | .error r => throw (.rejected r)
  unless c.pre = cm.obls do
    throw (.mismatch "the contract pre does not match the source obligations")
  if !c.pre.isEmpty then
    unless c.grid == [32, 1, 1] && c.workgroup == [32, 1, 1] do
      throw (.static "pre requires a single workgroup of 32 work-items")
    for a in c.args do
      if let .buffer name size .. := a then
        if size < 128 then throw (.mismatch s!"buffer {name} has fewer than 32 i32 words")
  let pm ← match Parser.parseLlvmModule text with
    | .ok pm => pure pm
    | .error e => throw (.static s!"parse error: {e}")
  let dl := pm.dataLayout
  let (mem, fns, decls, _) ← match initModuleExec pm.topLevel .modern dl with
    | .ok r => pure r
    | .error e => throw (.static s!"module initialisation: {repr e}")
  unless RjLLVM.CheckedModule.envOk fns decls do
    throw (.static s!"the module's function tables do not make the call of \
llvm.amdgcn.workitem.id.x the work-item ID (RjLLVM.CheckedModule.envOk)")
  let some defn := fns.get? (.name cm.kernel) |
    throw (.mismatch s!"the source has no definition of @{c.kernel}")
  let params ← match defn.prototype.type with
    | .function _ ps false => pure ps
    | _ => throw (.static s!"@{c.kernel} does not have a fixed-argument function type")
  if cm.params.any (·.param == .rsrc) then
    throw (.static s!"@{c.kernel} has a buffer resource parameter (ptr addrspace(8)); rjdiff \
does not run the raw buffer intrinsics")
  let cmParams : List LlvmType := cm.params.map fun p => match p.param with
    | .ptr => .ptr 1
    | .i32 => .int 32
    | .rsrc => .ptr 8
  unless params == cmParams do
    throw (.static s!"@{c.kernel}: the module's parameters differ from the checked module's")
  unless params.length == c.args.length do
    throw (.mismatch s!"@{c.kernel} has {params.length} parameters, the contract {c.args.length}")
  for (a, k) in c.args.zipIdx do
    if let .buffer n _ _ acc := a then
      for x in cm.accesses do
        if x.param == k && !(acc.perm.allows x.kind) then
          throw (.mismatch s!"buffer {n}: the contract's access is {acc.name}, but the kernel \
{if x.kind == .read then "reads" else "writes"} it")
  for (p, a) in params.zip c.args do
    match p, a with
    | .ptr _, .buffer .. => pure ()
    | .int w, .scalar n bits =>
      unless w == bits do throw (.mismatch s!"scalar {n}: the source parameter is i{w}, not i{bits}")
    | _, _ => throw (.mismatch s!"argument {a.name}: the source parameter type does not fit")
  return { dl, mem, fns, decls, defn, params }

/-- Runs every work-item of the launch on `inp` (module docstring). -/
def runSource (p : SourceProg) (c : ContractInfo) (inp : InputSpec) (fuel : Nat) :
    SourceResult := Id.run do
  let mut mem := p.mem
  let mut ids : List (String × Nat) := []
  let mut nextId := mem.nextAllocId
  let mut topAddr := mem.nextAddr
  for a in c.args do
    if let .buffer name _ align _ := a then
      let some b := inp.buffers.find? (·.name == name) | return .staticError s!"no buffer {name}"
      let obj : MemoryObject :=
        { allocId := nextId, baseAddr := b.address, size := b.bytes.size, align := max align 1,
          addrSpace := 1, name, state := .alive, allocKind := .global,
          bytes := b.bytes.toList.toArray.map memByteOf }
      mem := { mem with objects := mem.objects.insert nextId obj,
                        usedMem := mem.usedMem + b.bytes.size }
      ids := ids ++ [(name, nextId)]
      nextId := nextId + 1
      topAddr := max topAddr (b.address + b.bytes.size + 1)
  mem := { mem with nextAllocId := nextId, nextAddr := topAddr }
  let args : List RegisterValue := (p.params.zip c.args).map fun (ty, a) =>
    match ty, a with
    | .ptr as, .buffer name .. =>
      let id := ((ids.find? (·.1 == name)).map (·.2)).getD 0
      let addr := ((inp.buffers.find? (·.name == name)).map (·.address)).getD 0
      let w := p.dl.getPointerSizeInBits as
      .ptr as (.value { prov := .concrete id, addrWidth := w, addr := BitVec.ofNat w addr })
    | .int w, .scalar name _ =>
      let v := ((inp.scalars.find? (·.name == name)).map (·.value)).getD 0
      .bv w (.value (BitVec.ofNat w v))
    | _, _ => .void
  let mut k := 0
  for (x, y, z) in workItems c.grid do
    let cfg : SemanticsConfig := { SemanticsConfig.modern with workItemId? := some (x, y, z) }
    let c0 := initCallConfig cfg p.dl mem p.fns p.decls p.defn args
    match runCall fuel c0 with
    | (none, true) => return .nondet k
    | (none, false) => return .fuel k
    | (some (.halted _ m), _) => mem := m
    | (some (.ub msg), _) => return .ub k msg
    | (some (.staticError msg), _) => return .staticError msg
    | (some (.resourceError e), _) => return .resource k s!"{repr e}"
    | (some (.running _), _) => return .fuel k
    k := k + 1
  let bufs := ids.map fun (name, id) =>
    (name, match mem.objects.get? id with
      | some o => o.bytes.map srcByteOf
      | none => #[])
  return .ok bufs

end RjLLVMDiff
