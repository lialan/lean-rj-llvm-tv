-- SPDX-License-Identifier: MIT
import LeanNanoLlvm.AST.Parser.Module
import RjLLVM.LLVM.AttrPolicy
import RjLLVM.Gen.Source.Access
import RjLLVM.Gen.CFAccess
import RjLLVM.Gen.Vec.Source.Analyze

/-!
# The checked module

`check text kernel` reads the raw module text and returns one `CheckedModule`, or the reason
why the module is outside the supported class. Both the generated path (`RjLLVMCli.Gen`,
`rjtv`) and the differential path (`RjLLVMDiff.Source`, `rjdiff`) build it, and both take the
entry, the data layout and the parameter layout from it.

The structure records:

* the selected entry: an `amdgpu_kernel` returning `void`, the only definition of its name;
* the target triple, the CPU and the Wave32 feature, and the DataLayout (text and parsed);
* the declarations the kernel calls, with their type and attributes;
* the parameter layout (type, attributes, name) and the analysis results: the kernel class
  `cls` (`KernelClass`: the first analysis that accepts the definition: `srcAnalyze`, else
  `srcAnalyzeX` with a nonempty list of definedness obligations `obls`, else `cfSrcAnalyze`,
  else the vector class `vSrcAnalyze` with its result `vSrc?`),
  the specification `spec` (for the control-flow class `cfSpec?` and its launch data
  `CFSpec.toEW`), and the actual accesses `accesses` (`srcAccesses` or `cfSrcAccesses`, loads
  with an unused result included);
* the class of every attribute and field (`RjLLVM.AttrPolicy`).

The checks run in this order (so the first failing check gives the reason):

1. the text: no unknown top-level line, no unparsable header, every `define` closed, every
   attribute group defined once (INVALID INPUT for an ambiguous text);
2. the target: one `target triple`, `amdgcn-amd-amdhsa` (INVALID INPUT); one
   `target datalayout`, the one of the pinned LLVM (UNKNOWN);
3. the entry: one definition of the name (INVALID INPUT), with the `amdgpu_kernel` calling
   convention and `void` result (UNKNOWN: an ordinary function is not a kernel);
4. every attribute of the kernel, of the declaration of `llvm.amdgcn.workitem.id.x`, of the call
   sites, every instruction flag and metadata kind, by `AttrPolicy.classify` (a conflict between
   two values of the same attribute: INVALID INPUT; rejected or unknown: UNKNOWN);
5. the declarations and other definitions: the kernel calls only the work-item intrinsic, whose
   declaration is `i32 ()` (`widDeclOk`), and the intrinsics of `libNames`, whose declarations
   have the signature of the intrinsic (`i32 (i32, i32)`, `i32 (i32, i1)`), no `nobuiltin`, no
   return or parameter attribute but `immarg` on the `i1` operand of `llvm.abs.i32`, and function
   attributes that the policy accepts (`libDeclOk`; the conditions of `libOk` and `envOk`); an
   unused declaration of an ordinary function is accepted (irrelevant); no definition of an
   `llvm.*` name; the vector min/max intrinsics `vecMMTexts` of the vector class have the
   signature `<n x iw> (<n x iw>, <n x iw>)`;
6. the parse (lean-nano-llvm), `dlOk`, the class (`srcAnalyze`, `srcAnalyzeX`, `cfSrcAnalyze`)
   and the accesses (`srcAccesses`, `cfSrcAccesses`);
7. the obligations of the accepted attributes against the actual accesses and the contract's
   device: a store through a `readonly` parameter, a load through a `writeonly` one, or an
   access outside `memory(...)` is undefined behaviour (UNKNOWN, `sourceUndefined`); a wrong
   `target-cpu` or `target-features` contradicts the contract (INVALID INPUT); an instruction
   flag is accepted only in the class whose analysis handles it (`flagClass`: `icmp samesign`
   in the control-flow class; `nsw`, `nuw`, `exact`, `disjoint` in the class with obligations,
   and in the control-flow class, whose analysis accepts an obligation only on ground operands
   that it checks (`Obl.groundOk`)); in the vector class `align` and `dereferenceable` on a
   parameter are checked against the canonical alignment and size of its buffer (`canonAlign`,
   `canonSize`), and `initializes` holds only when a store of every work-item with stride 0
   covers its bytes and the kernel reads nothing through the parameter.

`widDeclOk` and `envOk` are the decidable facts about the parsed declaration and the module's
function tables that `RjLLVM.LLVM.Projection` uses (`full_source_defined`,
`projection_refines_full`).
-/

namespace RjLLVM.CheckedModule

open LeanNanoLlvm LeanNanoLlvm.AST LeanNanoLlvm.Semantics RjLLVM.Gen RjLLVM.Gen.Source
open RjLLVM.Manifest RjLLVM.AttrPolicy

/-! ## The facts the proofs use -/

/-- A return attribute of the declaration of the work-item intrinsic that keeps every
work-item ID of the launch (0 to 31) as it is. -/
def retAttrOk : ValueAttr → Bool
  | .noundef => true
  | .range lo hi => decide (lo = 0 ∧ 32 ≤ hi ∧ hi < 2 ^ 32)
  | _ => false

/-- The declaration of `llvm.amdgcn.workitem.id.x`: `i32 ()`, default calling convention, not
`nobuiltin`, no parameter attributes, and return attributes that keep the IDs 0 to 31. -/
def widDeclOk (d : Declaration) : Bool :=
  d.type == .function (.ret (.int 32)) [] false && !d.isNoBuiltin && d.argAttrs.isEmpty &&
    d.callingConv == "" && d.retAttrs.all retAttrOk

/-- The tables neither define `f` nor declare it `nobuiltin`: the call of `f` is the semantics'
library call (`MachineState.allowLibcallsFor`). -/
def libOk (fns : AssocMap FunctionId Definition) (decls : AssocMap FunctionId Declaration)
    (f : FunctionId) : Bool :=
  (fns.get? f).isNone && !(((decls.get? f).map (·.isNoBuiltin)).getD false)

/-- The vector min/max intrinsics of the vector class as text:
`llvm.{smax,smin,umax,umin}.v{2,3,4}i{8,16,32}` (`vecMMNames_eq`: the names of `vecMMSigs`). -/
def vecMMNames : List String :=
  ["llvm.smax.v2i8", "llvm.smax.v2i16", "llvm.smax.v2i32", "llvm.smax.v3i8",
   "llvm.smax.v3i16", "llvm.smax.v3i32", "llvm.smax.v4i8", "llvm.smax.v4i16",
   "llvm.smax.v4i32", "llvm.smin.v2i8", "llvm.smin.v2i16", "llvm.smin.v2i32",
   "llvm.smin.v3i8", "llvm.smin.v3i16", "llvm.smin.v3i32", "llvm.smin.v4i8",
   "llvm.smin.v4i16", "llvm.smin.v4i32", "llvm.umax.v2i8", "llvm.umax.v2i16",
   "llvm.umax.v2i32", "llvm.umax.v3i8", "llvm.umax.v3i16", "llvm.umax.v3i32",
   "llvm.umax.v4i8", "llvm.umax.v4i16", "llvm.umax.v4i32", "llvm.umin.v2i8",
   "llvm.umin.v2i16", "llvm.umin.v2i32", "llvm.umin.v3i8", "llvm.umin.v3i16",
   "llvm.umin.v3i32", "llvm.umin.v4i8", "llvm.umin.v4i16", "llvm.umin.v4i32"]

/-- The intrinsics of the source analyses other than the work-item ID: `llvm.smin/smax/umin/umax.i32`
(`SInstr.mm`), `llvm.abs.i32` (`SInstr.abs`), the prefetches of `pfArity` (`SInstr.pf`), the raw
buffer intrinsics, and the vector min/max intrinsics of the vector class (`vecMMNames`,
`RjLLVM.Gen.Vec.Source.vmmName`). -/
def libNames : List FunctionId :=
  [.name MM.smin.name, .name MM.smax.name, .name MM.umin.name, .name MM.umax.name, absName,
   .name "llvm.prefetch.p1", .name "llvm.amdgcn.global.prefetch",
   .name "llvm.amdgcn.s.prefetch.data.p1", bloadName, bstoreName] ++ vecMMNames.map .name

/-- The function tables of the full module: the intrinsics of `libNames` are the semantics'
intrinsics (`libOk`); no definition of the work-item intrinsic, and a declaration of it that
`widDeclOk` accepts. Then the call of each intrinsic is the semantics' intrinsic
(`MachineState.allowLibcallsFor`). -/
def envOk (fns : AssocMap FunctionId Definition) (decls : AssocMap FunctionId Declaration) :
    Bool :=
  libNames.all (libOk fns decls) &&
    ((fns.get? widName).isNone &&
      match decls.get? widName with
      | some d => widDeclOk d
      | none => false)

/-- The names of the raw buffer intrinsics (`SInstr.bload`, `SInstr.bstore`), as text. -/
def bufTexts : List String :=
  ["llvm.amdgcn.raw.ptr.buffer.load.i32", "llvm.amdgcn.raw.ptr.buffer.store.i32"]

/-- The vector min/max intrinsics of the vector class, `(name, n, w)`:
`llvm.{smax,smin,umax,umin}.v{2,3,4}i{8,16,32}` (`RjLLVM.Gen.Vec.Source.vmmName` accepts the
calls of the analysed subset; a declaration of another one of the list is accepted unused). Their
names are in `libNames` (`vecMMNames`), so `envOk` (and `moduleOkB`) states that the module's
tables neither define them nor declare them `nobuiltin`. -/
def vecMMSigs : List (String × Nat × Nat) :=
  ["smax", "smin", "umax", "umin"].flatMap fun op => [2, 3, 4].flatMap fun n =>
    [8, 16, 32].map fun w => (s!"llvm.{op}.v{n}i{w}", n, w)

/-- The names of `vecMMSigs`. -/
def vecMMTexts : List String := vecMMSigs.map (·.1)

theorem vecMMNames_eq : vecMMNames = vecMMTexts := by decide

/-- The names of `libNames`, as text, and the vector intrinsics `vecMMTexts`. -/
def libTexts : List String :=
  [MM.smin.name, MM.smax.name, MM.umin.name, MM.umax.name, "llvm.abs.i32", "llvm.prefetch.p1",
   "llvm.amdgcn.global.prefetch", "llvm.amdgcn.s.prefetch.data.p1"] ++ bufTexts ++ vecMMTexts

/-- The prefetch intrinsics of `libTexts` (`pfArity`). -/
def isPfText (name : String) : Bool :=
  name == "llvm.prefetch.p1" || name == "llvm.amdgcn.global.prefetch" ||
    name == "llvm.amdgcn.s.prefetch.data.p1"

/-- The return type and the parameter types of the intrinsic `name` of `libTexts`, as written
and parsed. -/
def libSig (name : String) : Option (String × List String × LlvmRetType × List LlvmType) :=
  if name == "llvm.abs.i32" then some ("i32", ["i32", "i1"], .ret (.int 32), [.int 32, .int 1])
  else if name == "llvm.prefetch.p1" then
    some ("void", ["ptr addrspace(1)", "i32", "i32", "i32"], .void, [.ptr 1, .int 32, .int 32, .int 32])
  else if isPfText name then
    some ("void", ["ptr addrspace(1)", "i32"], .void, [.ptr 1, .int 32])
  else if name == "llvm.amdgcn.raw.ptr.buffer.load.i32" then
    some ("i32", ["ptr addrspace(8)", "i32", "i32", "i32"], .ret (.int 32),
      [.ptr 8, .int 32, .int 32, .int 32])
  else if name == "llvm.amdgcn.raw.ptr.buffer.store.i32" then
    some ("void", ["i32", "ptr addrspace(8)", "i32", "i32", "i32"], .void,
      [.int 32, .ptr 8, .int 32, .int 32, .int 32])
  else if let some (_, n, w) := vecMMSigs.find? (·.1 == name) then
    let t := s!"<{n} x i{w}>"
    some (t, [t, t], .ret (.vector n (.int w)), [.vector n (.int w), .vector n (.int w)])
  else if libTexts.contains name then
    some ("i32", ["i32", "i32"], .ret (.int 32), [.int 32, .int 32])
  else none

/-- The parameter attributes that the parsed declaration of the intrinsic `name` may have: on the
resource operand of a buffer intrinsic, `readonly` and `captures(none)` (`AttrPolicy` decides each
attribute as written); none otherwise. -/
def libArgAttrOk (name : String) (a : ValueAttr) : Bool :=
  bufTexts.contains name && (a == .readonly || a == .noCapture)

/-- The parsed declaration of the intrinsic `name` of `libTexts`: the intrinsic's type
(`i32 (i32, i32)`, `i32 (i32, i1)`, `void (ptr addrspace(1), i32, ...)` for a prefetch, or the
buffer intrinsic's type), the default calling convention, not `nobuiltin` (so `libOk` holds when
the module does not define the name), no return attribute. The parameter attributes: any on a
prefetch (the semantics runs a prefetch as no effect for every operand value, `evalPrefetch`, and
a call does not use the parameter attributes of the declaration), only those of `libArgAttrOk`
otherwise (the parser drops `immarg`). -/
def libDeclOk (name : String) (d : Declaration) : Bool :=
  match libSig name with
  | some (_, _, rt, tys) =>
    d.type == .function rt tys false && !d.isNoBuiltin && d.callingConv == "" &&
      d.retAttrs.isEmpty && (isPfText name || d.argAttrs.all (·.all (libArgAttrOk name)))
  | none => false

/-! ## The checked module -/

/-- The kernel class of `RjLLVM.Strict.AsmClaim` that the analyses give. -/
inductive KernelClass where
  /-- `srcAnalyze`: straight-line, no definedness obligation (`AsmClaimEW`). -/
  | ew
  /-- `srcAnalyzeX` with a nonempty obligation list (`AsmClaimObl`). -/
  | obl
  /-- `cfSrcAnalyze`: control flow (`AsmClaimCF`). -/
  | cf
  /-- `vSrcAnalyze`: straight-line vector loads, stores and operations on byte windows of every
  work-item (`StrictAsmV`, `AsmClaimV`). -/
  | vec
  deriving DecidableEq, Repr

def KernelClass.name : KernelClass → String
  | .ew => "straight-line"
  | .obl => "straight-line with definedness obligations"
  | .cf => "control flow"
  | .vec => "vector"

/-- The short id of the class (`result.json`, `rjtv scan`). -/
def KernelClass.id : KernelClass → String
  | .ew => "straight"
  | .obl => "obligations"
  | .cf => "controlFlow"
  | .vec => "vector"

/-- Why a module is outside the class. -/
inductive Reject where
  /-- The text is ambiguous or contradicts the contract (INVALID INPUT). -/
  | invalid (msg : String)
  /-- The module is outside the supported class (UNKNOWN, `unsupportedSource`). -/
  | unsupported (msg : String)
  /-- The module has undefined behaviour (UNKNOWN, `sourceUndefined`). -/
  | undefined (msg : String)
  deriving DecidableEq, Repr

def Reject.msg : Reject → String
  | .invalid m | .unsupported m | .undefined m => m

/-- A parameter of the kernel. -/
structure ParamInfo where
  name : String
  param : Gen.Param
  attrs : List String
  deriving Repr

/-- A declaration the kernel calls. -/
structure DeclInfo where
  name : String
  line : Nat
  /-- The return type and the parameter types, as written. -/
  retTy : String
  paramTys : List String
  /-- The return attributes and the function attributes (groups resolved), as written. -/
  retAttrs : List String
  fnAttrs : List String
  /-- The parsed declaration. -/
  decl : Declaration

/-- One classified field. -/
structure AttrRecord where
  line : Nat
  pos : String
  attr : String
  cls : Cls
  why : String
  deriving Repr

structure CheckedModule where
  kernel : String
  defn : Definition
  dataLayout : DataLayout
  dataLayoutText : String
  triple : String
  cpu : String
  features : String
  calledDecls : List DeclInfo
  params : List ParamInfo
  /-- The class (`srcAnalyze`, else `srcAnalyzeX` with obligations, else `cfSrcAnalyze`). -/
  cls : KernelClass
  /-- The specification: of `srcAnalyze` or `srcAnalyzeX`; `CFSpec.toEW` of `cfSpec?`. -/
  spec : EWSpec
  /-- The definedness obligations (`srcAnalyzeX`; empty unless `cls = .obl`). -/
  obls : List Obl
  /-- The specification of the control-flow class (`cls = .cf`). -/
  cfSpec? : Option RjLLVM.Gen.CFG.CFSpec
  /-- The result of the analysis of the vector class (`cls = .vec`). `spec` is then
  `⟨params, out, .const 0⟩` and `accesses` the parameter and kind of each access of
  `spec.accs`. -/
  vSrc? : Option RjLLVM.Gen.Vec.Source.VSrc := none
  accesses : List Access
  attrs : List AttrRecord

/-! ## The expected compile context (the contract's device) -/

def expectedTriple : String := "amdgcn-amd-amdhsa"
def expectedCpu : String := "gfx1250"
def expectedFeatures : String := "+wavefrontsize32"
def expectedDataLayout : String :=
  "e-p:64:64-p1:64:64-p2:32:32-p3:32:32-p4:64:64-p5:32:32-p6:32:32-p7:160:256:256:32-p8:128:128:128:48-p9:192:256:256:32-i64:64-v16:16-v24:32-v32:32-v48:64-v96:128-v192:256-v256:256-v512:512-v1024:1024-v2048:2048-n32:64-S32-A5-G1-ni:7:8:9"

def widText : String := "llvm.amdgcn.workitem.id.x"

/-! ## Helpers -/

/-- The attributes of the groups `gs` (each group once). -/
def groupAttrs (m : Manifest) (gs : List Nat) : Except Reject (List String) := do
  let mut out : List String := []
  for g in gs do
    match m.groups.find? (·.2.1 == g) with
    | some (_, _, as) => out := out ++ as
    | none => throw (.invalid s!"attribute group #{g} is not defined")
  return out

/-- Two values of the same key (`"k"="v"`, `memory(...)`) in one attribute list. -/
def conflict? (as : List String) : Option String := Id.run do
  let mut seen : List (String × String) := []
  for a in as do
    let kv : Option (String × String) := match quoted? a with
      | some (k, some v) => some (k, v)
      | _ => if a.startsWith "memory(" then some ("memory", a) else none
    if let some (k, v) := kv then
      match seen.find? (·.1 == k) with
      | some (_, v') => if v' != v then return some s!"{k}: {v'} and {v}"
      | none => seen := (k, v) :: seen
  return none

def paramOfText : String → Option Gen.Param
  | "ptr addrspace(1)" => some .ptr
  | "ptr addrspace(8)" => some .rsrc
  | "i32" => some .i32
  | _ => none

/-- The decision for one field, recorded or turned into a rejection. -/
def decide1 (line : Nat) (posName : String) (pos : Pos) (a : String) :
    Except Reject (AttrRecord × List Obligation) :=
  match classify pos a with
  | .accept c obl why => .ok (⟨line, posName, a, c, why⟩, obl)
  | .rejected why => .error (.unsupported s!"line {line}: {posName}: {a} is rejected: {why}")
  | .unknown why => .error (.unsupported s!"line {line}: {posName}: {why} is not classified \
(RjLLVM.AttrPolicy)")

/-- Every field of `as` at `pos`. -/
def decideAll (line : Nat) (posName : String) (pos : Pos) (as : List String) :
    Except Reject (List AttrRecord × List Obligation) := do
  let mut recs : List AttrRecord := []
  let mut obls : List Obligation := []
  for a in as do
    let (r, o) ← decide1 line posName pos a
    recs := recs ++ [r]
    obls := obls ++ o
  return (recs, obls)

/-! ## The check -/

/-- **The checked module** of `kernel` in the module text, or the reason there is none. -/
def check (text kernel : String) : Except Reject CheckedModule := do
  let m := Manifest.ofText text
  -- 1. The text.
  if let some (n, l) := m.other.head? then
    throw (.unsupported s!"line {n}: the top-level line `{l}` is not supported")
  if let some (n, l) := m.badHeaders.head? then
    throw (.unsupported s!"line {n}: the header `{l}` is not supported")
  if let some n := m.unclosed.head? then
    throw (.invalid s!"line {n}: the definition has no closing brace")
  for (n, g, _) in m.groups do
    if (m.groups.filter (·.2.1 == g)).length > 1 then
      throw (.invalid s!"line {n}: attribute group #{g} is defined more than once (the \
attributes of the functions that use it are ambiguous)")
  -- 2. The target.
  let triple ← match m.triple with
    | [(_, t)] => pure t
    | [] => throw (.invalid "the module has no target triple: the compile context is not recorded")
    | _ => throw (.invalid "the module has more than one target triple")
  unless triple == expectedTriple do
    throw (.invalid s!"the target triple is {triple}; the contract's device (gfx1250) needs \
{expectedTriple}")
  let dlText ← match m.dataLayout with
    | [(_, t)] => pure t
    | [] => throw (.unsupported "the module has no target datalayout")
    | _ => throw (.invalid "the module has more than one target datalayout")
  unless dlText == expectedDataLayout do
    throw (.unsupported s!"the DataLayout `{dlText}` is not the AMDGPU layout of the pinned LLVM")
  for (n, l) in m.metadata do
    unless l.startsWith "!llvm.ident" || (l.startsWith "!" && (l.drop 1).toString.front.isDigit) do
      throw (.unsupported s!"line {n}: the named metadata `{l}` is not supported")
  -- 3. The entry.
  let d ← match m.defs.filter (·.header.name == kernel) with
    | [d] => pure d
    | [] => throw (.invalid s!"the source has no definition of @{kernel}")
    | _ => throw (.invalid s!"the source has more than one definition of @{kernel}")
  let h := d.header
  unless h.pre.contains "amdgpu_kernel" do
    throw (.unsupported s!"line {h.line}: @{kernel} is an ordinary function (calling convention \
{if h.pre.isEmpty then "ccc" else " ".intercalate h.pre}), not an amdgpu_kernel: it cannot be \
the kernel")
  unless h.retTy == "void" do
    throw (.unsupported s!"line {h.line}: @{kernel} returns {h.retTy}, not void")
  -- 4. The attributes of the kernel.
  let mut recs : List AttrRecord := []
  let mut obls : List Obligation := []
  let (r, o) ← decideAll h.line "kernel" .kernelPre h.pre
  recs := recs ++ r; obls := obls ++ o
  let ga ← groupAttrs m h.groups
  let fnAttrs := ga ++ h.inlineQuoted ++ (h.post.filter fun t =>
    t != "local_unnamed_addr" && t != "unnamed_addr")
  if let some c := conflict? fnAttrs then
    throw (.invalid s!"line {h.line}: @{kernel} has conflicting attributes ({c})")
  let (r, o) ← decideAll h.line "kernel" .kernelPost
    (h.post.filter fun t => t == "local_unnamed_addr" || t == "unnamed_addr")
  recs := recs ++ r; obls := obls ++ o
  let (r, o) ← decideAll h.line "kernel" .kernelFn fnAttrs
  recs := recs ++ r; obls := obls ++ o
  let cpus := fnAttrs.filterMap fun a => match quoted? a with
    | some ("target-cpu", some v) => some v
    | _ => none
  let feats := fnAttrs.filterMap fun a => match quoted? a with
    | some ("target-features", some v) => some v
    | _ => none
  let cpu ← match cpus with
    | [c] => pure c
    | _ => throw (.invalid s!"@{kernel} has no \"target-cpu\": the compile context is not recorded")
  let features ← match feats with
    | [f] => pure f
    | _ => throw (.invalid s!"@{kernel} has no \"target-features\": the wave size is not recorded")
  let mut params : List ParamInfo := []
  let mut pidx := 0
  for p in h.params do
    let some pp := paramOfText p.ty |
      throw (.unsupported s!"line {h.line}: parameter {pidx} has the type {p.ty} (the class has \
ptr addrspace(1), ptr addrspace(8) and i32)")
    let (r, o) ← decideAll h.line s!"parameter %{p.name}" (.kernelParam pidx) p.attrs
    recs := recs ++ r; obls := obls ++ o
    params := params ++ [⟨p.name, pp, p.attrs⟩]
    pidx := pidx + 1
  -- The body: flags, metadata, calls.
  let mut called : List String := []
  -- Preserve positions and repeated calls. A continuation line must not hide attributes.
  let mut sites : Array (Option (String × Bool × Bool)) := #[]
  for i in d.body do
    if i.opcode == "label" && i.text.endsWith ":" && !i.text.startsWith "#" then continue
    -- An attribute on the next line can share that line with another instruction.
    -- Counting instructions alone would miss it (e.g. "#99 %j = zext ...").
    unless i.text.startsWith "%" || ["call", "store", "br", "ret"].contains i.opcode do
      throw (.unsupported s!"line {i.line}: expected one complete instruction per line")
    for f in i.flags do
      let (r, o) ← decide1 i.line s!"{i.opcode}" (.instFlag i.opcode) f
      recs := recs ++ [r]; obls := obls ++ o
    for md in i.metadata do
      let (r, o) ← decide1 i.line s!"{i.opcode}" .metadata md
      recs := recs ++ [r]; obls := obls ++ o
    if i.opcode == "call" then
      let some c := i.callee? |
        throw (.unsupported s!"line {i.line}: expected one complete direct call")
      unless c == widText || libTexts.contains c do
        throw (.unsupported s!"line {i.line}: the kernel calls @{c}; the class calls only \
@{widText} and the intrinsics {", ".intercalate (libTexts.map ("@" ++ ·))}")
      unless called.contains c do called := called ++ [c]
      let groups := groupRefs i.callAttrs
      let inl := i.callAttrs.filter (!·.startsWith "#")
      unless groups.length + inl.length == i.callAttrs.length do
        throw (.invalid s!"line {i.line}: malformed call-site attribute group")
      let attrs := (← groupAttrs m groups) ++ inl ++ i.callPre
      let (r, o) ← decideAll i.line "call site" .callSite attrs
      recs := recs ++ r; obls := obls ++ o
      let noWrites := attrs.any fun a => a.startsWith "memory(" && !a.contains "write"
      sites := sites.push (some (c, i.flags.contains "tail", noWrites))
    else
      sites := sites.push none
  -- 5. Declarations and other definitions.
  let mut decls : List DeclInfo := []
  for dc in m.decls do
    if (m.decls.filter (·.name == dc.name)).length > 1 then
      throw (.invalid s!"line {dc.line}: @{dc.name} is declared more than once")
    if (m.defs.any (·.header.name == dc.name)) then
      throw (.invalid s!"line {dc.line}: @{dc.name} is both declared and defined")
    if dc.name == widText then
      unless dc.retTy == "i32" && dc.params.isEmpty do
        throw (.unsupported s!"line {dc.line}: the declaration of @{widText} is not `i32 ()`")
      let (r, o) ← decideAll dc.line s!"@{widText}" .widRet dc.pre
      recs := recs ++ r; obls := obls ++ o
      let ga ← groupAttrs m dc.groups
      let fa := ga ++ dc.inlineQuoted ++ dc.post
      if let some c := conflict? fa then
        throw (.invalid s!"line {dc.line}: @{widText} has conflicting attributes ({c})")
      let (r, o) ← decideAll dc.line s!"@{widText}" .widFn fa
      recs := recs ++ r; obls := obls ++ o
      if called.contains dc.name then
        let di : DeclInfo := ⟨dc.name, dc.line, dc.retTy, dc.params.map (·.ty), dc.pre, fa,
          { name := widName, type := .int 32 }⟩
        decls := decls ++ [di]
    else if let some (rt, tys, _) := libSig dc.name then
      -- An intrinsic of the source analysis, used or not (`envOk` covers every name of
      -- `libNames`).
      unless dc.retTy == rt && dc.params.map (·.ty) == tys do
        throw (.unsupported s!"line {dc.line}: the declaration of @{dc.name} is not \
`{rt} ({", ".intercalate tys})`")
      let (r, o) ← decideAll dc.line s!"@{dc.name}" (.libRet dc.name) dc.pre
      recs := recs ++ r; obls := obls ++ o
      let mut pk := 0
      for prm in dc.params do
        let (r, o) ← decideAll dc.line s!"@{dc.name} parameter {pk}" (.libParam dc.name pk) prm.attrs
        recs := recs ++ r; obls := obls ++ o
        pk := pk + 1
      let ga ← groupAttrs m dc.groups
      let fa := ga ++ dc.inlineQuoted ++ dc.post
      if let some c := conflict? fa then
        throw (.invalid s!"line {dc.line}: @{dc.name} has conflicting attributes ({c})")
      let (r, o) ← decideAll dc.line s!"@{dc.name}" (.libFn dc.name) fa
      recs := recs ++ r; obls := obls ++ o
      let di : DeclInfo := ⟨dc.name, dc.line, dc.retTy, dc.params.map (·.ty), dc.pre, fa,
        { name := .name dc.name, type := .int 32 }⟩
      decls := decls ++ [di]
    else if called.contains dc.name then
      throw (.unsupported s!"line {dc.line}: the kernel calls @{dc.name}")
    else if dc.name.startsWith "llvm." then
      throw (.unsupported s!"line {dc.line}: the unused intrinsic declaration @{dc.name} is not \
supported (its signature is not checked)")
  for od in m.defs do
    if od.header.name.startsWith "llvm." then
      throw (.invalid s!"line {od.header.line}: the module defines @{od.header.name}, an \
intrinsic name")
  -- 6. The parse and the analysis.
  let pm ← match Parser.parseLlvmModule text with
    | .ok pm => pure pm
    | .error e => throw (.unsupported s!"parse error: {e}")
  let tl ← match pm.topLevel.resolveTypes with
    | .ok tl => pure tl
    | .error e => throw (.unsupported s!"type resolution: {e}")
  let some defn := tl.entities.findSome? (fun
      | .definition df => if df.prototype.name == .name kernel then some df else none
      | _ => none) | throw (.invalid s!"the parser finds no definition of @{kernel}")
  unless defn.prototype.callingConv == "amdgpu_kernel" do
    throw (.unsupported s!"@{kernel}: the parser reads the calling convention \
`{defn.prototype.callingConv}`, not amdgpu_kernel")
  unless defn.args.length == params.length do
    throw (.unsupported s!"@{kernel}: the parser and the manifest disagree on the parameters")
  -- Check the call-site information retained by the parser against the raw attributes.
  let mut parsed := #[]
  for block in defn.blocks do
    for (_, inst) in block.code do
      match inst with
      | .call _ _ (.identifier (.global_id (.name c))) args [] [] false site =>
        unless site.callingConv == "" && args.all (·.2.2.isEmpty) do
          throw (.unsupported s!"@{kernel}: unsupported calling convention or argument attributes")
        parsed := parsed.push (some (c, site.isTail, site.noWrites))
      | .call .. => throw (.unsupported s!"@{kernel}: unsupported call or call-site attributes")
      | _ => parsed := parsed.push none
    parsed := parsed.push none  -- The terminator.
  unless parsed == sites do
    throw (.unsupported s!"@{kernel}: the parser and the manifest disagree on the call sites")
  let dl := pm.dataLayout
  unless dlOk dl do
    throw (.unsupported "the DataLayout does not give the facts the proof needs (dlOk)")
  -- The class: the first analysis that accepts the definition.
  let (cls, sp, kobls, cfSp?) ← match srcAnalyze defn dl with
    | some sp => pure (KernelClass.ew, sp, ([] : List Obl), (none : Option RjLLVM.Gen.CFG.CFSpec))
    | none =>
      match srcAnalyzeX defn dl with
      | some (sp, os@(_ :: _)) => pure (.obl, sp, os, none)
      | _ =>
        match RjLLVM.Gen.CFG.cfSrcAnalyze defn dl with
        | some csp => pure (.cf, csp.toEW, [], some csp)
        | none =>
          if (RjLLVM.Gen.Vec.Source.vSrcAnalyze defn dl).isSome then
            pure (.vec, (⟨[], 0, .const 0⟩ : EWSpec), [], none)
          else
          throw (.unsupported s!"@{kernel} is not a kernel of the supported classes (the \
straight-line class srcAnalyze, the class with definedness obligations srcAnalyzeX, the \
control-flow class cfSrcAnalyze, the vector class vSrcAnalyze; docs/support.md)")
  let vSrc? := if cls == .vec then RjLLVM.Gen.Vec.Source.vSrcAnalyze defn dl else none
  let sp : EWSpec := match vSrc? with
    | some r => ⟨r.spec.params, r.out, .const 0⟩
    | none => sp
  let accs? := match cfSp?, vSrc? with
    | some csp, _ => RjLLVM.Gen.CFG.cfSrcAccesses defn csp
    | none, some r =>
      some (r.spec.accs.map fun (a : RjLLVM.Gen.Vec.VAcc) => (⟨a.param, a.kind⟩ : Access))
    | none, none => srcAccesses defn sp
  let some accs := accs? |
    throw (.unsupported s!"@{kernel}: no access list")
  for od in tl.entities do
    if let .definition df := od then
      if let .name n := df.prototype.name then
        if libTexts.contains n || n == widText then
          throw (.invalid s!"the module defines @{n}, an intrinsic name")
  let declsP ← decls.mapM fun di => do
    let pd? := tl.entities.findSome? fun
      | .declaration dc => if dc.name == .name di.name then some dc else none
      | _ => none
    let some pd := pd? | throw (.invalid s!"the parser finds no declaration of @{di.name}")
    if di.name == widText then
      unless widDeclOk pd do
        throw (.unsupported s!"line {di.line}: the declaration of @{widText} (return attributes \
`{" ".intercalate di.retAttrs}`) is not one the proof covers (widDeclOk: i32 (), no nobuiltin, return attributes noundef or range(i32 0, hi) with \
32 ≤ hi)")
    else
      unless libDeclOk di.name pd do
        throw (.unsupported s!"line {di.line}: the parsed declaration of @{di.name} is not one \
the proof covers (libDeclOk: the intrinsic's type, the default calling convention, no nobuiltin, \
no return attribute, parameter attributes only on a prefetch and on the resource of a \
buffer intrinsic)")
    pure { di with decl := pd }
  for c in called do
    unless declsP.any (·.name == c) do
      throw (.invalid s!"the kernel calls @{c} without a declaration")
  -- 7. The obligations.
  let reads (k : Nat) := accs.contains ⟨k, .read⟩
  let writes (k : Nat) := accs.contains ⟨k, .write⟩
  let pname (k : Nat) : String := ((params[k]?).map (·.name)).getD s!"{k}"
  for ob in obls do
    match ob with
    | .noStore k =>
      if writes k then throw (.undefined s!"@{kernel} stores through parameter %{pname k}, which \
is readonly: undefined behaviour (LangRef, readonly)")
    | .noLoad k =>
      if reads k then throw (.undefined s!"@{kernel} loads through parameter %{pname k}, which is \
writeonly: undefined behaviour (LangRef, writeonly)")
    | .memArg p =>
      if accs.any (·.kind == .read) && !p.allowsRead then
        throw (.undefined s!"@{kernel} reads argument memory, which its memory(...) attribute \
does not allow: undefined behaviour")
      if accs.any (·.kind == .write) && !p.allowsWrite then
        throw (.undefined s!"@{kernel} writes argument memory, which its memory(...) attribute \
does not allow: undefined behaviour")
    | .onlyWid =>
      unless called.all (fun c => c == widText || libTexts.contains c) do
        throw (.unsupported s!"@{kernel} calls a function other than @{widText} and the pure \
intrinsics of the source analysis")
    | .flagClass op f =>
      -- In the straight-line class (`srcAnalyze`: `srcAnalyzeX` with no obligation) the analysis
      -- proves the obligation of every flag (for example `shl nuw nsw` of the work-item ID).
      if f == "samesign" && cls != .cf then
        throw (.unsupported s!"{op} {f}: the flag is accepted only in the control-flow class \
(cfSrcAnalyze); @{kernel} is in the {cls.name} class")
    | .noCall intr =>
      if called.contains s!"llvm.amdgcn.{intr}" then
        throw (.undefined s!"@{kernel} calls llvm.amdgcn.{intr} and has the hint that it does \
not: undefined behaviour (AMDGPUUsage)")
    | .alignDvd4 k a =>
      match vSrc? with
      | some r =>
        let ca := RjLLVM.Gen.Vec.Source.canonAlign r.aligns k
        unless a ≠ 0 && ca % a == 0 do
          throw (.unsupported s!"align {a} on parameter %{pname k}: the contract of the vector \
class aligns the buffer to {ca} bytes (the largest alignment of its accesses), which {a} does not \
divide")
      | none =>
        unless a ≠ 0 && 4 % a == 0 do
          throw (.unsupported s!"align {a}: the contract aligns the buffers to 4 bytes only")
    | .derefLe128 k n =>
      match vSrc? with
      | some r =>
        let cs := RjLLVM.Gen.Vec.canonSize r.spec.accs k
        unless n ≤ cs do
          throw (.unsupported s!"dereferenceable({n}) on parameter %{pname k}: the contract of \
the vector class gives the buffer {cs} bytes (the footprint of the 32 work-items)")
      | none =>
        unless n ≤ 128 do
          throw (.unsupported s!"dereferenceable({n}): the contract's buffers have 128 bytes")
    | .initializes k rs =>
      let some r := vSrc? |
        throw (.unsupported s!"initializes on parameter %{pname k}: accepted only in the vector \
class; @{kernel} is in the {cls.name} class, where work-item l writes word l of a buffer, not \
the bytes at the argument pointer")
      if r.spec.accs.any (fun a => a.param == k && a.kind == .read) then
        throw (.unsupported s!"initializes on parameter %{pname k}: the kernel also reads through \
the parameter; the class does not check that the writes come first")
      for (lo, hi) in rs do
        let covered := r.spec.accs.any fun a =>
          a.param == k && a.kind == .write && a.stride == 0 &&
            decide ((a.off : Int) ≤ lo) && decide (hi ≤ ((a.off + a.size : Nat) : Int))
        unless covered do
          throw (.unsupported s!"initializes(({lo}, {hi})) on parameter %{pname k}: no store of \
every work-item covers these bytes at the argument pointer (the stores of work-item l are at \
stride * l + offset); the attribute is not a fact of the kernel for every work-item")
    | .rangeLanes lo hi =>
      unless lo == 0 && 32 ≤ hi && hi < 2 ^ 32 do
        throw (.unsupported s!"range(i32 {lo}, {hi}) on @{widText}: not the form range(i32 0, \
hi) with 32 ≤ hi")
    | .targetCpu v =>
      unless v == expectedCpu do
        throw (.invalid s!"\"target-cpu\"=\"{v}\": the contract's device is {expectedCpu}")
    | .targetFeatures v =>
      unless v == expectedFeatures do
        if ((v.splitOn ",").contains "+wavefrontsize64") then
          throw (.invalid s!"\"target-features\"=\"{v}\": the contract's wave size is 32")
        else
          throw (.unsupported s!"\"target-features\"=\"{v}\": only \"{expectedFeatures}\" is \
supported")
    | .isPtr k =>
      unless isPtrAt sp.params k do
        throw (.unsupported s!"parameter %{pname k}: a pointer attribute on a scalar")
  return ⟨kernel, defn, dl, dlText, triple, cpu, features, declsP, params, cls, sp, kobls, cfSp?,
    vSrc?, accs, recs⟩

/-- The permission of each buffer that the accesses need (the `access` field of the canonical
contract). -/
def CheckedModule.perm (cm : CheckedModule) (k : Nat) : Perm := canonPerm cm.accesses k

end RjLLVM.CheckedModule
