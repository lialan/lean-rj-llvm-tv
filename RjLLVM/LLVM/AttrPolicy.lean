-- SPDX-License-Identifier: MIT
import RjLLVM.LLVM.Manifest
import RjLLVM.LLVM.SourceGate

/-!
# The attribute policy: every attribute and field of the supported class

Every attribute, flag, metadata kind and module field that the manifest
(`RjLLVM.Manifest.ofText`) finds gets one class:

* `modelled`: the semantics that the proofs use (lean-nano-llvm and `srcAnalyze`) covers it, or
  a theorem about the analysed kernel proves it (`lane_detHalts`, `full_source_defined`);
* `contract`: the contract establishes it for every input (`SrcBases`, the input domain);
* `irrelevant`: it does not change the observation (the bytes of the buffers at the end):
  `projection_refines_full` covers the full module for any such field;
* `rejected`: the class does not accept it;
* `unknown`: not classified. The checked module gives UNKNOWN.

An accepted class may carry obligations (`Obligation`): conditions on the kernel's actual
accesses, calls, declarations and the contract that `RjLLVM.CheckedModule` discharges. A
`readonly` parameter, for example, is accepted only if the kernel stores nothing through it
(`noStore`): the presence of the attribute in a list is not enough.

The table (`classify`) covers the fields of the fixtures (`fixtures/*/input.ll`) and the plan's
list: `readonly`/`writeonly`, `noalias`, `memory(...)`, `noundef`, `range`, `align`, `inbounds`,
`nneg`, the arithmetic flags, `volatile`/`atomic`, `nofree`, `captures`, `mustprogress`/
`willreturn`/`nosync`/`nounwind`/`norecurse`, `target-cpu`/`target-features`, the `amdgpu-no-*`
hints, and `range(i32 0, 1024)` on the declaration of `llvm.amdgcn.workitem.id.x`. For the
vector class (`RjLLVM.Gen.Vec.Source.vSrcAnalyze`): `initializes((lo, hi), ...)` on a pointer
parameter (an obligation `initializes`, checked against the kernel's accesses), and the
declarations of the vector min/max intrinsics (`llvm.{s,u}{min,max}.v<n>i<w>`, `libFn`). The
alignment of a load or a store is no attribute: `vSrcAnalyze` records it and the certificate
checks it against the contract (`alignOk`).
-/

namespace RjLLVM.AttrPolicy

/-- Where an attribute or field is. -/
inductive Pos where
  /-- A function attribute of the kernel (attribute group or inline). -/
  | kernelFn
  /-- A parameter attribute of the kernel. -/
  | kernelParam (k : Nat)
  /-- A token before the kernel's return type (linkage, calling convention, return attribute). -/
  | kernelPre
  /-- A token after the kernel's parameter list. -/
  | kernelPost
  /-- A function attribute of the declaration of the work-item intrinsic. -/
  | widFn
  /-- A return attribute of the declaration of the work-item intrinsic. -/
  | widRet
  /-- An attribute of a call site in the kernel. -/
  | callSite
  /-- A flag or keyword of an instruction of the kernel (`opcode` given). -/
  | instFlag (opcode : String)
  /-- A metadata attachment of an instruction of the kernel. -/
  | metadata
  /-- A function attribute of the declaration of the intrinsic `name` of the source analysis
  (`llvm.{s,u}{min,max}.i32`, `llvm.abs.i32`; `RjLLVM.CheckedModule.libNames`; the vector
  min/max intrinsics of `RjLLVM.CheckedModule.vecMMTexts`). -/
  | libFn (name : String)
  /-- An attribute of parameter `k` of the declaration of the intrinsic `name`. -/
  | libParam (name : String) (k : Nat)
  /-- A return attribute of the declaration of the intrinsic `name`. -/
  | libRet (name : String)
  deriving DecidableEq, Repr

/-- The memory-effect permission of `memory(...)` for argument memory. -/
inductive MemPerm where
  | none
  | read
  | write
  | readwrite
  deriving DecidableEq, Repr

def MemPerm.allowsRead : MemPerm → Bool
  | .read | .readwrite => true
  | _ => false

def MemPerm.allowsWrite : MemPerm → Bool
  | .write | .readwrite => true
  | _ => false

def MemPerm.parse? : String → Option MemPerm
  | "none" => some .none
  | "read" => some .read
  | "write" => some .write
  | "readwrite" => some .readwrite
  | _ => none

/-- The argument-memory permission of `memory(<spec>)`: the `argmem:` entry, else the default
entry (the one without a location), else `none`. `none` if the text does not parse. -/
def memArgPerm? (attr : String) : Option MemPerm := do
  let inner ← (Manifest.after? attr "memory(")
  let inner := Manifest.before inner ")"
  let entries := (inner.splitOn ",").map Manifest.trim
  let mut dflt : MemPerm := .none
  let mut arg : Option MemPerm := Option.none
  for e in entries do
    match e.splitOn ":" with
    | [p] => dflt ← MemPerm.parse? (Manifest.trim p)
    | [loc, p] =>
      let pm ← MemPerm.parse? (Manifest.trim p)
      let loc := Manifest.trim loc
      if loc == "argmem" then arg := some pm
      else if loc == "inaccessiblemem" || loc == "errnomem" || loc == "target_mem0" ||
          loc == "target_mem1" || loc == "other" then pure ()
      else failure
    | _ => failure
  pure (arg.getD dflt)

/-- A condition that the checked module must discharge before it accepts an attribute. -/
inductive Obligation where
  /-- The kernel stores nothing through pointer parameter `k` (`readonly`). -/
  | noStore (k : Nat)
  /-- The kernel loads nothing through pointer parameter `k` (`writeonly`). -/
  | noLoad (k : Nat)
  /-- The kernel's accesses (all through pointer parameters) are within `memory(...)`. -/
  | memArg (p : MemPerm)
  /-- The kernel calls no function and no intrinsic other than
  `llvm.amdgcn.workitem.id.x` and the intrinsics of the source analysis
  (`llvm.{s,u}{min,max}.i32`, `llvm.abs.i32`, and the prefetches `llvm.prefetch.p1`,
  `llvm.amdgcn.global.prefetch`, `llvm.amdgcn.s.prefetch.data.p1`: no memory access, no side
  effect in the semantics). -/
  | onlyWid
  /-- The kernel does not call `llvm.amdgcn.<intrinsic>`. -/
  | noCall (intrinsic : String)
  /-- `align a` on pointer parameter `k`: the contract's alignment of the buffer gives it. In the
  classes of 128-byte buffers: `4 % a = 0` (the buffers are 4-byte aligned). In the vector class:
  `a` divides the canonical alignment of buffer `k` (`canonAlign`, the `align` of its contract
  entry). -/
  | alignDvd4 (k a : Nat)
  /-- `dereferenceable(n)` on pointer parameter `k`: the contract's buffer has at least `n` bytes.
  In the classes of 128-byte buffers: `n ≤ 128`. In the vector class: `n` is at most the canonical
  size of buffer `k` (`canonSize`, the `size_bytes` of its contract entry). -/
  | derefLe128 (k n : Nat)
  /-- `initializes((lo, hi), ...)` on pointer parameter `k`: every work-item writes the bytes
  `[lo, hi)` at the argument pointer before it reads them. Accepted only in the vector class, and
  only when the attribute is a fact of the kernel for every work-item: a store of every work-item
  to buffer `k` with stride 0 covers each range, and the kernel reads nothing through `k`. -/
  | initializes (k : Nat) (ranges : List (Int × Int))
  /-- `range(i32 lo, hi)` contains every work-item ID of the launch (0 to 31). -/
  | rangeLanes (lo hi : Int)
  /-- The value of `"target-cpu"` is the contract's device (`gfx1250`). -/
  | targetCpu (v : String)
  /-- The value of `"target-features"` gives Wave32. -/
  | targetFeatures (v : String)
  /-- The parameter is a pointer (`ptr addrspace(1)`). -/
  | isPtr (k : Nat)
  /-- The flag `f` of an instruction `op` is one that the analysis of the kernel's class handles:
  `samesign` on `icmp` in the control-flow class (`cfSrcAnalyze` accepts it only when both
  operands are non-negative), `nsw`, `nuw`, `exact`, `disjoint` in the class with definedness
  obligations (`srcAnalyzeX`: each flagged instruction gives an obligation, a precondition of
  the contract, `ContractDesc.pre`). -/
  | flagClass (op f : String)
  deriving DecidableEq, Repr

/-- The class of an accepted field. -/
inductive Cls where
  | modelled
  | contract
  | irrelevant
  deriving DecidableEq, Repr

def Cls.name : Cls → String
  | .modelled => "modelled"
  | .contract => "proved by the contract"
  | .irrelevant => "proved irrelevant to the observation"

/-- The decision of the policy for one field. -/
inductive Decision where
  | accept (c : Cls) (obl : List Obligation) (why : String)
  | rejected (why : String)
  | unknown (why : String)
  deriving DecidableEq, Repr

/-! ## The table -/

/-- The `amdgpu-no-*` hints of AMDGPUUsage that state that the function does not use a feature
other than an intrinsic of `SourceGate.hintTable`. The class uses none of these features: its
only call is the work-item intrinsic. -/
def featureHints : List String :=
  ["amdgpu-no-completion-action", "amdgpu-no-default-queue", "amdgpu-no-flat-scratch-init",
   "amdgpu-no-heap-ptr", "amdgpu-no-hostcall-ptr", "amdgpu-no-lds-dma",
   "amdgpu-no-multigrid-sync-arg", "amdgpu-no-wwm"]

/-- The prefetch intrinsics of the source analysis (`RjLLVM.Gen.Source.pfArity`). -/
def isPfName (name : String) : Bool :=
  name == "llvm.prefetch.p1" || name == "llvm.amdgcn.global.prefetch" ||
    name == "llvm.amdgcn.s.prefetch.data.p1"

/-- A function attribute of the declaration of a prefetch intrinsic: the semantics runs the call
as no effect (`evalPrefetch`: no memory access, no UB, for every operand), which every attribute
here allows. -/
def classifyPfFn (name a : String) : Decision :=
  match a with
  | "mustprogress" | "willreturn" | "nofree" | "nosync" | "nounwind" | "nocallback" =>
    .accept .modelled [] s!"{name} has no effect in the semantics (evalPrefetch): it returns, \
frees nothing, does not synchronise, unwind or call back"
  | _ =>
    if a.startsWith "memory(" && (memArgPerm? a).isSome then
      .accept .modelled [] s!"{name} accesses no memory in the semantics (evalPrefetch); {a} \
allows that"
    else .unknown s!"the function attribute {a} of {name}"

/-- A function attribute of the declaration of a raw buffer intrinsic `name`
(`llvm.amdgcn.raw.ptr.buffer.load.i32` or `.store.i32`): the semantics' intrinsic halts, does not
synchronise, free, unwind or call back, and reads (load) or writes (store) only the buffer of its
resource operand (`amdgpuBufferLoad`, `amdgpuBufferStore`). -/
def classifyBufFn (name a : String) : Decision :=
  let isLoad := name == "llvm.amdgcn.raw.ptr.buffer.load.i32"
  match a with
  | "mustprogress" | "willreturn" | "nofree" | "nosync" | "nounwind" | "nocallback" =>
    .accept .modelled [] s!"{name} halts and does not free, synchronise, unwind or call back (the \
semantics' buffer intrinsic is one memory access)"
  | "memory(argmem: read)" =>
    if isLoad then .accept .modelled [] s!"{name} reads only the buffer of its resource operand"
    else .unknown s!"the function attribute {a} of {name}"
  | "memory(argmem: write)" =>
    if isLoad then .unknown s!"the function attribute {a} of {name}"
    else .accept .modelled [] s!"{name} writes only the buffer of its resource operand"
  | _ => .unknown s!"the function attribute {a} of {name}"

/-- A function attribute of the declaration of the intrinsic `name` (`llvm.{s,u}{min,max}.i32`,
`llvm.abs.i32`, the vector min/max `llvm.{s,u}{min,max}.v<n>i<w>`, elementwise): a fact about
the intrinsic, which the semantics evaluates as a pure function of its operands. `nocreateundeforpoison` holds for the minimum and maximum (defined operands give a
defined result), not for `llvm.abs.i32` (`is_int_min_poison`). -/
def classifyLibFn (name a : String) : Decision :=
  if isPfName name then classifyPfFn name a else
  if name == "llvm.amdgcn.raw.ptr.buffer.load.i32" || name == "llvm.amdgcn.raw.ptr.buffer.store.i32" then
    classifyBufFn name a
  else
  match a with
  | "mustprogress" | "willreturn" | "nofree" | "nosync" | "nounwind" | "norecurse"
  | "nocallback" | "speculatable" =>
    .accept .modelled [] s!"{name} has no side effect, no memory access and no UB (the semantics \
evaluates it as a pure function of its operands)"
  | "nocreateundeforpoison" =>
    if name == "llvm.abs.i32" then .unknown s!"nocreateundeforpoison on {name}"
    else .accept .modelled [] s!"{name} of defined operands is defined (the semantics' intrinsic)"
  | _ =>
    if a == "memory(none)" then
      .accept .modelled [] s!"{name} reads and writes no memory"
    else .unknown s!"the function attribute {a} of {name}"

/-- A parameter attribute of the declaration of the intrinsic `name`: `immarg` on the `i1`
operand of `llvm.abs.i32` (the source analysis takes the operand as a constant, `SInstr.abs`);
on a raw buffer intrinsic, `immarg` on the `aux` operand (the analysis takes it as the constant
0), and `readonly` (load), `writeonly` (store) or `captures(none)` on the resource operand. -/
def classifyLibParam (name : String) (k : Nat) (a : String) : Decision :=
  if a == "immarg" && name == "llvm.abs.i32" && k == 1 then
    .accept .modelled [] "the analysis takes the is_int_min_poison operand as a constant"
  else if isPfName name && k == 0 && (a == "readonly" || a == "captures(none)" || a == "nocapture") then
    .accept .modelled [] s!"{name} reads no byte and keeps no pointer in the semantics \
(evalPrefetch)"
  else if isPfName name && k ≠ 0 && (a == "immarg" || a.startsWith "range(") then
    .accept .modelled [] s!"{name} has no effect for every operand value (evalPrefetch), poison \
included"
  else if name == "llvm.amdgcn.raw.ptr.buffer.load.i32" then
    match k, a with
    | 3, "immarg" => .accept .modelled [] "the analysis takes the aux operand as the constant 0"
    | 0, "readonly" => .accept .modelled [] "the semantics' buffer load only reads through the \
resource"
    | 0, "captures(none)" => .accept .modelled [] "the semantics' buffer load does not keep the \
resource"
    | _, _ => .unknown s!"the attribute {a} of parameter {k} of {name}"
  else if name == "llvm.amdgcn.raw.ptr.buffer.store.i32" then
    match k, a with
    | 4, "immarg" => .accept .modelled [] "the analysis takes the aux operand as the constant 0"
    | 1, "writeonly" => .accept .modelled [] "the semantics' buffer store only writes through the \
resource"
    | 1, "captures(none)" => .accept .modelled [] "the semantics' buffer store does not keep the \
resource"
    | _, _ => .unknown s!"the attribute {a} of parameter {k} of {name}"
  else .unknown s!"the attribute {a} of parameter {k} of {name}"

/-- A function attribute that describes what the kernel does and that the class has. -/
def classifyFnWord (pos : Pos) (a : String) : Decision :=
  match pos with
  | .libFn name => classifyLibFn name a
  | _ =>
  match a with
  | "mustprogress" | "willreturn" =>
    .accept .modelled [] "every work-item halts (lane_detHalts, full_source_defined)"
  | "nofree" | "nosync" | "nounwind" | "norecurse" | "nocallback" =>
    .accept .modelled [.onlyWid] "the kernel calls only llvm.amdgcn.workitem.id.x and the \
intrinsics of the source analysis (pure, or prefetches without effect): no free, no \
synchronisation, no unwinding, no recursion, no callback"
  | "speculatable" =>
    if pos == .widFn then .accept .modelled [] "the intrinsic has no side effect and no UB \
(the semantics evaluates it as the work-item ID)"
    else .unknown "speculatable on a definition"
  | _ =>
    if a.startsWith "memory(" then
      match memArgPerm? a with
      | some p =>
        if pos == .widFn then
          if p == .none then .accept .modelled [] "the intrinsic reads no memory"
          else .unknown s!"{a} on the work-item intrinsic"
        else .accept .modelled [.memArg p] "checked against the kernel's accesses (argument \
memory only)"
      | none => .unknown s!"the memory effects {a} do not parse"
    else .unknown s!"the function attribute {a}"

/-- A quoted function attribute `"key"[="value"]`. -/
def classifyQuoted (pos : Pos) (key : String) (val : Option String) : Decision :=
  match key, val with
  | "target-cpu", some v => .accept .contract [.targetCpu v] "the contract's device is gfx1250"
  | "target-features", some v => .accept .contract [.targetFeatures v] "the contract's wave size \
is 32"
  | k, none =>
    if pos == .kernelFn then
      match (SourceGate.hintTable.find? (·.2 == k)) with
      | some (intr, _) => .accept .irrelevant [.noCall intr] s!"the kernel does not call \
llvm.amdgcn.{intr} (else undefined behaviour: SourceGate)"
      | none =>
        if featureHints.contains k then .accept .irrelevant [.onlyWid] "the kernel uses no \
such feature (its only call is llvm.amdgcn.workitem.id.x)"
        else .unknown s!"the attribute \"{k}\""
    else .unknown s!"the attribute \"{k}\" on a declaration"
  | k, some v => .unknown s!"the attribute \"{k}\"=\"{v}\""

/-- The number in `name(N)`. -/
def argNat? (a pre : String) : Option Nat := do
  let r ← Manifest.after? a pre
  (Manifest.before r ")").toNat?

/-- `range(i32 lo, hi)` → `(lo, hi)`. -/
def rangeArgs? (a : String) : Option (Int × Int) := do
  let r ← Manifest.after? a "range(i32 "
  let r := Manifest.before r ")"
  match (r.splitOn ",").map Manifest.trim with
  | [lo, hi] => pure (← lo.toInt?, ← hi.toInt?)
  | _ => none

/-- `initializes((lo1, hi1), (lo2, hi2), ...)` → `[(lo1, hi1), ...]`: a nonempty list of ranges
with `lo < hi` each (else `none`). -/
def initRanges? (a : String) : Option (List (Int × Int)) := do
  let r ← Manifest.after? a "initializes("
  guard (r.endsWith ")")
  let inner := (r.dropEnd 1).toString
  let rs ← (Manifest.pieces inner).mapM fun piece => do
    guard (piece.startsWith "(" && piece.endsWith ")")
    match (((piece.drop 1).dropEnd 1).toString.splitOn ",").map Manifest.trim with
    | [lo, hi] =>
      let lo ← lo.toInt?
      let hi ← hi.toInt?
      guard (lo < hi)
      pure (lo, hi)
    | _ => none
  guard (!rs.isEmpty)
  pure rs

/-- A parameter attribute of the kernel, for parameter `k`. -/
def classifyParam (k : Nat) (a : String) : Decision :=
  match a with
  | "noalias" => .accept .contract [] "the contract makes the buffers pairwise disjoint and the \
kernel reaches memory only through its parameters"
  | "noundef" => .accept .contract [] "the contract gives a defined value to every argument"
  | "nonnull" => .accept .contract [.isPtr k] "the contract makes every buffer non-null"
  | "readonly" => .accept .modelled [.isPtr k, .noStore k] "checked against the kernel's stores"
  | "writeonly" => .accept .modelled [.isPtr k, .noLoad k] "checked against the kernel's loads"
  | "nofree" => .accept .modelled [.onlyWid] "the kernel frees nothing (no call but the \
work-item intrinsic)"
  | "nocapture" => .accept .modelled [] "the kernel stores only integer values (i32; in the \
vector class integer or float vectors) and returns void: no pointer escapes"
  | _ =>
    if a.startsWith "captures(" then
      .accept .modelled [] "the kernel stores only integer values (i32; in the vector class \
integer or float vectors) and returns void: no pointer escapes"
    else if a.startsWith "align " then
      match (a.drop 6).toString.toNat? with
      | some n => .accept .contract [.isPtr k, .alignDvd4 k n] "the contract aligns every buffer \
(4 bytes; in the vector class the alignment of the buffer's contract entry, which a must divide)"
      | none => .unknown s!"the parameter attribute {a}"
    else if a.startsWith "dereferenceable_or_null(" then
      match argNat? a "dereferenceable_or_null(" with
      | some n => .accept .contract [.isPtr k, .derefLe128 k n] "the contract gives non-null \
buffers of 128 bytes (in the vector class: of the buffer's size_bytes, which must be at least n)"
      | none => .unknown s!"the parameter attribute {a}"
    else if a.startsWith "dereferenceable(" then
      match argNat? a "dereferenceable(" with
      | some n => .accept .contract [.isPtr k, .derefLe128 k n] "the contract gives buffers of \
128 bytes (in the vector class: of the buffer's size_bytes, which must be at least n)"
      | none => .unknown s!"the parameter attribute {a}"
    else if a.startsWith "initializes(" then
      match initRanges? a with
      | some rs => .accept .modelled [.isPtr k, .initializes k rs] "a fact of the kernel, checked \
against its accesses (vector class only): every work-item stores to the covered bytes at the \
argument pointer itself (a store with stride 0) and the kernel reads nothing through the \
parameter. The parser drops the attribute; it is accepted only when it holds, so the source \
without it has the same runs"
      | none => .unknown s!"the parameter attribute {a}"
    else if a.startsWith "range(" then
      .rejected s!"{a} on parameter {k}: the contract does not restrict the scalar arguments"
    else .unknown s!"the parameter attribute {a}"

/-- A return attribute of the declaration of `llvm.amdgcn.workitem.id.x`. -/
def classifyWidRet (a : String) : Decision :=
  if a == "noundef" then .accept .modelled [] "the work-item ID is a defined value"
  else if a.startsWith "range(" then
    match rangeArgs? a with
    | some (lo, hi) => .accept .contract [.rangeLanes lo hi] "the contract launches the \
work-items 0 to 31 (full_source_defined: declRetOk)"
    | none => .unknown s!"the return attribute {a}"
  else .unknown s!"the return attribute {a} of llvm.amdgcn.workitem.id.x"

/-- A token before the kernel's return type. -/
def classifyKernelPre (a : String) : Decision :=
  match a with
  | "amdgpu_kernel" => .accept .modelled [] "the entry is an AMDGPU kernel"
  | "dso_local" => .accept .irrelevant [] "symbol visibility in the linked image"
  | _ => .unknown s!"{a} before the kernel's return type"

/-- A token after the kernel's parameter list. -/
def classifyKernelPost (a : String) : Decision :=
  match a with
  | "local_unnamed_addr" | "unnamed_addr" =>
    .accept .irrelevant [] "the address of the kernel is not observed"
  | _ => .unknown s!"{a} after the kernel's parameter list"

/-- A call-site attribute (inline or through a group). -/
def classifyCallSite (a : String) : Decision :=
  match a with
  | "nounwind" | "nofree" | "nosync" | "willreturn" | "mustprogress" | "nocallback" =>
    .accept .modelled [] "the called intrinsic (the work-item ID or a pure intrinsic of the \
source analysis) has no side effect"
  | _ =>
    if a.startsWith "memory(" && memArgPerm? a == some .none then
      .accept .modelled [] "the called intrinsic reads no memory"
    else .unknown s!"the call-site attribute {a}"

/-- A flag or keyword of an instruction. -/
def classifyFlag (op f : String) : Decision :=
  match op, f with
  | "zext", "nneg" => .accept .modelled [] "the work-item ID is non-negative (conv_ok)"
  | "getelementptr", "inbounds" | "getelementptr", "nuw" | "getelementptr", "nusw" =>
    .accept .modelled [] "the slot of work-item l is inside its 128-byte buffer (gep_val); in the \
vector class inside its buffer of the contract (footOk, inBuf)"
  | "call", "tail" => .accept .modelled [] "the semantics models tail calls"
  | "add", "nsw" | "add", "nuw" | "sub", "nsw" | "sub", "nuw" | "mul", "nsw" | "mul", "nuw"
  | "shl", "nsw" | "shl", "nuw" | "lshr", "exact" | "ashr", "exact" | "or", "disjoint" =>
    .accept .modelled [.flagClass op f] s!"{op} {f}: a definedness obligation of the kernel \
(srcAnalyzeX), stated as a precondition of the contract (ContractDesc.pre); in the control-flow \
class an obligation on ground operands that cfSrcAnalyze checks (Obl.groundOk)"
  | "icmp", "samesign" =>
    .accept .modelled [.flagClass op f] "icmp samesign: cfSrcAnalyze accepts it only when both \
operands are non-negative, so the flag does not make the result poison"
  | _, "nsw" | _, "nuw" | _, "exact" | _, "disjoint" | _, "samesign" =>
    .rejected s!"{op} {f}: no analysis of the supported classes handles the flag on {op}"
  | _, "volatile" => .rejected s!"{op} volatile: the contract excludes volatile accesses"
  | _, "atomic" => .rejected s!"{op} atomic: the contract excludes atomic accesses"
  | _, _ => .unknown s!"the flag {f} of {op}"

/-- An instruction metadata kind. -/
def classifyMetadata (kind : String) : Decision :=
  match kind with
  | "noundef" => .accept .modelled [] "the loaded bytes are defined (loadValueChecks)"
  | "dbg" => .accept .irrelevant [] "debug location"
  | "llvm.loop" => .accept .irrelevant [] "a loop hint for the optimizer (llvm.loop.unroll.disable): \
the parsed terminator has no metadata, so the semantics does not read it"
  | _ => .unknown s!"the metadata !{kind}"

/-- The decision for an attribute at a position. -/
def classify (pos : Pos) (a : String) : Decision :=
  match Manifest.quoted? a with
  | some (k, v) => classifyQuoted pos k v
  | none =>
    match pos with
    | .kernelFn | .widFn => classifyFnWord pos a
    | .kernelParam k => classifyParam k a
    | .kernelPre => classifyKernelPre a
    | .kernelPost => classifyKernelPost a
    | .widRet => classifyWidRet a
    | .callSite => classifyCallSite a
    | .instFlag op => classifyFlag op a
    | .metadata => classifyMetadata a
    | .libFn name => classifyLibFn name a
    | .libParam name k => classifyLibParam name k a
    | .libRet name => .unknown s!"the return attribute {a} of {name}"

end RjLLVM.AttrPolicy
