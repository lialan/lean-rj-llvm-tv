-- SPDX-License-Identifier: MIT
import Lean.Data.Json
import RjLLVM.Gen.Vec.Source.Analyze
import RjLLVM.Gen.Vec.TV
import RjLLVM.Gen.Vec.Target.Analyze
import RjLLVM.Gen.Vec.Target.Check
import RjLLVMCli.Front
import RjLLVMCli.Contract
import RjLLVMCli.StrictText

/-!
# The canonical contract of a kernel of the vector class

A kernel of the vector class (`RjLLVM.Gen.Vec.Source.vSrcAnalyze`, `KernelClass.vec`) accesses
byte windows of its buffers: work-item `l` accesses the bytes `stride * l + off` to
`stride * l + off + size - 1` of a buffer (`RjLLVM.Gen.Vec.VAcc`). Its contract is the canonical
descriptor `VSrc.contract r kernel` (`RjLLVM.Gen.Vec.VContractDesc`): for each pointer parameter
the permission of its accesses (`access`), the bytes of the 32 work-items (`size_bytes`,
`canonSize`), the largest alignment that an access to it states (`align`, `canonAlign`) and the
bytes between two work-items (`stride`, `canonStride`). The fixed part is the one of the other
classes: gfx1250, Wave32, one workgroup of 32 work-items, non-null buffers that overlap neither
the code object, the kernarg segment nor each other, arbitrary initial contents, arbitrary
scalars, no other writer, no volatile, atomic, barrier or LDS access. The field `class` is
`"vector"`: it selects the certificate type `RjLLVM.Strict.StrictAsmV` (`isVecContract`).

`vecSourceCheck` runs the checks of `StrictAsmV.sync_of_checks` that need only the source, with a
reason for each failure: `sizesOk`, `footOk` (the racy kernel of llvm/llvm-project#252830 stores
to `%out` without a work-item index: every work-item writes the same bytes), `alignOk`, and the
stores to one pointer parameter. The certificate checks each of them again in the kernel.
-/

open Lean
open RjLLVM.Gen RjLLVM.Gen.Vec RjLLVM.Gen.Vec.Source
open RjLLVM.Gen.Source (Perm AccKind)

namespace RjLLVMCli

/-! ## The contract JSON -/

/-- The canonical contract (JSON) of the kernel `kernel` of the vector class with parameter names
`names` and the descriptor `c` (`VSrc.contract`). -/
def vecContractJson (kernel : String) (names : List String) (c : VContractDesc) : Json :=
  let args := (c.args.zip names).map fun (a, n) =>
    match a.kind with
    | .i32 => Json.mkObj [("name", n), ("kind", "scalar"), ("type", "i32"), ("value", "arbitrary")]
    | _ => Json.mkObj [("name", n), ("kind", "global_buffer"),
        ("access", (a.access.getD .unused).name), ("size_bytes", a.size), ("align", a.align),
        ("stride", a.stride), ("non_null", true),
        ("no_overlap", Json.arr #["code_object", "kernarg"]), ("initial_contents", "arbitrary")]
  let ptrs := (c.args.zip names).filterMap fun (a, n) =>
    if a.kind.isPtr then some (Json.str n) else none
  Json.mkObj [
    ("kernel", kernel),
    ("class", "vector"),
    ("device", Json.mkObj [("arch", "gfx1250"), ("model", "mi455x"), ("wave_size", (32 : Nat))]),
    ("grid", Json.arr #[(32 : Nat), (1 : Nat), (1 : Nat)]),
    ("workgroup", Json.arr #[(32 : Nat), (1 : Nat), (1 : Nat)]),
    ("args", Json.arr args.toArray),
    ("pairwise_disjoint", Json.arr ptrs.toArray),
    ("no_concurrent_writers", true),
    ("no_volatile_atomic_barrier_lds", true)]

/-- The contract JSON is one of the vector class (field `class` is `"vector"`). -/
def isVecContract (cj : Json) : Bool :=
  (cj.getObjValAs? String "class").toOption == some "vector"

/-- The descriptor of a vector contract JSON object (already accepted by `checkContract`). -/
def vecContractDescOf (cj : Json) : Except String VContractDesc := do
  let kernel ← cj.getObjValAs? String "kernel"
  let args ← cj.getObjValAs? (Array Json) "args"
  let items ← args.toList.mapM fun a => do
    let name := (a.getObjValAs? String "name").toOption.getD "?"
    let nat (f : String) : Except String Nat := do
      let v ← match a.getObjVal? f with
        | .ok v => pure v
        | .error _ => throw s!"buffer {name} has no field {f}"
      match natOf? v with
      | .ok n => pure n
      | .error _ => throw s!"buffer {name}: {f} is not a natural number"
    match a.getObjValAs? String "kind" with
    | .ok "global_buffer" =>
      let acc ← match a.getObjValAs? String "access" with
        | .ok s => pure s
        | .error _ => throw s!"buffer {name} has no access field"
      let some p := Perm.ofString? acc | throw s!"buffer {name}: unknown access {acc}"
      pure ({ kind := .ptr, access := some p, size := ← nat "size_bytes",
              align := ← nat "align", stride := ← nat "stride" } : VArgDesc)
    | .ok "scalar" =>
      match a.getObjValAs? String "type" with
      | .ok "i32" => pure ({ kind := .i32, access := none, size := 0, align := 0, stride := 0 } :
          VArgDesc)
      | _ => throw s!"scalar {name} is not an i32"
    | _ => throw s!"argument {name} is not a global_buffer or a scalar (the vector class)"
  return { kernel, args := items }

/-! ## Lean text -/

def vArgDescLean (a : VArgDesc) : String :=
  let kind := match a.kind with
    | .ptr => ".ptr"
    | .i32 => ".i32"
    | .rsrc => ".rsrc"
  let acc := match a.access with
    | some p => s!"some {permLean p}"
    | none => "none"
  s!"\{ kind := {kind}, access := {acc}, size := {a.size}, align := {a.align}, \
stride := {a.stride} }"

/-- The descriptor as a Lean term. -/
def vContractDescLean (c : VContractDesc) : String :=
  s!"\{ kernel := {c.kernel.quote},\n      args := [{",\n        ".intercalate
    (c.args.map vArgDescLean)}] }"

def vBinLean : VBin → String
  | .add => ".add" | .sub => ".sub" | .mul => ".mul" | .and => ".and" | .or => ".or"
  | .xor => ".xor" | .smin => ".smin" | .smax => ".smax" | .umin => ".umin" | .umax => ".umax"

def vExprLean : VExpr → String
  | .ld p s o => s!"(.ld {p} {s} {o})"
  | .arg i => s!"(.arg {i})"
  | .lane => ".lane"
  | .const w v => s!"(.const {w} {v})"
  | .concat hi lo => s!"(.concat {vExprLean hi} {vExprLean lo})"
  | .slice lo w a => s!"(.slice {lo} {w} {vExprLean a})"
  | .zext w a => s!"(.zext {w} {vExprLean a})"
  | .sext w a => s!"(.sext {w} {vExprLean a})"
  | .bin o a b => s!"(.bin {vBinLean o} {vExprLean a} {vExprLean b})"
  | .not a => s!"(.not {vExprLean a})"
  | .shl a k => s!"(.shl {vExprLean a} {k})"
  | .lshr a k => s!"(.lshr {vExprLean a} {k})"
  | .ashr a k => s!"(.ashr {vExprLean a} {k})"
  | .ucvtF32 a => s!"(.ucvtF32 {vExprLean a})"

def accKindLean : AccKind → String
  | .read => ".read"
  | .write => ".write"

def vAccLean (a : VAcc) : String :=
  s!"⟨{a.param}, {accKindLean a.kind}, {a.stride}, {a.off}, {a.size}⟩"

def vStoreLean (s : VStore) : String :=
  s!"⟨{s.param}, {s.stride}, {s.off},\n            {vExprLean s.val}⟩"

/-- A `VSpec` (the result of the target analysis `vTgtAnalyze`) as a Lean term. -/
def vSpecLean (sp : VSpec) : String :=
  let ps := ", ".intercalate (sp.params.map Param.toLean)
  let accs := ", ".intercalate (sp.accs.map vAccLean)
  let sts := ",\n          ".intercalate (sp.stores.map vStoreLean)
  s!"\{ params := [{ps}],\n    accs := [{accs}],\n    stores := [\n          {sts}] }"

/-- The result of the source analysis as a Lean term. -/
def vSrcLean (r : VSrc) : String :=
  let ps := ", ".intercalate (r.spec.params.map Param.toLean)
  let accs := ", ".intercalate (r.spec.accs.map vAccLean)
  let sts := ",\n          ".intercalate (r.spec.stores.map vStoreLean)
  let als := ", ".intercalate (r.aligns.map fun (k, a) => s!"({k}, {a})")
  s!"
  \{ spec :=
      \{ params := [{ps}],
        accs := [{accs}],
        stores := [
          {sts}] },
    aligns := [{als}],
    out := {r.out} }"

/-! ## The checks of the source -/

/-- Why `footOk c.params c.buf accs` fails, in words (`none`: it holds). The parameter names
`names` name the buffers. -/
def footWhy (names : List String) (c : VContractDesc) (accs : List VAcc) : Option String :=
    Id.run do
  let nm (k : Nat) : String := "%" ++ (names[k]?.getD s!"{k}")
  if footOk c.params c.buf accs then return none
  for a in accs do
    unless isPtrAt c.params a.param do
      return some s!"an access is to parameter {nm a.param}, which is not a pointer"
    unless 0 < a.size do return some s!"an access to {nm a.param} has no bytes"
    unless a.inBuf c.buf do
      return some s!"the access of work-item 31 to {nm a.param} ends at byte \
{a.stride * 31 + a.off + a.size}, past the {(c.buf a.param).size} bytes of the buffer"
  for a in accs do
    if written accs a.param then
      if a.stride == 0 && a.kind == .write then
        return some s!"work-items write the same bytes: the store to {nm a.param} has no \
work-item index (stride 0), so all 32 work-items write bytes {a.off} to {a.off + a.size - 1} \
of the buffer (a data race between the work-items; footOk)"
      if a.stride == 0 then
        return some s!"work-items read the same bytes of {nm a.param}, a buffer that they write \
(an access without a work-item index, stride 0; footOk)"
      unless a.windowed do
        return some s!"the access of work-item l to {nm a.param} (bytes {a.stride} * l + {a.off} \
to {a.stride} * l + {a.off + a.size - 1}) reaches the bytes of work-item l + 1 of a written buffer \
(footOk: off + size ≤ stride)"
      for b in accs do
        if b.param == a.param && b.stride != a.stride then
          return some s!"the written buffer {nm a.param} has accesses with the strides \
{a.stride} and {b.stride} (footOk: one stride per written buffer)"
  return some "two stores of one work-item to one buffer write the same bytes (footOk)"

/-- **The checks of the source of the vector class** (module docstring), with a reason for each
failure. Returns the analysis result and the canonical descriptor. -/
def vecSourceCheck (k : Kernel) : Except Verdict (VSrc × VContractDesc) := do
  let some r := k.checked.vSrc? |
    throw (.unknown (.proofFailed "the checked module of the vector class has no analysis result"))
  let c := r.contract k.checked.kernel
  let names := k.paramNames
  let nm (j : Nat) : String := "%" ++ (names[j]?.getD s!"{j}")
  unless c.sizesOk do
    throw (.unknown (.unsupportedSource "a pointer parameter is not accessed: its canonical \
size_bytes is 0, and the contract of the vector class has no empty buffer (sizesOk)"))
  if let some why := footWhy names c r.spec.accs then
    throw (.unknown (.unsupportedSource why))
  unless alignOk c.buf r.aligns do
    throw (.unknown (.unsupportedSource "an access states an alignment that the contract's \
alignment of its buffer does not give (alignOk)"))
  unless r.spec.stores.all (·.param == r.out) && isPtrAt r.spec.params r.out do
    throw (.unknown (.unsupportedSource s!"the stores are not all to the pointer parameter \
{nm r.out}"))
  unless permOk c.perm r.spec.accs do
    throw (.unknown (.proofFailed "the canonical permissions do not allow the accesses"))
  return (r, c)

/-- The canonical contract of a kernel of the vector class, after `vecSourceCheck`. -/
def vecContractOf (k : Kernel) : Except Verdict Json := do
  let (_, c) ← vecSourceCheck k
  return vecContractJson k.checked.kernel k.paramNames c

/-- The contract check of a generated certificate of the vector class: the source checks, then
the contract must be the canonical contract (`rjtv contract` prints it), as in the other
classes. -/
def vecContractCheck (k : Kernel) (cj : Json) : Except Verdict Unit := do
  let canon ← vecContractOf k
  unless jsonEquiv cj canon do
    throw (.unknown (.unsupportedSource s!"the contract is not the canonical contract of \
{k.checked.kernel} (`rjtv contract` prints it; the vector class has the field class = vector and \
the size_bytes, align and stride of each buffer)"))

end RjLLVMCli
