-- SPDX-License-Identifier: MIT

/-!
# The source gate: checks on the raw IR text before any parse

The LLVM IR parser of lean-nano-llvm drops function attributes. A source property that only an
attribute carries is therefore invisible to the proof. This module scans the raw UTF-8 text,
before that information is lost, for the cases where an attribute makes the program undefined
or the text ambiguous. `rjtv` runs it before the registry selection, before certificate
generation, and in `replay` (`RjLLVMCli.Main`). A finding is never repaired here.

Findings:

* `abiHintConflict`: a `define` carries `"amdgpu-no-<X>"` (in an attribute group it references,
  or inline) and its body calls the intrinsic of `<X>`. AMDGPUUsage (`"amdgpu-no-workitem-id-x"`
  and the attributes documented as "the same as" it) defines this as undefined behaviour of the
  whole program. The pinned LLVM's `AMDGPUAttributorPass` adds such hints to kernels
  (docs/investigations/amdgpu-no-workitem-id-x.md).
* `unresolvedAttrGroup`: a `define` references an attribute group `#N` that the text does not
  define.
* `duplicateDefine`: two `define`s of the same name.

Limits: the scan reads one `define` per line header and a body up to a line `}`, the format that
`opt -S` writes. Call-site attributes on calls to other defined functions are not followed (the
supported class has no such calls; `srcAnalyze` rejects them).
-/

namespace RjLLVM.SourceGate

/-- The intrinsic (after `llvm.amdgcn.`) and the hint that contradicts it (AMDGPUUsage). The same
table is in `scripts/strip_abi_hints.py`. -/
def hintTable : List (String × String) := [
  ("workitem.id.x", "amdgpu-no-workitem-id-x"),
  ("workitem.id.y", "amdgpu-no-workitem-id-y"),
  ("workitem.id.z", "amdgpu-no-workitem-id-z"),
  ("workgroup.id.x", "amdgpu-no-workgroup-id-x"),
  ("workgroup.id.y", "amdgpu-no-workgroup-id-y"),
  ("workgroup.id.z", "amdgpu-no-workgroup-id-z"),
  ("cluster.id.x", "amdgpu-no-cluster-id-x"),
  ("cluster.id.y", "amdgpu-no-cluster-id-y"),
  ("cluster.id.z", "amdgpu-no-cluster-id-z"),
  ("dispatch.ptr", "amdgpu-no-dispatch-ptr"),
  ("implicitarg.ptr", "amdgpu-no-implicitarg-ptr"),
  ("dispatch.id", "amdgpu-no-dispatch-id"),
  ("queue.ptr", "amdgpu-no-queue-ptr"),
  ("lds.kernel.id", "amdgpu-no-lds-kernel-id")]

inductive Finding where
  | abiHintConflict (fn hint intrinsic : String) (line : Nat)
  | unresolvedAttrGroup (fn : String) (group : Nat) (line : Nat)
  | duplicateDefine (fn : String) (line : Nat)
  deriving DecidableEq, Repr

/-- `true` if the finding makes the program undefined (as opposed to an ambiguous text). -/
def Finding.isUndefined : Finding → Bool
  | .abiHintConflict .. => true
  | _ => false

def Finding.describe : Finding → String
  | .abiHintConflict fn h i l =>
    s!"line {l}: @{fn} has \"{h}\" and calls llvm.amdgcn.{i}; AMDGPUUsage defines this as \
undefined behaviour"
  | .unresolvedAttrGroup fn g l => s!"line {l}: @{fn} references attribute group #{g}, which the \
text does not define"
  | .duplicateDefine fn l => s!"line {l}: a second definition of @{fn}"

/-- The characters of `s` after the first occurrence of `pat`, if any. -/
def after? (s pat : String) : Option String :=
  match s.splitOn pat with
  | _ :: rest@(_ :: _) => some (pat.intercalate rest)
  | _ => none

/-- The longest prefix of `s` whose characters satisfy `p`. -/
def takeWhile (p : Char → Bool) (s : String) : String :=
  String.ofList (s.toList.takeWhile p)

def isNameChar (c : Char) : Bool := c.isAlphanum || c == '_' || c == '.' || c == '$' || c == '-'

/-- The attribute groups: `attributes #N = { a b c }` → `(N, [a, b, c])`. -/
def attrGroups (lines : List String) : List (Nat × List String) :=
  lines.filterMap fun l => do
    let rest ← after? l "attributes #"
    let n ← (takeWhile Char.isDigit rest).toNat?
    let body ← after? rest "= {"
    let inner := (body.splitOn "}").headD ""
    pure (n, (inner.splitOn " ").filter (· ≠ ""))

/-- The `#N` references and the quoted attributes of a `define` header, after its parameter
list. -/
def headerAttrs (header : String) : List Nat × List String :=
  let tail := ((header.splitOn ")").getLast?).getD ""
  let toks := (tail.splitOn " ").filter (· ≠ "")
  (toks.filterMap fun t => if t.startsWith "#" then (t.drop 1).toString.toNat? else none,
   toks.filter (·.startsWith "\""))

/-- The `llvm.amdgcn.*` intrinsics that a line calls. -/
def amdgcnCalls (line : String) : List String :=
  match line.splitOn "@llvm.amdgcn." with
  | _ :: rest => rest.filterMap fun s =>
      let name := takeWhile isNameChar s
      if (s.drop name.length).trimAsciiStart.startsWith "(" then some name else none
  | [] => []

structure Define where
  name : String
  line : Nat
  groups : List Nat
  inline : List String
  calls : List String

/-- The `define`s of the text with their header attributes and the intrinsics their bodies call.
Lines are numbered from 1. -/
def defines (lines : List String) : List Define := Id.run do
  let mut out : Array Define := #[]
  let mut cur : Option Define := none
  let mut n := 0
  for l in lines do
    n := n + 1
    match cur with
    | some d =>
      if l == "}" then
        out := out.push d
        cur := none
      else
        cur := some { d with calls := d.calls ++ amdgcnCalls l }
    | none =>
      if l.startsWith "define " then
        let name := takeWhile isNameChar (((after? l "@").getD ""))
        let (gs, inl) := headerAttrs l
        if (l.splitOn "{").length > 1 && l.endsWith "}" then
          out := out.push { name, line := n, groups := gs, inline := inl, calls := amdgcnCalls l }
        else
          cur := some { name, line := n, groups := gs, inline := inl, calls := [] }
  if let some d := cur then out := out.push d
  return out.toList

/-- All findings of the text, in line order of the `define`s. -/
def findings (text : String) : List Finding := Id.run do
  let lines := text.splitOn "\n"
  let groups := attrGroups lines
  let ds := defines lines
  let mut out : Array Finding := #[]
  let mut seen : List String := []
  for d in ds do
    if seen.contains d.name then out := out.push (.duplicateDefine d.name d.line)
    seen := d.name :: seen
    let mut attrs : List String := d.inline.map (fun a => ((a.drop 1).takeWhile (· != '"')).toString)
    for g in d.groups do
      match groups.find? (·.1 == g) with
      | some (_, as) => attrs := attrs ++ as.map (fun a => ((a.drop 1).takeWhile (· != '"')).toString)
      | none => out := out.push (.unresolvedAttrGroup d.name g d.line)
    for (intr, hint) in hintTable do
      if d.calls.contains intr && attrs.contains hint then
        out := out.push (.abiHintConflict d.name hint intr d.line)
  return out.toList

end RjLLVM.SourceGate
