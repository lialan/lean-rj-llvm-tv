-- SPDX-License-Identifier: MIT
import Lean.Data.Json
import RjLLVM.Refinement.StrictModel
import RjLLVMCli.Profile
import RjLLVMCli.Obl

/-!
# The text of the certificate type

`rjtv` writes the type `RjLLVM.Strict.StrictTV3` of a certificate as Lean text
(`theoremType`): the source (`ll_source% userSource "K"`), the code object (`userTarget`), the
entry, the contract descriptor, the profile and the model. The text depends only on the inputs,
the profile and the model of this checkout (`RjLLVM.Strict.ModelVersion.current`), so
`rjtv replay --strict` computes it again and compares it with the recorded text and with
`Cert.lean`.

The contract descriptor comes from the user's contract JSON (`contractDescOf`), not from the
source analysis: Lean then checks that the descriptor of the theorem (the canonical descriptor of
the source) is the user's.
-/

open Lean
open RjLLVM.Gen RjLLVM.Gen.Source
open RjLLVM.Strict (ContractDesc ArgDesc ModelVersion)

namespace RjLLVMCli

def permLean : RjLLVM.Gen.Source.Perm → String
  | .read => ".read"
  | .write => ".write"
  | .readWrite => ".readWrite"
  | .unused => ".unused"

def ArgDesc.toLean (a : ArgDesc) : String :=
  let kind := match a.kind with
    | .ptr => ".ptr"
    | .i32 => ".i32"
    | .rsrc => ".rsrc"
  let acc := match a.access with
    | some p => s!"some {permLean p}"
    | none => "none"
  s!"\{ kind := {kind}, access := {acc} }"

/-- The descriptor as a Lean term. The field `pre` (the definedness obligations) is printed only
when it is not empty, so the descriptor of a kernel without obligations is the text of claim
version 3. -/
def ContractDesc.toLean (c : ContractDesc) : String :=
  let pre := if c.pre.isEmpty then "" else s!",\n      pre := {oblsLean c.pre}"
  s!"\{ kernel := {c.kernel.quote},\n      args := [{", ".intercalate (c.args.map ArgDesc.toLean)}]{pre} }"

/-- The contract descriptor of a contract JSON object (already accepted by `checkContract`). -/
def contractDescOf (cj : Json) : Except String ContractDesc := do
  let kernel ← cj.getObjValAs? String "kernel"
  let args ← cj.getObjValAs? (Array Json) "args"
  let items ← args.toList.mapM fun a => do
    let name := (a.getObjValAs? String "name").toOption.getD "?"
    match a.getObjValAs? String "kind" with
    | .ok "global_buffer" =>
      let acc ← match a.getObjValAs? String "access" with
        | .ok s => pure s
        | .error _ => throw s!"buffer {name} has no access field"
      let some p := RjLLVM.Gen.Source.Perm.ofString? acc | throw s!"buffer {name}: unknown access {acc}"
      pure ({ kind := .ptr, access := some p } : ArgDesc)
    | .ok "buffer_resource" =>
      let acc ← match a.getObjValAs? String "access" with
        | .ok s => pure s
        | .error _ => throw s!"buffer resource {name} has no access field"
      let some p := RjLLVM.Gen.Source.Perm.ofString? acc |
        throw s!"buffer resource {name}: unknown access {acc}"
      pure ({ kind := .rsrc, access := some p } : ArgDesc)
    | .ok "scalar" =>
      match a.getObjValAs? String "type" with
      | .ok "i32" => pure ({ kind := .i32, access := none } : ArgDesc)
      | _ => throw s!"scalar {name} is not an i32"
    | _ => throw s!"argument {name} is not a global_buffer, a buffer_resource or a scalar"
  let pre ← preOf cj
  return { kernel, args := items, pre }

def strListLean (xs : List String) : String :=
  "[" ++ ", ".intercalate (xs.map String.quote) ++ "]"

def ModelVersion.toLean (m : ModelVersion) : String :=
  let deps := ", ".intercalate (m.deps.map fun (n, r) => s!"({n.quote}, {r.quote})")
  s!"\{ claim := {m.claim},
      timingTable := {m.timingTable.quote},
      timingAssumptions := {strListLean m.timingAssumptions},
      environment := {strListLean m.environment},
      toolchain := {m.toolchain.quote},
      deps := [{deps}] }"

def modelJson (m : ModelVersion) : Json :=
  Json.mkObj [("claim_version", toJson m.claim),
    ("timing_table", Json.str m.timingTable),
    ("timing_assumptions", toJson m.timingAssumptions),
    ("environment", toJson m.environment),
    ("toolchain", Json.str m.toolchain),
    ("deps", Json.arr (m.deps.toArray.map fun (n, r) =>
      Json.mkObj [("name", Json.str n), ("rev", Json.str r)]))]

/-- **The certificate type** (`RjLLVM.Strict.StrictTV3`) of a kernel, a contract descriptor, a
profile and a model, as it appears in `Cert.lean`. -/
def theoremType (kernel : String) (c : ContractDesc) (p : Profile) (m : ModelVersion) : String :=
  s!"StrictTV3 (ll_source% userSource {kernel.quote}) userTarget {kernel.quote}
    {ContractDesc.toLean c}
    {p.leanCtor}
    {ModelVersion.toLean m}"

end RjLLVMCli
