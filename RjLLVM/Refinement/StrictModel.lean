-- SPDX-License-Identifier: MIT
import RjLLVM.Timing.Table
import RjLLVM.Gen.Source.Access

/-!
# The indices of the certificate type `StrictTV3` (plan §5.1, PR 07)

This module has the data part of the certificate type: the profile, the contract descriptor and
the model version. It is light, so the command-line tool `rjtv` imports it and prints the same
values into the certificate file `Cert.lean`. The type itself is in
`RjLLVM.Refinement.StrictTV3`.

* `Profile`: `legacySync`, `checkedSync`, `checkedAsync` (docs/certificates.md, "Profiles").
* `ContractDesc`: the variable part of the contract of an elementwise kernel: the kernel name,
  and for each parameter its kind (`ptr` buffer or `i32` scalar) and, for a buffer, its access
  permission. The fixed part (gfx1250, mi455x, wave32, one workgroup of 32 work-items, 128-byte
  buffers, alignment 4, no null pointer, no overlap with the code object, the kernarg segment and
  the other buffers) is the definition of the contract class, `EWLaunchContract` and `ewInputs`.
  `rjtv` reads the descriptor from the user's contract JSON.
* `ModelVersion`: the version of the claim (`claimVersion`), the timing table version
  (`RjLLVM.Timing.tableVersion`), the ids of its named assumptions, the environment assumptions,
  the Lean toolchain and the dependency pins that this library was built for. `ModelVersion.current` is the value of this checkout;
  `scripts/check_deps.sh` checks `leanToolchain` and `depPins` against `lean-toolchain` and
  `lake-manifest.json`.
-/

namespace RjLLVM.Strict

open RjLLVM.Gen RjLLVM.Gen.Source

/-- The semantic profile of a certificate (docs/certificates.md, "Profiles"). -/
inductive Profile where
  | legacySync
  | checkedSync
  | checkedAsync
  deriving DecidableEq, Repr

/-- One parameter of the contract: its kind and, for a buffer, its access permission. -/
structure ArgDesc where
  kind : Param
  access : Option Perm
  deriving DecidableEq, Repr

/-- The variable part of the contract of an elementwise kernel (module docstring). `pre`: the
definedness obligations of the source (`RjLLVM.Gen.Source.srcAnalyzeX`), a precondition on the
inputs: the contract has the inputs on which every obligation holds in every work-item
(`RjLLVM.Gen.Source.OblsHold pre bufs args`). Empty for the kernels without obligations. -/
structure ContractDesc where
  kernel : String
  args : List ArgDesc
  pre : List Obl := []
  deriving DecidableEq, Repr

/-- The canonical descriptor of the kernel `name` with parameters `ps` and actual source
accesses `accs`: each buffer has the permission `canonPerm accs k` (the `access` field of the
canonical contract, `RjLLVMCli.EWContract`). -/
def ContractDesc.ofSpec (name : String) (ps : List Param) (accs : List Access) : ContractDesc where
  kernel := name
  args := ps.zipIdx.map fun (p, k) =>
    { kind := p, access := if p.isPtr then some (canonPerm accs k) else none }

/-- The canonical descriptor with the definedness obligations `obls` as the precondition. -/
def ContractDesc.ofSpecX (name : String) (ps : List Param) (accs : List Access)
    (obls : List Obl) : ContractDesc :=
  { ContractDesc.ofSpec name ps accs with pre := obls }

/-- The Lean toolchain of this checkout (`lean-toolchain`). -/
def leanToolchain : String := "leanprover/lean4:v4.36.0"

/-- The dependency pins of this checkout (`lake-manifest.json`). -/
def depPins : List (String × String) :=
  [("lean-nano-llvm", "67c0badcc04610d838a63439184af23cd6425737"),
   ("lean-rj-isa", "b13d560928685cb5735bb26386f7aa26ada9e2b2"),
   ("lean-rj-arith", "afb4a5be4ae515041daaa4c82c920bd57910aabb")]

/-- The environment assumptions of every result, by name. Each one is a part of the statement:

* `NoExternalReleases`: no wait-counter completion from outside the wave, i.e. no other agent
  with memory operations (`EWCheckedSync.envModel`, the target system `ewTgt`);
* `single-wave`: one workgroup of 32 work-items, one wave32, the device mi455x (`ewInputs`);
* `contract`: the buffers of `EWLaunchContract` (128 bytes, aligned, not null, no overlap),
  arbitrary contents and scalars (`ewContract`);
* `no-concurrent-writer`: no other writer or observer of the buffers (the observation is the
  final memory of the one wave). -/
def envAssumptions : List String :=
  ["NoExternalReleases", "single-wave", "contract", "no-concurrent-writer"]

/-- The version of the claim of `RjLLVM.Strict.StrictTV3` (`RjLLVM.Strict.Claim`) and of
`RjLLVM.Strict.StrictAsm` (`RjLLVM.Strict.AsmClaim`). A change of
the certificate type increments it, so a certificate of an older claim does not check.

* 1: PR 07; the full-module part of `checkedSync` and `checkedAsync` under the hypothesis
  `fidelity : SourceFidelity …`.
* 2: the full module `ewFull` and its `SourceFidelity` are proved (`ewFull_fidelity`); the
  module's tables are checked in the kernel (`ModuleEnv`); `layout_exists`; the access log
  (`SyncEvidence.accessLog`).
* 3: the assembly path `RjLLVM.Strict.StrictAsm` has the same closure: `ModuleEnv`, and the
  full module at the entry states `ewFullAt` with its proved `SourceFidelity`
  (`ewFullAt_fidelity`; no hypothesis `fidelity`), `layout_exists`.
* 4: `AsmClaim` has three kernel classes: the straight-line class (as in 3), the control-flow
  class (`cfSrcAnalyze`, `cfTgtAnalyze`, `joinF`; `RjLLVM.Strict.AsmClaimCF`) and the class
  with definedness obligations (`srcAnalyzeX`; the obligations are the precondition
  `ContractDesc.pre`; `RjLLVM.Strict.AsmClaimObl`).
* 5: `StrictAsm` checks every target buffer load against the contract descriptor.
* 6: the vector class: the certificate type `RjLLVM.Strict.StrictAsmV` with the claim
  `RjLLVM.Strict.AsmClaimV` and the contract descriptor `RjLLVM.Gen.Vec.VContractDesc` (buffer
  sizes, alignments, strides); its claim is about the full module (`VRefines` for every table
  with `envOk` and every layout with `VLayoutsWf`). `envOk` (`CheckedModule.libNames`) also
  covers the vector min/max intrinsics, for every class. -/
def claimVersion : Nat := 6

/-- The model a certificate is about. -/
structure ModelVersion where
  /-- `claimVersion`. -/
  claim : Nat
  /-- `RjLLVM.Timing.tableVersion`. -/
  timingTable : String
  /-- The ids of the named assumptions of the timing table (`RjLLVM.Timing.assumptions`). -/
  timingAssumptions : List String
  /-- `envAssumptions`. -/
  environment : List String
  /-- `leanToolchain`. -/
  toolchain : String
  /-- `depPins`. -/
  deps : List (String × String)
  deriving DecidableEq, Repr

/-- The model of this checkout. -/
def ModelVersion.current : ModelVersion where
  claim := claimVersion
  timingTable := RjLLVM.Timing.tableVersion
  timingAssumptions := RjLLVM.Timing.assumptions.map (·.1)
  environment := envAssumptions
  toolchain := leanToolchain
  deps := depPins

end RjLLVM.Strict
