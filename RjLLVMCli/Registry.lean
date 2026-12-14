-- SPDX-License-Identifier: MIT
import RjLLVMCli.Verdict
import RjLLVMCli.Profile

/-!
# The kernel registry of `rjtv`

One entry for each kernel that has (or will have) a certificate module. An entry is data only:
the tool does not check here that the module or the constants exist. Lean checks that when it
elaborates the generated `Cert.lean`; a missing module or theorem gives `UNKNOWN`
(`openObligation`).

A kernel can have more than one entry: one for each compile configuration that has a
certificate (`add3_i32` at `-O3` and at `-O0`). The entries of one kernel differ in the code
object. `rjtv` selects the entry whose fixture target is byte for byte equal to the given target
(`RjLLVMCli.selectEntry`); if no entry matches, it uses the first entry of the kernel, and the
target check gives `certificateMismatch`.

Each entry names its `StrictAsm` theorem for each profile (`asmTheorems`,
`RjLLVM.Refinement.AsmExamples`; the assembly path, which `rjtv prove` uses) and the constant of
its instruction words (`asmCodeConst`); an entry is selected by the source text and the words
(`RjLLVMCli.selectAsmEntry`). The `StrictTV3` fields below belong to the frozen ELF path (library
`RjLLVMElf`): only `rjtv replay` of a certificate of format 2 uses them.

Each entry names its `StrictTV3` theorem for each profile (`strictTheorems`,
`RjLLVM.Refinement.StrictExamples`) and the source and target constants those theorems are about.
A profile without a theorem gives UNKNOWN with an open obligation; every entry has the three
profiles (`checked-async` from PR 06, `RjLLVM.Refinement.AsyncExamples`). The fields `certModule`, `theoremName`, `sourceConst` and
`targetConst` name the hand-written certificate: `rjtv replay` uses them for a certificate of
format 1 (made before `StrictTV3`).

`contract` is the canonical contract of the theorem. `prove` accepts a user contract only if it is
equal to this one after JSON normalization. The files `contracts/*.json` are copies of these
texts for the user; `scripts/test_rjtv.sh` checks that they agree.
-/

namespace RjLLVMCli

structure Entry where
  /-- The kernel symbol name. -/
  kernel : String
  /-- The Lean module that holds the top theorem. -/
  certModule : String
  /-- The top theorem: the kernel certificate. -/
  theoremName : String
  /-- The level of the top theorem. -/
  level : Level
  /-- The `String` constant that holds the source text the theorem is about. -/
  sourceConst : String
  /-- The `ByteArray` constant that holds the code object the theorem is about. -/
  targetConst : String
  /-- The source file the constants were made from, relative to the repository root. -/
  fixtureSource : String
  /-- The code object the constants were made from, relative to the repository root. -/
  fixtureTarget : String
  /-- The user copy of the canonical contract, relative to the repository root. -/
  contractFile : String
  /-- The canonical contract (JSON text). -/
  contract : String
  /-- The module of the `StrictTV3` theorems. -/
  strictModule : String := "RjLLVM.Refinement.StrictExamples"
  /-- The `StrictTV3` theorem of each profile that has one. -/
  strictTheorems : List (Profile × String) := []
  /-- The `String` constant of the source text of the `StrictTV3` theorems. -/
  strictSourceConst : String := ""
  /-- The `ByteArray` constant of the code object of the `StrictTV3` theorems. -/
  strictTargetConst : String := ""
  /-- The module of the `StrictAsm` theorems (the assembly path). -/
  asmModule : String := "RjLLVM.Refinement.AsmExamples"
  /-- The `StrictAsm` theorem of each profile that has one. -/
  asmTheorems : List (Profile × String) := []
  /-- The `Array (BitVec 32)` constant of the instruction words of the `StrictAsm` theorems. -/
  asmCodeConst : String := ""

def fillContract : String := r#"{
  "kernel": "fill_i32",
  "device": { "arch": "gfx1250", "model": "mi455x", "wave_size": 32 },
  "grid": [32, 1, 1],
  "workgroup": [32, 1, 1],
  "args": [
    { "name": "out", "kind": "global_buffer", "access": "write", "size_bytes": 128,
      "align": 4, "non_null": true, "no_overlap": ["code_object", "kernarg"],
      "initial_contents": "arbitrary" },
    { "name": "value", "kind": "scalar", "type": "i32", "value": "arbitrary" }
  ],
  "pairwise_disjoint": ["out"],
  "no_concurrent_writers": true,
  "no_volatile_atomic_barrier_lds": true
}"#

def add3Contract : String := r#"{
  "kernel": "add3_i32",
  "device": { "arch": "gfx1250", "model": "mi455x", "wave_size": 32 },
  "grid": [32, 1, 1],
  "workgroup": [32, 1, 1],
  "args": [
    { "name": "d", "kind": "global_buffer", "access": "write", "size_bytes": 128,
      "align": 4, "non_null": true, "no_overlap": ["code_object", "kernarg"],
      "initial_contents": "arbitrary" },
    { "name": "a", "kind": "global_buffer", "access": "read", "size_bytes": 128,
      "align": 4, "non_null": true, "no_overlap": ["code_object", "kernarg"],
      "initial_contents": "arbitrary" },
    { "name": "b", "kind": "global_buffer", "access": "read", "size_bytes": 128,
      "align": 4, "non_null": true, "no_overlap": ["code_object", "kernarg"],
      "initial_contents": "arbitrary" },
    { "name": "c", "kind": "global_buffer", "access": "read", "size_bytes": 128,
      "align": 4, "non_null": true, "no_overlap": ["code_object", "kernarg"],
      "initial_contents": "arbitrary" }
  ],
  "pairwise_disjoint": ["d", "a", "b", "c"],
  "no_concurrent_writers": true,
  "no_volatile_atomic_barrier_lds": true
}"#

def registry : List Entry := [
  { kernel := "fill_i32"
    certModule := "RjLLVM.Certificates.Fill"
    theoremName := "RjLLVM.Certificates.Fill.fill_i32_translation_valid"
    level := .tv3
    sourceConst := "RjLLVM.LLVM.Fill.fillSrc"
    targetConst := "RjLLVM.Fill.fillHsaco"
    fixtureSource := "fixtures/fill_i32/input.ll"
    fixtureTarget := "fixtures/fill_i32/kernel.hsaco"
    contractFile := "contracts/fill32.json"
    contract := fillContract
    strictTheorems := [(.legacySync, "RjLLVM.Strict.Examples.FillI32.legacy"),
      (.checkedSync, "RjLLVM.Strict.Examples.FillI32.sync"),
      (.checkedAsync, "RjLLVM.Strict.Examples.FillI32.async")]
    strictSourceConst := "RjLLVM.Gen.Source.Examples.fill_i32_src"
    strictTargetConst := "RjLLVM.Gen.Kernels.FillI32.hsaco"
    asmTheorems := [(.checkedSync, "RjLLVM.Strict.AsmExamples.FillI32.sync"),
      (.checkedAsync, "RjLLVM.Strict.AsmExamples.FillI32.async")]
    asmCodeConst := "RjLLVM.Strict.AsmExamples.FillI32.code" },
  { kernel := "add3_i32"
    certModule := "RjLLVM.Certificates.Add3Kernel"
    theoremName := "RjLLVM.Certificates.Add3Kernel.add3_i32_translation_valid"
    level := .tv3
    sourceConst := "RjLLVM.LLVM.Add3K.add3Src"
    targetConst := "RjLLVM.Add3Kernel.add3Hsaco"
    fixtureSource := "fixtures/add3_i32/input.ll"
    fixtureTarget := "fixtures/add3_i32/kernel.hsaco"
    contractFile := "contracts/add3_32.json"
    contract := add3Contract
    strictTheorems := [(.legacySync, "RjLLVM.Strict.Examples.Add3I32.legacy"),
      (.checkedSync, "RjLLVM.Strict.Examples.Add3I32.sync"),
      (.checkedAsync, "RjLLVM.Strict.Examples.Add3I32.async")]
    strictSourceConst := "RjLLVM.Gen.Source.Examples.add3_i32_src"
    strictTargetConst := "RjLLVM.Gen.Kernels.Add3I32.hsaco"
    asmTheorems := [(.checkedSync, "RjLLVM.Strict.AsmExamples.Add3I32.sync"),
      (.checkedAsync, "RjLLVM.Strict.AsmExamples.Add3I32.async")]
    asmCodeConst := "RjLLVM.Strict.AsmExamples.Add3I32.code" },
  -- The same kernel compiled with `llc -O0`: the same source text and contract.
  { kernel := "add3_i32"
    certModule := "RjLLVM.Certificates.Add3KernelO0"
    theoremName := "RjLLVM.Certificates.Add3KernelO0.add3_i32_O0_translation_valid"
    level := .tv3
    sourceConst := "RjLLVM.LLVM.Add3K.add3Src"
    targetConst := "RjLLVM.Add3KernelO0.add3Hsaco"
    fixtureSource := "fixtures/add3_i32_O0/input.ll"
    fixtureTarget := "fixtures/add3_i32_O0/kernel.hsaco"
    contractFile := "contracts/add3_32.json"
    contract := add3Contract
    strictTheorems := [(.legacySync, "RjLLVM.Strict.Examples.Add3I32O0.legacy"),
      (.checkedSync, "RjLLVM.Strict.Examples.Add3I32O0.sync"),
      (.checkedAsync, "RjLLVM.Strict.Examples.Add3I32O0.async")]
    strictSourceConst := "RjLLVM.Gen.Source.Examples.add3_i32_src"
    strictTargetConst := "RjLLVM.Gen.Kernels.Add3I32O0.hsaco"
    asmTheorems := [(.checkedSync, "RjLLVM.Strict.AsmExamples.Add3I32O0.sync"),
      (.checkedAsync, "RjLLVM.Strict.AsmExamples.Add3I32O0.async")]
    asmCodeConst := "RjLLVM.Strict.AsmExamples.Add3I32O0.code" }
]

/-- The `StrictTV3` theorem of the entry for profile `p`. -/
def Entry.strictTheorem? (e : Entry) (p : Profile) : Option String :=
  (e.strictTheorems.find? (·.1 == p)).map (·.2)

/-- The `StrictAsm` theorem of the entry for profile `p`. -/
def Entry.asmTheorem? (e : Entry) (p : Profile) : Option String :=
  (e.asmTheorems.find? (·.1 == p)).map (·.2)

/-- The first entry of the kernel. -/
def lookup? (kernel : String) : Option Entry :=
  registry.find? (·.kernel == kernel)

/-- All entries of the kernel, in registry order. -/
def lookupAll (kernel : String) : List Entry :=
  registry.filter (·.kernel == kernel)

end RjLLVMCli
