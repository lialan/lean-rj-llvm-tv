-- SPDX-License-Identifier: MIT
import RjLLVMCli.Verdict

/-!
# The kernel registry of `rjtv`

One entry for each kernel that has (or will have) a certificate module. An entry is data only:
the tool does not check here that the module or the constants exist. Lean checks that when it
elaborates the generated `Cert.lean`; a missing module or theorem gives `UNKNOWN`
(`openObligation`).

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
    contract := fillContract },
  { kernel := "add3_i32"
    certModule := "RjLLVM.Certificates.Add3Kernel"
    theoremName := "RjLLVM.Certificates.Add3Kernel.add3_i32_translation_valid"
    level := .tv3
    sourceConst := "RjLLVM.LLVM.Add3K.add3Src"
    targetConst := "RjLLVM.Add3Kernel.add3Hsaco"
    fixtureSource := "fixtures/add3_i32/input.ll"
    fixtureTarget := "fixtures/add3_i32/kernel.hsaco"
    contractFile := "contracts/add3_32.json"
    contract := add3Contract }
]

def lookup? (kernel : String) : Option Entry :=
  registry.find? (·.kernel == kernel)

end RjLLVMCli
