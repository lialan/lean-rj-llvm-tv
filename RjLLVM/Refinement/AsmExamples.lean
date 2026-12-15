-- SPDX-License-Identifier: MIT
import RjLLVM.Refinement.StrictAsm
import RjLLVM.Gen.Source.Examples
import RjLLVM.Gen.Target.Examples

/-!
# The `StrictAsm` theorems of the registry

The registry of `rjtv` (`RjLLVMCli.Registry`) has three entries: `fill_i32`, `add3_i32` at
`llc -O3` and `add3_i32` at `llc -O0`. On the assembly path each entry issues the theorems of
this module, one per profile; `Cert.lean` states their type with the user's source text and
instruction words. The source texts are `RjLLVM.Gen.Source.Examples.*_src` (the fixtures'
`input.ll`, byte for byte). The instruction words `*.code` are the words of the kernel symbol of
the fixture (`kernel.s` assembled by the pinned `llvm-mc`, or the `.text` of `kernel.hsaco`): the
common prologue, the body `RjLLVM.Gen.Target.Examples.*.body` and `s_endpgm`. No ELF file is in
the proof. The `checkedSync` and `checkedAsync` theorems check the module (`moduleOkB` by
evaluation, `moduleDef` by `kernel_rfl`) on the parsed module `*_top` (`ll_top_of%`).

The ELF theorems of the same kernels (`RjLLVM.Refinement.StrictExamples`, `StrictTV3`) are in
the frozen library `RjLLVMElf`.
-/

set_option maxRecDepth 100000

namespace RjLLVM.Strict.AsmExamples

open RjLLVM.Gen RjLLVM.Gen.Target RjLLVM.Gen.Source RjLLVM.Gen.Source.Examples

/-- The parsed module of `fill_i32_src` (the field `top` of
`ll_source% fill_i32_src "fill_i32"`). -/
def fill_i32_top : LeanNanoLlvm.AST.TopLevel := ll_top_of% fill_i32_src

/-- The parsed module of `add3_i32_src`. -/
def add3_i32_top : LeanNanoLlvm.AST.TopLevel := ll_top_of% add3_i32_src

/-! ## `fill_i32` -/

namespace FillI32

/-- The instruction words of `fill_i32` (`fixtures/fill_i32`). -/
def code : Array (BitVec 32) := #[
    0xB9800641#32, 0x00000001#32, 0xBEC00180#32, 0x7E000000#32, 0xEE174040#32, 0x00040000#32,
    0x00000000#32, 0xF410A000#32, 0xF8000000#32, 0xBFC70000#32, 0x7E020202#32, 0xEE068000#32,
    0x00810000#32, 0x00000000#32, 0xBFB00000#32]

/-- The contract descriptor of `contracts/fill32.json`. -/
def contract : ContractDesc :=
  { kernel := "fill_i32", args := [⟨.ptr, some .write⟩, ⟨.i32, none⟩] }

theorem src_ok : srcAnalyze fill_i32_def fill_i32_dl = some fill_i32_spec := rfl

theorem tgt : tgtAnalyze fill_i32_spec.params Target.Examples.FillI32.body =
    some Target.Examples.FillI32.result := Target.Examples.FillI32.tgt

/-- **`fill_i32`, profile `checked-sync`, assembly path.** -/
theorem sync : StrictAsm ⟨fill_i32_src, fill_i32_def, fill_i32_dl, fill_i32_top⟩
    code "fill_i32" contract .checkedSync ModelVersion.current :=
  StrictAsm.sync_of_checks src_ok (by decide +kernel) rfl (by decide +kernel)
    (by kernel_rfl) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) tgt Target.Examples.FillI32.facts (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

/-- **`fill_i32`, profile `checked-async`, assembly path.** -/
theorem async : StrictAsm ⟨fill_i32_src, fill_i32_def, fill_i32_dl, fill_i32_top⟩
    code "fill_i32" contract .checkedAsync ModelVersion.current :=
  StrictAsm.async_of_checks src_ok (by decide +kernel) rfl (by decide +kernel)
    (by kernel_rfl) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) tgt Target.Examples.FillI32.facts (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (k0 := 4)
    (by decide +kernel)

end FillI32

/-- The contract descriptor of `contracts/add3_32.json` (both `add3_i32` entries). -/
def add3Contract : ContractDesc :=
  { kernel := "add3_i32",
    args := [⟨.ptr, some .write⟩, ⟨.ptr, some .read⟩, ⟨.ptr, some .read⟩, ⟨.ptr, some .read⟩] }

theorem add3_src_ok : srcAnalyze add3_i32_def add3_i32_dl = some add3_i32_spec := rfl

/-! ## `add3_i32` at `-O3` -/

namespace Add3I32

/-- The instruction words of `add3_i32` at `-O3` (`fixtures/add3_i32`). -/
def code : Array (BitVec 32) := #[
    0xB9800641#32, 0x00000001#32, 0xBEC00180#32, 0x7E000000#32, 0xEE174040#32, 0x00040000#32,
    0x00000000#32, 0xF4106100#32, 0xF8000000#32, 0xBFC70000#32, 0xBF850002#32, 0xEE050006#32,
    0x00010001#32, 0x00000000#32, 0xEE050008#32, 0x00010002#32, 0x00000000#32, 0xEE05000A#32,
    0x00010003#32, 0x00000000#32, 0xBFC00000#32, 0xD6550001#32, 0x040E0302#32, 0xEE068004#32,
    0x00810000#32, 0x00000000#32, 0xBFB00000#32]

theorem tgt : tgtAnalyze add3_i32_spec.params Target.Examples.Add3I32.body =
    some Target.Examples.Add3I32.result := Target.Examples.Add3I32.tgt

/-- **`add3_i32` (`-O3`), profile `checked-sync`, assembly path.** -/
theorem sync : StrictAsm ⟨add3_i32_src, add3_i32_def, add3_i32_dl, add3_i32_top⟩
    code "add3_i32" add3Contract .checkedSync ModelVersion.current :=
  StrictAsm.sync_of_checks add3_src_ok (by decide +kernel) rfl (by decide +kernel)
    (by kernel_rfl) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) tgt Target.Examples.Add3I32.facts (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel)

/-- **`add3_i32` (`-O3`), profile `checked-async`, assembly path.** -/
theorem async : StrictAsm ⟨add3_i32_src, add3_i32_def, add3_i32_dl, add3_i32_top⟩
    code "add3_i32" add3Contract .checkedAsync ModelVersion.current :=
  StrictAsm.async_of_checks add3_src_ok (by decide +kernel) rfl (by decide +kernel)
    (by kernel_rfl) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) tgt Target.Examples.Add3I32.facts (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel) (k0 := 4) (by decide +kernel)

end Add3I32

/-! ## `add3_i32` at `-O0` -/

namespace Add3I32O0

/-- The instruction words of `add3_i32` at `-O0` (`fixtures/add3_i32_O0`). -/
def code : Array (BitVec 32) := #[
    0xB9800641#32, 0x00000001#32, 0xBEC00180#32, 0x7E000000#32, 0xEE174040#32, 0x00040000#32,
    0x00000000#32, 0xBE820100#32, 0xF4102001#32, 0xF8000000#32, 0xBFC70000#32, 0xF4102001#32,
    0xF8000008#32, 0xBFC70000#32, 0xF4102001#32, 0xF8000010#32, 0xBFC70000#32, 0xF4102001#32,
    0xF8000018#32, 0xBFC70000#32, 0xF4102001#32, 0xF8000000#32, 0xF4102181#32, 0xF8000008#32,
    0xF4102101#32, 0xF8000010#32, 0xBFC50000#32, 0xF4102081#32, 0xF8000018#32, 0xBFC70000#32,
    0xEE050006#32, 0x00010002#32, 0x00000000#32, 0xEE050004#32, 0x00010001#32, 0x00000000#32,
    0xEE050002#32, 0x00010003#32, 0x00000000#32, 0xBFC00000#32, 0xD6550001#32, 0x040E0501#32,
    0xEE068000#32, 0x00810000#32, 0x00000000#32, 0xBFB00000#32]

theorem tgt : tgtAnalyze add3_i32_spec.params Target.Examples.Add3I32O0.body =
    some Target.Examples.Add3I32O0.result := Target.Examples.Add3I32O0.tgt

/-- **`add3_i32` (`-O0`), profile `checked-sync`, assembly path.** -/
theorem sync : StrictAsm ⟨add3_i32_src, add3_i32_def, add3_i32_dl, add3_i32_top⟩
    code "add3_i32" add3Contract .checkedSync ModelVersion.current :=
  StrictAsm.sync_of_checks add3_src_ok (by decide +kernel) rfl (by decide +kernel)
    (by kernel_rfl) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) tgt Target.Examples.Add3I32O0.facts
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

/-- **`add3_i32` (`-O0`), profile `checked-async`, assembly path.** -/
theorem async : StrictAsm ⟨add3_i32_src, add3_i32_def, add3_i32_dl, add3_i32_top⟩
    code "add3_i32" add3Contract .checkedAsync ModelVersion.current :=
  StrictAsm.async_of_checks add3_src_ok (by decide +kernel) rfl (by decide +kernel)
    (by kernel_rfl) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) tgt Target.Examples.Add3I32O0.facts
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (k0 := 4) (by decide +kernel)

end Add3I32O0

end RjLLVM.Strict.AsmExamples
