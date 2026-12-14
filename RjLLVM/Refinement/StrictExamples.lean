-- SPDX-License-Identifier: MIT
import RjLLVM.Refinement.StrictTV3
import RjLLVM.Refinement.Examples
import RjLLVM.Refinement.AsyncExamples

/-!
# The `StrictTV3` theorems of the registry (PR 07)

The registry of `rjtv` (`RjLLVMCli.Registry`) has three entries: `fill_i32`, `add3_i32` at
`llc -O3` and `add3_i32` at `llc -O0`. Each entry issues the theorems of this module, one per
profile; `Cert.lean` states their type with the user's bytes. The source texts are
`RjLLVM.Gen.Source.Examples.*_src` (the fixtures' `input.ll`, byte for byte, without
`amdgpu-no-workitem-id-x`; `scripts/sync_src_texts.py` checks them), the code objects are
`RjLLVM.Gen.Kernels.*.hsaco`. The `-O0` and the `-O3` theorems share the source text and the
contract and are proved separately, each for its own code object bytes.

The `checkedSync` and `checkedAsync` theorems check the module (`moduleOkB` by evaluation,
`moduleDef` by `kernel_rfl`) on the parsed module `*_top`. The `checkedAsync` theorems take the
`EWCheckedAsync` instances of PR 06 (`RjLLVM.Refinement.Async.Examples.*.checked_async`, body
program `Target.Examples.*.result.prog`, `k0 = 4`).

The hand-written certificates (`RjLLVM.Certificates.*`) are about the same bytes
(`RjLLVM.Refinement.TV3.Examples`: `src_eq`, `hsaco_eq`, `body_eq`).
-/

set_option maxRecDepth 100000

namespace RjLLVM.Strict.Examples

open RjLLVM.Gen RjLLVM.Gen.Target RjLLVM.Gen.Source RjLLVM.Gen.Source.Examples

/-- The parsed module of `fill_i32_src` (the field `top` of
`ll_source% fill_i32_src "fill_i32"`). -/
def fill_i32_top : LeanNanoLlvm.AST.TopLevel := ll_top_of% fill_i32_src

/-- The parsed module of `add3_i32_src`. -/
def add3_i32_top : LeanNanoLlvm.AST.TopLevel := ll_top_of% add3_i32_src

/-! ## `fill_i32` -/

namespace FillI32

open RjLLVM.Refinement.TV3.Examples.FillI32 (F tgt facts src_ok)

/-- The contract descriptor of `contracts/fill32.json`. -/
def contract : ContractDesc :=
  { kernel := "fill_i32", args := [⟨.ptr, some .write⟩, ⟨.i32, none⟩] }

/-- **`fill_i32`, profile `legacy-sync`.** -/
theorem legacy : StrictTV3 ⟨fill_i32_src, fill_i32_def, fill_i32_dl, fill_i32_top⟩
    Kernels.FillI32.hsaco "fill_i32" contract .legacySync ModelVersion.current :=
  StrictTV3.legacy_of_checks src_ok (by decide +kernel) rfl F tgt facts
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

/-- **`fill_i32`, profile `checked-sync`.** -/
theorem sync : StrictTV3 ⟨fill_i32_src, fill_i32_def, fill_i32_dl, fill_i32_top⟩
    Kernels.FillI32.hsaco "fill_i32" contract .checkedSync ModelVersion.current :=
  StrictTV3.sync_of_checks src_ok (by decide +kernel) rfl (by decide +kernel) (by kernel_rfl) F
    tgt facts (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)


/-- **`fill_i32`, profile `checked-async`.** -/
theorem async : StrictTV3 ⟨fill_i32_src, fill_i32_def, fill_i32_dl, fill_i32_top⟩
    Kernels.FillI32.hsaco "fill_i32" contract .checkedAsync ModelVersion.current :=
  StrictTV3.async_of src_ok (by decide +kernel) rfl (by decide +kernel) (by kernel_rfl) F
    (SyncEvidence.of_checks src_ok F tgt facts (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
    RjLLVM.Refinement.TV3.Examples.FillI32.ewtv3 (by decide +kernel)
    (fun _ hF => RjLLVM.Refinement.Async.Examples.FillI32.checked_async hF)

end FillI32

/-! ## `add3_i32` at `-O3` -/

/-- The contract descriptor of `contracts/add3_32.json` (both `add3_i32` entries). -/
def add3Contract : ContractDesc :=
  { kernel := "add3_i32",
    args := [⟨.ptr, some .write⟩, ⟨.ptr, some .read⟩, ⟨.ptr, some .read⟩, ⟨.ptr, some .read⟩] }

namespace Add3I32

open RjLLVM.Refinement.TV3.Examples.Add3I32 (F tgt facts src_ok)

/-- **`add3_i32` (`-O3`), profile `legacy-sync`.** -/
theorem legacy : StrictTV3 ⟨add3_i32_src, add3_i32_def, add3_i32_dl, add3_i32_top⟩
    Kernels.Add3I32.hsaco "add3_i32" add3Contract .legacySync ModelVersion.current :=
  StrictTV3.legacy_of_checks src_ok (by decide +kernel) rfl F tgt facts
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

/-- **`add3_i32` (`-O3`), profile `checked-sync`.** -/
theorem sync : StrictTV3 ⟨add3_i32_src, add3_i32_def, add3_i32_dl, add3_i32_top⟩
    Kernels.Add3I32.hsaco "add3_i32" add3Contract .checkedSync ModelVersion.current :=
  StrictTV3.sync_of_checks src_ok (by decide +kernel) rfl (by decide +kernel) (by kernel_rfl) F
    tgt facts (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)


/-- **`add3_i32 (-O3)`, profile `checked-async`.** -/
theorem async : StrictTV3 ⟨add3_i32_src, add3_i32_def, add3_i32_dl, add3_i32_top⟩
    Kernels.Add3I32.hsaco "add3_i32" add3Contract .checkedAsync ModelVersion.current :=
  StrictTV3.async_of src_ok (by decide +kernel) rfl (by decide +kernel) (by kernel_rfl) F
    (SyncEvidence.of_checks src_ok F tgt facts (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
    RjLLVM.Refinement.TV3.Examples.Add3I32.ewtv3 (by decide +kernel)
    (fun _ hF => RjLLVM.Refinement.Async.Examples.Add3I32.checked_async hF)

end Add3I32

/-! ## `add3_i32` at `-O0` -/

namespace Add3I32O0

open RjLLVM.Refinement.TV3.Examples.Add3I32O0 (F tgt facts)
open RjLLVM.Refinement.TV3.Examples.Add3I32 (src_ok)

/-- **`add3_i32` (`-O0`), profile `legacy-sync`.** Its own code object bytes. -/
theorem legacy : StrictTV3 ⟨add3_i32_src, add3_i32_def, add3_i32_dl, add3_i32_top⟩
    Kernels.Add3I32O0.hsaco "add3_i32" add3Contract .legacySync ModelVersion.current :=
  StrictTV3.legacy_of_checks src_ok (by decide +kernel) rfl F tgt facts
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

/-- **`add3_i32` (`-O0`), profile `checked-sync`.** Its own code object bytes. -/
theorem sync : StrictTV3 ⟨add3_i32_src, add3_i32_def, add3_i32_dl, add3_i32_top⟩
    Kernels.Add3I32O0.hsaco "add3_i32" add3Contract .checkedSync ModelVersion.current :=
  StrictTV3.sync_of_checks src_ok (by decide +kernel) rfl (by decide +kernel) (by kernel_rfl) F
    tgt facts (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)


/-- **`add3_i32 (-O0)`, profile `checked-async`.** -/
theorem async : StrictTV3 ⟨add3_i32_src, add3_i32_def, add3_i32_dl, add3_i32_top⟩
    Kernels.Add3I32O0.hsaco "add3_i32" add3Contract .checkedAsync ModelVersion.current :=
  StrictTV3.async_of src_ok (by decide +kernel) rfl (by decide +kernel) (by kernel_rfl) F
    (SyncEvidence.of_checks src_ok F tgt facts (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
    RjLLVM.Refinement.TV3.Examples.Add3I32O0.ewtv3 (by decide +kernel)
    (fun _ hF => RjLLVM.Refinement.Async.Examples.Add3I32O0.checked_async hF)

end Add3I32O0

end RjLLVM.Strict.Examples
