-- SPDX-License-Identifier: MIT
import RjLLVM.Refinement.StrictExamples

/-!
# Regressions of the certificate type `StrictTV3` (PR 07)

* The registry theorems have the `StrictTV3` type of their bytes and profile
  (`fill_types`, …); the `-O0` and `-O3` theorems are about different code objects
  (`add3_O0_O3_bytes_differ`).
* A certificate is about the model of the library: a type with another model has no proof
  (`no_other_model`).
* A type of the claim of PR 07 has no proof (`no_old_claim`); the claim version is pinned
  (`claim_version`). The module check of `fill_i32` holds (`fill_module`).
* The contract descriptor is bound to the source: `fill_i32` with a `read` buffer instead of the
  canonical `write` buffer has no proof, in any profile (`fill_wrong_access`).
* `ll_source%` gives the same source as the library constants (`ll_source_fill`); it rejects a
  source that the gate rejects (the file `input.raw.ll`; checked by `scripts/test_rjtv.sh`,
  because the failure is an elaboration error).
-/

set_option maxRecDepth 100000

namespace RjLLVMTest.StrictTV3

open RjLLVM.Gen RjLLVM.Gen.Source RjLLVM.Gen.Source.Examples RjLLVM.Strict

example : StrictTV3 ⟨fill_i32_src, fill_i32_def, fill_i32_dl, Examples.fill_i32_top⟩
    Kernels.FillI32.hsaco "fill_i32"
    Examples.FillI32.contract .checkedSync ModelVersion.current :=
  Examples.FillI32.sync

example : StrictTV3 ⟨add3_i32_src, add3_i32_def, add3_i32_dl, Examples.add3_i32_top⟩
    Kernels.Add3I32O0.hsaco "add3_i32"
    Examples.add3Contract .checkedAsync ModelVersion.current :=
  Examples.Add3I32O0.async

/-- The `-O0` and the `-O3` theorems are about different code objects. -/
theorem add3_O0_O3_bytes_differ : Kernels.Add3I32.hsaco ≠ Kernels.Add3I32O0.hsaco := by
  intro h
  have : Kernels.Add3I32.hsaco.size = Kernels.Add3I32O0.hsaco.size := by rw [h]
  revert this
  decide +kernel

/-- A certificate type with a model other than the library's has no proof. -/
theorem no_other_model {src : Source} {B : ByteArray} {e : String} {c : ContractDesc}
    {p : Profile} :
    ¬ StrictTV3 src B e c p { ModelVersion.current with timingTable := "another table" } := by
  intro h
  have := congrArg ModelVersion.timingTable h.model_current
  revert this
  decide +kernel

/-- The claim version of this checkout (`RjLLVM.Strict.claimVersion`): 2, the claim with the
full module `ewFull`, the module check `ModuleEnv` and the access log. -/
theorem claim_version : ModelVersion.current.claim = 2 := rfl

/-- A certificate type of the claim of PR 07 (version 1, with the hypothesis `fidelity`) has no
proof. -/
theorem no_old_claim {src : Source} {B : ByteArray} {e : String} {c : ContractDesc}
    {p : Profile} : ¬ StrictTV3 src B e c p { ModelVersion.current with claim := 1 } := by
  intro h
  have := congrArg ModelVersion.claim h.model_current
  revert this
  decide +kernel

/-- The module check of `fill_i32`: `initModuleExec` of the parsed module gives tables that pass
`envOk`, no inaccessible object, and the definition of `@fill_i32` is `fill_i32_def`. -/
theorem fill_module : ModuleEnv ⟨fill_i32_src, fill_i32_def, fill_i32_dl, Examples.fill_i32_top⟩
    "fill_i32" :=
  ModuleEnv.of_checks (by decide +kernel) (by kernel_rfl)

/-- `fill_i32` with a `read` output buffer. -/
def wrongContract : ContractDesc :=
  { kernel := "fill_i32", args := [⟨.ptr, some .read⟩, ⟨.i32, none⟩] }

theorem fill_accesses : srcAccesses fill_i32_def fill_i32_spec = some [⟨0, .write⟩] := by
  decide +kernel

/-- The contract descriptor is the canonical one of the source: a wrong permission has no
proof, in any profile. -/
theorem fill_wrong_access {B : ByteArray} {p : Profile} {m : ModelVersion} :
    ¬ StrictTV3 ⟨fill_i32_src, fill_i32_def, fill_i32_dl, Examples.fill_i32_top⟩ B "fill_i32"
      wrongContract p m := by
  have key : ∀ sp, ¬ Bound ⟨fill_i32_src, fill_i32_def, fill_i32_dl, Examples.fill_i32_top⟩
      "fill_i32" wrongContract sp := by
    rintro sp ⟨hs, accs, ha, hc⟩
    rw [RjLLVM.Refinement.TV3.Examples.FillI32.src_ok] at hs
    cases hs
    rw [fill_accesses] at ha
    cases ha
    revert hc
    decide +kernel
  rintro ⟨-, h⟩
  cases p <;> obtain ⟨sp, hb, -⟩ := h <;> exact key sp hb

/-- `ll_source%` elaborates the library's source. -/
theorem ll_source_fill :
    (ll_source% fill_i32_src "fill_i32") =
      ⟨fill_i32_src, fill_i32_def, fill_i32_dl, Examples.fill_i32_top⟩ := rfl

end RjLLVMTest.StrictTV3
