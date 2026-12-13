-- SPDX-License-Identifier: MIT
import RjLLVM.Refinement.CheckedSync
import RjLLVM.Gen.Source.Examples
import RjLLVM.Gen.Target.Examples
import RjLLVM.Gen.Kernels.FillI32.Launch
import RjLLVM.Gen.Kernels.Add3I32.Launch
import RjLLVM.Gen.Kernels.Add3I32O0.Launch
import RjLLVM.Certificates.Fill
import RjLLVM.Certificates.Add3Kernel
import RjLLVM.Certificates.Add3KernelO0

/-!
# Checked-sync for the three hand-written certificates (PR 04)

The hand-written certificates `RjLLVM.Certificates.Fill.fill_i32_translation_valid`,
`RjLLVM.Certificates.Add3Kernel.add3_i32_translation_valid` and
`RjLLVM.Certificates.Add3KernelO0.add3_i32_O0_translation_valid` bind the source texts `fillSrc`
and `add3Src` and the code objects `fillHsaco`, `add3Hsaco` (`-O3`) and the `-O0` `add3Hsaco`.
Their statements are not changed. This module shows that the same three (source bytes, code
object bytes, entry) are instances of the generated class, and gives each the checked-sync
statement `EWCheckedSync`:

* the source: `RjLLVM.Gen.Source.Examples.fill_i32_def` (`add3_i32_def`) is elaborated from
  `fill_i32_src` (`add3_i32_src`), which is the text `fillSrc` (`add3Src`) of the hand-written
  certificate (`fill_src_eq`, `add3_src_eq`); the `-O0` and `-O3` certificates share the source
  text;
* the code object: the generated parse facts `RjLLVM.Gen.Kernels.*.facts` are about the bytes
  `RjLLVM.Gen.Kernels.*.hsaco`, which are the hand-written certificate's bytes (`fill_hsaco_eq`,
  `add3_hsaco_eq`, `add3O0_hsaco_eq`), with the same entry name;
* the target: the bodies are the bodies of the hand proofs (`RjLLVM.Gen.Target.Examples`,
  `fill_body_eq`, `add3_body_eq`, `add3O0_body_eq`), with their analysis and facts.

Each `*_checked_sync` takes the hypothesis bundle of PR 03 (`SourceFidelity`) for its source and
nothing else. `*_ewtv3` is the `EWTV3` instance.
-/

set_option maxRecDepth 100000

namespace RjLLVM.Refinement.TV3.Examples

open RjLLVM.Gen RjLLVM.Gen.Target RjLLVM.Gen.Source RjLLVM.Gen.Source.Examples

/-! ## `fill_i32` -/

namespace FillI32

/-- The parse facts of the code object. -/
def F : ObjFacts Kernels.FillI32.hsaco Kernels.FillI32.kernelName fill_i32_spec.params
    Kernels.FillI32.body :=
  Kernels.FillI32.facts

theorem tgt : tgtAnalyze fill_i32_spec.params Kernels.FillI32.body =
    some Target.Examples.FillI32.result := Target.Examples.FillI32.tgt

theorem facts : ∀ b, BodyFacts b Kernels.FillI32.body 0 Target.Examples.FillI32.result.prog :=
  Target.Examples.FillI32.facts

theorem src_ok : srcAnalyze fill_i32_def fill_i32_dl = some fill_i32_spec := rfl

/-- The `EWTV3` instance. -/
theorem ewtv3 : EWTV3 fill_i32_def fill_i32_dl Kernels.FillI32.hsaco Kernels.FillI32.kernelName
    fill_i32_spec F :=
  ew_tv3 src_ok F (ew_kernel tgt facts) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- **Checked-sync for `fill_i32`.** -/
theorem checked_sync {Full : Beh EWIn (Result Obs)}
    (hF : SourceFidelity (ewC fill_i32_spec) (ewSrc fill_i32_def fill_i32_dl fill_i32_spec F).beh
      Full) :
    EWCheckedSync fill_i32_def fill_i32_dl Kernels.FillI32.hsaco Kernels.FillI32.kernelName
      fill_i32_spec F Full :=
  ew_checked_sync src_ok F tgt facts (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hF

/-- The source text is the hand-written certificate's. -/
theorem src_eq : fill_i32_src = RjLLVM.LLVM.Fill.fillSrc := by decide +kernel

/-- The code object bytes are the hand-written certificate's. -/
theorem hsaco_eq : Kernels.FillI32.hsaco = RjLLVM.Fill.fillHsaco := by
  apply ByteArray.ext
  kernel_rfl

theorem name_eq : Kernels.FillI32.kernelName = "fill_i32" := rfl

/-- The body is the hand proof's. -/
theorem body_eq : Kernels.FillI32.body = RjLLVM.Fill.bodyCode := by decide +kernel

end FillI32

/-! ## `add3_i32` (`-O3`) -/

namespace Add3I32

/-- The parse facts of the code object. -/
def F : ObjFacts Kernels.Add3I32.hsaco Kernels.Add3I32.kernelName add3_i32_spec.params
    Kernels.Add3I32.body :=
  Kernels.Add3I32.facts

theorem tgt : tgtAnalyze add3_i32_spec.params Kernels.Add3I32.body =
    some Target.Examples.Add3I32.result := Target.Examples.Add3I32.tgt

theorem facts : ∀ b, BodyFacts b Kernels.Add3I32.body 0 Target.Examples.Add3I32.result.prog :=
  Target.Examples.Add3I32.facts

theorem src_ok : srcAnalyze add3_i32_def add3_i32_dl = some add3_i32_spec := rfl

/-- The `EWTV3` instance. -/
theorem ewtv3 : EWTV3 add3_i32_def add3_i32_dl Kernels.Add3I32.hsaco Kernels.Add3I32.kernelName
    add3_i32_spec F :=
  ew_tv3 src_ok F (ew_kernel tgt facts) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- **Checked-sync for `add3_i32` (`-O3`).** -/
theorem checked_sync {Full : Beh EWIn (Result Obs)}
    (hF : SourceFidelity (ewC add3_i32_spec) (ewSrc add3_i32_def add3_i32_dl add3_i32_spec F).beh
      Full) :
    EWCheckedSync add3_i32_def add3_i32_dl Kernels.Add3I32.hsaco Kernels.Add3I32.kernelName
      add3_i32_spec F Full :=
  ew_checked_sync src_ok F tgt facts (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hF

/-- The source text is the hand-written certificate's. -/
theorem src_eq : add3_i32_src = RjLLVM.LLVM.Add3K.add3Src := by decide +kernel

/-- The code object bytes are the hand-written certificate's. -/
theorem hsaco_eq : Kernels.Add3I32.hsaco = RjLLVM.Add3Kernel.add3Hsaco := by
  apply ByteArray.ext
  kernel_rfl

theorem name_eq : Kernels.Add3I32.kernelName = "add3_i32" := rfl

/-- The body is the hand proof's. -/
theorem body_eq : Kernels.Add3I32.body = RjLLVM.Add3Kernel.bodyCode := by decide +kernel

end Add3I32

/-! ## `add3_i32` at `-O0` -/

namespace Add3I32O0

/-- The parse facts of the code object. -/
def F : ObjFacts Kernels.Add3I32O0.hsaco Kernels.Add3I32O0.kernelName add3_i32_spec.params
    Kernels.Add3I32O0.body :=
  Kernels.Add3I32O0.facts

theorem tgt : tgtAnalyze add3_i32_spec.params Kernels.Add3I32O0.body =
    some Target.Examples.Add3I32O0.result := Target.Examples.Add3I32O0.tgt

theorem facts :
    ∀ b, BodyFacts b Kernels.Add3I32O0.body 0 Target.Examples.Add3I32O0.result.prog :=
  Target.Examples.Add3I32O0.facts

/-- The `EWTV3` instance. -/
theorem ewtv3 : EWTV3 add3_i32_def add3_i32_dl Kernels.Add3I32O0.hsaco
    Kernels.Add3I32O0.kernelName add3_i32_spec F :=
  ew_tv3 Add3I32.src_ok F (ew_kernel tgt facts) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- **Checked-sync for `add3_i32` at `-O0`.** -/
theorem checked_sync {Full : Beh EWIn (Result Obs)}
    (hF : SourceFidelity (ewC add3_i32_spec) (ewSrc add3_i32_def add3_i32_dl add3_i32_spec F).beh
      Full) :
    EWCheckedSync add3_i32_def add3_i32_dl Kernels.Add3I32O0.hsaco Kernels.Add3I32O0.kernelName
      add3_i32_spec F Full :=
  ew_checked_sync Add3I32.src_ok F tgt facts (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hF

/-- The code object bytes are the hand-written certificate's. -/
theorem hsaco_eq : Kernels.Add3I32O0.hsaco = RjLLVM.Add3KernelO0.add3Hsaco := by
  apply ByteArray.ext
  kernel_rfl

theorem name_eq : Kernels.Add3I32O0.kernelName = "add3_i32" := rfl

/-- The body is the hand proof's. -/
theorem body_eq : Kernels.Add3I32O0.body = RjLLVM.Add3KernelO0.bodyCode := by decide +kernel

end Add3I32O0

end RjLLVM.Refinement.TV3.Examples
