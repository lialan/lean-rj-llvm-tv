-- SPDX-License-Identifier: MIT
import RjLLVM.Refinement.Async
import RjLLVM.Refinement.Examples

/-!
# Checked-async for the hand-written certificates (PR 06)

For `fill_i32`, `add3_i32` (`-O3`) and `add3_i32` (`-O0`), the code object bytes, the entry and
the source of `RjLLVM.Refinement.TV3.Examples` (PR 04) get the checked-async statement
`EWCheckedAsync`. The asynchronous machine runs on the body that `tgtAnalyze` reads from the
body words of the code object (`Target.Examples.*.result.prog`, with `BodyFacts`), at index
`k0 = 4` of the effect list of the kernel text `ewText body` (the prologue has four
instructions: `s_setreg_imm32_b32`, `s_mov_b64`, `v_nop`, `global_prefetch_b8`). The Boolean
check `asyncOkB` of the kernel text (the timing check `timingOk`, the body, the end, the prologue
and the decoded operations of the body) is decided by the kernel (`decide +kernel`).

Each `checked_async` takes the hypothesis bundle of PR 03 (`SourceFidelity`) for its source and
nothing else. The certificates (`RjLLVM.Strict.StrictTV3.async_of`) apply it to the projected
source and to the full module `ewFull fns decls … Lf`, whose `SourceFidelity` is proved
(`RjLLVM.Refinement.TV3.ewFull_fidelity`).
-/

set_option maxRecDepth 100000

namespace RjLLVM.Refinement.Async.Examples

open RjLLVM.Gen RjLLVM.Gen.Target RjLLVM.Gen.Source RjLLVM.Gen.Source.Examples
open RjLLVM.Refinement.TV3
open RjLLVM.Timing.Async

/-! ## `fill_i32` -/

namespace FillI32

open RjLLVM.Refinement.TV3.Examples.FillI32 (F)

/-- The Boolean check of the kernel text of `fill_i32`. -/
theorem async_ok :
    asyncOkB (ewText Kernels.FillI32.body) 4 Target.Examples.FillI32.result.prog = true := by
  decide +kernel

/-- **Checked-async for `fill_i32`.** -/
theorem checked_async {Full : Beh EWIn (Result TV3.Obs)}
    (hF : SourceFidelity (ewC fill_i32_spec) (ewSrc fill_i32_def fill_i32_dl fill_i32_spec F).beh
      Full) :
    EWCheckedAsync fill_i32_def fill_i32_dl Kernels.FillI32.hsaco Kernels.FillI32.kernelName
      fill_i32_spec F Full Target.Examples.FillI32.result.prog 4 :=
  ew_checked_async (TV3.Examples.FillI32.checked_sync hF) TV3.Examples.FillI32.ewtv3
    (by decide +kernel) TV3.Examples.FillI32.tgt TV3.Examples.FillI32.facts (by decide +kernel)
    (by decide +kernel) (by decide +kernel) async_ok

end FillI32

/-! ## `add3_i32` (`-O3`) -/

namespace Add3I32

open RjLLVM.Refinement.TV3.Examples.Add3I32 (F)

/-- The Boolean check of the kernel text of `add3_i32` (`-O3`). -/
theorem async_ok :
    asyncOkB (ewText Kernels.Add3I32.body) 4 Target.Examples.Add3I32.result.prog = true := by
  decide +kernel

/-- **Checked-async for `add3_i32` (`-O3`).** -/
theorem checked_async {Full : Beh EWIn (Result TV3.Obs)}
    (hF : SourceFidelity (ewC add3_i32_spec) (ewSrc add3_i32_def add3_i32_dl add3_i32_spec F).beh
      Full) :
    EWCheckedAsync add3_i32_def add3_i32_dl Kernels.Add3I32.hsaco Kernels.Add3I32.kernelName
      add3_i32_spec F Full Target.Examples.Add3I32.result.prog 4 :=
  ew_checked_async (TV3.Examples.Add3I32.checked_sync hF) TV3.Examples.Add3I32.ewtv3
    (by decide +kernel) TV3.Examples.Add3I32.tgt TV3.Examples.Add3I32.facts (by decide +kernel)
    (by decide +kernel) (by decide +kernel) async_ok

end Add3I32

/-! ## `add3_i32` at `-O0` -/

namespace Add3I32O0

open RjLLVM.Refinement.TV3.Examples.Add3I32O0 (F)

/-- The Boolean check of the kernel text of `add3_i32` (`-O0`). -/
theorem async_ok :
    asyncOkB (ewText Kernels.Add3I32O0.body) 4 Target.Examples.Add3I32O0.result.prog = true := by
  decide +kernel

/-- **Checked-async for `add3_i32` at `-O0`.** -/
theorem checked_async {Full : Beh EWIn (Result TV3.Obs)}
    (hF : SourceFidelity (ewC add3_i32_spec) (ewSrc add3_i32_def add3_i32_dl add3_i32_spec F).beh
      Full) :
    EWCheckedAsync add3_i32_def add3_i32_dl Kernels.Add3I32O0.hsaco Kernels.Add3I32O0.kernelName
      add3_i32_spec F Full Target.Examples.Add3I32O0.result.prog 4 :=
  ew_checked_async (TV3.Examples.Add3I32O0.checked_sync hF) TV3.Examples.Add3I32O0.ewtv3
    (by decide +kernel) TV3.Examples.Add3I32O0.tgt TV3.Examples.Add3I32O0.facts
    (by decide +kernel) (by decide +kernel) (by decide +kernel) async_ok

end Add3I32O0

end RjLLVM.Refinement.Async.Examples
