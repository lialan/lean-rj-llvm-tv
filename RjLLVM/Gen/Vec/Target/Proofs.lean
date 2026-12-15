-- SPDX-License-Identifier: MIT
import RjLLVM.Gen.Vec.Target.Log
import RjLLVM.Gen.Vec.Target.Examples
import RjLLVM.Gen.Vec.EntrySat

/-!
# The vector class, target side: the target obligation of the bodies of llvm/llvm-project#252830

For the bodies that `vTgtAnalyze` accepts (`RjLLVM.Gen.Vec.Target.Examples`): the base and head
bodies of `t_max_i16_v_test_imax_sge_v3i16`, and the base and head bodies of the adapted
`t_cvt_f32_ubyte_load_v7i8_to_v7f32` (the store at `out + 32 * tid`), the target obligation
`VTgtOk` for the layout of the reference contract (`maxC`, `cvtC`), from one `vtgt_body` (the step
facts) and one `decide +kernel` (`footOk`) each, and the access log for that contract. The racy
bodies of the PR are not accepted (`Examples`), so they have no obligation.
-/

namespace RjLLVM.Gen.Vec.Target.Proofs

open RjLLVM.Gen.Vec RjLLVM.Gen.Vec.Examples RjLLVM.Gen.Vec.Target.Examples

theorem maxBase_ok :
    ∃ sp, vTgtAnalyze maxPs maxBase = some sp ∧ VTgtOk (ewText maxBase) maxPs maxC.buf sp.stores :=
  vTgtOk_of_check (by vtgt_body) (by decide +kernel)

theorem maxHead_ok :
    ∃ sp, vTgtAnalyze maxPs maxHead = some sp ∧ VTgtOk (ewText maxHead) maxPs maxC.buf sp.stores :=
  vTgtOk_of_check (by vtgt_body) (by decide +kernel)

theorem cvtBase_ok :
    ∃ sp, vTgtAnalyze cvtPs cvtBase = some sp ∧ VTgtOk (ewText cvtBase) cvtPs cvtC.buf sp.stores :=
  vTgtOk_of_check (by vtgt_body) (by decide +kernel)

theorem cvtHead_ok :
    ∃ sp, vTgtAnalyze cvtPs cvtHead = some sp ∧ VTgtOk (ewText cvtHead) cvtPs cvtC.buf sp.stores :=
  vTgtOk_of_check (by vtgt_body) (by decide +kernel)

/-- The parameters of the reference contracts are those of the bodies. -/
example : maxC.params = maxPs := by decide +kernel
example : cvtC.params = cvtPs := by decide +kernel

end RjLLVM.Gen.Vec.Target.Proofs
