-- SPDX-License-Identifier: MIT
import RjLLVM.Refinement.StrictAsm
import RjLLVM.Gen.CFG.Examples

/-!
# `StrictAsm` theorems of the control-flow class

The `checkedSync` certificates of the assembly path for `ifelse_i32` (a divergent branch, a
`phi`) and `select_i32` (a `select`), from `StrictAsm.cf_sync_of_checks`: the source analysis
`cfSrcAnalyze`, the body analysis `cfTgtAnalyze` and its facts (`RjLLVM.Gen.CFG.Examples`), the
join `joinF`, the contract descriptor of `cfSrcAccesses`, the module checks. The words are
`ewText body` (the common prologue, the body, `s_endpgm`).
-/

set_option maxRecDepth 100000

namespace RjLLVM.Strict.ClassExamples

open RjLLVM.Gen RjLLVM.Gen.CFG RjLLVM.Gen.CFG.Examples

/-- The parsed module of `ifelse_i32_src`. -/
def ifelse_i32_top : LeanNanoLlvm.AST.TopLevel := ll_top_of% ifelse_i32_src

/-- The parsed module of `select_i32_src`. -/
def select_i32_top : LeanNanoLlvm.AST.TopLevel := ll_top_of% select_i32_src

/-- The contract of both kernels: `out` written, `a` and `b` read. -/
def contract (name : String) : ContractDesc :=
  { kernel := name, args := [⟨.ptr, some .write⟩, ⟨.ptr, some .read⟩, ⟨.ptr, some .read⟩] }

set_option maxHeartbeats 0 in
/-- **`ifelse_i32`, profile `checked-sync`, assembly path.** -/
theorem ifelse_sync : StrictAsm ⟨ifelse_i32_src, ifelse_i32_def, ifelse_i32_dl, ifelse_i32_top⟩
    (ewText IfElseI32.body) "ifelse_i32" (contract "ifelse_i32") .checkedSync
    ModelVersion.current :=
  StrictAsm.cf_sync_of_checks (sp := ifelse_i32_spec) (r := IfElseI32.result) (by decide +kernel)
    (by decide +kernel) rfl (by decide +kernel)
    (by kernel_rfl) rfl (by decide +kernel) (by decide +kernel) IfElseI32.tgt IfElseI32.facts
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

set_option maxHeartbeats 0 in
/-- **`select_i32`, profile `checked-sync`, assembly path.** -/
theorem select_sync : StrictAsm ⟨select_i32_src, select_i32_def, select_i32_dl, select_i32_top⟩
    (ewText SelectI32.body) "select_i32" (contract "select_i32") .checkedSync
    ModelVersion.current :=
  StrictAsm.cf_sync_of_checks (sp := select_i32_spec) (r := SelectI32.result) (by decide +kernel)
    (by decide +kernel) rfl (by decide +kernel)
    (by kernel_rfl) rfl (by decide +kernel) (by decide +kernel) SelectI32.tgt SelectI32.facts
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

end RjLLVM.Strict.ClassExamples
