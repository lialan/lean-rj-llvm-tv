-- SPDX-License-Identifier: MIT
import RjLLVM.Gen.Vec.Norm
import RjLLVM.Gen.Vec.Target.Examples

/-!
# The join on the target analysis of the PR bodies

`vjoinB` of the reference source results (`maxSrc`, `cvtSrc`) and the stores of the target
analysis `vTgtAnalyze` of the base and head bodies of llvm/llvm-project#252830
(`RjLLVM.Gen.Vec.Target.Examples`) is `true`; for the target mutants that change a value or an
offset (`mutUmax`, `mutOff`, `mutByte`, `mutB96Off`) it is `false`. `mutNoWait` (no wait before
the store) joins: the join compares values only, and the synchronous model of level 1 completes
each access at issue.
-/

namespace RjLLVM.Gen.Vec.JoinExamples

open RjLLVM.Gen RjLLVM.Gen.Vec RjLLVM.Gen.Vec.Examples RjLLVM.Gen.Vec.Target
open RjLLVM.Gen.Vec.Target.Examples

/-- The target analysis accepts the body and its stores join the source's. -/
def joinsSrc (ps : List Param) (src : VSpec) (body : Array (BitVec 32)) : Bool :=
  match vTgtAnalyze ps body with
  | some sp => vjoinB src.stores sp.stores
  | none => false

example : joinsSrc maxPs maxSrc maxBase = true := by decide +kernel
example : joinsSrc maxPs maxSrc maxHead = true := by decide +kernel
example : joinsSrc cvtPs cvtSrc cvtBase = true := by decide +kernel
example : joinsSrc cvtPs cvtSrc cvtHead = true := by decide +kernel
example : joinsSrc maxPs maxSrc mutUmax = false := by decide +kernel
example : joinsSrc maxPs maxSrc mutOff = false := by decide +kernel
example : joinsSrc cvtPs cvtSrc mutByte = false := by decide +kernel
example : joinsSrc cvtPs cvtSrc mutB96Off = false := by decide +kernel
example : joinsSrc cvtPs cvtSrc mutNoWait = true := by decide +kernel

end RjLLVM.Gen.Vec.JoinExamples
