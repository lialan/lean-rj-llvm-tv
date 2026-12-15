-- SPDX-License-Identifier: MIT
import RjLLVM.Gen.Vec.Expr
import RjLLVM.Gen.Vec.Foot
import RjLLVM.Gen.Vec.Spec
import RjLLVM.Gen.Vec.Entry
import RjLLVM.Gen.Vec.Examples

/-!
# The vector class: the shared interface

The value model (`VExpr`, `Expr`), the byte footprint and the observation (`VAcc`, `VStore`,
`footOk`, `outByte`, `VJoinOk`, `Foot`), the analysis result and the contract descriptor
(`VSpec`, `VContractDesc`, `Spec`), the launch contract, the entry assumption and the target
obligation (`VLaunchContract`, `VAbiEntry`, `VTgtOk`, `Entry`), and the reference results of the
two kernels of llvm/llvm-project#252830 (`Examples`).

No kernel class uses it yet: `AsmClaim` and the claim version are unchanged.
-/
