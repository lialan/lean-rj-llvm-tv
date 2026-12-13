-- SPDX-License-Identifier: MIT
/-!
Deliberate violations for the `tvlint` self-test. This module is not imported by `RjLLVM`; each
constant here must be reported (`RjLLVMLint.expectedFlagged`).
-/

namespace RjLLVMLint.Fixture

theorem usesSorry : 1 = 2 := by sorry

axiom declaredAxiom : 1 = 2

theorem usesAxiom : 1 = 2 := declaredAxiom

theorem usesNative : 10 + 10 = 20 := by native_decide

end RjLLVMLint.Fixture
