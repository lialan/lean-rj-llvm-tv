-- SPDX-License-Identifier: MIT
import RjLLVM.LLVM.SourceGate
import RjLLVMCli.Verdict

/-!
# The verdict of the source gate

`RjLLVM.SourceGate.findings` on the raw source text. `rjtv` (prove, gen, contract, replay) and
`rjdiff` call `gateVerdict?` before any other use of the source, so a source with undefined
behaviour gets no certificate and no counterexample.
-/

namespace RjLLVMCli

open RjLLVM.SourceGate in
/-- `none` if the gate finds nothing. A finding of undefined behaviour gives UNKNOWN
(`sourceUndefined`); an ambiguous text (unresolved attribute group, duplicate definition) gives
INVALID INPUT (`malformed`). -/
def gateVerdict? (source : String) : Option Verdict :=
  let fs := findings source
  if fs.isEmpty then none
  else
    let text := "; ".intercalate (fs.map Finding.describe)
    if fs.any Finding.isUndefined then some (.unknown (.sourceUndefined text))
    else some (.invalidInput (.malformed text))

/-- The descriptions of the findings, for `result.json`. -/
def gateFindings (source : String) : List String :=
  (RjLLVM.SourceGate.findings source).map RjLLVM.SourceGate.Finding.describe

end RjLLVMCli
