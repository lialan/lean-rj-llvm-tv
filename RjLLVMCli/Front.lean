-- SPDX-License-Identifier: MIT
import RjLLVM.LLVM.CheckedModule
import RjLLVMCli.Verdict

/-!
# Reading the kernel from the source text at run time

`kernelOf src fn` builds the checked module of `@fn` (`RjLLVM.CheckedModule.check`): it reads the
raw text (attributes, attribute groups, metadata, target fields, declarations) before the parse
drops them, classifies every field (`RjLLVM.AttrPolicy`), parses the module with the same parser
that `ll_def_of%` runs at elaboration time (`RjLLVM.LLVM.Text`), and analyses the kernel
(`srcAnalyze`, `srcAccesses`). `rjdiff` (`RjLLVMDiff.Source`) builds the same structure and takes
the entry and the parameter layout from it.

The tool uses it to analyze the kernel before it writes the certificate; the certificate itself
elaborates the definition again from the text constant, so nothing here is trusted.
-/

open LeanNanoLlvm

namespace RjLLVMCli

structure Kernel where
  defn : AST.Definition
  dataLayout : AST.DataLayout
  paramNames : List String
  /-- The checked module (entry, target, declarations, parameters, analysis, accesses). -/
  checked : RjLLVM.CheckedModule.CheckedModule

/-- The verdict of a rejection of the checked module. -/
def rejectVerdict : RjLLVM.CheckedModule.Reject → Verdict
  | .invalid m => .invalidInput (.malformed s!"the source: {m}")
  | .unsupported m => .unknown (.unsupportedSource s!"the source: {m}")
  | .undefined m => .unknown (.sourceUndefined s!"the source: {m}")

def kernelOf (src fn : String) : Except Verdict Kernel := do
  let cm ← match RjLLVM.CheckedModule.check src fn with
    | .ok cm => pure cm
    | .error r => throw (rejectVerdict r)
  return { defn := cm.defn, dataLayout := cm.dataLayout,
           paramNames := cm.defn.args.map (·.toString), checked := cm }

end RjLLVMCli
