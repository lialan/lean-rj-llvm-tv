-- SPDX-License-Identifier: MIT
import LeanNanoLlvm.AST.Parser.Module

/-!
# Reading the kernel from the source text at run time

`kernelOf src fn` parses the module text `src` with the same parser that `ll_def_of%` runs at
elaboration time (`RjLLVM.LLVM.Text`), resolves named types, and returns the definition of
`@fn`, the module's DataLayout and the names of the parameters. The tool uses it to analyze the
kernel before it writes the certificate; the certificate itself elaborates the definition again
from the text constant, so nothing here is trusted.
-/

open LeanNanoLlvm

namespace RjLLVMCli

structure Kernel where
  defn : AST.Definition
  dataLayout : AST.DataLayout
  paramNames : List String

def kernelOf (src fn : String) : Except String Kernel := do
  let pm ← AST.Parser.parseLlvmModule src
  let tl ← pm.topLevel.resolveTypes
  let found := tl.entities.findSome? fun
    | .definition d => if d.prototype.name == .name fn then some d else none
    | _ => none
  let some d := found | throw s!"the source has no definition of @{fn}"
  return { defn := d, dataLayout := pm.dataLayout, paramNames := d.args.map (·.toString) }

end RjLLVMCli
