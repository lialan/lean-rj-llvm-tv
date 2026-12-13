-- SPDX-License-Identifier: MIT
import Lean
import LeanNanoLlvm.AST.Parser
import LeanNanoLlvm.AST.Syntax
import LeanNanoLlvm.Semantics.Module
import LeanNanoLlvm.Refinement.Refinement

/-!
# Source binding

A certificate names its LLVM module by a `String` constant whose value is the module's text,
byte for byte (`def src : String := "..."`). The terms below are elaborated from that constant,
never from a second copy of the text:

* `ll_def_of% src "f"`: the definition of `@f` (named types resolved);
* `ll_dl_of% src`: the module's DataLayout (pointer widths per address space, endianness);

Trust: `LeanNanoLlvm.AST.Parser.parseLlvmModule` runs at elaboration time; the kernel does not
re-check it (its loops use Lean core's `partial` `Loop`). The replay script compares the
constant's value with the input file (`scripts/replay.sh`).
-/

namespace RjLLVM.LLVM.Text

open Lean Elab Term Meta LeanNanoLlvm

/-- The literal value of a `String` constant. -/
def stringConstValue (n : Name) : TermElabM String := do
  let some ci := (← getEnv).find? n | throwError "unknown constant {n}"
  let some v := ci.value? | throwError "{n} has no value"
  match v with
  | .lit (.strVal s) => return s
  | _ =>
    match (← whnf v) with
    | .lit (.strVal s) => return s
    | _ => throwError "{n} is not a string literal constant"

def parse (n : Name) : TermElabM AST.Parser.ParsedModule := do
  match AST.Parser.parseLlvmModule (← stringConstValue n) with
  | .ok pm => return pm
  | .error e => throwError "{n}: parse error: {e}"

def definitionOf (n : Name) (fn : String) : TermElabM AST.Definition := do
  let pm ← parse n
  let tl ← match pm.topLevel.resolveTypes with
    | .ok tl => pure tl
    | .error e => throwError "{n}: {e}"
  let found := tl.entities.findSome? fun
    | .definition d => if d.prototype.name == .name fn then some d else none
    | _ => none
  match found with
  | some d => return d
  | none => throwError "{n}: no definition of @{fn}"

/-- `ll_def_of% src "f"`: the definition of `@f` in the module text `src`. -/
elab "ll_def_of% " c:ident fn:str : term => do
  let n ← realizeGlobalConstNoOverloadWithInfo c
  return toExpr (← definitionOf n fn.getString)

/-- `ll_dl_of% src`: the DataLayout of the module text `src`. -/
elab "ll_dl_of% " c:ident : term => do
  let n ← realizeGlobalConstNoOverloadWithInfo c
  return toExpr (← parse n).dataLayout

end RjLLVM.LLVM.Text
