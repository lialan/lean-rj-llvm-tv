-- SPDX-License-Identifier: MIT
import Lean
import RjLLVM
import RjLLVMTest
import RjLLVMLint.Fixture

/-!
`tvlint`: the rules of lean-rj-isa's `isalint`, applied to every constant declared in a module of
this repository (`RjLLVM`, `RjLLVMTest`, and certificates under `RjLLVM.Certificates`).

* no `sorry`, no declared axioms, no `opaque`/`partial`/`unsafe`, no `@[extern]`, no
  non-internal `@[implemented_by]`;
* the transitive axioms of every constant are within `allowlist`; anything else is an error,
  including the native certificates of `native_decide` and `bv_decide` (`Lean.ofReduceBool`,
  `Lean.ofReduceNat`) and `sorryAx`;
* no host floating point (`Float`, `Float32`) reachable from a theorem.

The rules first run on `RjLLVMLint.Fixture`, whose constants must all be reported.
-/

open Lean

namespace RjLLVMLint

/-- The toolchain the allowlist was reviewed for; a toolchain bump must review it again. -/
def allowlistToolchain : String := "leanprover/lean4:v4.37.0"

def allowlist : List Name := [``propext, ``Classical.choice, ``Quot.sound]

def forbidden : List Name := [``sorryAx]

/-- Forbidden in the closure of a theorem (definitions of the LLVM semantics may use host floats
for printing; the statements and proofs may not depend on them). -/
def forbiddenInTheorems : List Name := [``Float, ``Float32]

def fixturePrefix : Name := `RjLLVMLint.Fixture

def expectedFlagged : List Name :=
  [`RjLLVMLint.Fixture.usesSorry, `RjLLVMLint.Fixture.declaredAxiom,
   `RjLLVMLint.Fixture.usesAxiom, `RjLLVMLint.Fixture.usesNative]

def isOwnModule (m : Name) : Bool :=
  [`RjLLVM, `RjLLVMTest].any fun p => m == p || p.isPrefixOf m

def isFixtureModule (m : Name) : Bool := m == `RjLLVMLint.Fixture

/-- Transitive constant closure, memoized across roots by `seen`. -/
partial def axiomsOf (env : Environment) (cache : IO.Ref (Std.HashMap Name NameSet)) (n : Name) :
    IO NameSet := do
  if let some s := (← cache.get).get? n then return s
  cache.modify (·.insert n {})  -- cycle guard
  let mut acc : NameSet := {}
  if let some ci := env.find? n then
    if ci matches .axiomInfo _ then acc := acc.insert n
    if forbidden.contains n || forbiddenInTheorems.contains n then acc := acc.insert n
    for d in ci.getUsedConstantsAsSet do
      for a in (← axiomsOf env cache d) do acc := acc.insert a
  cache.modify (·.insert n acc)
  return acc

def check (env : Environment) (cache : IO.Ref (Std.HashMap Name NameSet)) (n : Name)
    (ci : ConstantInfo) : IO (Array String) := do
  let mut errs := #[]
  match ci with
  | .axiomInfo _ => errs := errs.push s!"axiom declared: {n}"
  | .opaqueInfo _ => errs := errs.push s!"opaque or partial definition: {n}"
  | _ => pure ()
  let ctorIdxImpl := match n with
    | .str p "_impl" => (isCtorIdxCore? env p).isSome
    | _ => false
  if ci.isUnsafe && !ctorIdxImpl then errs := errs.push s!"unsafe: {n}"
  if isExtern env n then errs := errs.push s!"@[extern]: {n}"
  if let some impl := Compiler.implementedByAttr.getParam? env n then
    unless impl.isInternal do errs := errs.push s!"@[implemented_by {impl}]: {n}"
  let ax ← axiomsOf env cache n
  for a in ax do
    if forbidden.contains a then errs := errs.push s!"{n} reaches forbidden {a}"
    else if forbiddenInTheorems.contains a then
      if ci matches .thmInfo _ then errs := errs.push s!"theorem {n} reaches host float {a}"
    else unless allowlist.contains a do
      errs := errs.push s!"{n} depends on axiom {a} (allowlist for {allowlistToolchain})"
  return errs

end RjLLVMLint

open RjLLVMLint in
def main : IO UInt32 := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{ module := `RjLLVM }, { module := `RjLLVMTest },
    { module := `RjLLVMLint.Fixture }] {} (trustLevel := 0)
  let cache ← IO.mkRef ({} : Std.HashMap Name NameSet)
  let mut errors : Array String := #[]
  let mut flagged : NameSet := {}
  let mut nThms := 0
  let mut nDefs := 0
  for (n, ci) in env.constants.toList do
    let some idx := env.getModuleIdxFor? n | continue
    let m := env.header.moduleNames[idx.toNat]!
    if isFixtureModule m then
      if !(← check env cache n ci).isEmpty then flagged := flagged.insert n
      continue
    unless isOwnModule m do continue
    match ci with
    | .thmInfo _ => nThms := nThms + 1
    | .defnInfo _ => unless n.isInternal do nDefs := nDefs + 1
    | _ => pure ()
    errors := errors ++ (← check env cache n ci)
  for e in expectedFlagged do
    unless flagged.contains e do errors := errors.push s!"self-test: {e} was not reported"
  IO.println s!"tvlint self-test: {expectedFlagged.length} expected reports"
  IO.println s!"tvlint: {nDefs} definitions, {nThms} theorems checked ({allowlistToolchain})"
  for e in errors do IO.eprintln s!"error: {e}"
  return if errors.isEmpty then 0 else 1
