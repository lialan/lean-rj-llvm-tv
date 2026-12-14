-- SPDX-License-Identifier: MIT
import RjLLVM.Gen.CFG.Source.Analyze
import RjLLVM.Gen.Source.Access

/-!
# The accesses of a kernel with control flow

`cfSrcAccesses D sp` is the list of the memory accesses of the paths of `D` that
`cfSrcAnalyze` follows (`runCode`, `walk`): one `read` of pointer parameter `k` per `load` whose
pointer register is the slot of `k`, one `write` per `store`, on every path (the two alternatives
of a branch or a `select` both count). It uses the same abstract registers as the analysis
(`absStep`, `phiUps`, `pushUps`), so the loads with an unused result are in it. The contract
descriptor of the control-flow class (`RjLLVM.Strict.BoundCF`) and the checks of the attributes
(`readonly`, `writeonly`, `memory(...)`; `RjLLVM.CheckedModule.check`) use it.
-/

namespace RjLLVM.Gen.CFG

open LeanNanoLlvm LeanNanoLlvm.AST LeanNanoLlvm.Semantics RjLLVM.Gen RjLLVM.Gen.Source

/-- The accesses of the paths from a jump. -/
abbrev AJump := BlockId → BlockId → Ctx → Conds → Stored → Option (List Access)

/-- Both lists, or `none`. -/
def accBoth : Option (List Access) → Option (List Access) → Option (List Access)
  | some a, some b => some (a ++ b)
  | _, _ => none

/-- The accesses of the paths from a terminator of block `cur`. -/
def accTerm (J : AJump) (cur : BlockId) : Terminator → Ctx → Conds → Stored → Option (List Access)
  | .retVoid, _, _, _ => some []
  | .br dest, Γ, Δ, st => J cur dest Γ Δ st
  | .condBr (.identifier (.local_id _)) t f, Γ, Δ, st => accBoth (J cur t Γ Δ st) (J cur f Γ Δ st)
  | _, _, _, _ => none

/-- The accesses of the paths from the instructions `cs` of block `cur` (terminator `term`). -/
def accCode (J : AJump) (cur : BlockId) (term : Terminator) :
    List CInstr → Ctx → Conds → Stored → Option (List Access)
  | [], Γ, Δ, st => accTerm J cur term Γ Δ st
  | .base s :: cs, Γ, Δ, st =>
    match absStep Γ st s with
    | some (Γ', st') => (accCode J cur term cs Γ' Δ st').map (accOf Γ s ++ ·)
    | none => none
  | .icmp dst _ p a b :: cs, Γ, Δ, st =>
    match absOpnd Γ a, absOpnd Γ b with
    | some ea, some eb => accCode J cur term cs Γ ((dst, .cmp (cmpOf p) ea eb) :: Δ) st
    | _, _ => none
  | .sel dst _ a b :: cs, Γ, Δ, st =>
    match absOpnd Γ a, absOpnd Γ b with
    | some ea, some eb =>
      accBoth (accCode J cur term cs ((dst, .val ea) :: Γ) Δ st)
        (accCode J cur term cs ((dst, .val eb) :: Γ) Δ st)
    | _, _ => none

/-- The accesses of the paths from a jump, with at most `fuel` jumps. -/
def accWalk (D : Definition) : Nat → AJump
  | 0 => fun _ _ _ _ _ => none
  | n + 1 => fun pred dest Γ Δ st =>
    match D.findBlock? dest with
    | some blk =>
      match phiUps Γ Δ pred (splitPhis blk.code).1, decodeAllC (splitPhis blk.code).2 with
      | some ups, some cs => accCode (accWalk D n) blk.id blk.terminator.2 cs (pushUps Γ ups) Δ st
      | _, _ => none
    | none => none

/-- **The accesses of a kernel with control flow** (module docstring), without repetitions. -/
def cfSrcAccesses (D : Definition) (sp : CFSpec) : Option (List Access) :=
  match D.blocks with
  | blk :: _ =>
    match decodeAllC blk.code with
    | some cs =>
      (accCode (accWalk D D.blocks.length) blk.id blk.terminator.2 cs
        (initCtx 0 D.args sp.params []) [] none).map List.eraseDups
    | none => none
  | [] => none

end RjLLVM.Gen.CFG
