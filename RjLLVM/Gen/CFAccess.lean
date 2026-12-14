-- SPDX-License-Identifier: MIT
import RjLLVM.Gen.CFG.Source.Analyze
import RjLLVM.Gen.Source.Access

/-!
# The accesses of a kernel with control flow

`cfSrcAccesses D sp` is the list of the memory accesses of the paths of `D` that
`cfSrcAnalyze` follows (`runCode`, `walk`): one `read` of pointer parameter `k` per `load` whose
pointer register is the slot of `k`, one `write` per `store`, on every path that the analysis
follows: at a `br i1 %c` whose condition is decided (`BExpr.decide?`) only the successor that
the analysis takes; otherwise the two alternatives of a branch or a `select` both count. It
uses the same abstract registers and conditions as the analysis (`absStep`, `phiUps`,
`pushUps`, the `icmp` conditions), the same number of jumps (`cfFuel`) and the same walk (`lp`:
with the loop summaries `loopSum` only if the walk without them fails), so the loads with an
unused result are in it, a loop with a constant trip count counts the loads of each iteration,
and a loop that `loopSum` summarises counts the loads of its body (`accLoopAcc`; the pointer
registers of the body are the parameters' slots, the same in every iteration). The contract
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
  | .condBr (.identifier (.local_id c)) t f, Γ, Δ, st =>
    match (Δ.lookup c).bind BExpr.decide? with
    | some true => J cur t Γ Δ st
    | some false => J cur f Γ Δ st
    | none => accBoth (J cur t Γ Δ st) (J cur f Γ Δ st)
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

/-- The accesses of the body of a loop (`bodyRun`: straight-line shapes and `icmp`), on the
registers of the first iteration. The registers that a load's pointer reads are those of the
parameters (`slot`), the same in every iteration, so one pass gives the accesses of all. -/
def accBody : List CInstr → Ctx → Stored → Option (List Access)
  | [], _, _ => some []
  | .base s :: cs, Γ, st =>
    match absStep Γ st s with
    | some (Γ', st') => (accBody cs Γ' st').map (accOf Γ s ++ ·)
    | none => none
  | .icmp .. :: cs, Γ, st => accBody cs Γ st
  | .sel .. :: _, _, _ => none

/-- The accesses of a single-block loop with the accumulator `acc` (`loopSumAcc`): the body,
and the paths from the exit with the registers and conditions after the loop. -/
def accLoopAcc (J : AJump) (blk : Block) (pred : BlockId) (Γ : Ctx) (Δ : Conds) (st : Stored)
    (acc : Option RawId) : Option (List Access) :=
  match selfLoop blk, phiUps Γ Δ pred (splitPhis blk.code).1,
      decodeAllC (splitPhis blk.code).2 with
  | some (_, X, _), some ups, some cs =>
    let Γh := pushUps Γ (loopForms acc ups)
    match accBody cs Γh st, bodyRun (fun _ => true) cs Γh Δ st with
    | some ab, some (Γ2, Δ2) =>
      match phiUps Γ2 Δ2 blk.id (splitPhis blk.code).1 with
      | some bs =>
        (J blk.id X (exitCtx (stepOf acc bs) Γ2) (Δ2.filter (fun x => x.2.argsAll okX)) st).map
          (ab ++ ·)
      | none => none
    | _, _ => none
  | _, _, _ => none

/-- The accesses of the paths from a jump, with at most `fuel` jumps. With `lp`, a jump into a
single-block loop that `loopSum` summarises gives the accesses of the loop (`accLoopAcc`, the
accumulator that `loopSum` takes). -/
def accWalk (D : Definition) (lp : Bool) : Nat → AJump
  | 0 => fun _ _ _ _ _ => none
  | n + 1 => fun pred dest Γ Δ st =>
    match D.findBlock? dest with
    | some blk =>
      match (if lp then (accCands blk).find? fun acc =>
          (loopSumAcc (walk D lp n) blk pred Γ Δ st acc).isSome else none) with
      | some acc => accLoopAcc (accWalk D lp n) blk pred Γ Δ st acc
      | none =>
        match phiUps Γ Δ pred (splitPhis blk.code).1, decodeAllC (splitPhis blk.code).2 with
        | some ups, some cs =>
          accCode (accWalk D lp n) blk.id blk.terminator.2 cs (pushUps Γ ups) Δ st
        | _, _ => none
    | none => none

/-- **The accesses of a kernel with control flow** (module docstring), without repetitions. -/
def cfSrcAccesses (D : Definition) (sp : CFSpec) : Option (List Access) :=
  match D.blocks with
  | blk :: _ =>
    match decodeAllC blk.code with
    | some cs =>
      -- the walk that `cfSrcAnalyze` takes: without loop summaries if it succeeds, else with
      let lp := (runCode (walk D false (cfFuel D)) blk.id blk.terminator.2 cs
        (initCtx 0 D.args sp.params []) [] none).isNone
      (accCode (accWalk D lp (cfFuel D)) blk.id blk.terminator.2 cs
        (initCtx 0 D.args sp.params []) [] none).map List.eraseDups
    | none => none
  | [] => none

end RjLLVM.Gen.CFG
