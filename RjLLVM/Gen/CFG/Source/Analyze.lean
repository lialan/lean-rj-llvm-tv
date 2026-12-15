-- SPDX-License-Identifier: MIT
import RjLLVM.Gen.CFG.Source.Spec
import RjLLVM.Gen.CFG.Fold
import RjLLVM.Gen.Source.Analyze

/-!
# The source analysis with control flow: from an LLVM definition to a `CFSpec`

`cfSrcAnalyze D dl` extends `srcAnalyze` (`RjLLVM.Gen.Source.Analyze`) from one block to a
control-flow graph whose loops have a constant trip count, and from the straight-line instructions to `icmp` and `select`. It
returns the `CFSpec` of the kernel, or `none`. It is a plain structural function: a certificate
checks `cfSrcAnalyze D dl = some sp` by `decide`, and `cf_kernel_source`
(`RjLLVM.Gen.CFG.Source`) turns that check into the source semantics of the kernel.

## Instructions

`CInstr` adds two shapes to the straight-line `SInstr`:

* `%dst = icmp [samesign] p i32 a, b`: an `i1` register whose value in a lane is the condition
  `BExpr.cmp p ea eb`. The analysis accepts `samesign` only when both operands are known to be
  non-negative (`nonneg`: the work-item id, which is below 32, or a constant below `2^31`); then
  the flag cannot make the result poison.
* `%dst = select i1 %c, i32 a, i32 b` (no fast-math flags).

## Paths

The analysis follows every path of the function from the entry block (`runCode`, `runTerm`,
`walk`) with abstract registers: `Γ : Ctx` for the `i32`, `i64` and pointer registers (as in
`absRun`), `Δ : Conds` for the `i1` registers. At a `select` and at a `br i1 %c` it follows both
alternatives and joins the two results as `ite c r₁ r₂` (`joinRes`, with `CExpr.mkIte`). So each
`i32` register holds an `LExpr` on each path, and only the stored value is a `CExpr`.

* At a jump from block `pred` to block `dest` (`walk`), the phis of `dest` (`phi i32`, no flags)
  take the incoming value of `pred`, all evaluated with the registers before the jump
  (`phiUps`), then bound in order (`pushUps`), as `EvalPhis` and `commitPhiUpdates` do.
* `ret void` ends the path; the path must have stored exactly once (`Stored`), and the result is
  the stored parameter and value.
* At a `br i1 %c` whose condition is ground (`BExpr.decide?`: its compares read only
  constants), the analysis follows the one successor; so a loop whose counter is a constant on
  the path is walked iteration by iteration.
* A path takes at most `fuel` jumps (`cfFuel`: the number of blocks plus 256); a loop whose exit
  test is not ground runs out of fuel and the analysis gives `none`.
* A straight-line shape with a definedness obligation is accepted when every obligation is on
  ground operands and holds (`Obl.groundOk`), as `add nuw nsw %k, 1` on a loop counter.
* The two results of a join must store to the same parameter.

A straight-line instruction must not need a definedness obligation (`oblOf Γ s = []`): the
analysis with control flow rejects the flags `nuw`, `nsw`, `exact`, `disjoint`, a shift by a
register, and `llvm.abs` with `is_int_min_poison`. It accepts the other shapes of `srcAnalyze`,
`llvm.{s,u}{min,max}.i32` and `llvm.abs.i32` with `i1 false` included.

A register that the analysis defines must not be bound in the other context (`freshIn`, and
`look Γ dst = none` for an `icmp`), so a binding in `Γ` never hides a binding in `Δ` or the
reverse.
-/

namespace RjLLVM.Gen.CFG

open LeanNanoLlvm LeanNanoLlvm.AST LeanNanoLlvm.Semantics RjLLVM.Gen RjLLVM.Gen.Source

/-! ## Instruction shapes -/

/-- The instruction shapes of the kernels with control flow. -/
inductive CInstr where
  /-- A straight-line shape. -/
  | base (s : SInstr)
  /-- `%dst = icmp [samesign] p i32 a, b`. -/
  | icmp (dst : RawId) (ss : Bool) (p : ICmpPred) (a b : Opnd)
  /-- `%dst = select i1 %c, i32 a, i32 b`. -/
  | sel (dst : RawId) (c : RawId) (a b : Opnd)

def CInstr.enc : CInstr → InstructionId × Instruction
  | .base s => s.enc
  | .icmp dst ss p a b => (.id dst, .icmp ss p (.int 32) a.exp b.exp)
  | .sel dst c a b =>
    (.id dst, .select {} (.int 1) (.identifier (.local_id c)) (.int 32) a.exp b.exp)

/-- The shapes that `decode` does not know. -/
def decodeNew : InstructionId × Instruction → Option CInstr
  | (.id dst, .icmp ss p (.int 32) a b) =>
    match decodeOpnd a, decodeOpnd b with
    | some a, some b => some (.icmp dst ss p a b)
    | _, _ => none
  | (.id dst, .select fmf (.int 1) (.identifier (.local_id c)) (.int 32) a b) =>
    if fmf = {} then
      match decodeOpnd a, decodeOpnd b with
      | some a, some b => some (.sel dst c a b)
      | _, _ => none
    else none
  | _ => none

def cdecode (x : InstructionId × Instruction) : Option CInstr :=
  match decode x with
  | some s => some (.base s)
  | none => decodeNew x

def decodeAllC : List (InstructionId × Instruction) → Option (List CInstr)
  | [] => some []
  | x :: xs =>
    match cdecode x, decodeAllC xs with
    | some s, some ss => some (s :: ss)
    | _, _ => none

/-! ## Conditions -/

/-- The `i1` registers and their conditions, newest first. -/
abbrev Conds := List (RawId × BExpr)

def cmpOf : ICmpPred → CmpP
  | .eq => .eq
  | .ne => .ne
  | .ugt => .ugt
  | .uge => .uge
  | .ult => .ult
  | .ule => .ule
  | .sgt => .sgt
  | .sge => .sge
  | .slt => .slt
  | .sle => .sle

/-- An operand that is non-negative as a signed 32-bit value in every work-item: the work-item
id (below 32) or a constant below `2^31`. -/
def nonneg : LExpr → Bool
  | .lane => true
  | .const c => decide (c < 2 ^ 31)
  | _ => false

/-! ## Paths -/

/-- The result of the paths from a point: the stored parameter and the stored value. -/
abbrev PRes := Option (Nat × CExpr)

/-- The results of the two alternatives of the condition `c`. -/
def joinRes (c : BExpr) : PRes → PRes → PRes
  | some (k₁, v₁), some (k₂, v₂) => if k₁ = k₂ then some (k₁, CExpr.mkIte c v₁ v₂) else none
  | _, _ => none

/-- An obligation on ground operands that holds: it holds in every work-item. -/
def _root_.RjLLVM.Gen.Source.Obl.groundOk : Obl → Bool
  | .bin op a b => a.isGround && b.isGround && defOk op (a.eval env0) (b.eval env0)
  | .notMin a => a.isGround && a.eval env0 != BitVec.intMin 32

theorem _root_.RjLLVM.Gen.Source.Obl.holds_of_groundOk {o : Obl} (h : o.groundOk = true) (ρ : Env) : o.holds ρ = true := by
  cases o with
  | bin op a b =>
    simp only [Obl.groundOk, Bool.and_eq_true] at h
    simp only [Obl.holds, LExpr.eval_ground h.1.1 ρ env0, LExpr.eval_ground h.1.2 ρ env0, h.2]
  | notMin a =>
    simp only [Obl.groundOk, Bool.and_eq_true] at h
    simp only [Obl.holds, LExpr.eval_ground h.1 ρ env0, h.2]

/-- The number of jumps a path may take: the blocks, and 256 more for the iterations of loops
whose branch conditions are decided (`BExpr.decide?`). -/
def cfFuel (D : Definition) : Nat := D.blocks.length + 256

/-- The register a straight-line shape defines. -/
def sdst : SInstr → Option RawId
  | .wid d .. | .ext d .. | .gep d .. | .load d .. | .bin d .. | .mm d .. | .abs d ..
  | .gepc d .. | .bload d .. => some d
  | .store .. | .pf .. | .bstore .. => none

/-- The register is not an `i1` register. -/
def freshIn (Δ : Conds) : Option RawId → Bool
  | some d => (Δ.lookup d).isNone
  | none => true

/-- A straight-line shape of the class (no raw buffer call) whose register is fresh. -/
def freshS (Δ : Conds) (s : SInstr) : Bool := !s.isBuf && freshIn Δ (sdst s)

/-- The continuation at a jump: from block `pred` to block `dest`. -/
abbrev Jump := BlockId → BlockId → Ctx → Conds → Stored → PRes

/-- The paths from a terminator of block `cur`. -/
def runTerm (J : Jump) (cur : BlockId) : Terminator → Ctx → Conds → Stored → PRes
  | .retVoid, _, _, some (k, e) => some (k, .leaf e)
  | .br dest, Γ, Δ, st => J cur dest Γ Δ st
  | .condBr (.identifier (.local_id c)) t f, Γ, Δ, st =>
    match Δ.lookup c with
    | some bc =>
      match bc.decide? with
      | some true => J cur t Γ Δ st
      | some false => J cur f Γ Δ st
      | none => joinRes bc (J cur t Γ Δ st) (J cur f Γ Δ st)
    | none => none
  | _, _, _, _ => none

/-- The paths from the instructions `cs` of block `cur` (terminator `term`). -/
def runCode (J : Jump) (cur : BlockId) (term : Terminator) :
    List CInstr → Ctx → Conds → Stored → PRes
  | [], Γ, Δ, st => runTerm J cur term Γ Δ st
  | .base s :: cs, Γ, Δ, st =>
    if freshS Δ s && (oblOf Γ s).all Obl.groundOk then
      match absStep Γ st s with
      | some (Γ', st') => runCode J cur term cs Γ' Δ st'
      | none => none
    else none
  | .icmp dst ss p a b :: cs, Γ, Δ, st =>
    match absOpnd Γ a, absOpnd Γ b with
    | some ea, some eb =>
      if (look Γ dst).isNone && (!ss || (nonneg ea && nonneg eb)) then
        runCode J cur term cs Γ ((dst, .cmp (cmpOf p) ea eb) :: Δ) st
      else none
    | _, _ => none
  | .sel dst c a b :: cs, Γ, Δ, st =>
    match Δ.lookup c, absOpnd Γ a, absOpnd Γ b with
    | some bc, some ea, some eb =>
      if (Δ.lookup dst).isNone then
        joinRes bc (runCode J cur term cs ((dst, .val ea) :: Γ) Δ st)
          (runCode J cur term cs ((dst, .val eb) :: Γ) Δ st)
      else none
    | _, _, _ => none

/-- A phi `%rid = phi i32 [incs]` without flags and metadata. -/
def decodePhi : InstructionId × Instruction → Option (RawId × List (Exp × BlockId))
  | (.id rid, .phi (.int 32) fmf incs md) => if fmf = {} ∧ md = [] then some (rid, incs) else none
  | _ => none

/-- The values the phis `(rid, e)` of a block take when the block is entered from `pred`. -/
def phiUps (Γ : Ctx) (Δ : Conds) (pred : BlockId) : Code → Option (List (RawId × LExpr))
  | [] => some []
  | x :: rest =>
    match decodePhi x with
    | some (rid, incs) =>
      if (Δ.lookup rid).isNone then
        match incs.find? (fun (_, b') => b' == pred) with
        | some (ie, _) =>
          match decodeOpnd ie with
          | some o =>
            match absOpnd Γ o, phiUps Γ Δ pred rest with
            | some e, some ups => some ((rid, e) :: ups)
            | _, _ => none
          | none => none
        | none => none
      else none
    | none => none

/-- The registers after the phis, bound in order. -/
def pushUps (Γ : Ctx) : List (RawId × LExpr) → Ctx
  | [] => Γ
  | (r, e) :: ups => pushUps ((r, .val e) :: Γ) ups

/-! ## Loops with a trip count that is an argument

A block `B` that ends with `br i1 %c, B, X` (or `br i1 %c, X, B`) is a single-block loop. When
`walk` (with `lp = true`) jumps to such a block, `loopSum` describes all iterations at once:

* the phis of `B` take the placeholder forms of iteration `j` (`loopForms`): the phi `acc` (at
  most one) the accumulator `arg accIx`, every other phi `e0 + arg idxIx` with `e0` its value on
  entry (an induction variable);
* the body (`bodyRun`: straight-line shapes without a store, and `icmp`) runs once on these
  forms; at the back edge each induction variable must be `e0 + (arg idxIx + 1)` (ring normal
  form), and the accumulator's incoming value is the step;
* the continue test (`%c`, or `¬%c`) gives the trip count `eqCount E` and a bound `U` of it
  (`cntOf`); the obligations of the body hold in every iteration `j < U` (`oblLoop`);
* at the exit the registers whose value reads a placeholder are dropped, except the step, which
  becomes `arg xBase`; the result of the exit path `v` becomes `fold ⟨xBase, E, init, step⟩ v`.

The registers and conditions before the loop must not read the placeholders (`argsAll`), and
their names must be distinct (`Nodup`), so that dropping a binding never uncovers an older one. -/

/-- The arguments a value after a loop may read: not the placeholders, not the loop result. -/
def okX (i : Nat) : Bool := noLV i && i != xBase

/-- The bound placeholders of an abstract register allow `f`. -/
def _root_.RjLLVM.Gen.Source.AVal.argsAll (f : Nat → Bool) : AVal → Bool
  | .val e => e.argsAll f
  | _ => true

/-- An `add` with flags on `e0 + j` and the constant `c` that does not wrap for `j < U`. -/
def addIdxOk (U : Nat) (a : LExpr) (c : Nat) : Bool :=
  match affIdx a with
  | some (e0, true) =>
    e0.isGround && decide ((e0.eval env0).toNat + (U - 1) + c % 2 ^ 32 < 2 ^ 31)
  | _ => false

/-- **An obligation in every iteration `j < U`** of a loop: ground and true, or an `add` with
flags of an induction variable and a constant that stays below `2^31`. -/
def oblLoop (U : Nat) : Obl → Bool
  | .bin (.add nuw nsw) a (.const c) =>
    (Obl.bin (.add nuw nsw) a (.const c)).groundOk || addIdxOk U a c
  | o => o.groundOk

/-- The body of a loop: straight-line shapes that define a register (no store), and `icmp`; the
registers and conditions at the terminator. -/
def bodyRun (ok : Obl → Bool) : List CInstr → Ctx → Conds → Stored → Option (Ctx × Conds)
  | [], Γ, Δ, _ => some (Γ, Δ)
  | .base s :: cs, Γ, Δ, st =>
    if (sdst s).isSome && freshS Δ s && (oblOf Γ s).all ok then
      match absStep Γ st s with
      | some (Γ', st') => if st' = st then bodyRun ok cs Γ' Δ st else none
      | none => none
    else none
  | .icmp dst ss p a b :: cs, Γ, Δ, st =>
    match absOpnd Γ a, absOpnd Γ b with
    | some ea, some eb =>
      if (look Γ dst).isNone && (!ss || (nonneg ea && nonneg eb)) then
        bodyRun ok cs Γ ((dst, .cmp (cmpOf p) ea eb) :: Δ) st
      else none
    | _, _ => none
  | .sel .. :: _, _, _, _ => none

/-- A single-block loop: the condition register, the exit block, and whether `true` continues. -/
def selfLoop (B : Block) : Option (RawId × BlockId × Bool) :=
  match B.terminator.2 with
  | .condBr (.identifier (.local_id c)) t f =>
    if t = B.id ∧ f ≠ B.id then some (c, f, true)
    else if f = B.id ∧ t ≠ B.id then some (c, t, false)
    else none
  | _ => none

/-- The forms of the phis in iteration `j`: `acc` is `arg accIx`, the others `e0 + arg idxIx`. -/
def loopForms (acc : Option RawId) (ups : List (RawId × LExpr)) : List (RawId × LExpr) :=
  ups.map fun u => (u.1, if acc = some u.1 then .arg accIx else .ac .add u.2 (.arg idxIx))

/-- The back-edge values agree with the forms: an induction variable `e0 + (arg idxIx + 1)`. -/
def backOk (acc : Option RawId) : List (RawId × LExpr) → List (RawId × LExpr) → Bool
  | [], [] => true
  | u :: us, b :: bs =>
    u.1 == b.1 &&
      (acc == some u.1 ||
        LExpr.beq (rnormE b.2) (rnormE (.ac .add u.2 (.ac .add (.arg idxIx) (.const 1))))) &&
      backOk acc us bs
  | _, _ => false

/-- The step of the accumulator: its back-edge value (`arg accIx` without an accumulator). -/
def stepOf (acc : Option RawId) (bs : List (RawId × LExpr)) : LExpr :=
  match acc with
  | some r => (bs.lookup r).getD (.arg accIx)
  | none => .arg accIx

/-- The initial value of the accumulator. -/
def initOf (acc : Option RawId) (ups : List (RawId × LExpr)) : LExpr :=
  match acc with
  | some r => (ups.lookup r).getD (.const 0)
  | none => .const 0

/-- The registers after the loop: the step becomes the loop result `arg xBase`; a register that
reads a placeholder (or an older loop result) is dropped. -/
def exitCtx (step : LExpr) : Ctx → Ctx
  | [] => []
  | (r, a) :: Γ =>
    if a.argsAll okX then (r, a) :: exitCtx step Γ
    else if a = .val step then (r, .val (.arg xBase)) :: exitCtx step Γ
    else exitCtx step Γ

/-- The stored value does not read the placeholders or the loop result. -/
def storedOk : Stored → Bool
  | some (_, e) => e.argsAll okX
  | none => true

/-- **One single-block loop** `blk` entered from `pred`, with the accumulator `acc`: the
continuation `J` from the exit, the result wrapped in the fold. -/
def loopSumAcc (J : Jump) (blk : Block) (pred : BlockId) (Γ : Ctx) (Δ : Conds) (st : Stored)
    (acc : Option RawId) : PRes :=
  match selfLoop blk, phiUps Γ Δ pred (splitPhis blk.code).1,
      decodeAllC (splitPhis blk.code).2 with
  | some (c, X, pos), some ups, some cs =>
    let Γh := pushUps Γ (loopForms acc ups)
    if Γ.all (fun x => x.2.argsAll noLV) && Δ.all (fun x => x.2.argsAll okX) &&
        ups.all (fun u => u.2.argsAll noLV) && (ups.map (·.1)).Nodup &&
        storedOk st then
      match bodyRun (fun _ => true) cs Γh Δ st with
      | none => none
      | some (_, Δ1) =>
        match Δ1.lookup c with
        | none => none
        | some bc =>
          match cntOf (if pos then bc else .not bc) with
          | none => none
          | some (E, U) =>
            match bodyRun (oblLoop U) cs Γh Δ st with
            | none => none
            | some (Γ2, Δ2) =>
              match phiUps Γ2 Δ2 blk.id (splitPhis blk.code).1 with
              | none => none
              | some bs =>
                let step := stepOf acc bs
                if Δ2.lookup c == some bc && backOk acc ups bs && (Γ2.map (·.1)).Nodup &&
                    (Δ2.map (·.1)).Nodup then
                  match J blk.id X (exitCtx step Γ2) (Δ2.filter (fun x => x.2.argsAll okX)) st with
                  | some (k, v) => some (k, .fold ⟨xBase, E, initOf acc ups, step⟩ v)
                  | none => none
                else none
    else none
  | _, _, _ => none

/-- The candidates for the accumulator: no phi, or one of the phis. -/
def accCands (blk : Block) : List (Option RawId) :=
  none :: ((splitPhis blk.code).1.filterMap fun x => (decodePhi x).map fun p => some p.1)

/-- **A single-block loop**: the first candidate accumulator that `loopSumAcc` accepts. -/
def loopSum (J : Jump) (blk : Block) (pred : BlockId) (Γ : Ctx) (Δ : Conds) (st : Stored) :
    PRes :=
  (accCands blk).findSome? fun acc => loopSumAcc J blk pred Γ Δ st acc

/-- The paths from a jump, with at most `fuel` jumps; with `lp`, a single-block loop with an
undecided exit test is summarised by `loopSum`. -/
def walk (D : Definition) (lp : Bool) : Nat → Jump
  | 0 => fun _ _ _ _ _ => none
  | n + 1 => fun pred dest Γ Δ st =>
    match D.findBlock? dest with
    | some blk =>
      match (if lp then loopSum (walk D lp n) blk pred Γ Δ st else none) with
      | some r => some r
      | none =>
        match phiUps Γ Δ pred (splitPhis blk.code).1, decodeAllC (splitPhis blk.code).2 with
        | some ups, some cs =>
          runCode (walk D lp n) blk.id blk.terminator.2 cs (pushUps Γ ups) Δ st
        | _, _ => none
    | none => none

/-! ## The analysis -/

/-- **The source analysis with control flow.** -/
def cfSrcAnalyze (D : Definition) (dl : DataLayout) : Option CFSpec :=
  if dlOk dl && !D.prototype.hasScalable && !D.prototype.isNoReturn && D.phisChoiceFree &&
      D.prototype.argAttrs.all (·.all attrOk) then
    match D.prototype.type, D.blocks with
    | .function .void argTys false, blk :: _ =>
      match paramsOf argTys, decodeAllC blk.code with
      | some ps, some cs =>
        if D.args.length == ps.length then
          match runCode (walk D false (cfFuel D)) blk.id blk.terminator.2 cs
              (initCtx 0 D.args ps []) [] none <|>
              runCode (walk D true (cfFuel D)) blk.id blk.terminator.2 cs
              (initCtx 0 D.args ps []) [] none with
          | some (k, v) => if CFSpec.wf ⟨ps, k, v⟩ then some ⟨ps, k, v⟩ else none
          | none => none
        else none
      | _, _ => none
    | _, _ => none
  else none

end RjLLVM.Gen.CFG
