-- SPDX-License-Identifier: MIT
import RjLLVM.Gen.CFG.Source.Spec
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
  | .wid d .. | .ext d .. | .gep d .. | .load d .. | .bin d .. | .mm d .. | .abs d .. => some d
  | .store .. => none

/-- The register is not an `i1` register. -/
def freshIn (Δ : Conds) : Option RawId → Bool
  | some d => (Δ.lookup d).isNone
  | none => true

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
    if freshIn Δ (sdst s) && (oblOf Γ s).all Obl.groundOk then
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

/-- The paths from a jump, with at most `fuel` jumps. -/
def walk (D : Definition) : Nat → Jump
  | 0 => fun _ _ _ _ _ => none
  | n + 1 => fun pred dest Γ Δ st =>
    match D.findBlock? dest with
    | some blk =>
      match phiUps Γ Δ pred (splitPhis blk.code).1, decodeAllC (splitPhis blk.code).2 with
      | some ups, some cs => runCode (walk D n) blk.id blk.terminator.2 cs (pushUps Γ ups) Δ st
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
          match runCode (walk D (cfFuel D)) blk.id blk.terminator.2 cs
              (initCtx 0 D.args ps []) [] none with
          | some (k, v) => if CFSpec.wf ⟨ps, k, v⟩ then some ⟨ps, k, v⟩ else none
          | none => none
        else none
      | _, _ => none
    | _, _ => none
  else none

end RjLLVM.Gen.CFG
