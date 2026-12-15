-- SPDX-License-Identifier: MIT
import RjLLVM.Gen.CFG.Target.Prog
import RjLLVM.Gen.CFG.Target.Check

set_option maxRecDepth 100000

/-!
# Control flow, target side: the facts of a body by tactic

`cfg_facts` proves `∀ b, CFacts b body 0 P` for a concrete body and item list `P`: one Boolean
check of the items with a check (`RjLLVM.Gen.CFG.Target.Check.cfacts_of_check`), and the fact
`CI.Ok b code k i` of each other item by `cfg_fact`. `cfg_fact` selects the tactic of the
item's kind: `cfg_fact_check` (one Boolean check by evaluation, `Check.ciB_sound`) for the
straight-line instructions, the SALU items and the branches, the `cfg_fact_*` tactics of
`RjLLVM.Gen.CFG.Target.Isa` for the VALU compares and `v_cndmask_b32`. Each item has its own
heartbeat budget.
-/

namespace RjLLVM.Gen.CFG.Target

open RjIsa RjIsa.Machine RjIsa.Exec RjIsa.Logic RjIsa.Logic.Cdna5 RjIsa.Logic.Examples.Cdna5
  RjIsa.Logic.Cdna5.Auto
open RjLLVM.Gen.Target

/-- The fact `InstOkW b code k n (wCmpF .vccLo true (CmpP.f p) a c) none` of one
`v_cmp_*_e32`. -/
macro "cfg_fact_vcmp32" : tactic => `(tactic| (
  refine vcmp32_ok (f := ?f) (bd := ?bd) (name := ?name) (m := ?m) (oa := ?oa) (oc := ?oc)
    (commit := ?commit) ?hp ?hk ?hs ?hd ?hsz ?hf ?hkern ?hsalu ?hbody ?hm ?hxa ?ha ?hc ?hcm
  case hd => tgt_dec
  case hp => decide
  case hk => decide
  case hs => decide
  case hsz => rfl
  case hf => rfl
  case hkern => rfl
  case hsalu => rfl
  case hbody => body_rfl
  case hm => rfl
  case hxa => decide
  case ha => tgt_src
  case hc => tgt_src
  case hcm => exact commitIs_vccF _ rfl _
  done))

/-- The fact `InstOkW b code k n (wCmpF (.sgpr D) false (CmpP.f p) a c) none` of one
`v_cmp_*_e64`. -/
macro "cfg_fact_vcmp64" : tactic => `(tactic| (
  refine vcmp64_ok (f := ?f) (bd := ?bd) (name := ?name) (m := ?m) (oa := ?oa) (oc := ?oc)
    (commit := ?commit) ?hp ?hk ?hs ?hd ?hsz ?hf ?hkern ?hsalu ?hbody ?hm ?hxa ?ha ?hc ?hcm ?hD
  case hd => tgt_dec
  case hp => decide
  case hk => decide
  case hs => decide
  case hsz => rfl
  case hf => rfl
  case hkern => rfl
  case hsalu => rfl
  case hbody => body_rfl
  case hm => rfl
  case hxa => decide
  case ha => tgt_src
  case hc => tgt_src
  case hcm => exact commitIs_sdstF _ rfl (by decide)
  case hD => decide
  done))

/-- `scmp_ok` at class `cls` with the mirror lemma `hm`. -/
macro "cfg_fact_scmp_at" cls:num hm:ident : tactic => `(tactic| (
  refine scmp_ok (cls := $cls) (f := ?f) (bd := ?bd) (sp := ?sp) (ops := ?ops) (m := ?m)
    ?hp ?hk ?hs ?hd ?hsz ?hf ?hkern ?hbody ?hx ?hn ?hsh ?hmir ?hm ?ha ?hb
  case hd => tgt_dec
  case hp => decide
  case hk => decide
  case hs => decide
  case hsz => rfl
  case hf => rfl
  case hkern => rfl
  case hbody => rfl
  case hx => decide
  case hn => decide
  case hsh => rfl
  case hmir => rfl
  case hm => exact $hm
  case ha => cfg_ssrc
  case hb => cfg_ssrc
  done))

/-- The fact `BrOkC b code k n j t cls` of one `s_branch`, `s_cbranch_scc0` or
`s_cbranch_scc1`. -/
macro "cfg_fact_brc" : tactic => `(tactic| (
  refine brc_ok ?hcls ?hp ?hk ?hs ?hd ?hsz ?htgt ?hn ?hj ?hz
  case hcls => decide
  case hd => tgt_dec
  case hp => decide
  case hk => decide
  case hs => decide
  case hsz => rfl
  case htgt => first | decide | rfl
  case hn => decide
  case hj => rfl
  case hz => rfl))

/-- The class and mirror lemma of `s_cmp_<p>` with signedness `sg`. -/
def scmpClsName : Lean.Name → Bool → Option (Nat × Lean.Name)
  | ``CmpP.eq, true => some (91, ``mirrorS_s_cmp_eq_i32)
  | ``CmpP.ne, true => some (92, ``mirrorS_s_cmp_lg_i32)
  | ``CmpP.sgt, _ => some (93, ``mirrorS_s_cmp_gt_i32)
  | ``CmpP.sge, _ => some (94, ``mirrorS_s_cmp_ge_i32)
  | ``CmpP.slt, _ => some (95, ``mirrorS_s_cmp_lt_i32)
  | ``CmpP.sle, _ => some (96, ``mirrorS_s_cmp_le_i32)
  | ``CmpP.eq, false => some (97, ``mirrorS_s_cmp_eq_u32)
  | ``CmpP.ne, false => some (98, ``mirrorS_s_cmp_lg_u32)
  | ``CmpP.ugt, _ => some (99, ``mirrorS_s_cmp_gt_u32)
  | ``CmpP.uge, _ => some (100, ``mirrorS_s_cmp_ge_u32)
  | ``CmpP.ult, _ => some (101, ``mirrorS_s_cmp_lt_u32)
  | ``CmpP.ule, _ => some (102, ``mirrorS_s_cmp_le_u32)
  | _, _ => none

/-- The class and mirror lemma of a `SAOp`. -/
def saopClsName : Lean.Name → Option (Nat × Lean.Name)
  | ``SAOp.addU => some (189, ``mirrorS_s_add_co_u32)
  | ``SAOp.subU => some (190, ``mirrorS_s_sub_co_u32)
  | ``SAOp.addI => some (191, ``mirrorS_s_add_co_i32)
  | ``SAOp.subI => some (192, ``mirrorS_s_sub_co_i32)
  | ``SAOp.minI => some (206, ``mirrorS_s_min_i32)
  | ``SAOp.minU => some (207, ``mirrorS_s_min_u32)
  | ``SAOp.maxI => some (208, ``mirrorS_s_max_i32)
  | ``SAOp.maxU => some (209, ``mirrorS_s_max_u32)
  | _ => none

/-- The fact of one item `CI.Ok b code k i` by `Check.ciB_sound`: the checks `Check.ciB` by
`decide +kernel` and the premises that are equalities of functions by `kernel_rfl`. -/
macro "cfg_fact_check" : tactic => `(tactic| (
  refine Check.ciB_sound ?h ?hs _
  case h => decide +kernel
  case hs => kernel_rfl))

open Lean Elab Tactic in
/-- The fact of one item `CI.Ok b code k i`: the tactic of the kind of `i`, and for the SALU
forms the tactic of the class of its operation (one decode per item: a failed decode is not
backtracked). -/
elab "cfg_fact" : tactic => do
  let t ← instantiateMVars (← getMainTarget)
  unless t.isAppOfArity ``CI.Ok 4 do throwError "cfg_fact: the goal is not `CI.Ok b code k i`"
  let i ← Meta.whnf t.getAppArgs[3]!
  let args := i.getAppArgs
  let head (e : Expr) : MetaM (Option Name) := return (← Meta.whnf e).getAppFn.constName?
  -- the kinds with a Boolean check (`Check.ciB`): `cfg_fact_check`
  let checked ← match i.getAppFn.constName? with
    | some ``CI.vcmp | some ``CI.cnd => pure false
    | some ``CI.xe => pure ((← head args[1]!) != some ``XK.cmpx)
    | _ => pure true
  if checked then
    evalTactic (← `(tactic| cfg_fact_check))
    return
  evalTactic (← `(tactic| dsimp only [CI.Ok, XK.W, SOp.K, SOp.c, SOp.F, SAOp.K, mcell,
    Option.isNone]))
  match i.getAppFn.constName? with
  | some ``CI.ti => evalTactic (← `(tactic| tgt_fact))
  | some ``CI.smask =>
    match ← head args[0]! with
    | some ``SOp.mov => evalTactic (← `(tactic| cfg_fact_smask_at 1 mirrorS_s_mov_b32))
    | some ``SOp.and => evalTactic (← `(tactic| cfg_fact_smask_at 210 mirrorS_s_and_b32))
    | some ``SOp.or => evalTactic (← `(tactic| cfg_fact_smask_at 212 mirrorS_s_or_b32))
    | some ``SOp.xor => evalTactic (← `(tactic| cfg_fact_smask_at 214 mirrorS_s_xor_b32))
    | some ``SOp.andn1 =>
      evalTactic (← `(tactic| cfg_fact_smask_at 222 mirrorS_s_and_not1_b32))
    | _ => throwError "cfg_fact: the SALU operation is not a constructor of `SOp`"
  | some ``CI.brz => evalTactic (← `(tactic| cfg_fact_brt))
  | some ``CI.brc => evalTactic (← `(tactic| cfg_fact_brc))
  | some ``CI.scmp =>
    let some p ← head args[0]! | throwError "cfg_fact: the predicate is not a constructor"
    let some sg ← head args[1]! | throwError "cfg_fact: the signedness is not a constructor"
    match scmpClsName p (sg == ``Bool.true) with
    | some (cls, hm) =>
      evalTactic (← `(tactic| cfg_fact_scmp_at $(Syntax.mkNumLit (toString cls)) $(mkIdent hm)))
    | none => throwError "cfg_fact: no `s_cmp` class"
  | some ``CI.sarith =>
    let some op ← head args[0]! | throwError "cfg_fact: the operation is not a constructor"
    match saopClsName op with
    | some (cls, hm) =>
      evalTactic (← `(tactic| cfg_fact_smask_at $(Syntax.mkNumLit (toString cls)) $(mkIdent hm)))
    | none => throwError "cfg_fact: no SALU class"
  | some ``CI.vcmp =>
    match ← head args[2]! with
    | some ``Option.none => evalTactic (← `(tactic| cfg_fact_vcmp32))
    | _ => evalTactic (← `(tactic| cfg_fact_vcmp64))
  | some ``CI.cnd =>
    match ← head args[4]! with
    | some ``Option.none => evalTactic (← `(tactic| cfg_fact_cnd_at 563))
    | _ => evalTactic (← `(tactic| cfg_fact_cnd_at 724))
  | some ``CI.xe =>
    let x ← Meta.whnf args[1]!
    match x.getAppFn.constName? with
    | some ``XK.cmpx => evalTactic (← `(tactic| cfg_fact_cmpx))
    | some ``XK.saven1 => evalTactic (← `(tactic| cfg_fact_saven1))
    | some ``XK.sexec =>
      match ← head x.getAppArgs[0]! with
      | some ``SOp.and => evalTactic (← `(tactic| cfg_fact_sexec_at 210 mirrorS_s_and_b32))
      | some ``SOp.or => evalTactic (← `(tactic| cfg_fact_sexec_at 212 mirrorS_s_or_b32))
      | some ``SOp.xor => evalTactic (← `(tactic| cfg_fact_sexec_at 214 mirrorS_s_xor_b32))
      | some ``SOp.andn1 =>
        evalTactic (← `(tactic| cfg_fact_sexec_at 222 mirrorS_s_and_not1_b32))
      | _ => throwError "cfg_fact: the EXEC operation has no `s_*_b32 exec_lo` form"
    | _ => throwError "cfg_fact: the EXEC writer is not a constructor of `XK`"
  | _ => throwError "cfg_fact: the item is not a constructor of `CI`"

open Lean Elab Tactic in
/-- **The facts of a body with control flow**: `∀ b, CFacts b body 0 P` for a concrete body and
list `P` (`Check.cfacts_of_check`): the checks of the items with a check (`Check.cfactsB`) by one
`decide +kernel`, the premises that are equalities of functions by one `kernel_rfl`, and the fact
of each other item (`Check.deferred`: the VALU compares, `v_cndmask_b32`) by `cfg_fact`, with a
heartbeat budget of 2000000 and a recursion limit of 100000 per item; before it, the word index
is reduced to a literal. -/
elab "cfg_facts" : tactic => do
  evalTactic (← `(tactic| intro b))
  evalTactic (← `(tactic| refine Check.cfacts_of_check ?h ?hs ?hr))
  evalTactic (← `(tactic| case h => decide +kernel))
  evalTactic (← `(tactic| case hs => kernel_rfl))
  evalTactic (← `(tactic| repeat' first | exact True.intro | apply And.intro))
  let gs ← getGoals
  for g in gs do
    unless ← g.isAssigned do
      withTheReader Core.Context
          (fun c => { c.setOptions (maxRecDepth.set (maxHeartbeats.set c.options 2000000) 100000)
            with maxRecDepth := 100000, maxHeartbeats := 2000000 * 1000 }) <|
        withCurrHeartbeats do
          setGoals [g]
          -- `deferred i = true → CI.Ok b code k i`
          evalTactic (← `(tactic| intro hd))
          let g ← getMainGoal
          let t ← instantiateMVars (← g.getType)
          unless t.isAppOfArity ``CI.Ok 4 do throwError "cfg_facts: the goal is not `CI.Ok`"
          let d ← Meta.whnf (mkApp (mkConst ``Check.deferred) t.getAppArgs[3]!)
          if d.isConstOf ``Bool.false then
            evalTactic (← `(tactic| cases hd))
          else
            let k ← Meta.reduce t.getAppArgs[2]!
            let g ← g.replaceTargetDefEq (mkAppN t.getAppFn #[t.getAppArgs[0]!, t.getAppArgs[1]!,
              k, t.getAppArgs[3]!])
            setGoals [g]
            evalTactic (← `(tactic| cfg_fact))
          unless (← getUnsolvedGoals).isEmpty do throwError "cfg_facts: a fact is not closed"
  setGoals []

end RjLLVM.Gen.CFG.Target
