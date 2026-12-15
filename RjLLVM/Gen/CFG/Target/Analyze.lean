-- SPDX-License-Identifier: MIT
import RjLLVM.Gen.CFG.Target.Prog
import RjLLVM.Gen.CFG.Fold
import RjLLVM.Gen.Target.Analyze

/-!
# Control flow, target side: the analysis of the body

`cfTgtAnalyze ps body` decodes the body (`decodeC`: one `CI` per instruction; the straight-line
instructions through `RjLLVM.Gen.Target.classify`) and runs an abstract interpretation over the
list in code order (`CState.run`). The abstract state describes one lane `l < 32` of the wave in
the environment of lane `l`:

* `g`: the condition of the lane's EXEC bit (`BExpr`; `tt` at the entry);
* `sg`: the scalar SGPR values of the straight-line analysis (`SV`: the kernarg pointer, kernarg
  dwords, the uniform value of a SALU operation `TI.vbin (.s _)`); `sm`: SGPRs that hold a
  lane mask, as the condition of the lane's bit; `vcc`: the same for VCC_LO;
* `vg`: each VGPR's lane value as a `CExpr` (`unk` where no instruction wrote it). A VALU write
  or a per-lane load into `v[D]` under the condition `g` gives `ite g new old`
  (`CState.setV`), since the lanes outside EXEC keep their values; a VOPD pair computes both
  slots' values from the state before it, then sets X's destination and Y's;
* the scalar loads, the per-lane loads and the store as in `RjLLVM.Gen.Target.Analyze`. The store
  needs EXEC to hold every lane (`taut`) and the stored value defined on every lane (`defOn`).

`s_cbranch_execz` (`CI.brz`) does not change the state: the analysis checks that its target is
the start of a later item and that every item it skips is *inert* (`CI.inert`: waits, VALU
operations, per-lane loads, CMPX; not a SALU operation, which writes an SGPR whatever EXEC
is). When the branch is taken EXEC is empty, so every lane's condition `g` is false and the
inert items, which write only the lanes of EXEC, leave every lane as it is: the state after
them describes the wave at the target
(`RjLLVM.Gen.CFG.Target.Sound`).

A compare (`CI.vcmp`) sets its mask cell to `g ∧ compare`; `v_cndmask_b32` (`CI.cnd`) writes
`ite m c a` under `g`, where `m` is the mask cell's lane condition.

Uniform control flow (`runF`, `stepR`; used when `CState.run` fails): the state also has a path
condition `pc` and the abstract SCC `scc` (set by `s_cmp_*`, `CI.scmp`). `s_branch`,
`s_cbranch_scc0` and `s_cbranch_scc1` (`CI.brc`) branch on `takenC`. A decided condition
(`BExpr.decide?`, for example on a loop counter that is a ground value) is followed, backward
too, so a loop with a constant trip count is unrolled; an undecided branch must be forward, and
the target gets the state under `pc ∧ c` in a list of pending states, which joins the state of
the fall-through path at the target word (`mergeAt`, `CState.merge`). `CI.sarith`
(`s_add_co_*`, `s_sub_co_*`, `s_{min,max}_*`) writes the uniform value `SAOp.exprN`.

The SGPRs the analysis tracks are `s0`-`s101`; any other SGPR gives `none`. All functions are
structurally recursive, so the kernel evaluates `cfTgtAnalyze ps body = some r`.
-/

namespace RjLLVM.Gen.CFG.Target

open RjIsa RjIsa.Exec RjIsa.Logic.Cdna5.Auto
open RjLLVM.Gen.Target (TI SV VOp srcOf classify paramAt smemCnt sgExpr)

attribute [local instance high] RjLLVM.ISA.fillRegs

/-! ## Decoding -/

/-- The predicate of a `v_cmpx_*_e32` class. -/
def cmpxP : Nat → Option CmpP
  | 536 => some .slt
  | 537 => some .eq
  | 538 => some .sle
  | 539 => some .sgt
  | 540 => some .ne
  | 541 => some .sge
  | 542 => some .ult
  | 543 => some .eq
  | 544 => some .ule
  | 545 => some .ugt
  | 546 => some .ne
  | 547 => some .uge
  | _ => none

/-- The operation of a SALU class with two sources. -/
def salu2 : Nat → Option SOp
  | 210 => some .and
  | 212 => some .or
  | 214 => some .xor
  | 222 => some .andn1
  | _ => none

/-- The predicate of a `v_cmp_*_e32` class (into VCC): the inverse of `CmpP.cmpE32Cls`. -/
def cmpE32P : Nat → Option CmpP
  | 455 => some .slt
  | 457 => some .sle
  | 458 => some .sgt
  | 460 => some .sge
  | 461 => some .ult
  | 462 => some .eq
  | 463 => some .ule
  | 464 => some .ugt
  | 465 => some .ne
  | 466 => some .uge
  | _ => none

/-- The predicate of a `v_cmp_*_e64` class (into an SGPR): the inverse of `CmpP.cmpE64Cls`. -/
def cmpE64P : Nat → Option CmpP
  | 1043 => some .slt
  | 1045 => some .sle
  | 1046 => some .sgt
  | 1048 => some .sge
  | 1049 => some .ult
  | 1050 => some .eq
  | 1051 => some .ule
  | 1052 => some .ugt
  | 1053 => some .ne
  | 1054 => some .uge
  | _ => none

/-- The predicate and signedness of a `s_cmp_*` class (91-102). -/
def scmpP : Nat → Option (CmpP × Bool)
  | 91 => some (.eq, true)
  | 92 => some (.ne, true)
  | 93 => some (.sgt, true)
  | 94 => some (.sge, true)
  | 95 => some (.slt, true)
  | 96 => some (.sle, true)
  | 97 => some (.eq, false)
  | 98 => some (.ne, false)
  | 99 => some (.ugt, false)
  | 100 => some (.uge, false)
  | 101 => some (.ult, false)
  | 102 => some (.ule, false)
  | _ => none

/-- The target word of a SOPP branch at word `k` of `n` words with SIMM16 `j`. -/
def brTgt (k n j : Nat) : Option Nat :=
  if j < 32768 then some (k + n + j)
  else if 65536 - j ≤ k + n then some (k + n - (65536 - j)) else none

/-- A SALU source: `exec_lo`, an SGPR, or an inline constant. -/
def ssrcOf (o : Operand.Cdna5.Opnd) : Option SrcK :=
  if o.ev = 126 ∧ o.lit64 = none then some .execLo else srcOf o

/-- A SALU destination SGPR `s0`-`s101`. -/
def sdstOf (o : Operand.Cdna5.Opnd) : Option Nat := sdstOf? o

/-- The item of a decoded instruction of `n` words at word `k`, or `none` outside the supported
set. -/
def cclassify (d : Decode.Cdna5.DecodedInst) (n k : Nat) : Option CI :=
  let i := Step.Cdna5.instOfDecoded d
  match d.cls with
  | 1 => do
    let D ← sdstOf (Cdna5.opnd i.dsts 0)
    let a ← ssrcOf (Cdna5.opnd i.srcs 0)
    some (.smask .mov n D a a)
  | 48 => do
    let D ← sdstOf (Cdna5.opnd i.dsts 0)
    let S ← ssrcOf (Cdna5.opnd i.srcs 0)
    some (.xe n (.saven1 D S))
  | 157 =>
    let j := (d.words.getD 0 0).toNat % 65536
    if j < 32768 then some (.brz n j (k + n + j)) else none
  | 152 | 153 | 154 =>
    let j := (d.words.getD 0 0).toNat % 65536
    (brTgt k n j).map (.brc d.cls n j)
  | c =>
    match scmpP c, SAOp.ofCls c with
    | some (p, sg), _ => do
      let a ← ssrcOf (Cdna5.opnd i.srcs 0)
      let b ← ssrcOf (Cdna5.opnd i.srcs 1)
      some (.scmp p sg n a b)
    | none, some op => do
      let D ← sdstOf (Cdna5.opnd i.dsts 0)
      let a ← ssrcOf (Cdna5.opnd i.srcs 0)
      let b ← ssrcOf (Cdna5.opnd i.srcs 1)
      some (.sarith op n D a b)
    | none, none =>
    match salu2 c with
    | some op => do
      let a ← ssrcOf (Cdna5.opnd i.srcs 0)
      let b ← ssrcOf (Cdna5.opnd i.srcs 1)
      if (Cdna5.opnd i.dsts 0).ev = 126 then some (.xe n (.sexec op a b))
      else do
        let D ← sdstOf (Cdna5.opnd i.dsts 0)
        some (.smask op n D a b)
    | none =>
      match cmpxP c with
      | some p => do
        let a ← srcOf (Cdna5.opnd i.srcs 0)
        let b ← srcOf (Cdna5.opnd i.srcs 1)
        some (.xe n (.cmpx p a b))
      | none =>
        match cmpE32P c, cmpE64P c with
        | some p, _ => do
          let a ← srcOf (Cdna5.opnd i.srcs 0)
          let b ← srcOf (Cdna5.opnd i.srcs 1)
          some (.vcmp p n none a b)
        | none, some p => do
          let D ← sdstOf (Cdna5.opnd i.dsts 0)
          let a ← srcOf (Cdna5.opnd i.srcs 0)
          let b ← srcOf (Cdna5.opnd i.srcs 1)
          some (.vcmp p n (some D) a b)
        | none, none =>
          if c = 563 then do
            let r ← vgprOf? (Cdna5.opnd i.dsts 0)
            let a ← srcOf (Cdna5.opnd i.srcs 0)
            let b ← srcOf (Cdna5.opnd i.srcs 1)
            some (.cnd n r a b none)
          else if c = 724 then do
            let r ← vgprOf? (Cdna5.opnd i.dsts 0)
            let a ← srcOf (Cdna5.opnd i.srcs 0)
            let b ← srcOf (Cdna5.opnd i.srcs 1)
            match srcOf (Cdna5.opnd i.srcs 2) with
            | some (.sgpr x) => some (.cnd n r a b (some x))
            | _ => none
          else (classify d n).map .ti

/-- Decode from word `k`; `fuel` bounds the number of instructions. -/
def decodeFromC (body : Array (BitVec 32)) : Nat → Nat → Option (List CI)
  | 0, _ => none
  | fuel + 1, k =>
    if k = body.size then some []
    else if body.size < k then none
    else
      match Decode.Cdna5.decodeWindow Decode.Cdna5.gfx1250Features (body.extract k body.size) with
      | .ok (d, n) =>
        if n = 0 then none
        else do
          let i ← cclassify d n k
          let P ← decodeFromC body fuel (k + n)
          some (i :: P)
      | .error _ => none

/-- The body as a list of items. -/
def decodeC (body : Array (BitVec 32)) : Option (List CI) := decodeFromC body (body.size + 1) 0

/-! ## The abstract state -/

/-- The abstract state of one lane. -/
structure CState where
  /-- The lane's EXEC bit. -/
  g : BExpr
  sg : Nat → SV
  /-- The lane's bit of an SGPR that holds a lane mask. -/
  sm : Nat → Option BExpr
  /-- The lane's bit of VCC_LO, when it holds a lane mask. -/
  vcc : Option BExpr
  vg : Nat → CExpr
  kmax : Nat
  loads : List Nat
  out : Option (Nat × CExpr)
  /-- The path condition: a uniform condition that holds on the path the analysis follows. -/
  pc : BExpr := .tt
  /-- SCC, when the last SCC write was a compare: the compare (the same on every lane). -/
  scc : Option BExpr := none

/-- The entry state: EXEC all lanes, `s[0:1]` the kernarg pointer, `v0` the lane id. -/
def CState.init : CState where
  g := .tt
  sg := fun j => if j = 0 then .kLo else if j = 1 then .kHi else .unk
  sm := fun _ => none
  vcc := none
  vg := fun r => if r = 0 then .leaf .lane else .unk
  kmax := 0
  loads := []
  out := none

/-- A VALU source as a selected value. -/
def srcC (ps : List Param) (A : CState) : SrcK → Option CExpr
  | .vgpr r => some (A.vg r)
  | .sgpr j => if j ≤ 101 then (sgExpr ps (A.sg j)).map .leaf else none
  | .const v => some (.leaf (.const v.toNat))
  | .execLo => none

/-- A SALU source: the value of an SGPR `s0`-`s101` or a constant, the same on every lane. -/
def ssrcC (ps : List Param) (A : CState) : SrcK → Option LExpr
  | .sgpr j => if j ≤ 101 then sgExpr ps (A.sg j) else none
  | .const v => some (.const v.toNat)
  | _ => none

/-- A VALU source that is one `LExpr` on every lane. -/
def srcL (ps : List Param) (A : CState) (a : SrcK) : Option LExpr :=
  match srcC ps A a with
  | some (.leaf e) => some e
  | _ => none

/-- A SALU source as a lane mask. -/
def maskOf (A : CState) : SrcK → Option BExpr
  | .execLo => some A.g
  | .sgpr j => if j ≤ 101 then A.sm j else none
  | .const v => if v = 0 then some .ff else if v = BitVec.allOnes 32 then some .tt else none
  | .vgpr _ => none

/-- The lane condition of a mask cell (`mcell`). -/
def mbit (A : CState) : Option Nat → Option BExpr
  | none => A.vcc
  | some j => if j ≤ 101 then A.sm j else none

/-- The value after a write of `e` under the condition `g` over `old`: each arm pruned under its
condition (`CExpr.prune`). -/
def guardV (g : BExpr) (e old : CExpr) : CExpr :=
  if g = .tt then e
  else
    let as := g.atoms ++ e.atoms ++ old.atoms
    CExpr.mkIte g (e.prune as g) (old.prune as (.not g))

/-- `v[D]` written with `e` on the lanes of EXEC. -/
def CState.setV (A : CState) (D : Nat) (e : CExpr) : CState :=
  { A with vg := fun r => if r = D then guardV A.g e (A.vg r) else A.vg r }

/-- `s[D]` set to the lane mask `b`. -/
def CState.setS (A : CState) (D : Nat) (b : BExpr) : CState :=
  { A with sg := fun j => if j = D then .unk else A.sg j,
           sm := fun j => if j = D then some b else A.sm j }

/-- The pointer parameter whose kernarg dwords `s[S:S+1]` hold. -/
def ptrAtC (ps : List Param) (A : CState) (S : Nat) : Option Nat :=
  if S + 1 ≤ 101 then
    match A.sg S, A.sg (S + 1) with
    | .karg o, .karg o' => if o' = o + 4 then paramAt ps .ptr o else none
    | _, _ => none
  else none

/-- A value defined on every lane: `defOn`, under the folds of loop results. -/
def defAll : CExpr → Bool
  | .fold _ body => defAll body
  | e => defOn e.atoms .tt e

theorem defAll_sound : ∀ {v : CExpr}, defAll v = true → ∀ ρ, ∃ w, v.evalP ρ = some w
  | .fold _ body, h, ρ => by
    simp only [defAll] at h
    exact defAll_sound h _
  | .leaf _, h, ρ | .ite .., h, ρ | .unk, h, ρ =>
    defOn_sound h (fun x hx => by cases hx) (fun x hx => hx) ρ rfl

/-- One straight-line instruction. -/
def CState.stepTI (ps : List Param) (A : CState) : TI → Option CState
  | .sload _ _ D cnt S off =>
    match A.sg S, A.sg (S + 1), A.out with
    | .kLo, .kHi, none =>
      if off % 4 = 0 ∧ 0 < cnt ∧ D + cnt ≤ 102 ∧ S + 1 ≤ 101 then
        some { A with
          sg := fun j => if D ≤ j ∧ j < D + cnt then .karg (off + 4 * (j - D)) else A.sg j,
          sm := fun j => if D ≤ j ∧ j < D + cnt then none else A.sm j,
          kmax := max A.kmax (off + 4 * cnt) }
      else none
    | _, _, _ => none
  | .wait cls _ imm => if (RjLLVM.Gen.Target.waitT cls imm).satisfied {} then some A else none
  | .nop .. => some A
  | .smov D S =>
    if D + 1 ≤ 101 ∧ S + 1 ≤ 101 then
      some { A with
        sg := fun j => if j = D then A.sg S else if j = D + 1 then A.sg (S + 1) else A.sg j,
        sm := fun j => if j = D then A.sm S else if j = D + 1 then A.sm (S + 1) else A.sm j }
    else none
  | .vmov _ D a =>
    if D < 1024 then (srcC ps A a).map (A.setV D) else none
  | .vbin (.bin op) _ D a c =>
    if D < 1024 then
      match srcC ps A a, srcC ps A c with
      | some ea, some ec => (CExpr.map2 op.expr ea ec).map (A.setV D)
      | _, _ => none
    else none
  | .vbin (.un op) _ D a _ =>
    if D < 1024 then
      match srcC ps A a with
      | some ea => (ea.map1 fun e => some (op.expr e)).map (A.setV D)
      | none => none
    else none
  | .vbin (.s op) _ D a c =>
    if D ≤ 101 then
      match ssrcC ps A a, ssrcC ps A c with
      | some ea, some ec =>
        (op.expr ea ec).map fun e =>
          { A with sg := fun j => if j = D then .val e else A.sg j,
                   sm := fun j => if j = D then none else A.sm j }
      | _, _ => none
    else none
  | .vbin (.dual x y DY aY cY) _ DX aX cX =>
    if DX < 1024 ∧ DY < 1024 then
      match srcC ps A aX, srcC ps A cX, srcC ps A aY, srcC ps A cY with
      | some a1, some c1, some a2, some c2 =>
        match CExpr.map2 x.expr a1 c1, CExpr.map2 y.expr a2 c2 with
        | some e1, some e2 => some ((A.setV DX e1).setV DY e2)
        | _, _ => none
      | _, _, _, _ => none
    else none
  | .vtern op _ D a c e =>
    if D < 1024 then
      match srcC ps A a, srcC ps A c, srcC ps A e with
      | some ea, some ec, some ee => (CExpr.map3 op.expr ea ec ee).map (A.setV D)
      | _, _, _ => none
    else none
  | .lload _ D S V =>
    match A.out, A.vg V with
    | none, .leaf .lane =>
      if D < 1024 then
        (ptrAtC ps A S).map fun p => { A.setV D (.leaf (.buf p)) with loads := p :: A.loads }
      else none
    | _, _ => none
  | .lstore _ S V R =>
    match A.out, A.vg V with
    | none, .leaf .lane =>
      if taut A.g.atoms A.g ∧ defAll (A.vg R) then
        (ptrAtC ps A S).map fun p => { A with out := some (p, A.vg R) }
      else none
    | _, _ => none
  | .bload .. | .bstore .. => none

/-- The items a taken branch may skip: they write only the lanes of EXEC. -/
def CI.inert : CI → Bool
  | .ti (.wait ..) | .ti (.nop ..) | .ti (.vmov ..) | .ti (.vbin (.bin _) ..)
  | .ti (.vbin (.un _) ..) | .ti (.vbin (.dual ..) ..) | .ti (.vtern ..) | .ti (.lload ..) => true
  | .xe _ (.cmpx ..) => true
  | .cnd .. => true
  | _ => false

/-- One item at word `k`, followed by the items `P`. -/
def CState.step (ps : List Param) (A : CState) (k : Nat) (P : List CI) : CI → Option CState
  | .ti i => A.stepTI ps i
  | .smask op _ D a c =>
    if D ≤ 101 then
      if op = .mov then
        match maskOf A a, ssrcC ps A a with
        | none, none => none
        | m, e =>
          some { A with sg := fun j => if j = D then (e.map SV.val).getD .unk else A.sg j,
                        sm := fun j => if j = D then m else A.sm j }
      else
        match maskOf A a, maskOf A c with
        | some x, some y => some (A.setS D (op.B x y))
        | _, _ => none
    else none
  | .xe _ (.cmpx p a c) =>
    match srcL ps A a, srcL ps A c with
    | some ea, some ec => some { A with g := BExpr.mkAnd A.g (.cmp p ea ec) }
    | _, _ => none
  | .xe _ (.saven1 D S) =>
    if D ≤ 101 then
      match maskOf A S with
      | some m => some { A.setS D A.g with g := .and m (.not A.g) }
      | none => none
    else none
  | .xe _ (.sexec op a c) =>
    match maskOf A a, maskOf A c with
    | some x, some y => some { A with g := op.B x y }
    | _, _ => none
  | .brz n j t =>
    if 0 < n ∧ t = k + n + j then
      match skipW P j with
      | some (Q, _) => if Q.all CI.inert then some A else none
      | none => none
    else none
  | .vcmp p _ D a c =>
    match srcL ps A a, srcL ps A c with
    | some ea, some ec =>
      match D with
      | none => some { A with vcc := some (BExpr.mkAnd A.g (.cmp p ea ec)) }
      | some j => if j ≤ 101 then some (A.setS j (BExpr.mkAnd A.g (.cmp p ea ec))) else none
    | _, _ => none
  | .cnd _ r a c x =>
    if r < 1024 then
      match srcC ps A a, srcC ps A c, mbit A x with
      | some ea, some ec, some m => some (A.setV r (CExpr.mkIte m ec ea))
      | _, _, _ => none
    else none
  | .scmp p sg _ a c =>
    if scmpSg p sg then
      match ssrcC ps A a, ssrcC ps A c with
      | some ea, some ec => some { A with scc := some (.cmp p ea ec) }
      | _, _ => none
    else none
  | .sarith op _ D a c =>
    if D ≤ 101 then
      match ssrcC ps A a, ssrcC ps A c with
      | some ea, some ec =>
        some { A with sg := fun j => if j = D then .val (op.exprN ea ec) else A.sg j,
                      sm := fun j => if j = D then none else A.sm j }
      | _, _ => none
    else none
  | .brc .. => none

/-- A list of items from word `k`. -/
def CState.run (ps : List Param) : CState → Nat → List CI → Option CState
  | A, _, [] => some A
  | A, k, i :: P =>
    match A.step ps k P i with
    | some A' => A'.run ps (k + i.size) P
    | none => none

/-! ## Control flow between items -/

/-- The items after which SCC is the SCC before them, or the compare they set: the compare, the
waits, and the VALU operations that write one VGPR (`v_mov`, the binary and unary VALU
operations, the ternary ones). -/
def CI.keepsScc : CI → Bool
  | .scmp .. | .ti (.wait ..) | .ti (.nop ..) | .ti (.vmov ..) | .ti (.vbin (.bin _) ..)
  | .ti (.vbin (.un _) ..) | .ti (.vtern ..) => true
  | _ => false

/-- One item that is not a SOPP branch: `CState.step`, the path condition kept, SCC forgotten
unless the item keeps it. -/
def CState.stepF (ps : List Param) (A : CState) (k : Nat) (P : List CI) (i : CI) :
    Option CState :=
  (A.step ps k P i).map fun A' => { A' with pc := A.pc, scc := if i.keepsScc then A'.scc else none }

/-- The join of two states at a word, on two paths whose path conditions exclude each other:
each register selects on `A.pc`; scalar values that differ become unknown. -/
def CState.merge (A B : CState) : Option CState :=
  if A.out = B.out then
    some { g := BExpr.bite A.pc A.g B.g
           sg := fun j => if A.sg j = B.sg j then A.sg j else .unk
           sm := fun j =>
             match A.sm j, B.sm j with
             | some x, some y => some (BExpr.bite A.pc x y)
             | _, _ => none
           vcc :=
             match A.vcc, B.vcc with
             | some x, some y => some (BExpr.bite A.pc x y)
             | _, _ => none
           vg := fun r => CExpr.mkIte A.pc (A.vg r) (B.vg r)
           kmax := max A.kmax B.kmax
           loads := A.loads ++ B.loads
           out := A.out
           pc := .or A.pc B.pc
           scc :=
             match A.scc, B.scc with
             | some x, some y => some (BExpr.bite A.pc x y)
             | _, _ => none }
  else none

/-- The path conditions of `A` and `B` exclude each other. -/
def exclOk (A B : CState) : Bool :=
  let e := BExpr.not (.and A.pc B.pc)
  taut e.atoms e

/-- Join the pending states at word `k` into the current state. -/
def mergeAt (k : Nat) : Option CState → List (Nat × CState) →
    Option (Option CState × List (Nat × CState))
  | cur, [] => some (cur, [])
  | cur, (w, B) :: rest =>
    if w = k then
      match cur with
      | none => mergeAt k (some B) rest
      | some A =>
        if exclOk A B then
          match A.merge B with
          | some C => mergeAt k (some C) rest
          | none => none
        else none
    else (mergeAt k cur rest).map fun x => (x.1, (w, B) :: x.2)

/-- The condition under which a SOPP branch of class `cls` is taken. -/
def takenC (A : CState) : Nat → Option BExpr
  | 152 => some .tt
  | 153 => A.scc.map .not
  | 154 => A.scc
  | _ => none

/-! ## Loops with an undecided exit test

At a word `k` where the items run up to a backward `s_cbranch_scc*` to `k` (`splitBody`), the
analysis with loops (`lp`) describes every iteration by one abstract state, the *invariant*
`invState A0 L K` (`A0` the state on entry):

* the accumulator VGPR `L.ra` is `arg accIx`, its value in iteration `j` (`init` on entry);
* the counter SGPR `L.rc` is `e0 + arg idxIx` (`L.up`) or `e0 - arg idxIx` (`e0` on entry);
* the registers of `K` keep their entry values, every other register is unknown.

The body (`runS`, items without a branch) runs once from the invariant to `A_B`; `loopCheck`
checks that `A_B` gives the invariant of the next iteration: the counter is ring-equal to
`e0 ± (arg idxIx + 1)`, the accumulator is `leaf step`, the kept registers are unchanged and
read no placeholder. The branch condition (`takenC`) is a continue test of `cntOf`: the loop
runs `eqCount E` iterations; `E` must read a kernel argument (a ground count is left to
unrolling). After the loop (`exitState`) the accumulator is
`fold ⟨xBase, E, init, step⟩ (leaf (arg xBase))`, a register that reads a placeholder is
unknown. The registers `K` and the candidates `L` come from trial runs (`loopItem`). -/

/-- A scalar value that reads no placeholder. -/
def svFree : SV → Bool
  | .val e => e.argsAll noLV
  | _ => true

/-- An optional lane condition that reads no placeholder. -/
def obFree : Option BExpr → Bool
  | some b => b.argsAll noLV
  | none => true

/-- The registers the invariant keeps. -/
structure LKeep where
  v : List Nat
  s : List Nat
  m : List Nat
  vcc : Bool
  deriving DecidableEq, Repr

/-- The accumulator VGPR, the counter SGPR, the direction, the initial values. -/
structure LShape where
  ra : Nat
  rc : Nat
  up : Bool
  init : LExpr
  e0 : LExpr
  deriving DecidableEq, Repr

/-- The counter in iteration `arg idxIx`. -/
def LShape.form (L : LShape) : LExpr :=
  if L.up then .ac .add L.e0 (.arg idxIx) else .sub L.e0 (.arg idxIx)

/-- The counter after iteration `arg idxIx`. -/
def LShape.next (L : LShape) : LExpr :=
  if L.up then .ac .add L.e0 (.ac .add (.arg idxIx) (.const 1))
  else .sub L.e0 (.ac .add (.arg idxIx) (.const 1))

/-- **The invariant** of a loop entered with `A0`. -/
def invState (A0 : CState) (L : LShape) (K : LKeep) : CState :=
  { A0 with
    vg := fun r => if r = L.ra then .leaf (.arg accIx) else if r ∈ K.v then A0.vg r else .unk
    sg := fun j => if j = L.rc then .val L.form else if j ∈ K.s then A0.sg j else .unk
    sm := fun j => if j ∈ K.m then A0.sm j else none
    vcc := if K.vcc then A0.vcc else none
    scc := none }

/-- A branch item. -/
def CI.isBr : CI → Bool
  | .brz .. | .brc .. => true
  | _ => false

/-- The items before the first branch, and that branch (`brc`). -/
def splitBody : List CI → Option (List CI × Nat × Nat × Nat × Nat)
  | [] => none
  | .brc cls n j t :: _ => some ([], cls, n, j, t)
  | .brz .. :: _ => none
  | i :: P => (splitBody P).map fun (Q, x) => (i :: Q, x)

/-- Items without a branch from word `k`, each by `stepF`. -/
def runS (ps : List Param) : CState → Nat → List CI → Option CState
  | A, _, [] => some A
  | A, k, i :: Q =>
    if 0 < i.size ∧ i.isBr = false then
      match A.stepF ps k Q i with
      | some A' => runS ps A' (k + i.size) Q
      | none => none
    else none

/-- The registers that keep their value: `K` without the ones `B` changes from `A`. -/
def keepAfter (A B : CState) (K : LKeep) : LKeep :=
  { v := K.v.filter fun r => B.vg r = A.vg r
    s := K.s.filter fun j => B.sg j = A.sg j
    m := K.m.filter fun j => B.sm j = A.sm j
    vcc := K.vcc && B.vcc = A.vcc }

/-- The registers of `A0` without placeholders (VGPRs below 256). -/
def keep0 (A0 : CState) : LKeep :=
  { v := (List.range 256).filter fun r => A0.vg r != .unk && (A0.vg r).argsAll noLV
    s := (List.range 102).filter fun j => A0.sg j != .unk && svFree (A0.sg j)
    m := (List.range 102).filter fun j => (A0.sm j).isSome && obFree (A0.sm j)
    vcc := A0.vcc.isSome && obFree A0.vcc }

/-- **The checks of a loop**: the body from the invariant gives `B`; `B` gives the invariant of
the next iteration. -/
def loopCheck (A0 : CState) (L : LShape) (K : LKeep) (B : CState) : Bool :=
  (B.vg L.ra matches .leaf _) &&
  (match B.sg L.rc with
   | .val eB => LExpr.beq (rnormE eB) (rnormE L.next)
   | _ => false) &&
  L.init.argsAll noLV && L.e0.argsAll noLV && L.ra ∉ K.v && L.rc ∉ K.s && L.rc ≤ 101 &&
  K.v.all (fun r => B.vg r == A0.vg r && (A0.vg r).argsAll noLV) &&
  K.s.all (fun j => j ≤ 101 && B.sg j == A0.sg j && svFree (A0.sg j)) &&
  K.m.all (fun j => j ≤ 101 && B.sm j == A0.sm j && obFree (A0.sm j)) &&
  (!K.vcc || (B.vcc == A0.vcc && obFree A0.vcc)) &&
  B.g == A0.g && B.out == none && B.pc == A0.pc

/-- The step of the accumulator. -/
def stepOfB (L : LShape) (B : CState) : LExpr :=
  match B.vg L.ra with
  | .leaf e => e
  | _ => .const 0

/-- **The state after the loop**: the accumulator is the fold, registers that read a placeholder
are unknown. -/
def exitState (L : LShape) (b : LoopBind) (B : CState) : CState :=
  { B with
    vg := fun r => if r = L.ra then .fold b (.leaf (.arg xBase))
      else if (B.vg r).argsAll noLV then B.vg r else .unk
    sg := fun j => if j = L.rc then .unk else if svFree (B.sg j) then B.sg j else .unk
    sm := fun j => if obFree (B.sm j) then B.sm j else none
    vcc := if obFree B.vcc then B.vcc else none
    scc := none }

/-- The fixed point of the kept registers, at most `n` rounds. -/
def keepFix (ps : List Param) (A0 : CState) (L : LShape) (k : Nat) (Q : List CI) :
    Nat → LKeep → Option (LKeep × CState)
  | 0, _ => none
  | n + 1, K =>
    match runS ps (invState A0 L K) k Q with
    | none => none
    | some B =>
      let K' := keepAfter (invState A0 L K) B K
      if K' = K then some (K, B) else keepFix ps A0 L k Q n K'

/-- One candidate shape: the invariant, the checks, the count, the state after the loop. -/
def loopTry (ps : List Param) (A0 : CState) (k cls : Nat) (Q : List CI) (K0 : LKeep)
    (L : LShape) : Option CState :=
  match keepFix ps A0 L k Q 4 K0 with
  | none => none
  | some (K, B) =>
    if loopCheck A0 L K B && A0.vg L.ra == .leaf L.init && sgExpr ps (A0.sg L.rc) == some L.e0 then
      match takenC B cls with
      | none => none
      | some c =>
        match cntOf c with
        | none => none
        | some (E, _) =>
          -- a ground count is left to unrolling (`runF` without loops)
          if E.argsAll (fun _ => false) then none
          else some (exitState L ⟨xBase, E, L.init, stepOfB L B⟩ B)
    else none

/-- **A loop at word `k`**: the word after the loop and the state there. -/
def loopItem (ps : List Param) (k : Nat) (A0 : CState) (P : List CI) : Option (Nat × CState) :=
  if ps.length ≤ accIx ∧ A0.out = none ∧ A0.g.argsAll noLV = true ∧ A0.pc.argsAll noLV = true then
    match splitBody P with
    | none => none
    | some (Q, cls, n, _, t) =>
      if t = k ∧ 0 < n then
        let K0 := keep0 A0
        let T := invState A0 ⟨1024, 102, true, .const 0, .const 0⟩ K0
        match runS ps T k Q with
        | none => none
        | some B0 =>
          let cv := K0.v.filter fun r => B0.vg r != T.vg r
          let cs := K0.s.filter fun j => B0.sg j != T.sg j
          let K1 := keepAfter T B0 K0
          let K1 := { K1 with v := K1.v.filter (· ∉ cv), s := K1.s.filter (· ∉ cs) }
          let cands := cv.flatMap fun ra => cs.flatMap fun rc => [true, false].filterMap fun up =>
            match A0.vg ra, sgExpr ps (A0.sg rc) with
            | .leaf init, some e0 => some (LShape.mk ra rc up init e0)
            | _, _ => none
          (cands.findSome? fun L => loopTry ps A0 k cls Q K1 L).map fun AX => (k + sizeOf Q + n, AX)
      else none
  else none

/-- The result of one step of `runF`: the end with a result, or the next word, state and pending
states. -/
inductive SR where
  | done (r : Option CState)
  | next (k : Nat) (cur : Option CState) (pend : List (Nat × CState))

/-- **One step of the analysis with uniform branches.** At word `k` with the current state `cur`
(`none`: no path reaches `k` from the item before it) and the pending states `pend` of the
forward branches to later words: the pending states of word `k` join the current state, then the
item at `k` runs. A branch whose condition is decided (`BExpr.decide?`) is followed (a backward
branch too: the analysis then unrolls the loop); an undecided branch must be forward, the target
gets the state with the path condition `pc ∧ c`, the fall-through `pc ∧ ¬c`. An EXEC branch
(`brz`) is not accepted here (`CState.run` accepts it). -/
def stepR (ps : List Param) (Pall : List CI) (k : Nat) (cur : Option CState)
    (pend : List (Nat × CState)) : SR :=
  if pend.all (fun e => k ≤ e.1) then
    match mergeAt k cur pend with
    | none => .done none
    | some (cur', pend') =>
      match skipW Pall k with
      | none => .done none
      | some (_, []) => .done (if pend' = [] then cur' else none)
      | some (_, i :: P) =>
        if 0 < i.size then
          match cur' with
          | none => .next (k + i.size) none pend'
          | some A =>
            match i with
            | .brc cls n _ t =>
              match takenC A cls with
              | none => .done none
              | some c =>
                match c.decide? with
                | some true =>
                  if t ≤ k then .next t (some A) pend'
                  else .next (k + n) none ((t, A) :: pend')
                | some false => .next (k + n) (some A) pend'
                | none =>
                  if k < t then
                    .next (k + n) (some { A with pc := BExpr.mkAnd A.pc (.not c) })
                      ((t, { A with pc := BExpr.mkAnd A.pc c }) :: pend')
                  else .done none
            | .brz .. => .done none
            | _ =>
              match A.stepF ps k P i with
              | some A' => .next (k + i.size) (some A') pend'
              | none => .done none
        else .done none
  else .done none

/-- **A loop at word `k`** (`loopItem`), after the joins at `k`. -/
def loopStep (ps : List Param) (Pall : List CI) (k : Nat) (cur : Option CState)
    (pend : List (Nat × CState)) : Option (Nat × CState × List (Nat × CState)) :=
  if pend.all (fun e => k ≤ e.1) then
    match mergeAt k cur pend with
    | some (some A, pend') =>
      match skipW Pall k with
      | some (_, P) => (loopItem ps k A P).map fun x => (x.1, x.2, pend')
      | none => none
    | _ => none
  else none

/-- **The analysis with uniform branches**: `stepR` until the end, at most `fuel` steps. -/
def runF (ps : List Param) (lp : Bool) (Pall : List CI) :
    Nat → Nat → Option CState → List (Nat × CState) → Option CState
  | 0, _, _, _ => none
  | fuel + 1, k, cur, pend =>
    match (if lp then loopStep ps Pall k cur pend else none) with
    | some (k', A', pend') => runF ps lp Pall fuel k' (some A') pend'
    | none =>
      match stepR ps Pall k cur pend with
      | .done r => r
      | .next k' cur' pend' => runF ps lp Pall fuel k' cur' pend'

/-- The analysis of a list of items: `CState.run` (EXEC branches), else `runF` (uniform
branches and loops with a decided trip count). -/
def runAll (ps : List Param) (P : List CI) (fuel : Nat) : Option CState :=
  match CState.init.run ps 0 P with
  | some A => some A
  | none =>
    match runF ps false P fuel 0 (some CState.init) [] with
    | some A => some A
    | none => runF ps true P fuel 0 (some CState.init) []

/-! ## The result -/

/-- What the target computes. -/
structure CTgtResult where
  /-- The pointer parameter the store writes. -/
  out : Nat
  /-- The stored value of lane `l`. -/
  val : CExpr
  /-- The kernarg bytes the scalar loads read, from offset 0. -/
  kargRead : Nat
  /-- The pointer parameters the per-lane loads read. -/
  loads : List Nat
  /-- The body as a list of items (`decodeC`). -/
  prog : List CI
  deriving DecidableEq, Repr

/-- **The target analysis of a body with control flow.** `none` outside the supported set. -/
def cfTgtAnalyze (ps : List Param) (body : Array (BitVec 32)) : Option CTgtResult :=
  if body.size < 2 ^ 32 then
    match decodeC body with
    | none => none
    | some P =>
      match runAll ps P (2 * body.size + 256) with
      | none => none
      | some A =>
        match A.out with
        | some (p, e) => some { out := p, val := e, kargRead := A.kmax, loads := A.loads, prog := P }
        | none => none
  else none

end RjLLVM.Gen.CFG.Target
