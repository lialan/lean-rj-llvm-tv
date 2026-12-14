-- SPDX-License-Identifier: MIT
import RjLLVM.Gen.CFG.Target.Prog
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
  (`CState.setV`), since the lanes outside EXEC keep their values;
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
  | c =>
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
        some { A with sg := fun j => if j = D then .val (op.expr ea ec) else A.sg j,
                      sm := fun j => if j = D then none else A.sm j }
      | _, _ => none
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
      if taut A.g.atoms A.g ∧ defOn (A.vg R).atoms .tt (A.vg R) then
        (ptrAtC ps A S).map fun p => { A with out := some (p, A.vg R) }
      else none
    | _, _ => none

/-- The items a taken branch may skip: they write only the lanes of EXEC. -/
def CI.inert : CI → Bool
  | .ti (.wait ..) | .ti (.nop ..) | .ti (.vmov ..) | .ti (.vbin (.bin _) ..)
  | .ti (.vbin (.un _) ..) | .ti (.vtern ..) | .ti (.lload ..) => true
  | .xe _ (.cmpx ..) => true
  | .cnd .. => true
  | _ => false

/-- One item at word `k`, followed by the items `P`. -/
def CState.step (ps : List Param) (A : CState) (k : Nat) (P : List CI) : CI → Option CState
  | .ti i => A.stepTI ps i
  | .smask op _ D a c =>
    if D ≤ 101 then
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

/-- A list of items from word `k`. -/
def CState.run (ps : List Param) : CState → Nat → List CI → Option CState
  | A, _, [] => some A
  | A, k, i :: P =>
    match A.step ps k P i with
    | some A' => A'.run ps (k + i.size) P
    | none => none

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
      match CState.init.run ps 0 P with
      | none => none
      | some A =>
        match A.out with
        | some (p, e) => some { out := p, val := e, kargRead := A.kmax, loads := A.loads, prog := P }
        | none => none
  else none

end RjLLVM.Gen.CFG.Target
