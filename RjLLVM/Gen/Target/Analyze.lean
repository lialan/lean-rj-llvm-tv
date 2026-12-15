-- SPDX-License-Identifier: MIT
import RjLLVM.Gen.Target.Prog

/-!
# Elementwise kernels, target side: the analysis of the body

`tgtAnalyze ps body` decodes the body words with the ISA decoder (`tgtDecode`: one `TI` per
instruction, from the decoder's class and operand fields) and runs an abstract interpretation over
the list (`AState.run`):

* an SGPR holds the kernarg pointer (`kLo`, `kHi`: `s0`, `s1` of the body's entry wave), the
  kernarg dword at byte offset `o` (`karg o`), or an unknown value;
* a VGPR holds, on every lane `l < 32`, the value of an `LExpr` in the environment of lane `l`
  (`v0` holds `.lane`), or an unknown value;
* `s_load` from the kernarg pointer gives `karg` values; a `global_load_b32 vD, vV, s[S:S+1]
  scale_offset` with `v[V] = lane` and `s[S:S+1]` the kernarg dwords of pointer parameter `k`
  gives `buf k`; an SGPR source holding the kernarg dword of `i32` parameter `i` is `arg i`; the
  VALU operations build their `LExpr` (`VBin.expr`, `VTern.expr`);
* `buffer_load_b32 vD, vV, s[R:R+3], null offen offset:c` with `s[R:R+3]` the kernarg dwords of
  buffer resource parameter `k` and `v[V] = 4 lane + d` (`LExpr.laneOff`) gives `bld k (d + c)`
  (`d + c` a multiple of 4 below 128);
* a VOPD pair (`TI.vbin (.dual ..)`) computes both slots' `LExpr`s from the state before the
  pair, then sets X's destination and Y's: a Y source that names X's destination reads the old
  value, as the machine does;
* the store `global_store_b32 vV, vR, s[S:S+1] scale_offset` fixes `out` (pointer parameter `k`)
  and `expr` (the value of `v[R]`); so does `buffer_store_b32 vR, vV, s[R':R'+3], null offen` with
  `v[V] = 4 lane` (buffer resource parameter `k`); no memory instruction may follow it.

Anything else gives `none`. All functions are structurally recursive (fuel for the decode), so
the kernel evaluates `tgtAnalyze ps body = some r` (`kernel_rfl`, `decide`).
-/

namespace RjLLVM.Gen.Target

open RjIsa RjIsa.Exec RjIsa.Logic.Cdna5.Auto

attribute [local instance high] RjLLVM.ISA.fillRegs
set_option hygiene false in
local notation "cfg" => @WaveConfig.gfx1250R RjLLVM.ISA.fillRegs

/-! ## Decoding -/

/-- The dwords of an `s_load` class. -/
def smemCnt : Nat → Option Nat
  | 263 => some 1
  | 264 => some 2
  | 265 => some 4
  | 266 => some 8
  | 268 => some 3
  | _ => none

/-- An integer constant operand: an inline constant (encodings 128-192: 0..64; 193-208:
-1..-16) or a 32-bit literal (`simm32`). -/
def constOf (o : Operand.Cdna5.Opnd) : Option SrcK :=
  if (o.type = .src ∨ o.type = .ssrc) ∧ o.size = 32 ∧ o.lit64 = none then
    if 128 ≤ o.ev ∧ o.ev ≤ 192 then some (.const (BitVec.ofNat 32 (o.ev - 128)))
    else if 193 ≤ o.ev ∧ o.ev ≤ 208 then some (.const (0 - BitVec.ofNat 32 (o.ev - 192)))
    else none
  else if o.type = .simm32 ∧ o.size = 32 ∧ o.lit64 = none ∧ o.ev < 2 ^ 32 then
    some (.const (BitVec.ofNat 32 o.ev))
  else none

/-- A VALU source operand: a register (`srcK?`), or an integer constant (`constOf`). -/
def srcOf (o : Operand.Cdna5.Opnd) : Option SrcK :=
  match srcK? o with
  | some k => some k
  | none => constOf o

/-- A SALU source operand: an SGPR `s0`-`s101` (`ssrcOf?`), or an integer constant. -/
def ssrcOf (o : Operand.Cdna5.Opnd) : Option SrcK :=
  match ssrcOf? o with
  | some k => some (.sgpr k)
  | none => constOf o

/-- The three-source operation of a decoded instruction. `v_bitop3_b32` (class 809) takes its
truth table from the fields `omod`, `abs`, `neg` (`RjIsa.Exec.Cdna5.Vint.termEval`, `.bitop3`);
CLAMP must be clear. -/
def VTern.ofDec (d : Decode.Cdna5.DecodedInst) : Option VTern :=
  if d.cls = 809 then
    if d.get "clamp" = 0 then
      some (.bitop3 (BitVec.ofNat 8 ((d.get "omod" <<< 6) ||| (d.get "abs" <<< 3) ||| d.get "neg")))
    else none
  else VTern.ofCls d.cls

/-- An inline integer constant (encodings 128-192: 0..64; 193-208: -1..-16). -/
def inlineK (ev : Nat) : Option SrcK :=
  if 128 ≤ ev ∧ ev ≤ 192 then some (.const (BitVec.ofNat 32 (ev - 128)))
  else if 193 ≤ ev ∧ ev ≤ 208 then some (.const (0 - BitVec.ofNat 32 (ev - 192)))
  else none

/-- A source operand of a VOPD slot: a register or a constant (`srcOf`), or an inline integer
of the VOPD3 type `srcSimple`. -/
def dsrcOf (o : Operand.Cdna5.Opnd) : Option SrcK :=
  match srcOf o with
  | some k => some k
  | none =>
    if o.type = .srcSimple ∧ o.size = 32 ∧ o.lit64 = none then inlineK o.ev else none

/-- The operation of a VOPD slot (`DOp.code`); BITOP2 takes its truth table from `src2_imm`. -/
def DOp.ofSlot (x : RjIsa.Exec.Cdna5.Vopd.Slot) : Option DOp :=
  match x.op with
  | 8 => some .mov
  | 16 => some .add
  | 17 => some .lshlrev
  | 18 => if x.imm < 256 then some (.bitop2 (BitVec.ofNat 8 x.imm)) else none
  | 20 => some .sub
  | 21 => some .lshrrev
  | 22 => some .ashrrev
  | 23 => some .maxI
  | 24 => some .minI
  | _ => none

/-- The second source of a VOPD slot of the operation `o`: `.const 0` for a move (the slot
reads no `src1`), else `dsrcOf src1`. -/
def dsrc1 (o : DOp) (x : RjIsa.Exec.Cdna5.Vopd.Slot) : Option SrcK :=
  if o = .mov then some (.const 0) else dsrcOf x.src1

/-- The `TI` of a VOPD instruction (class 0, `n` words): `TI.vbin (.dual ..)` of its two slots
(`Glue.Cdna5.Vopd.slots`). A move slot's second source is not read (`.const 0`). -/
def classifyD (d : Decode.Cdna5.DecodedInst) (n : Nat) : Option TI := do
  let xy := Glue.Cdna5.Vopd.slots d.words
  let ox ← DOp.ofSlot xy.1
  let oy ← DOp.ofSlot xy.2
  let DX ← vgprOf? xy.1.dst
  let DY ← vgprOf? xy.2.dst
  let aX ← dsrcOf xy.1.src0
  let cX ← dsrc1 ox xy.1
  let aY ← dsrcOf xy.2.src0
  let cY ← dsrc1 oy xy.2
  some (.vbin (.dual ox oy DY aY cY) n DX aX cX)

/-- The `TI` of a decoded instruction of `n` words, or `none` outside the supported set. -/
def classify (d : Decode.Cdna5.DecodedInst) (n : Nat) : Option TI :=
  let i := Step.Cdna5.instOfDecoded d
  let F := Mem.Cdna5.Flat.Fields.ofWords d.words
  let G := Mem.Cdna5.Smem.Fields.ofInst i
  match d.cls with
  | 171 | 175 => some (.wait d.cls n ((d.words.getD 0 0).toNat % 65536))
  | 141 | 143 | 173 | 1602 | 1507 | 288 => some (.nop d.cls n)
  | 2 => some (.smov (Cdna5.opnd i.dsts 0).ev (Cdna5.opnd i.srcs 0).ev)
  | 292 => do
    let D ← vgprOf? (Cdna5.opnd i.dsts 0)
    let a ← srcOf (Cdna5.opnd i.srcs 0)
    some (.vmov n D a)
  | 1 | 232 | 189 | 190 | 191 | 192 | 196 | 198 | 200 | 202 | 203 | 204 | 205 | 206 | 207 | 208
  | 209 | 210 | 212 | 214 | 216 | 218 | 220 | 222 | 224 | 226 | 227 | 30 | 21 => do
    let op ← SOp.ofCls d.cls
    let D ← sdstOf? (Cdna5.opnd i.dsts 0)
    let a ← ssrcOf (Cdna5.opnd i.srcs 0)
    let c ← if op.sh.twoSrc then ssrcOf (Cdna5.opnd i.srcs 1) else some (.const 0)
    some (.vbin (.s op) n D a c)
  | 338 | 665 | 619 => do
    let op ← VUn.ofCls d.cls
    let D ← vgprOf? (Cdna5.opnd i.dsts 0)
    let a ← srcOf (Cdna5.opnd i.srcs 0)
    some (.vbin (.un op) n D a (.const 0))
  | 589 | 750 | 599 | 755 | 597 | 753 | 598 | 754 | 587 | 748 | 588 | 749 | 957 | 584 | 745
  | 585 | 746 | 586 | 747 | 577 | 738 | 578 | 739 | 579 | 740 | 580 | 741 => do
    let op ← VBin.ofCls d.cls
    let D ← vgprOf? (Cdna5.opnd i.dsts 0)
    let a ← srcOf (Cdna5.opnd i.srcs 0)
    let c ← srcOf (Cdna5.opnd i.srcs 1)
    some (.vbin (.bin op) n D a c)
  | 836 | 837 | 810 | 839 | 818 | 838 | 824 | 825 | 776 | 850 | 849 | 852 | 851 | 790 | 789
  | 809 => do
    let op ← VTern.ofDec d
    let D ← vgprOf? (Cdna5.opnd i.dsts 0)
    let a ← srcOf (Cdna5.opnd i.srcs 0)
    let c ← srcOf (Cdna5.opnd i.srcs 1)
    let e ← srcOf (Cdna5.opnd i.srcs 2)
    some (.vtern op n D a c e)
  | 1539 =>
    if F.scaleOffset ∧ F.ioffset = 0 then some (.lload n F.vdst F.saddr F.vaddr) else none
  | 1545 =>
    if F.scaleOffset ∧ F.ioffset = 0 then some (.lstore n F.saddr F.vaddr F.vsrc) else none
  | 1393 =>
    let B := Mem.Cdna5.Vbuffer.Fields.ofInst i
    if Mem.Cdna5.hasSmemOffset B.soffset = false ∧ B.offen = true ∧ B.idxen = false then
      some (.bload n B.vdata B.vaddr B.rsrc B.ioffset)
    else none
  | 1399 =>
    let B := Mem.Cdna5.Vbuffer.Fields.ofInst i
    if Mem.Cdna5.hasSmemOffset B.soffset = false ∧ B.offen = true ∧ B.idxen = false then
      some (.bstore n B.vaddr B.rsrc B.vdata B.ioffset)
    else none
  | 0 => classifyD d n
  | c => do
    let cnt ← smemCnt c
    if G.ioffset < 2 ^ 23 then some (.sload c n G.sdata cnt (2 * G.sbase) G.ioffset) else none

/-- Decode from word `k`; `fuel` bounds the number of instructions. -/
def decodeFrom (body : Array (BitVec 32)) : Nat → Nat → Option (List TI)
  | 0, _ => none
  | fuel + 1, k =>
    if k = body.size then some []
    else if body.size < k then none
    else
      match Decode.Cdna5.decodeWindow Decode.Cdna5.gfx1250Features (body.extract k body.size) with
      | .ok (d, n) =>
        if n = 0 then none
        else do
          let i ← classify d n
          let P ← decodeFrom body fuel (k + n)
          some (i :: P)
      | .error _ => none

/-- The body as a list of `TI`. -/
def tgtDecode (body : Array (BitVec 32)) : Option (List TI) := decodeFrom body (body.size + 1) 0

/-! ## The abstract interpretation -/

/-- The abstract value of an SGPR. -/
inductive SV where
  /-- `s0` of the entry wave (the kernarg pointer's low dword). -/
  | kLo
  /-- `s1` of the entry wave (the kernarg pointer's high dword). -/
  | kHi
  /-- The kernarg dword at byte offset `o`. -/
  | karg (o : Nat)
  /-- The value of an `LExpr` without per-lane leaves (`LExpr.uni`), the same on every lane. -/
  | val (e : LExpr)
  | unk
  deriving DecidableEq, Repr

/-- The abstract state. -/
structure AState where
  sg : Nat → SV
  vg : Nat → Option LExpr
  /-- The kernarg bytes the scalar loads read, from offset 0. -/
  kmax : Nat
  /-- The pointer parameters the per-lane loads read. -/
  loads : List Nat
  /-- The store: the pointer parameter and the stored value. -/
  out : Option (Nat × LExpr)

/-- The entry state: `s[0:1]` the kernarg pointer, `v0` the lane id. -/
def AState.init : AState where
  sg := fun j => if j = 0 then .kLo else if j = 1 then .kHi else .unk
  vg := fun r => if r = 0 then some .lane else none
  kmax := 0
  loads := []
  out := none

/-- The index of the parameter of kind `want` at kernarg offset `o`. -/
def idxAt (want : Param) (o : Nat) : List Param → List Nat → Nat → Option Nat
  | p :: ps, x :: xs, i => if p = want ∧ x = o then some i else idxAt want o ps xs (i + 1)
  | _, _, _ => none

/-- The parameter of kind `want` at kernarg offset `o`. -/
def paramAt (ps : List Param) (want : Param) (o : Nat) : Option Nat :=
  idxAt want o ps (kargOffsets ps) 0

/-- The `LExpr` of the value of an SGPR. -/
def sgExpr (ps : List Param) : SV → Option LExpr
  | .karg o => (paramAt ps .i32 o).map LExpr.arg
  | .val e => some e
  | _ => none

/-- The `LExpr` of a VALU source. -/
def srcExpr (ps : List Param) (A : AState) : SrcK → Option LExpr
  | .vgpr r => A.vg r
  | .sgpr j => sgExpr ps (A.sg j)
  | .const v => some (.const v.toNat)
  | .execLo => none

/-- The `LExpr` of a SALU source (no VGPR). -/
def ssrcExpr (ps : List Param) (A : AState) : SrcK → Option LExpr
  | .sgpr j => sgExpr ps (A.sg j)
  | .const v => some (.const v.toNat)
  | _ => none

/-- The pointer parameter whose kernarg dwords `s[S:S+1]` hold. -/
def ptrAt (ps : List Param) (A : AState) (S : Nat) : Option Nat :=
  match A.sg S, A.sg (S + 1) with
  | .karg o, .karg o' => if o' = o + 4 then paramAt ps .ptr o else none
  | _, _ => none

/-- The buffer resource parameter whose kernarg dwords `s[R:R+3]` hold (its V#). -/
def rsrcAt (ps : List Param) (A : AState) (R : Nat) : Option Nat :=
  match A.sg R, A.sg (R + 1), A.sg (R + 2), A.sg (R + 3) with
  | .karg o, .karg o1, .karg o2, .karg o3 =>
    if o1 = o + 4 ∧ o2 = o + 8 ∧ o3 = o + 12 then paramAt ps .rsrc o else none
  | _, _, _, _ => none

/-- `vg` with `v[D] := e`. -/
def AState.setV (A : AState) (D : Nat) (e : LExpr) : AState :=
  { A with vg := fun r => if r = D then some e else A.vg r }

/-- One instruction. -/
def AState.step (ps : List Param) (A : AState) : TI → Option AState
  | .sload _ _ D cnt S off =>
    match A.sg S, A.sg (S + 1), A.out with
    | .kLo, .kHi, none =>
      if off % 4 = 0 ∧ 0 < cnt ∧ D + cnt ≤ 128 then
        some { A with
          sg := fun j => if D ≤ j ∧ j < D + cnt then .karg (off + 4 * (j - D)) else A.sg j,
          kmax := max A.kmax (off + 4 * cnt) }
      else none
    | _, _, _ => none
  | .wait cls _ imm => if (waitT cls imm).satisfied {} then some A else none
  | .nop .. => some A
  | .smov D S =>
    if D + 1 ≤ 101 then
      some { A with sg := fun j => if j = D then A.sg S else if j = D + 1 then A.sg (S + 1) else A.sg j }
    else none
  | .vmov _ D a =>
    if D < 1024 then (srcExpr ps A a).map (A.setV D) else none
  | .vbin (.un op) _ D a _ =>
    if D < 1024 then (srcExpr ps A a).map (fun e => A.setV D (op.expr e)) else none
  | .vbin (.s op) _ D a c =>
    if D ≤ 101 then
      match ssrcExpr ps A a, ssrcExpr ps A c with
      | some ea, some ec =>
        (op.expr ea ec).map fun e => { A with sg := fun j => if j = D then .val e else A.sg j }
      | _, _ => none
    else none
  | .vbin (.bin op) _ D a c =>
    if D < 1024 then
      match srcExpr ps A a, srcExpr ps A c with
      | some ea, some ec => (op.expr ea ec).map (A.setV D)
      | _, _ => none
    else none
  | .vbin (.dual x y DY aY cY) _ DX aX cX =>
    if DX < 1024 ∧ DY < 1024 then
      match srcExpr ps A aX, srcExpr ps A cX, srcExpr ps A aY, srcExpr ps A cY with
      | some a1, some c1, some a2, some c2 =>
        match x.expr a1 c1, y.expr a2 c2 with
        | some e1, some e2 => some ((A.setV DX e1).setV DY e2)
        | _, _ => none
      | _, _, _, _ => none
    else none
  | .vtern op _ D a c e =>
    if D < 1024 then
      match srcExpr ps A a, srcExpr ps A c, srcExpr ps A e with
      | some ea, some ec, some ee => (op.expr ea ec ee).map (A.setV D)
      | _, _, _ => none
    else none
  | .lload _ D S V =>
    match A.out, A.vg V with
    | none, some .lane =>
      if D < 1024 then (ptrAt ps A S).map fun p => { A.setV D (.buf p) with loads := p :: A.loads }
      else none
    | _, _ => none
  | .lstore _ S V R =>
    match A.out, A.vg V, A.vg R with
    | none, some .lane, some e => (ptrAt ps A S).map fun p => { A with out := some (p, e) }
    | _, _, _ => none
  | .bload _ D V R c =>
    match A.out, A.vg V with
    | none, some ev =>
      match ev.laneOff with
      | some d =>
        if D < 1024 ∧ (d + c) % 4 = 0 ∧ d + c < 128 then
          (rsrcAt ps A R).map fun k => { A.setV D (.bld k (d + c)) with loads := k :: A.loads }
        else none
      | none => none
    | _, _ => none
  | .bstore _ V R S c =>
    match A.out, A.vg V, A.vg S with
    | none, some ev, some e =>
      if ev.laneOff = some 0 ∧ c = 0 then (rsrcAt ps A R).map fun k => { A with out := some (k, e) }
      else none
    | _, _, _ => none

/-- A list of instructions. -/
def AState.run (ps : List Param) : AState → List TI → Option AState
  | A, [] => some A
  | A, i :: P =>
    match A.step ps i with
    | some A' => A'.run ps P
    | none => none

/-! ## The result -/

/-- What the target computes. -/
structure TgtResult where
  /-- The pointer parameter the store writes. -/
  out : Nat
  /-- The stored value of lane `l`. -/
  expr : LExpr
  /-- The kernarg bytes the scalar loads read, from offset 0. -/
  kargRead : Nat
  /-- The pointer parameters the per-lane loads read. -/
  loads : List Nat
  /-- The body as a list of instructions (`tgtDecode`). -/
  prog : List TI
  deriving DecidableEq, Repr

/-- **The target analysis.** `none` outside the supported set. -/
def tgtAnalyze (ps : List Param) (body : Array (BitVec 32)) : Option TgtResult :=
  if body.size < 2 ^ 32 then
    match tgtDecode body with
    | none => none
    | some P =>
      match AState.init.run ps P with
      | none => none
      | some A =>
        match A.out with
        | some (p, e) => some { out := p, expr := e, kargRead := A.kmax, loads := A.loads, prog := P }
        | none => none
  else none

end RjLLVM.Gen.Target
