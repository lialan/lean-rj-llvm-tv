-- SPDX-License-Identifier: MIT
import RjLLVM.Gen.Vec.Target.Prog
import RjLLVM.Gen.Vec.Spec
import RjLLVM.Gen.Target.Analyze

/-!
# The vector class, target side: the analysis of the body

`vTgtAnalyze ps body` decodes the body words (`vTgtDecode`: one `VTI` per instruction) and runs
an abstract interpretation over the list (`VAState.run`):

* an SGPR holds the kernarg pointer (`kLo`, `kHi`), the kernarg dword at byte offset `o`
  (`karg o`), or an unknown value (the scalar part of `RjLLVM.Gen.Target.AState`);
* a VGPR holds, on every lane `l < 32`, the value of a 32-bit `VExpr` in the environment of lane
  `l` (`v0` holds `.lane`), or an unknown value;
* a load `gload n D S V sz off` with `s[S:S+1]` the kernarg dwords of pointer parameter `p` and
  `v[V] = st * lane` (`laneStride?`: `lane`, shifted left by constants) gives
  `zext 32 (ldN p st off sz)` and records the read access `⟨p, read, st, off, sz⟩`;
* a store `gstore n S V R sz off` records the store of the bytes of `v[R]` (`sz = 2`: its low 16
  bits; `sz = 12`, `16`: `v[R]`, `v[R+1]`, ... as one little-endian value) at
  `st * lane + off` of `p`, and the write access;
* `v_pk_max_i16` gives `pkBin .smax`, `v_cvt_u32_u16` the zero-extended low half,
  `v_cvt_f32_ubyteN` `ucvtF32` of byte `N`; `v_lshlrev_b32` by a constant a shift,
  `v_add_nc_u32` and the bitwise operations `bin`; a VOPD pair computes both slots from the state
  before the pair.

The lane slots of a memory access must ascend (`0 < sz ≤ st`, so a store without a lane index,
stride 0, is rejected) and stay below `2 ^ 31` (the VGPR offset is sign-extended); no load may
follow a store. The result is a `VSpec` whose stores pass `storesOk` and `leavesOk`, and the
kernarg bytes read are at most 4096.

Anything else gives `none`. All functions are structurally recursive (fuel for the decode), so
the kernel evaluates `vTgtAnalyze ps body` (`decide +kernel`).
-/

namespace RjLLVM.Gen.Vec.Target

open RjIsa RjIsa.Exec RjIsa.Logic.Cdna5.Auto
open RjLLVM.Gen.Target (TI VOp BOp DOp SV paramAt ptrAt classify waitT)
open RjLLVM.Gen.Source (AccKind)

set_option warn.classDefReducibility false
attribute [local instance high] RjLLVM.ISA.fillRegs

/-! ## Decoding -/

/-- The elementwise instructions of the vector bodies. -/
def tiOk : TI → Bool
  | .sload .. | .wait .. | .nop .. | .vmov .. => true
  | .vbin (.bin op) .. => op.op == .lshlrev || op.op == .add || op.op == .and || op.op == .or ||
      op.op == .xor
  | .vbin (.dual x y ..) .. =>
    (x == .mov || x == .lshlrev || x == .add) && (y == .mov || y == .lshlrev || y == .add)
  | _ => false

/-- The VGPR of a VALU source of any size (a 16-bit `vS.l` included): encodings 256-511. -/
def vsrcOf (o : Operand.Cdna5.Opnd) : Option SrcK :=
  if 256 ≤ o.ev ∧ o.ev < 512 then some (.vgpr (o.ev - 256)) else none

/-- The offset field of a flat instruction as a natural number, if it is not negative and below
`2 ^ 20`. -/
def offOf (F : Mem.Cdna5.Flat.Fields) : Option Nat :=
  let x := (Mem.Cdna5.Flat.signedIoffset F).toNat
  if x < 2 ^ 20 then some x else none

/-- The `VTI` of a decoded instruction of `n` words, or `none` outside the supported set. -/
def vclassify (d : Decode.Cdna5.DecodedInst) (n : Nat) : Option VTI :=
  let i := Step.Cdna5.instOfDecoded d
  let F := Mem.Cdna5.Flat.Fields.ofWords d.words
  let gl (sz : Nat) : Option VTI :=
    if F.scaleOffset then none else (offOf F).map (.gload n F.vdst F.saddr F.vaddr sz)
  let gs (sz : Nat) : Option VTI :=
    if F.scaleOffset then none else (offOf F).map (.gstore n F.saddr F.vaddr F.vsrc sz)
  match d.cls with
  | 1535 => gl 1
  | 1537 => gl 2
  | 1539 => gl 4
  | 1544 => gs 2
  | 1545 => gs 4
  | 1547 => gs 12
  | 1548 => gs 16
  | 1168 => do
    let D ← vgprOf? (Cdna5.opnd i.dsts 0)
    let a ← vsrcOf (Cdna5.opnd i.srcs 0)
    let c ← vsrcOf (Cdna5.opnd i.srcs 1)
    some (.pkmax n D a c)
  | 382 => do
    let D ← vgprOf? (Cdna5.opnd i.dsts 0)
    let a ← vsrcOf (Cdna5.opnd i.srcs 0)
    some (.cvtu16 n D a)
  | 307 | 308 | 309 | 310 => do
    let D ← vgprOf? (Cdna5.opnd i.dsts 0)
    let a ← vsrcOf (Cdna5.opnd i.srcs 0)
    some (.cvtbyte (d.cls - 307) n D a)
  | _ => (classify d n).bind fun t => if tiOk t then some (.ti t) else none

/-- Decode from word `k`; `fuel` bounds the number of instructions. -/
def vdecodeFrom (body : Array (BitVec 32)) : Nat → Nat → Option (List VTI)
  | 0, _ => none
  | fuel + 1, k =>
    if k = body.size then some []
    else if body.size < k then none
    else
      match Decode.Cdna5.decodeWindow Decode.Cdna5.gfx1250Features (body.extract k body.size) with
      | .ok (d, n) =>
        if n = 0 then none
        else do
          let i ← vclassify d n
          let P ← vdecodeFrom body fuel (k + n)
          some (i :: P)
      | .error _ => none

/-- The body as a list of `VTI`. -/
def vTgtDecode (body : Array (BitVec 32)) : Option (List VTI) :=
  vdecodeFrom body (body.size + 1) 0

/-! ## The abstract interpretation -/

/-- The abstract state. -/
structure VAState where
  sg : Nat → SV
  vg : Nat → Option VExpr
  /-- The kernarg bytes the scalar loads read, from offset 0. -/
  kmax : Nat
  /-- The accesses, in program order. -/
  accs : List VAcc
  /-- The stores, in program order. -/
  stores : List VStore

/-- The entry state: `s[0:1]` the kernarg pointer, `v0` the lane id. -/
def VAState.init : VAState where
  sg := fun j => if j = 0 then .kLo else if j = 1 then .kHi else .unk
  vg := fun r => if r = 0 then some .lane else none
  kmax := 0
  accs := []
  stores := []

/-- The `VExpr` of a VALU source. -/
def srcE (ps : List Param) (A : VAState) : SrcK → Option VExpr
  | .vgpr r => A.vg r
  | .sgpr j =>
    match A.sg j with
    | .karg o => (paramAt ps .i32 o).map VExpr.arg
    | _ => none
  | .const v => some (.const 32 v.toNat)
  | .execLo => none

/-- `e` is `st * lane` on every lane (as long as it stays below `2 ^ 32`): `lane` shifted left by
constants. -/
def laneStride? : VExpr → Option Nat
  | .lane => some 1
  | .shl a k => (laneStride? a).map (· * 2 ^ k)
  | _ => none

/-- `v[D] := e`, for a 32-bit `e`. -/
def VAState.setV (A : VAState) (D : Nat) (e : VExpr) : Option VAState :=
  if D < 1024 ∧ e.width = 32 then
    some { A with vg := fun r => if r = D then some e else A.vg r }
  else none

/-- The value of a two-source VALU operation of the elementwise subset. -/
def binE (op : BOp) (a : SrcK) (ea ec : VExpr) : Option VExpr :=
  match op with
  | .lshlrev =>
    match a with
    | .const v => some (.shl ec (v.toNat % 32))
    | _ => none
  | .add => some (.bin .add ea ec)
  | .and => some (.bin .and ea ec)
  | .or => some (.bin .or ea ec)
  | .xor => some (.bin .xor ea ec)
  | _ => none

/-- The value of a VOPD slot of the elementwise subset. -/
def dualE (op : DOp) (a : SrcK) (ea ec : VExpr) : Option VExpr :=
  match op with
  | .mov => some ea
  | .lshlrev => binE .lshlrev a ea ec
  | .add => binE .add a ea ec
  | _ => none

/-- The stored value of a store of `sz` bytes from the VGPRs at `R`. -/
def storeVal (A : VAState) (R sz : Nat) : Option VExpr :=
  match sz with
  | 2 => (A.vg R).map (.slice 0 16)
  | 4 => A.vg R
  | 12 => do
    let x ← A.vg R
    let y ← A.vg (R + 1)
    let z ← A.vg (R + 2)
    some (VExpr.ofElems [x, y, z])
  | 16 => do
    let x ← A.vg R
    let y ← A.vg (R + 1)
    let z ← A.vg (R + 2)
    let w ← A.vg (R + 3)
    some (VExpr.ofElems [x, y, z, w])
  | _ => none

/-- The pointer parameter and the lane stride of a memory access with SADDR `s[S:S+1]` and VGPR
offset `v[V]`, if the lane slots of `sz` bytes ascend and stay below `2 ^ 31`. -/
def laneAcc (ps : List Param) (A : VAState) (S V sz : Nat) : Option (Nat × Nat) := do
  let ev ← A.vg V
  let st ← laneStride? ev
  let p ← ptrAt' ps A S
  if 0 < sz ∧ sz ≤ st ∧ st * 31 < 2 ^ 31 then some (p, st) else none
where
  /-- `RjLLVM.Gen.Target.ptrAt` on the scalar part. -/
  ptrAt' (ps : List Param) (A : VAState) (S : Nat) : Option Nat :=
    match A.sg S, A.sg (S + 1) with
    | .karg o, .karg o' => if o' = o + 4 then paramAt ps .ptr o else none
    | _, _ => none

/-- One instruction. -/
def VAState.step (ps : List Param) (A : VAState) : VTI → Option VAState
  | .ti (.sload _ _ D cnt S off) =>
    match A.sg S, A.sg (S + 1) with
    | .kLo, .kHi =>
      if off % 4 = 0 ∧ 0 < cnt ∧ D + cnt ≤ 128 ∧ A.stores = [] then
        some { A with
          sg := fun j => if D ≤ j ∧ j < D + cnt then .karg (off + 4 * (j - D)) else A.sg j,
          kmax := max A.kmax (off + 4 * cnt) }
      else none
    | _, _ => none
  | .ti (.wait cls _ imm) => if (waitT cls imm).satisfied {} then some A else none
  | .ti (.nop ..) => some A
  | .ti (.vmov _ D a) => (srcE ps A a).bind (A.setV D)
  | .ti (.vbin (.bin op) _ D a c) =>
    match srcE ps A a, srcE ps A c with
    | some ea, some ec => (binE op.op a ea ec).bind (A.setV D)
    | _, _ => none
  | .ti (.vbin (.dual x y DY aY cY) _ DX aX cX) =>
    match srcE ps A aX, srcE ps A cX, srcE ps A aY, srcE ps A cY with
    | some a1, some c1, some a2, some c2 =>
      match dualE x aX a1 c1, dualE y aY a2 c2 with
      | some e1, some e2 => (A.setV DX e1).bind fun A' => A'.setV DY e2
      | _, _ => none
    | _, _, _, _ => none
  | .ti _ => none
  | .gload _ D S V sz off =>
    if A.stores = [] then
      (laneAcc ps A S V sz).bind fun (p, st) =>
        (A.setV D (.zext 32 (VExpr.ldN p st off sz))).map fun A' =>
          { A' with accs := A.accs ++ [⟨p, .read, st, off, sz⟩] }
    else none
  | .gstore _ S V R sz off =>
    (laneAcc ps A S V sz).bind fun (p, st) =>
      (storeVal A R sz).bind fun e =>
        if e.width = 8 * sz then
          some { A with accs := A.accs ++ [⟨p, .write, st, off, sz⟩],
                        stores := A.stores ++ [⟨p, st, off, e⟩] }
        else none
  | .pkmax _ D a c =>
    match srcE ps A a, srcE ps A c with
    | some ea, some ec =>
      if ea.width = 32 ∧ ec.width = 32 then A.setV D (VExpr.pkBin .smax ea ec) else none
    | _, _ => none
  | .cvtu16 _ D a =>
    (srcE ps A a).bind fun ea =>
      if ea.width = 32 then A.setV D (.zext 32 (.slice 0 16 ea)) else none
  | .cvtbyte N _ D a =>
    (srcE ps A a).bind fun ea =>
      if N < 4 ∧ ea.width = 32 then A.setV D (.ucvtF32 (.slice (8 * N) 8 ea)) else none

/-- A list of instructions. -/
def VAState.run (ps : List Param) : VAState → List VTI → Option VAState
  | A, [] => some A
  | A, i :: P =>
    match A.step ps i with
    | some A' => A'.run ps P
    | none => none

/-! ## The result -/

/-- The final checks: the stores are well formed and read only bytes of the read accesses, and
the scalar loads read at most the 4096 kernarg bytes. -/
def finalOk (sp : VSpec) (kmax : Nat) : Bool :=
  sp.storesOk && sp.leavesOk && decide (kmax ≤ 4096)

/-- The analysis of a decoded body: the result and the kernarg bytes read. -/
def vTgtRun (ps : List Param) (P : List VTI) : Option (VSpec × Nat) :=
  match VAState.init.run ps P with
  | some A =>
    let sp : VSpec := { params := ps, accs := A.accs, stores := A.stores }
    if finalOk sp A.kmax then some (sp, A.kmax) else none
  | none => none

/-- **The target analysis** of the vector class. `none` outside the supported set. -/
def vTgtAnalyze (ps : List Param) (body : Array (BitVec 32)) : Option VSpec :=
  if body.size < 2 ^ 32 then
    match vTgtDecode body with
    | some P => (vTgtRun ps P).map Prod.fst
    | none => none
  else none

end RjLLVM.Gen.Vec.Target
