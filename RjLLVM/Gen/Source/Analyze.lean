-- SPDX-License-Identifier: MIT
import RjLLVM.Gen.Spec
import RjLLVM.LLVM.Run

/-!
# The source analysis: from an LLVM definition to an `EWSpec`

`srcAnalyze D dl` recognizes the elementwise `i32` kernels that `opt -O3` gives for the fixtures
and returns their `EWSpec`; it returns `none` for every other program. It is a plain structural
function, so a certificate checks `srcAnalyze D dl = some sp` by `decide` (or `rfl`), and
`ew_kernel_source` (`RjLLVM.Gen.Source`) turns that check into the source semantics of the
kernel.

The analysis has two parts.

* `decode` maps each instruction of the only block to an `SInstr`, a shape the proof knows; the
  shape keeps every field the semantics may read, and `SInstr.enc` maps it back
  (`decode_sound`: `decode x = some s → x = s.enc`).
* `absRun` runs the `SInstr`s on abstract values (`AVal`): each SSA register holds an `i32`
  value `val e` (an `LExpr`), the `i64` work-item index `idx`, the pointer parameter `ptr k`, or
  the pointer to the work-item's slot of pointer parameter `k`, `slot k`. It allows loads only
  before the single store, and returns the store's parameter and value.

Every check that the proof needs about the data layout is in `dlOk`.
-/

namespace RjLLVM.Gen.Source

open LeanNanoLlvm LeanNanoLlvm.AST LeanNanoLlvm.Semantics

/-! ## Instruction shapes -/

/-- An `i32` operand: a register or an integer constant. -/
inductive Opnd where
  | reg (r : RawId)
  | imm (x : Int)
  deriving DecidableEq, Repr

def Opnd.exp : Opnd → Exp
  | .reg r => .identifier (.local_id r)
  | .imm x => .int x

def decodeOpnd : Exp → Option Opnd
  | .identifier (.local_id r) => some (.reg r)
  | .int x => some (.imm x)
  | _ => none

/-- The instruction shapes of the supported kernels. -/
inductive SInstr where
  /-- `%dst = [tail] call i32 @llvm.amdgcn.workitem.id.x()`. -/
  | wid (dst : RawId) (fmf : FastMathFlags) (nr : Bool) (site : CallSiteInfo)
  /-- `%dst = zext [nneg] i32 %src to i64` or `sext`. -/
  | ext (dst : RawId) (op : ConversionOp) (src : RawId)
  /-- `%dst = getelementptr [flags] bt, ptr addrspace(1) %p, it %i`. -/
  | gep (dst : RawId) (flags : GEPFlags) (bt : LlvmType) (p : RawId) (it : LlvmType) (i : RawId)
  /-- `%dst = load i32, ptr addrspace(1) %q, align 4` (`!noundef` allowed). -/
  | load (dst : RawId) (q : RawId) (noundef : Bool)
  /-- `%dst = op i32 a, b`. -/
  | bin (dst : RawId) (op : IntBinaryOp) (a b : Opnd)
  /-- `store i32 v, ptr addrspace(1) %q, align 4`. -/
  | store (iid : InstructionId) (v : Opnd) (q : RawId)

/-- The name of the work-item intrinsic, compared byte-wise (`strEq`). -/
def isWid : RawId → Bool
  | .name s => strEq s "llvm.amdgcn.workitem.id.x"
  | .anonymous _ => false

/-- The conversions from the `i32` work-item id to `i64`. -/
def extOk : ConversionOp → Bool
  | .zext _ => true
  | .sext => true
  | _ => false

def widName : RawId := .name "llvm.amdgcn.workitem.id.x"

def SInstr.enc : SInstr → InstructionId × Instruction
  | .wid dst fmf nr site =>
    (.id dst, .call (.ret (.int 32)) fmf (.identifier (.global_id widName)) [] [] [] nr site)
  | .ext dst op src => (.id dst, .conversionOp op (.int 32) (.identifier (.local_id src)) (.int 64))
  | .gep dst flags bt p it i =>
    (.id dst, .getelementptr flags bt (.ptr 1) (.identifier (.local_id p))
      [(it, .identifier (.local_id i))])
  | .load dst q nu => (.id dst, .load (.int 32) (.ptr 1) (.identifier (.local_id q)) (some 4) false nu [])
  | .bin dst op a b => (.id dst, .intBinaryOp op (.int 32) a.exp b.exp)
  | .store iid v q => (iid, .store (.int 32) v.exp (.ptr 1) (.identifier (.local_id q)) (some 4) false)

def decode : InstructionId × Instruction → Option SInstr
  | (.id dst, .call (.ret (.int 32)) fmf (.identifier (.global_id f)) [] [] [] nr site) =>
    if isWid f then some (.wid dst fmf nr site) else none
  | (.id dst, .conversionOp op (.int 32) (.identifier (.local_id src)) (.int 64)) =>
    if extOk op then some (.ext dst op src) else none
  | (.id dst, .getelementptr flags bt (.ptr 1) (.identifier (.local_id p))
      [(it, .identifier (.local_id i))]) => some (.gep dst flags bt p it i)
  | (.id dst, .load (.int 32) (.ptr 1) (.identifier (.local_id q)) (some 4) false nu []) =>
    some (.load dst q nu)
  | (.id dst, .intBinaryOp op (.int 32) a b) =>
    match decodeOpnd a, decodeOpnd b with
    | some a, some b => some (.bin dst op a b)
    | _, _ => none
  | (iid, .store (.int 32) v (.ptr 1) (.identifier (.local_id q)) (some 4) false) =>
    (decodeOpnd v).map fun v => .store iid v q
  | _ => none

def decodeAll : List (InstructionId × Instruction) → Option (List SInstr)
  | [] => some []
  | x :: xs =>
    match decode x, decodeAll xs with
    | some s, some ss => some (s :: ss)
    | _, _ => none

/-! ## Abstract values -/

/-- The value of an SSA register in work-item `l`. -/
inductive AVal where
  /-- The `i32` value of an `LExpr`. -/
  | val (e : LExpr)
  /-- The `i64` work-item id `l`. -/
  | idx
  /-- Pointer parameter `k`. -/
  | ptr (k : Nat)
  /-- The pointer to word `l` of pointer parameter `k`. -/
  | slot (k : Nat)
  deriving DecidableEq, Repr

/-- The abstract registers, newest first (a later definition hides an earlier one, as
`AssocMap.insert` does). -/
abbrev Ctx := List (RawId × AVal)

def look (Γ : Ctx) (r : RawId) : Option AVal := Γ.lookup r

def absOpnd (Γ : Ctx) : Opnd → Option LExpr
  | .reg r =>
    match look Γ r with
    | some (.val e) => some e
    | _ => none
  | .imm x => some (.const (BitVec.ofInt 32 x).toNat)

/-- A shift amount: a constant in `[0, 32)`. -/
def shiftAmt : Opnd → Option Nat
  | .imm x => if 0 ≤ x ∧ x < 32 then some x.toNat else none
  | .reg _ => none

/-- The binary operations without flags. -/
def absBin (op : IntBinaryOp) (a b : LExpr) (bo : Opnd) : Option LExpr :=
  match op with
  | .add false false => some (.ac .add a b)
  | .mul false false => some (.ac .mul a b)
  | .sub false false => some (.sub a b)
  | .and => some (.ac .and a b)
  | .or false => some (.ac .or a b)
  | .xor => some (.ac .xor a b)
  | .shl false false => (shiftAmt bo).map (.shl a ·)
  | .lshr false => (shiftAmt bo).map (.lshr a ·)
  | .ashr false => (shiftAmt bo).map (.ashr a ·)
  | _ => none

/-- The element types of a slot `getelementptr` (`dlOk` makes their size 4). -/
def gepTyOk : LlvmType → Bool
  | .array 4 (.int 8) => true
  | .int 32 => true
  | _ => false

/-- The index of a slot `getelementptr`: the `i64` id, or the `i32` id. -/
def gepIdxOk : LlvmType → Option AVal → Bool
  | .int 64, some .idx => true
  | .int 32, some (.val .lane) => true
  | _, _ => false

/-- The stored slot and value, once the store ran. -/
abbrev Stored := Option (Nat × LExpr)

def absStep (Γ : Ctx) (st : Stored) : SInstr → Option (Ctx × Stored)
  | .wid dst .. => some ((dst, .val .lane) :: Γ, st)
  | .ext dst op src =>
    if extOk op && look Γ src == some (.val .lane) then some ((dst, .idx) :: Γ, st) else none
  | .gep dst _ bt p it i =>
    match look Γ p with
    | some (.ptr k) => if gepTyOk bt && gepIdxOk it (look Γ i) then some ((dst, .slot k) :: Γ, st)
      else none
    | _ => none
  | .load dst q _ =>
    match st, look Γ q with
    | none, some (.slot k) => some ((dst, .val (.buf k)) :: Γ, none)
    | _, _ => none
  | .bin dst op a b =>
    match absOpnd Γ a, absOpnd Γ b with
    | some ea, some eb =>
      match absBin op ea eb b with
      | some e => some ((dst, .val e) :: Γ, st)
      | none => none
    | _, _ => none
  | .store _ v q =>
    match st, look Γ q, absOpnd Γ v with
    | none, some (.slot k), some e => some (Γ, some (k, e))
    | _, _, _ => none

def absRun (Γ : Ctx) (st : Stored) : List SInstr → Option Stored
  | [] => some st
  | s :: ss =>
    match absStep Γ st s with
    | some (Γ', st') => absRun Γ' st' ss
    | none => none

/-! ## Parameters -/

def paramOf : LlvmType → Option Param
  | .ptr 1 => some .ptr
  | .int 32 => some .i32
  | _ => none

def paramsOf : List LlvmType → Option (List Param)
  | [] => some []
  | t :: ts =>
    match paramOf t, paramsOf ts with
    | some p, some ps => some (p :: ps)
    | _, _ => none

def _root_.RjLLVM.Gen.Param.aval (k : Nat) : Param → AVal
  | .ptr => .ptr k
  | .i32 => .val (.arg k)

/-- The registers of the parameters, bound in order (a later one hides an earlier one). -/
def initCtx : Nat → List RawId → List Param → Ctx → Ctx
  | k, nm :: nms, p :: ps, Γ => initCtx (k + 1) nms ps ((nm, p.aval k) :: Γ)
  | _, _, _, Γ => Γ

/-- The parameter attributes that leave the arguments of the contract (`SrcBases`) as they are:
`noalias`, `readonly`, `captures(none)`, `noundef`, `nonnull`, `align a` with `a ∣ 4`,
`dereferenceable(n)` and `dereferenceable_or_null(n)` with `n ≤ 128`. (The parser drops
`nofree`, `writeonly` and other attributes without semantics.) -/
def attrOk : ValueAttr → Bool
  | .noalias | .readonly | .noCapture | .noundef | .nonnull => true
  | .align a => 4 % a == 0
  | .dereferenceable n | .dereferenceableOrNull n => decide (n ≤ 128)
  | _ => false

/-! ## The data layout -/

/-- What the proof needs of the data layout: little-endian, `i32` of 4 bytes, the slot element
types of 4 bytes, 64-bit pointers and indices in address space 1, null at address 0 in
address space 1. -/
def dlOk (dl : DataLayout) : Bool :=
  dl.endianness == .little && dl.typeSizeInBits (.int 32) == 32 &&
  dl.typeStoreSize (.int 32) == 4 && dl.typeAllocSize (.int 32) == 4 &&
  dl.typeAllocSize (.array 4 (.int 8)) == 4 && dl.getIndexSizeInBits 1 == 64 &&
  dl.getPointerSizeInBits 1 == 64 && dl.getNullPtrValue 1 == 0

/-! ## The analysis -/

/-- **The source analysis.** -/
def srcAnalyze (D : Definition) (dl : DataLayout) : Option EWSpec :=
  if dlOk dl && !D.prototype.hasScalable && !D.prototype.isNoReturn && D.phisChoiceFree &&
      D.prototype.argAttrs.all (·.all attrOk) then
    match D.prototype.type, D.blocks with
    | .function .void argTys false, [⟨_, code, (_, .retVoid)⟩] =>
      match paramsOf argTys, decodeAll code with
      | some ps, some ss =>
        if D.args.length == ps.length then
          match absRun (initCtx 0 D.args ps []) none ss with
          | some (some (k, e)) =>
            if (EWSpec.wf ⟨ps, k, e⟩) then some ⟨ps, k, e⟩ else none
          | _ => none
        else none
      | _, _ => none
    | _, _ => none
  else none

end RjLLVM.Gen.Source
