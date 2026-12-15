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

/-- The two-operand `i32` minimum and maximum intrinsics. -/
inductive MM where
  | smin
  | smax
  | umin
  | umax
  deriving DecidableEq, Repr

/-- The intrinsic's name. -/
def MM.name : MM → String
  | .smin => "llvm.smin.i32"
  | .smax => "llvm.smax.i32"
  | .umin => "llvm.umin.i32"
  | .umax => "llvm.umax.i32"

/-- The `LExpr` operation of the intrinsic. -/
def MM.op : MM → ACOp
  | .smin => .smin
  | .smax => .smax
  | .umin => .umin
  | .umax => .umax

/-- The intrinsic of a callee name, compared byte-wise (`strEq`). -/
def MM.ofId : RawId → Option MM
  | .name s =>
    if strEq s "llvm.smin.i32" then some .smin
    else if strEq s "llvm.smax.i32" then some .smax
    else if strEq s "llvm.umin.i32" then some .umin
    else if strEq s "llvm.umax.i32" then some .umax
    else none
  | .anonymous _ => none

/-- The name of `llvm.abs.i32`, compared byte-wise. -/
def isAbs : RawId → Bool
  | .name s => strEq s "llvm.abs.i32"
  | .anonymous _ => false

def absName : RawId := .name "llvm.abs.i32"

/-- The prefetch intrinsics, with the number of `i32` operands after the pointer:
`llvm.prefetch.p1` (read or write, locality, cache type), `llvm.amdgcn.global.prefetch` (cache
policy), `llvm.amdgcn.s.prefetch.data.p1` (length). The semantics runs each as a hint without
effect, for every address (lean-nano-llvm `evalPrefetch`). Names compared byte-wise. -/
def pfArity : RawId → Option Nat
  | .name s =>
    if strEq s "llvm.prefetch.p1" then some 3
    else if strEq s "llvm.amdgcn.global.prefetch" then some 1
    else if strEq s "llvm.amdgcn.s.prefetch.data.p1" then some 1
    else none
  | .anonymous _ => none

/-- An `i32` operand of a call, without attributes. -/
def Opnd.arg (o : Opnd) : LlvmType × Exp × List ValueAttr := (.int 32, o.exp, [])

/-- The `i32` operands of a call (no attributes). -/
def decodeArgs : List (LlvmType × Exp × List ValueAttr) → Option (List Opnd)
  | [] => some []
  | (.int 32, e, []) :: xs =>
    match decodeOpnd e, decodeArgs xs with
    | some o, some os => some (o :: os)
    | _, _ => none
  | _ => none

/-- The name of `llvm.amdgcn.raw.ptr.buffer.load.i32`, compared byte-wise. -/
def isBLoad : RawId → Bool
  | .name s => strEq s "llvm.amdgcn.raw.ptr.buffer.load.i32"
  | .anonymous _ => false

/-- The name of `llvm.amdgcn.raw.ptr.buffer.store.i32`, compared byte-wise. -/
def isBStore : RawId → Bool
  | .name s => strEq s "llvm.amdgcn.raw.ptr.buffer.store.i32"
  | .anonymous _ => false

def bloadName : RawId := .name "llvm.amdgcn.raw.ptr.buffer.load.i32"
def bstoreName : RawId := .name "llvm.amdgcn.raw.ptr.buffer.store.i32"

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
  /-- `%dst = [tail] call i32 @llvm.{s,u}{min,max}.i32(i32 a, i32 b)`. -/
  | mm (dst : RawId) (k : MM) (fmf : FastMathFlags) (a b : Opnd) (nr : Bool) (site : CallSiteInfo)
  /-- `%dst = [tail] call i32 @llvm.abs.i32(i32 a, i1 p)`: `p` makes the minimum poison. -/
  | abs (dst : RawId) (fmf : FastMathFlags) (a : Opnd) (p : Bool) (nr : Bool) (site : CallSiteInfo)
  /-- `%dst = getelementptr i8, ptr addrspace(1) %p, i64 c` without flags: the address `c` bytes
  after `%p`. -/
  | gepc (dst : RawId) (p : RawId) (c : Int)
  /-- `[tail] call void @f(ptr addrspace(1) %q, i32 x, ...)` of a prefetch intrinsic `f`
  (`pfArity`): no effect. -/
  | pf (iid : InstructionId) (f : RawId) (fmf : FastMathFlags) (q : RawId) (xs : List Opnd)
      (nr : Bool) (site : CallSiteInfo)
  /-- `%dst = [tail] call i32 @llvm.amdgcn.raw.ptr.buffer.load.i32(ptr addrspace(8) %r, i32 vo,
  i32 so, i32 0)`. -/
  | bload (dst : RawId) (fmf : FastMathFlags) (r : RawId) (vo so : Opnd) (nr : Bool)
      (site : CallSiteInfo)
  /-- `[tail] call void @llvm.amdgcn.raw.ptr.buffer.store.i32(i32 v, ptr addrspace(8) %r, i32 vo,
  i32 so, i32 0)`. -/
  | bstore (iid : InstructionId) (fmf : FastMathFlags) (v : Opnd) (r : RawId) (vo so : Opnd)
      (nr : Bool) (site : CallSiteInfo)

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

/-- A raw buffer call (`bload`, `bstore`): only the straight-line class supports them. -/
def SInstr.isBuf : SInstr → Bool
  | .bload .. | .bstore .. => true
  | _ => false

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
  | .mm dst k fmf a b nr site =>
    (.id dst, .call (.ret (.int 32)) fmf (.identifier (.global_id (.name k.name)))
      [(.int 32, a.exp, []), (.int 32, b.exp, [])] [] [] nr site)
  | .abs dst fmf a p nr site =>
    (.id dst, .call (.ret (.int 32)) fmf (.identifier (.global_id absName))
      [(.int 32, a.exp, []), (.int 1, .bool p, [])] [] [] nr site)
  | .gepc dst p c =>
    (.id dst, .getelementptr {} (.int 8) (.ptr 1) (.identifier (.local_id p)) [(.int 64, .int c)])
  | .pf iid f fmf q xs nr site =>
    (iid, .call .void fmf (.identifier (.global_id f))
      ((.ptr 1, .identifier (.local_id q), []) :: xs.map Opnd.arg) [] [] nr site)
  | .bload dst fmf r vo so nr site =>
    (.id dst, .call (.ret (.int 32)) fmf (.identifier (.global_id bloadName))
      [(.ptr 8, .identifier (.local_id r), []), (.int 32, vo.exp, []), (.int 32, so.exp, []),
        (.int 32, .int 0, [])] [] [] nr site)
  | .bstore iid fmf v r vo so nr site =>
    (iid, .call .void fmf (.identifier (.global_id bstoreName))
      [(.int 32, v.exp, []), (.ptr 8, .identifier (.local_id r), []), (.int 32, vo.exp, []),
        (.int 32, so.exp, []), (.int 32, .int 0, [])] [] [] nr site)

def decode : InstructionId × Instruction → Option SInstr
  | (.id dst, .call (.ret (.int 32)) fmf (.identifier (.global_id f)) [] [] [] nr site) =>
    if isWid f then some (.wid dst fmf nr site) else none
  | (.id dst, .call (.ret (.int 32)) fmf (.identifier (.global_id f))
      [(.int 32, a, []), (.int 32, b, [])] [] [] nr site) =>
    match MM.ofId f, decodeOpnd a, decodeOpnd b with
    | some k, some a, some b => some (.mm dst k fmf a b nr site)
    | _, _, _ => none
  | (.id dst, .call (.ret (.int 32)) fmf (.identifier (.global_id f))
      [(.int 32, a, []), (.int 1, .bool p, [])] [] [] nr site) =>
    if isAbs f then (decodeOpnd a).map fun a => .abs dst fmf a p nr site else none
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
  | (.id dst, .getelementptr flags (.int 8) (.ptr 1) (.identifier (.local_id p))
      [(.int 64, .int c)]) =>
    if flags = {} then some (.gepc dst p c) else none
  | (iid, .call .void fmf (.identifier (.global_id f))
      ((.ptr 1, .identifier (.local_id q), []) :: xs) [] [] nr site) =>
    match pfArity f, decodeArgs xs with
    | some n, some os => if os.length = n then some (.pf iid f fmf q os nr site) else none
    | _, _ => none
  | _ => none

/-- The raw buffer calls (`bload`, `bstore`). -/
def decodeBuf : InstructionId × Instruction → Option SInstr
  | (.id dst, .call (.ret (.int 32)) fmf (.identifier (.global_id f))
      [(.ptr 8, .identifier (.local_id r), []), (.int 32, vo, []), (.int 32, so, []),
        (.int 32, .int 0, [])] [] [] nr site) =>
    if isBLoad f then
      match decodeOpnd vo, decodeOpnd so with
      | some vo, some so => some (.bload dst fmf r vo so nr site)
      | _, _ => none
    else none
  | (iid, .call .void fmf (.identifier (.global_id f))
      [(.int 32, v, []), (.ptr 8, .identifier (.local_id r), []), (.int 32, vo, []),
        (.int 32, so, []), (.int 32, .int 0, [])] [] [] nr site) =>
    if isBStore f then
      match decodeOpnd v, decodeOpnd vo, decodeOpnd so with
      | some v, some vo, some so => some (.bstore iid fmf v r vo so nr site)
      | _, _, _ => none
    else none
  | _ => none

/-- `decode` with the raw buffer calls. -/
def decodeX (x : InstructionId × Instruction) : Option SInstr :=
  match decodeBuf x with
  | some s => some s
  | none => decode x

def decodeAll : List (InstructionId × Instruction) → Option (List SInstr)
  | [] => some []
  | x :: xs =>
    match decodeX x, decodeAll xs with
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
  /-- Pointer parameter `k` plus `c` bytes, plus `4 * l` bytes if `ln`: an address that only a
  prefetch reads (it may be outside the buffer). -/
  | poff (k : Nat) (ln : Bool) (c : BitVec 64)
  /-- The buffer resource (`ptr addrspace(8)`) of parameter `k`. -/
  | rsrc (k : Nat)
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

/-- The value of a binary operation, as an `LExpr`, when the result is not poison. A constant
shift amount must be in `[0, 32)`; a register amount gives the shift modulo 32 (`shlv`), which is
the value when the amount is below 32 (the definedness obligation, `needsObl`); a mask
`b & 31` of the amount is dropped (`stripMask`). The flags `nuw`,
`nsw`, `exact`, `disjoint` do not change a defined value; they make poison possible, so they
also need an obligation. -/
def absBin (op : IntBinaryOp) (a b : LExpr) (bo : Opnd) : Option LExpr :=
  match op with
  | .add _ _ => some (.ac .add a b)
  | .mul _ _ => some (.ac .mul a b)
  | .sub _ _ => some (.sub a b)
  | .and => some (.ac .and a b)
  | .or _ => some (.ac .or a b)
  | .xor => some (.ac .xor a b)
  | .shl _ _ =>
    match bo with
    | .imm _ => (shiftAmt bo).map (.shl a ·)
    | .reg _ => some (.shlv a (LExpr.stripMask b))
  | .lshr _ =>
    match bo with
    | .imm _ => (shiftAmt bo).map (.lshr a ·)
    | .reg _ => some (.lshrv a (LExpr.stripMask b))
  | .ashr _ =>
    match bo with
    | .imm _ => (shiftAmt bo).map (.ashr a ·)
    | .reg _ => some (.ashrv a (LExpr.stripMask b))
  | _ => none

/-- The binary operations whose result can be poison on some inputs (and that `absBin`
accepts): a flag `nuw`, `nsw`, `exact` or `disjoint`, or a shift by a register. -/
def needsObl : IntBinaryOp → Opnd → Bool
  | .add nuw nsw, _ => nuw || nsw
  | .sub nuw nsw, _ => nuw || nsw
  | .mul nuw nsw, _ => nuw || nsw
  | .or d, _ => d
  | .shl nuw nsw, bo => nuw || nsw || (match bo with | .reg _ => true | .imm _ => false)
  | .lshr ex, bo => ex || (match bo with | .reg _ => true | .imm _ => false)
  | .ashr ex, bo => ex || (match bo with | .reg _ => true | .imm _ => false)
  | _, _ => false

/-- **The definedness of a binary operation** on `i32` values `x`, `y`: LLVM's result
(`evalIntBinaryScalarPure`) is a value, not poison. -/
def defOk (op : IntBinaryOp) (x y : BitVec 32) : Bool :=
  match evalIntBinaryScalarPure op (.bv 32 (.value x)) (.bv 32 (.value y)) with
  | .ok (.bv _ (.value _)) => true
  | _ => false

/-- **A definedness obligation**. The kernel is defined on the inputs where every obligation
of every work-item holds. -/
inductive Obl where
  /-- The binary operation `op` on the values of `a` and `b` is not poison (`defOk`). -/
  | bin (op : IntBinaryOp) (a b : LExpr)
  /-- The value of `a` is not the minimum `i32` (`llvm.abs` with `is_int_min_poison`). -/
  | notMin (a : LExpr)
  deriving DecidableEq, Repr

def Obl.holds (ρ : Env) : Obl → Bool
  | .bin op a b => defOk op (a.eval ρ) (b.eval ρ)
  | .notMin a => a.eval ρ != BitVec.intMin 32

/-- The value of `llvm.abs.i32` when it is not poison: `smax (0 - a) a` (`abs_eq`). -/
def absE (a : LExpr) : LExpr := .ac .smax (.sub (.const 0) a) a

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

/-- A pointer of address space 1: a pointer parameter, a slot, or an offset from them. -/
def ptrOk : Option AVal → Bool
  | some (.ptr _) | some (.slot _) | some (.poff ..) => true
  | _ => false

/-- The byte offset `c` of a raw buffer access with the VGPR offset `ev` and the SGPR offset
`es`: `4 * lane + c`, `c` a multiple of 4 below 128. -/
def bOff (ev es : LExpr) : Option Nat :=
  match ev.laneOff, es with
  | some d, .const s => if (d + s) % 4 = 0 ∧ d + s < 128 then some (d + s) else none
  | _, _ => none

theorem bOff_some {ev es : LExpr} {c : Nat} (h : bOff ev es = some c) :
    ∃ d x, ev.laneOff = some d ∧ es = .const x ∧ c % 4 = 0 ∧ c < 128 ∧ d + x = c := by
  unfold bOff at h
  split at h
  · rename_i d x hd
    split at h
    · rename_i hc
      cases h
      exact ⟨d, x, hd, rfl, hc.1, hc.2, rfl⟩
    · cases h
  · cases h

/-- Every buffer load of parameter `o` in `e` is at offset `0` (the work-item's own word). -/
def _root_.RjLLVM.Gen.LExpr.bldOk (o : Nat) : LExpr → Bool
  | .bld k c => k != o || c == 0
  | .ac _ a b | .sub a b | .shlv a b | .lshrv a b | .ashrv a b => a.bldOk o && b.bldOk o
  | .not a | .shl a _ | .lshr a _ | .ashr a _ => a.bldOk o
  | _ => true

/-- No abstract register holds a buffer load of parameter `o` at another work-item's word (the
other work-items may have written those words of the output buffer `o`). -/
def ctxBldOk (o : Nat) (Γ : Ctx) : Bool :=
  Γ.all fun x => match x.2 with
    | .val e => e.bldOk o
    | _ => true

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
  | .mm dst k _ a b _ _ =>
    match absOpnd Γ a, absOpnd Γ b with
    | some ea, some eb => some ((dst, .val (.ac k.op ea eb)) :: Γ, st)
    | _, _ => none
  | .abs dst _ a _ _ _ =>
    match absOpnd Γ a with
    | some ea => some ((dst, .val (absE ea)) :: Γ, st)
    | none => none
  | .gepc dst p c =>
    match look Γ p with
    | some (.ptr k) => some ((dst, .poff k false (BitVec.ofInt 64 c)) :: Γ, st)
    | some (.slot k) => some ((dst, .poff k true (BitVec.ofInt 64 c)) :: Γ, st)
    | some (.poff k ln c0) => some ((dst, .poff k ln (c0 + BitVec.ofInt 64 c)) :: Γ, st)
    | _ => none
  | .pf _ f _ q xs _ _ =>
    if pfArity f = some xs.length && ptrOk (look Γ q) && xs.all (fun x => (absOpnd Γ x).isSome)
    then some (Γ, st) else none
  | .bload dst _ r vo so _ _ =>
    match st, look Γ r, absOpnd Γ vo, absOpnd Γ so with
    | none, some (.rsrc k), some ev, some es =>
      match bOff ev es with
      | some c => some ((dst, .val (.bld k c)) :: Γ, none)
      | none => none
    | _, _, _, _ => none
  | .bstore _ _ v r vo so _ _ =>
    match st, look Γ r, absOpnd Γ v, absOpnd Γ vo, absOpnd Γ so with
    | none, some (.rsrc k), some e, some ev, some es =>
      if bOff ev es = some 0 then some (Γ, some (k, e)) else none
    | _, _, _, _, _ => none

def absRun (Γ : Ctx) (st : Stored) : List SInstr → Option Stored
  | [] => some st
  | s :: ss =>
    match absStep Γ st s with
    | some (Γ', st') => absRun Γ' st' ss
    | none => none

theorem bldOk_head {o : Nat} {dst : RawId} {k c : Nat} {Γ : Ctx}
    (h : ctxBldOk o ((dst, .val (.bld k c)) :: Γ) = true) : k ≠ o ∨ c = 0 := by
  simp only [ctxBldOk, List.all_cons, Bool.and_eq_true, LExpr.bldOk, Bool.or_eq_true,
    bne_iff_ne, ne_eq, beq_iff_eq] at h
  exact h.1

/-- Every abstract register of the run holds only buffer loads of `o` at the work-item's own word
(`ctxBldOk`, checked after each step). -/
def absBldOk (o : Nat) (Γ : Ctx) (st : Stored) : List SInstr → Bool
  | [] => true
  | s :: ss =>
    match absStep Γ st s with
    | some (Γ', st') => ctxBldOk o Γ' && absBldOk o Γ' st' ss
    | none => true

/-- The obligation of one instruction. -/
def oblOf (Γ : Ctx) : SInstr → List Obl
  | .bin _ op a b =>
    match absOpnd Γ a, absOpnd Γ b with
    | some ea, some eb => if needsObl op b then [.bin op ea eb] else []
    | _, _ => []
  | .abs _ _ a p _ _ =>
    match absOpnd Γ a with
    | some ea => if p then [.notMin ea] else []
    | none => []
  | _ => []

/-- The obligation reads only `lane` and constants. -/
def Obl.laneOnly : Obl → Bool
  | .bin _ a b => a.laneOnly && b.laneOnly
  | .notMin a => a.laneOnly

/-- **A trivial obligation**: it reads only the work-item id and holds for the 32 work-items
(e.g. `shl nuw nsw i32 %id, 2`), so it holds on every input and is not a precondition. -/
def Obl.trivial (o : Obl) : Bool :=
  o.laneOnly && (List.range 32).all fun l => o.holds (laneOnlyEnv l)

theorem Obl.holds_of_trivial {o : Obl} (h : o.trivial = true) {ρ : Env} {l : Nat} (hl : l < 32)
    (hρ : ρ.lane = BitVec.ofNat 32 l) : o.holds ρ = true := by
  simp only [Obl.trivial, Bool.and_eq_true, List.all_eq_true, List.mem_range] at h
  have h2 := h.2 l hl
  have hl' : ρ.lane = (laneOnlyEnv l).lane := hρ
  cases o with
  | bin op a b =>
    simp only [Obl.laneOnly, Bool.and_eq_true] at h
    simp only [Obl.holds] at h2 ⊢
    rw [LExpr.eval_laneOnly hl' h.1.1, LExpr.eval_laneOnly hl' h.1.2]
    exact h2
  | notMin a =>
    simp only [Obl.laneOnly] at h
    simp only [Obl.holds] at h2 ⊢
    rw [LExpr.eval_laneOnly hl' h.1]
    exact h2

/-- The obligations of a list without the trivial ones hold: all hold. -/
theorem obls_of_filter {xs : List Obl} {ρ : Env} {l : Nat} (hl : l < 32)
    (hρ : ρ.lane = BitVec.ofNat 32 l) (h : ∀ o ∈ xs.filter (!·.trivial), o.holds ρ = true) :
    ∀ o ∈ xs, o.holds ρ = true := by
  intro o ho
  cases ht : o.trivial with
  | true => exact Obl.holds_of_trivial ht hl hρ
  | false => exact h o (List.mem_filter.2 ⟨ho, by simp [ht]⟩)

/-- The obligations of the abstract run, in program order, without the trivial ones. -/
def absObl (Γ : Ctx) (st : Stored) : List SInstr → List Obl
  | [] => []
  | s :: ss =>
    match absStep Γ st s with
    | some (Γ', st') => (oblOf Γ s).filter (!·.trivial) ++ absObl Γ' st' ss
    | none => []

/-! ## Parameters -/

def paramOf : LlvmType → Option Param
  | .ptr 1 => some .ptr
  | .int 32 => some .i32
  | .ptr 8 => some .rsrc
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
  | .rsrc => .rsrc k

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

/-- The attributes accepted on a buffer resource parameter: those that leave every defined
pointer as it is (no `nonnull`, `align` or `dereferenceable`). -/
def attrOk8 : ValueAttr → Bool
  | .noalias | .readonly | .noCapture | .noundef => true
  | _ => false

/-- The buffer resource parameters carry only `attrOk8` attributes. -/
def rsrcAttrsOk (ps : List Param) (attrsL : List (List ValueAttr)) : Bool :=
  (List.range ps.length).all fun i => !isRsrcAt ps i || (attrsL.getD i []).all attrOk8

/-! ## The data layout -/

/-- What the proof needs of the data layout: little-endian, `i32` of 4 bytes, the slot element
types of 4 bytes, 64-bit pointers and indices in address space 1, null at address 0 in
address space 1, `i8` of 1 byte (the byte offset `getelementptr` of a prefetch address), 128-bit
pointers (buffer resources) in address space 8. -/
def dlOk (dl : DataLayout) : Bool :=
  dl.endianness == .little && dl.typeSizeInBits (.int 32) == 32 &&
  dl.typeStoreSize (.int 32) == 4 && dl.typeAllocSize (.int 32) == 4 &&
  dl.typeAllocSize (.array 4 (.int 8)) == 4 && dl.getIndexSizeInBits 1 == 64 &&
  dl.getPointerSizeInBits 1 == 64 && dl.getNullPtrValue 1 == 0 &&
  dl.typeAllocSize (.int 8) == 1 && dl.getPointerSizeInBits 8 == 128

/-! ## The analysis -/

/-- **The source analysis with definedness obligations**: the specification and the
obligations (`absObl`) under which the kernel computes it. -/
def srcAnalyzeX (D : Definition) (dl : DataLayout) : Option (EWSpec × List Obl) :=
  if dlOk dl && !D.prototype.hasScalable && !D.prototype.isNoReturn && D.phisChoiceFree &&
      D.prototype.argAttrs.all (·.all attrOk) then
    match D.prototype.type, D.blocks with
    | .function .void argTys false, [⟨_, code, (_, .retVoid)⟩] =>
      match paramsOf argTys, decodeAll code with
      | some ps, some ss =>
        if D.args.length == ps.length then
          match absRun (initCtx 0 D.args ps []) none ss with
          | some (some (k, e)) =>
            if (EWSpec.wf ⟨ps, k, e⟩ && absBldOk k (initCtx 0 D.args ps []) none ss &&
                rsrcAttrsOk ps D.prototype.argAttrs) then
              some (⟨ps, k, e⟩, absObl (initCtx 0 D.args ps []) none ss)
            else none
          | _ => none
        else none
      | _, _ => none
    | _, _ => none
  else none

/-- **The source analysis**: `srcAnalyzeX` without obligations (every operation is defined on
every input). -/
def srcAnalyze (D : Definition) (dl : DataLayout) : Option EWSpec :=
  match srcAnalyzeX D dl with
  | some (sp, []) => some sp
  | _ => none

/-- `srcAnalyze` is `srcAnalyzeX` with no obligations. -/
theorem srcAnalyze_X {D : Definition} {dl : DataLayout} {sp : EWSpec}
    (h : srcAnalyze D dl = some sp) : srcAnalyzeX D dl = some (sp, []) := by
  unfold srcAnalyze at h
  split at h
  · rename_i sp' h'; cases h; exact h'
  · cases h

end RjLLVM.Gen.Source
