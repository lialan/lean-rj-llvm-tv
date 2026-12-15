-- SPDX-License-Identifier: MIT
import RjLLVM.Gen.Vec.Spec
import RjLLVM.Gen.Source.Analyze

/-!
# The source analysis of the vector class: from an LLVM definition to a `VSpec`

`vSrcAnalyze D dl` recognizes the straight-line kernels of the vector class and returns their
`VSpec` (the parameters, the byte accesses and the stores of every work-item) and the
alignments the IR states for its accesses; it returns `none` for every other program. It is a
plain structural function: a certificate checks `vSrcAnalyze D dl = some r` by `decide`.

The instruction shapes (`VI`):

* `%t = [tail] call i32 @llvm.amdgcn.workitem.id.x()` and `%i = zext [nneg] i32 %t to i64`
  (or `sext`): the work-item id;
* `%q = getelementptr [flags] T, ptr addrspace(1) %p, i64 %i`, `T` = `[m x i8]` or `<m x t>`
  (`vgepTy`): byte `S * lane` of pointer parameter `p` (`slot k S`), `S` the alloc size of `T`;
* `%v = load <n x iw>, ptr addrspace(1) %q, align a` (`w` 8, 16 or 32; not volatile, no
  metadata);
* `%v = [tail] call <n x i16> @llvm.<op>.v<n>i16(<n x i16> %a, <n x i16> %b)` for the names of
  `vmmName` (`smax`, `smin`, `umax`, `umin`; `n` 2 to 4);
* `%f = uitofp <n x i8> %v to <n x float>` (no `nneg`, no fast-math flags);
* `store <n x iw> %v, ptr addrspace(1) %q, align a` and `store <n x float> %v, ...`.

A pointer operand of a load or a store is a slot (`getelementptr`) or a pointer parameter (a
slot with stride 0: every work-item accesses the same bytes; `footOk` then rejects a write).
Every load comes before every store (`Phase`), so a work-item reads only launch bytes of its own
windows. The kernel has exactly one store (the class's kernels write one vector per work-item),
and the parameter names are distinct (so the registers of the entry frame are the abstract
context `initCtx`). Every stride is below `2 ^ 63 / 31` (`strideOk`). An `<n x iw>` value is the list of its elements as `VExpr` of `w` bits; an
`<n x float>` value the list of the 32-bit encodings. A load of `<n x iw>` at `slot k S` gives
element `i` = the `w / 8` bytes `ld k S (i * w / 8 + j)`; a store writes `ofElems` of its
elements.

The data layout and the types are checked where they are used (`dl.typeStoreSize`,
`dl.typeAllocSize`, `dl.typeSizeInBits`), so the proof reads them as facts.
-/

namespace RjLLVM.Gen.Vec.Source

open LeanNanoLlvm LeanNanoLlvm.AST LeanNanoLlvm.Semantics
open RjLLVM.Gen.Source (MM isWid extOk widName)

/-! ## Element types -/

/-- The element type of a vector value. -/
inductive VElem where
  /-- `iw`. -/
  | int (w : Nat)
  /-- `float` (binary32). -/
  | f32
  deriving DecidableEq, Repr

namespace VElem

def ty : VElem → LlvmType
  | int w => .int w
  | f32 => .float .float

def bits : VElem → Nat
  | int w => w
  | f32 => 32

/-- The integer element widths of the class. -/
def intOk (w : Nat) : Bool := w == 8 || w == 16 || w == 32

def ofTy : LlvmType → Option VElem
  | .int w => if intOk w then some (int w) else none
  | .float .float => some f32
  | _ => none

end VElem

/-! ## The min/max intrinsics on vectors -/

/-- The vector min/max intrinsics of the class (names compared byte-wise): `llvm.<op>.v<n>i16`
for `op` in `smin`, `smax`, `umin`, `umax` and `n` 2 to 4. -/
def vmmName : String → Option (MM × Nat × Nat) := fun s =>
  if strEq s "llvm.smin.v2i16" then some (.smin, 2, 16)
  else if strEq s "llvm.smin.v3i16" then some (.smin, 3, 16)
  else if strEq s "llvm.smin.v4i16" then some (.smin, 4, 16)
  else if strEq s "llvm.smax.v2i16" then some (.smax, 2, 16)
  else if strEq s "llvm.smax.v3i16" then some (.smax, 3, 16)
  else if strEq s "llvm.smax.v4i16" then some (.smax, 4, 16)
  else if strEq s "llvm.umin.v2i16" then some (.umin, 2, 16)
  else if strEq s "llvm.umin.v3i16" then some (.umin, 3, 16)
  else if strEq s "llvm.umin.v4i16" then some (.umin, 4, 16)
  else if strEq s "llvm.umax.v2i16" then some (.umax, 2, 16)
  else if strEq s "llvm.umax.v3i16" then some (.umax, 3, 16)
  else if strEq s "llvm.umax.v4i16" then some (.umax, 4, 16)
  else none

/-- The operation of a min/max intrinsic. -/
def _root_.RjLLVM.Gen.Source.MM.vop : MM → VBin
  | .smin => .smin
  | .smax => .smax
  | .umin => .umin
  | .umax => .umax

/-! ## Instruction shapes -/

/-- The instruction shapes of the vector class (module docstring). -/
inductive VI where
  | wid (dst : RawId) (fmf : FastMathFlags) (nr : Bool) (site : CallSiteInfo)
  | ext (dst : RawId) (op : ConversionOp) (src : RawId)
  | gep (dst : RawId) (flags : GEPFlags) (bt : LlvmType) (S : Nat) (p i : RawId)
  | load (dst : RawId) (n w : Nat) (q : RawId) (a : Nat)
  | mm (dst : RawId) (f : String) (k : MM) (n w : Nat) (fmf : FastMathFlags) (a b : RawId)
      (nr : Bool) (site : CallSiteInfo)
  | utof (dst : RawId) (n : Nat) (src : RawId)
  | store (iid : InstructionId) (n : Nat) (e : VElem) (v q : RawId) (a : Nat)
  deriving Repr

def lid (r : RawId) : Exp := .identifier (.local_id r)

def VI.enc : VI → InstructionId × Instruction
  | .wid dst fmf nr site =>
    (.id dst, .call (.ret (.int 32)) fmf (.identifier (.global_id widName)) [] [] [] nr site)
  | .ext dst op src => (.id dst, .conversionOp op (.int 32) (lid src) (.int 64))
  | .gep dst flags bt _ p i =>
    (.id dst, .getelementptr flags bt (.ptr 1) (lid p) [(.int 64, lid i)])
  | .load dst n w q a => (.id dst, .load (.vector n (.int w)) (.ptr 1) (lid q) (some a) false false [])
  | .mm dst f _ n w fmf a b nr site =>
    (.id dst, .call (.ret (.vector n (.int w))) fmf (.identifier (.global_id (RawId.name f)))
      [(.vector n (.int w), lid a, []), (.vector n (.int w), lid b, [])] [] [] nr site)
  | .utof dst n src =>
    (.id dst, .conversionOp (.uitofp false {}) (.vector n (.int 8)) (lid src)
      (.vector n (.float .float)))
  | .store iid n e v q a => (iid, .store (.vector n e.ty) (lid v) (.ptr 1) (lid q) (some a) false)

def decodeLid : Exp → Option RawId
  | .identifier (.local_id r) => some r
  | _ => none

/-- The base types of a slot `getelementptr`: `[S x i8]` and `<n x t>` for the element types of
the class. -/
def vgepTy : LlvmType → Bool
  | .array _ (.int 8) | .vector _ (.int 8) | .vector _ (.int 16) | .vector _ (.int 32)
  | .vector _ (.float .float) => true
  | _ => false

def decode (dl : DataLayout) : InstructionId × Instruction → Option VI
  | (.id dst, .call (.ret (.int 32)) fmf (.identifier (.global_id f)) [] [] [] nr site) =>
    if isWid f then some (.wid dst fmf nr site) else none
  | (.id dst, .call (.ret (.vector n (.int w))) fmf (.identifier (.global_id (.name f)))
      [(.vector n1 (.int w1), .identifier (.local_id a), []),
       (.vector n2 (.int w2), .identifier (.local_id b), [])] [] [] nr site) =>
    match vmmName f with
    | some (k, n', w') =>
      if n' = n ∧ w' = w ∧ n1 = n ∧ n2 = n ∧ w1 = w ∧ w2 = w then
        some (.mm dst f k n w fmf a b nr site)
      else none
    | none => none
  | (.id dst, .conversionOp op (.int 32) (.identifier (.local_id src)) (.int 64)) =>
    if extOk op then some (.ext dst op src) else none
  | (.id dst, .conversionOp (.uitofp false fmf) (.vector n (.int 8)) (.identifier (.local_id src))
      (.vector n' (.float .float))) =>
    if fmf = {} ∧ n' = n then some (.utof dst n src) else none
  | (.id dst, .getelementptr flags bt (.ptr 1) (.identifier (.local_id p))
      [(.int 64, .identifier (.local_id i))]) =>
    if vgepTy bt then some (.gep dst flags bt (dl.typeAllocSize bt) p i) else none
  | (.id dst, .load (.vector n (.int w)) (.ptr 1) (.identifier (.local_id q)) (some a) false false
      []) => some (.load dst n w q a)
  | (iid, .store (.vector n t) (.identifier (.local_id v)) (.ptr 1) (.identifier (.local_id q))
      (some a) false) =>
    (VElem.ofTy t).map fun e => .store iid n e v q a
  | _ => none

def decodeAll (dl : DataLayout) : List (InstructionId × Instruction) → Option (List VI)
  | [] => some []
  | x :: xs =>
    match decode dl x, decodeAll dl xs with
    | some s, some ss => some (s :: ss)
    | _, _ => none

/-! ## Abstract values -/

/-- The value of an SSA register in work-item `l`. -/
inductive VAV where
  /-- The `i32` work-item id. -/
  | lane
  /-- The `i64` work-item id. -/
  | idx
  /-- Pointer parameter `k`. -/
  | ptr (k : Nat)
  /-- Byte `S * l` of pointer parameter `k`. -/
  | slot (k S : Nat)
  /-- A vector of elements of type `e`. -/
  | vec (e : VElem) (xs : List VExpr)
  deriving DecidableEq, Repr

abbrev VCtx := List (RawId × VAV)

def look (Γ : VCtx) (r : RawId) : Option VAV := Γ.lookup r

/-- The state of the abstract run: the registers, the accesses and the stores so far, the
alignments the accesses state, and whether a store ran. -/
structure AState where
  Γ : VCtx
  accs : List VAcc
  stores : List VStore
  aligns : List (Nat × Nat)
  stored : Bool
  deriving Repr

/-- The stride of a pointer operand: a slot, or a parameter (stride 0). -/
def slotOf : Option VAV → Option (Nat × Nat)
  | some (.slot k S) => some (k, S)
  | some (.ptr k) => some (k, 0)
  | _ => none

/-- Element `i` of an `<n x iw>` load at `slot k S`. -/
def ldElem (k S w i : Nat) : VExpr := VExpr.ldN k S (i * (w / 8)) (w / 8)

/-- The facts of the data layout the step of a shape needs (checked on the concrete layout). -/
def VI.dlOk (dl : DataLayout) : VI → Bool
  | .gep _ _ bt S _ _ => dl.typeAllocSize bt == S
  | .load _ n w _ _ => dl.typeSizeInBits (.int w) == w && dl.typeStoreSize (.vector n (.int w)) == n * (w / 8)
  | .mm _ _ _ _ w _ _ _ _ _ => dl.typeSizeInBits (.int w) == w
  | .utof .. => dl.typeSizeInBits (.int 8) == 8 && dl.typeSizeInBits (.float .float) == 32
  | .store _ n e _ _ _ =>
    dl.typeSizeInBits e.ty == e.bits && dl.typeStoreSize (.vector n e.ty) == n * (e.bits / 8)
  | _ => true

def absStep (s : AState) : VI → Option AState
  | .wid dst .. => some { s with Γ := (dst, .lane) :: s.Γ }
  | .ext dst op src =>
    if extOk op && look s.Γ src == some .lane then some { s with Γ := (dst, .idx) :: s.Γ } else none
  | .gep dst _ _ S p i =>
    match look s.Γ p, look s.Γ i with
    | some (.ptr k), some .idx => some { s with Γ := (dst, .slot k S) :: s.Γ }
    | _, _ => none
  | .load dst n w q a =>
    match slotOf (look s.Γ q) with
    | some (k, S) =>
      if !s.stored && VElem.intOk w && 0 < n && 0 < a && S % a == 0 then
        some { s with
          Γ := (dst, .vec (.int w) ((List.range n).map (ldElem k S w))) :: s.Γ
          accs := s.accs ++ [⟨k, .read, S, 0, n * (w / 8)⟩]
          aligns := s.aligns ++ [(k, a)] }
      else none
    | none => none
  | .mm dst _ k n w _ a b _ _ =>
    match look s.Γ a, look s.Γ b with
    | some (.vec (.int w1) xs), some (.vec (.int w2) ys) =>
      if w1 = w ∧ w2 = w ∧ xs.length = n ∧ ys.length = n then
        some { s with Γ := (dst, .vec (.int w) (List.zipWith (VExpr.bin k.vop) xs ys)) :: s.Γ }
      else none
    | _, _ => none
  | .utof dst n src =>
    match look s.Γ src with
    | some (.vec (.int 8) xs) =>
      if xs.length = n then some { s with Γ := (dst, .vec .f32 (xs.map VExpr.ucvtF32)) :: s.Γ }
      else none
    | _ => none
  | .store _ n e v q a =>
    match look s.Γ v, slotOf (look s.Γ q) with
    | some (.vec e' xs), some (k, S) =>
      if e' = e ∧ xs.length = n ∧ 0 < n ∧ 0 < a ∧ S % a == 0 then
        some { s with
          accs := s.accs ++ [⟨k, .write, S, 0, n * (e.bits / 8)⟩]
          stores := s.stores ++ [⟨k, S, 0, VExpr.ofElems xs⟩]
          aligns := s.aligns ++ [(k, a)]
          stored := true }
      else none
    | _, _ => none

def absRun (s : AState) : List VI → Option AState
  | [] => some s
  | i :: is =>
    match absStep s i with
    | some s' => absRun s' is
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

/-- The registers of the pointer parameters, bound in order (a later one hides an earlier one);
an `i32` parameter has no abstract value (no shape reads it). -/
def initCtx : Nat → List RawId → List Param → VCtx → VCtx
  | k, nm :: nms, .ptr :: ps, Γ => initCtx (k + 1) nms ps ((nm, .ptr k) :: Γ)
  | k, _ :: nms, _ :: ps, Γ => initCtx (k + 1) nms ps Γ
  | _, _, _, Γ => Γ

/-- The parameter attributes that leave every argument of the contract as it is. (The parser
drops `nofree`, `writeonly`, `initializes` and other attributes without semantics.) -/
def attrOk : ValueAttr → Bool
  | .noalias | .readonly | .noCapture | .noundef | .nonnull => true
  | _ => false

/-! ## The analysis -/

/-- The result of the analysis: the specification and the alignments `(k, a)` the IR states. -/
structure VSrc where
  spec : VSpec
  aligns : List (Nat × Nat)
  /-- The written buffer (every store is to it). -/
  out : Nat
  deriving DecidableEq, Repr

/-- The address `stride * l` of every work-item `l < 32` is below `2 ^ 63` (a `getelementptr`
with `inbounds` or `nusw` has no signed overflow). -/
def strideOk (accs : List VAcc) : Bool := accs.all fun a => decide (a.stride * 31 < 2 ^ 63)

/-- **The source analysis of the vector class** (module docstring). -/
def vSrcAnalyze (D : Definition) (dl : DataLayout) : Option VSrc :=
  if RjLLVM.Gen.Source.dlOk dl && !D.prototype.hasScalable && !D.prototype.isNoReturn &&
      D.phisChoiceFree && D.prototype.argAttrs.all (·.all attrOk) && decide D.args.Nodup then
    match D.prototype.type, D.blocks with
    | .function .void argTys false, [⟨_, code, (_, .retVoid)⟩] =>
      match paramsOf argTys, decodeAll dl code with
      | some ps, some is =>
        if D.args.length == ps.length && is.all (VI.dlOk dl) then
          match absRun ⟨initCtx 0 D.args ps [], [], [], [], false⟩ is with
          | some s =>
            let sp : VSpec := ⟨ps, s.accs, s.stores⟩
            match s.stores with
            | [st0] =>
              if sp.storesOk && sp.leavesOk && strideOk s.accs then some ⟨sp, s.aligns, st0.param⟩
              else none
            | _ => none
          | none => none
        else none
      | _, _ => none
    | _, _ => none
  else none

/-- Every alignment the IR states for buffer `k` divides the alignment of its base. -/
def alignOk (bv : Nat → VBuf) (aligns : List (Nat × Nat)) : Bool :=
  aligns.all fun (k, a) => (bv k).align % a == 0

/-- The canonical alignment of buffer `k`: the largest alignment an access to it states (1 if
none). -/
def canonAlign (aligns : List (Nat × Nat)) (k : Nat) : Nat :=
  aligns.foldl (fun m (j, a) => if j = k then max m a else m) 1

/-- The canonical contract descriptor of the kernel `name` (`VContractDesc.ofSpec` with the
canonical alignment). -/
def VSrc.contract (r : VSrc) (name : String) : VContractDesc :=
  VContractDesc.ofSpec name r.spec (canonAlign r.aligns)

end RjLLVM.Gen.Vec.Source
