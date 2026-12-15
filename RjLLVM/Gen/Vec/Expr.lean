-- SPDX-License-Identifier: MIT
import RjLLVM.Gen.Spec

/-!
# Per-lane bit-vector expressions with an explicit width (`VExpr`)

`LExpr` (`RjLLVM.Gen.LExpr`) is a 32-bit expression over the word of a buffer at the slot
`4 * lane`. The vector kernels (`<3 x i16>`, `<7 x i8>`, `<7 x float>`) need values that are not
32 bits wide and memory that is not one word per lane. `VExpr` is the shared value model of the
vector class:

* every node has a width in bits (`VExpr.width`), computed from the node and its operands;
* a leaf `ld p s o` is one **byte** of the buffer of pointer parameter `p`: byte `s * lane + o`
  (the lane stride `s` in bytes and the offset `o` are part of the leaf, so the value does not
  depend on the contract);
* `concat`, `slice`, `zext`, `sext` move bits between widths; a vector value is the `concat` of
  its elements, the last element in the high bits (little-endian memory order);
* `bin` is an integer operation of the width of its first operand (LLVM's forms of `smax`, `smin`,
  `umax`, `umin`, as in lean-nano-llvm `evalPureIntrinsicExec?`);
* `ucvtF32 a` is the exact IEEE-754 binary32 bits of the unsigned value of `a` (`uitofp`, and
  `v_cvt_f32_ubyteN` of byte `N`); the conversion is exact when `a` has at most 24 bits, and
  `wf` requires that.

`eval` gives a natural number below `2 ^ width` (`eval_lt`), for every expression, well formed or
not. All functions are structurally recursive, so the kernel evaluates them (`decide`).

A packed 16-bit operation of the machine is a `concat` of two `bin` nodes on `slice`s (`pkBin`):
no node is needed for it. Byte `j` of a value is `slice (8 * j) 8` (`VExpr.byte`); the
observation of a store is its bytes (`RjLLVM.Gen.Vec.outByte`).
-/

namespace RjLLVM.Gen.Vec

/-! ## Integer operations of any width -/

/-- An integer operation on two operands of one width. -/
inductive VBin where
  | add
  | sub
  | mul
  | and
  | or
  | xor
  /-- `llvm.smin`: `x` when `x ≤ₛ y`. -/
  | smin
  /-- `llvm.smax`: `x` when `y ≤ₛ x`. -/
  | smax
  /-- `llvm.umin`: `x` when `x ≤ y`. -/
  | umin
  /-- `llvm.umax`: `x` when `y ≤ x`. -/
  | umax
  deriving DecidableEq, Repr

namespace VBin

/-- The operation on `BitVec w` (the min and max as lean-nano-llvm picks the operand). -/
def f {w : Nat} : VBin → BitVec w → BitVec w → BitVec w
  | .add, x, y => x + y
  | .sub, x, y => x - y
  | .mul, x, y => x * y
  | .and, x, y => x &&& y
  | .or, x, y => x ||| y
  | .xor, x, y => x ^^^ y
  | .smin, x, y => if x.sle y then x else y
  | .smax, x, y => if y.sle x then x else y
  | .umin, x, y => if x ≤ y then x else y
  | .umax, x, y => if y ≤ x then x else y

/-- A serialization index (to order operands in a normal form). -/
def idx : VBin → Nat
  | .add => 0
  | .sub => 1
  | .mul => 2
  | .and => 3
  | .or => 4
  | .xor => 5
  | .smin => 6
  | .smax => 7
  | .umin => 8
  | .umax => 9

/-- The operation is commutative. -/
def comm : VBin → Bool
  | .sub => false
  | _ => true

end VBin

/-! ## Exact conversion of an unsigned integer to binary32 -/

/-- The index of the highest set bit of `v` below `k` (0 if there is none). Structural. -/
def topBit : Nat → Nat → Nat
  | 0, _ => 0
  | k + 1, v => if 2 ^ k ≤ v then k else topBit k v

/-- **The binary32 bits of the unsigned integer `v`**, exact for `v < 2 ^ 24`: `+0.0` for 0, else
the biased exponent `127 + e` (`e` the index of the highest set bit) and the 23 bits below it.
`f32OfNat 1 = 0x3F800000`, `f32OfNat 255 = 0x437F0000`. -/
def f32OfNat (v : Nat) : Nat :=
  if v = 0 then 0
  else
    let e := topBit 24 v
    (127 + e) * 2 ^ 23 + (v * 2 ^ (23 - e)) % 2 ^ 23

example : f32OfNat 0 = 0 := by decide
example : f32OfNat 1 = 0x3F800000 := by decide
example : f32OfNat 127 = 0x42FE0000 := by decide
example : f32OfNat 255 = 0x437F0000 := by decide
example : f32OfNat (2 ^ 24 - 1) = 0x4B7FFFFF := by decide

/-! ## The expressions -/

/-- Per-lane bit-vector expressions with an explicit width (module docstring). -/
inductive VExpr where
  /-- Byte `s * lane + o` of the buffer of pointer parameter `p` at the launch (8 bits). -/
  | ld (p s o : Nat)
  /-- The 32-bit scalar argument `i`. -/
  | arg (i : Nat)
  /-- The work-item's index (32 bits). -/
  | lane
  /-- The constant `v mod 2 ^ w` (`w` bits). -/
  | const (w v : Nat)
  /-- `hi` above `lo` (`hi.width + lo.width` bits). -/
  | concat (hi lo : VExpr)
  /-- Bits `lo` to `lo + w - 1` of `a` (`w` bits). -/
  | slice (lo w : Nat) (a : VExpr)
  /-- `a` zero-extended (or truncated) to `w` bits. -/
  | zext (w : Nat) (a : VExpr)
  /-- `a` sign-extended (or truncated) to `w` bits. -/
  | sext (w : Nat) (a : VExpr)
  /-- `o` on two operands, at the width of `a` (`b` is read modulo that width). -/
  | bin (o : VBin) (a b : VExpr)
  /-- The complement, at the width of `a`. -/
  | not (a : VExpr)
  /-- Shift left by the constant `k`, at the width of `a`. -/
  | shl (a : VExpr) (k : Nat)
  /-- Logical shift right by the constant `k`, at the width of `a`. -/
  | lshr (a : VExpr) (k : Nat)
  /-- Arithmetic shift right by the constant `k`, at the width of `a`. -/
  | ashr (a : VExpr) (k : Nat)
  /-- The binary32 bits of the unsigned value of `a` (`f32OfNat`; 32 bits). -/
  | ucvtF32 (a : VExpr)
  deriving DecidableEq, Repr

/-- The values an expression reads, for one work-item. -/
structure VEnv where
  /-- Byte `n` of the buffer of pointer parameter `p` at the launch. -/
  mem : Nat → Nat → BitVec 8
  /-- The 32-bit scalar arguments. -/
  arg : Nat → BitVec 32
  /-- The work-item's index. -/
  lane : Nat

namespace VExpr

/-- The width in bits. -/
def width : VExpr → Nat
  | ld .. => 8
  | arg _ => 32
  | lane => 32
  | const w _ => w
  | concat hi lo => hi.width + lo.width
  | slice _ w _ => w
  | zext w _ => w
  | sext w _ => w
  | bin _ a _ => a.width
  | not a => a.width
  | shl a _ => a.width
  | lshr a _ => a.width
  | ashr a _ => a.width
  | ucvtF32 _ => 32

/-- The value, a natural number below `2 ^ width` (`eval_lt`). -/
def eval (ρ : VEnv) : VExpr → Nat
  | ld p s o => (ρ.mem p (s * ρ.lane + o)).toNat
  | arg i => (ρ.arg i).toNat
  | lane => ρ.lane % 2 ^ 32
  | const w v => v % 2 ^ w
  | concat hi lo => hi.eval ρ * 2 ^ lo.width + lo.eval ρ
  | slice lo w a => (a.eval ρ / 2 ^ lo) % 2 ^ w
  | zext w a => a.eval ρ % 2 ^ w
  | sext w a => ((BitVec.ofNat a.width (a.eval ρ)).signExtend w).toNat
  | bin o a b => (o.f (BitVec.ofNat a.width (a.eval ρ)) (BitVec.ofNat a.width (b.eval ρ))).toNat
  | not a => (~~~(BitVec.ofNat a.width (a.eval ρ))).toNat
  | shl a k => (BitVec.ofNat a.width (a.eval ρ) <<< k).toNat
  | lshr a k => (BitVec.ofNat a.width (a.eval ρ) >>> k).toNat
  | ashr a k => ((BitVec.ofNat a.width (a.eval ρ)).sshiftRight k).toNat
  | ucvtF32 a => f32OfNat (a.eval ρ) % 2 ^ 32

/-- The value as a bit vector of its width. -/
def bv (ρ : VEnv) (e : VExpr) : BitVec e.width := BitVec.ofNat e.width (e.eval ρ)

theorem concat_lt {a b m n : Nat} (ha : a < 2 ^ m) (hb : b < 2 ^ n) :
    a * 2 ^ n + b < 2 ^ (m + n) := by
  rw [Nat.pow_add]
  have h1 : a * 2 ^ n + b < (a + 1) * 2 ^ n := by rw [Nat.succ_mul]; omega
  have h2 : (a + 1) * 2 ^ n ≤ 2 ^ m * 2 ^ n := Nat.mul_le_mul_right _ ha
  omega

/-- **The value is below `2 ^ width`**, for every expression. -/
theorem eval_lt (ρ : VEnv) : ∀ e : VExpr, e.eval ρ < 2 ^ e.width
  | ld .. => by simp only [eval, width]; exact BitVec.isLt _
  | arg _ => by simp only [eval, width]; exact BitVec.isLt _
  | lane => by simp only [eval, width]; exact Nat.mod_lt _ (Nat.two_pow_pos _)
  | const .. => by simp only [eval, width]; exact Nat.mod_lt _ (Nat.two_pow_pos _)
  | concat hi lo => by
    simp only [eval, width]; exact concat_lt (eval_lt ρ hi) (eval_lt ρ lo)
  | slice .. => by simp only [eval, width]; exact Nat.mod_lt _ (Nat.two_pow_pos _)
  | zext .. => by simp only [eval, width]; exact Nat.mod_lt _ (Nat.two_pow_pos _)
  | sext .. => by simp only [eval, width]; exact BitVec.isLt _
  | bin .. => by simp only [eval, width]; exact BitVec.isLt _
  | not _ => by simp only [eval, width]; exact BitVec.isLt _
  | shl .. => by simp only [eval, width]; exact BitVec.isLt _
  | lshr .. => by simp only [eval, width]; exact BitVec.isLt _
  | ashr .. => by simp only [eval, width]; exact BitVec.isLt _
  | ucvtF32 _ => by simp only [eval, width]; exact Nat.mod_lt _ (Nat.two_pow_pos _)

theorem toNat_bv (ρ : VEnv) (e : VExpr) : (e.bv ρ).toNat = e.eval ρ := by
  simp only [bv, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (eval_lt ρ e)

/-- Byte `j` of the value (bits `8 j` to `8 j + 7`). -/
def byte (e : VExpr) (j : Nat) : VExpr := slice (8 * j) 8 e

/-- A packed operation on the two 16-bit halves of two 32-bit values (`v_pk_max_i16` and the
other `v_pk_*` integer operations without modifiers): `o` on the high halves above `o` on the
low halves. -/
def pkBin (o : VBin) (a b : VExpr) : VExpr :=
  concat (bin o (slice 16 16 a) (slice 16 16 b)) (bin o (slice 0 16 a) (slice 0 16 b))

/-- The `concat` of a list of elements, element 0 in the low bits (an LLVM vector in memory
order). The empty list is the 0-bit constant. -/
def ofElems : List VExpr → VExpr
  | [] => const 0 0
  | [x] => x
  | x :: xs => concat (ofElems xs) x

/-- The `n` bytes `ld p s o`, `ld p s (o + 1)`, ... as one little-endian value of `8 n` bits (a
load of `n` bytes at byte `s * lane + o`). -/
def ldN (p s o : Nat) : Nat → VExpr
  | 0 => const 0 0
  | 1 => ld p s o
  | n + 1 => concat (ld p s (o + n)) (ldN p s o n)

/-- **Well formed**: every leaf names a parameter of the right kind; a slice is inside its
operand; the operands of `bin` have one width; a shift is below the width; `ucvtF32` reads at
most 24 bits (where it is exact); `sext` reads at least one bit. -/
def wf (ps : List Param) : VExpr → Bool
  | ld p _ _ => isPtrAt ps p
  | arg i => isI32At ps i
  | lane => true
  | const .. => true
  | concat hi lo => hi.wf ps && lo.wf ps
  | slice lo w a => decide (lo + w ≤ a.width) && a.wf ps
  | zext _ a => a.wf ps
  | sext _ a => decide (0 < a.width) && a.wf ps
  | bin _ a b => decide (a.width = b.width) && a.wf ps && b.wf ps
  | not a => a.wf ps
  | shl a k | lshr a k | ashr a k => decide (k < a.width) && a.wf ps
  | ucvtF32 a => decide (a.width ≤ 24) && a.wf ps

/-- The byte leaves `(p, s, o)` the expression reads. -/
def lds : VExpr → List (Nat × Nat × Nat)
  | ld p s o => [(p, s, o)]
  | concat a b | bin _ a b => a.lds ++ b.lds
  | slice _ _ a | zext _ a | sext _ a | not a | shl a _ | lshr a _ | ashr a _ | ucvtF32 a =>
    a.lds
  | _ => []

/-- **Expressions read only their leaves**: two environments that agree on the bytes of the
leaves, on the arguments and on the lane give the same value. -/
theorem eval_congr {ρ ρ' : VEnv} (hl : ρ.lane = ρ'.lane) (ha : ∀ i, ρ.arg i = ρ'.arg i) :
    ∀ e : VExpr, (∀ x ∈ e.lds, ρ.mem x.1 (x.2.1 * ρ.lane + x.2.2) =
      ρ'.mem x.1 (x.2.1 * ρ'.lane + x.2.2)) → e.eval ρ = e.eval ρ'
  | ld p s o, h => by simp only [eval]; rw [h (p, s, o) (by simp [lds])]
  | arg i, _ => by simp only [eval, ha]
  | lane, _ => by simp only [eval, hl]
  | const .., _ => rfl
  | concat a b, h | bin _ a b, h => by
    have h1 := eval_congr hl ha a fun x hx => h x (by simp [lds, hx])
    have h2 := eval_congr hl ha b fun x hx => h x (by simp [lds, hx])
    simp only [eval, h1, h2]
  | slice _ _ a, h | zext _ a, h | sext _ a, h | not a, h | shl a _, h | lshr a _, h
  | ashr a _, h | ucvtF32 a, h => by
    have h1 := eval_congr hl ha a fun x hx => h x (by simpa [lds] using hx)
    simp only [eval, h1]

/-! ## Small checks of the value model -/

/-- An environment with the bytes `f p n` and lane `l`. -/
def envOf (f : Nat → Nat → Nat) (l : Nat) : VEnv :=
  { mem := fun p n => BitVec.ofNat 8 (f p n), arg := fun _ => 0, lane := l }

/-- Bytes `0x01 0x80` at lane 0 of buffer 0 read as the 16-bit value `0x8001`. -/
example : (ldN 0 8 0 2).eval (envOf (fun _ n => if n = 0 then 0x01 else 0x80) 0) = 0x8001 := by
  decide +kernel

/-- `smax` of 16-bit values is signed: `smax 0x8001 0x7FFF = 0x7FFF`. -/
example : (bin .smax (const 16 0x8001) (const 16 0x7FFF)).eval (envOf (fun _ _ => 0) 0) = 0x7FFF :=
  by decide +kernel

/-- The packed form: `v_pk_max_i16 (0x7FFF_8000, 0x8000_0001) = 0x7FFF_0001`. -/
example : (pkBin .smax (const 32 0x7FFF8000) (const 32 0x80000001)).eval (envOf (fun _ _ => 0) 0)
    = 0x7FFF0001 := by decide +kernel

/-- Byte 3 of a 32-bit load is the leaf at offset 3. -/
example : ((ldN 1 8 0 4).byte 3).eval (envOf (fun p n => p + n) 2) = 1 + 19 := by decide +kernel

end VExpr

end RjLLVM.Gen.Vec
