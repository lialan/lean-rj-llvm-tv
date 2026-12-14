-- SPDX-License-Identifier: MIT
import RjLLVM.Gen.CFG.Target.IsaU

/-!
# Control flow, target side: the body as a program with EXEC masks and branches

A body with divergent control flow is a list of items (`CI`), each at a word position of the
code:

* `ti i`: an instruction of the straight-line class (`RjLLVM.Gen.Target.TI`);
* `smask op n D a c`: a SALU operation into the SGPR `s[D]` (`s_mov_b32`, `s_and_b32`,
  `s_or_b32`, `s_xor_b32`, `s_and_not1_b32`) whose sources may be `exec_lo`; it saves or combines
  lane masks;
* `xe n x`: an instruction that writes EXEC (`XK`): `v_cmpx_*_e32` (EXEC := EXEC ∧ compare),
  `s_and_not1_saveexec_b32 sD, S` (`s[D]` := EXEC, EXEC := `S` ∧ ¬EXEC), and
  `s_{and,or,xor,and_not1}_b32 exec_lo, a, c`;
* `brz n j t`: `s_cbranch_execz` with SIMM16 `j`, whose target is the word `t` after it;
* `vcmp p n D a c`: `v_cmp_<p>_e32 a, c` into VCC (`D = none`) or `v_cmp_<p>_e64 sD, a, c`
  (`D = some j`): the lane mask EXEC ∧ compare;
* `cnd n r a c x`: `v_cndmask_b32 v[r], a, c, x` on the lanes of EXEC: `c` where the lane's bit
  of the mask `x` (VCC or an SGPR, `mcell`) is set, else `a`.

`CI.Ok b code k i` is the fact of the step of `i` at word `k` (`RjLLVM.Gen.CFG.Target.Isa`);
`CFacts` is the facts of a list that covers the code. `skipW P m` splits `P` at `m` words: the
items a taken branch skips and the items from its target.
-/

set_option maxRecDepth 100000

namespace RjLLVM.Gen.CFG.Target

open RjIsa RjIsa.Machine RjIsa.Exec RjIsa.Mem RjIsa.Logic RjIsa.Logic.Cdna5
  RjIsa.Logic.Examples.Cdna5 RjIsa.Logic.Cdna5.Auto
open RjIsa.Logic.Cdna5.MemLift hiding cfg
open RjLLVM.ISA
open RjIsa.Logic.Cdna5.Lift
open RjLLVM.Gen.Target (TI)
open RjIsa.Operand (Write)

attribute [local instance high] RjLLVM.ISA.fillRegs
set_option hygiene false in
local notation "cfg" => @WaveConfig.gfx1250R RjLLVM.ISA.fillRegs

/-! ## The SALU operations on lane masks -/

/-- A 32-bit SALU operation on lane masks. -/
inductive SOp where
  | mov | and | or | xor | andn1
  deriving DecidableEq, Repr

namespace SOp

/-- The value. -/
def F : SOp → BitVec 32 → BitVec 32 → BitVec 32
  | .mov, a, _ => a
  | .and, a, b => a &&& b
  | .or, a, b => a ||| b
  | .xor, a, b => a ^^^ b
  | .andn1, a, b => a &&& ~~~b

/-- The kernel of the `rj_arith` entry (value and SCC). -/
def K : SOp → BitVec 32 → BitVec 32 → Bool → BitVec 32 × BitVec 32
  | .mov => fun a _ _ => (RjArith.Scalar.mov a, 0)
  | .and => fun a b _ => RjArith.Scalar.andB a b
  | .or => fun a b _ => RjArith.Scalar.orB a b
  | .xor => fun a b _ => RjArith.Scalar.xorB a b
  | .andn1 => fun a b _ => RjArith.Scalar.andNot1B a b

/-- Whether the operation writes SCC. -/
def c : SOp → Bool
  | .mov => false
  | _ => true

theorem K_fst (op : SOp) (a b : BitVec 32) (x : Bool) : (op.K a b x).1 = op.F a b := by
  cases op <;> rfl

/-- The condition of the lanes. -/
def B : SOp → BExpr → BExpr → BExpr
  | .mov, a, _ => a
  | .and, a, b => .and a b
  | .or, a, b => .or a b
  | .xor, a, b => .xor a b
  | .andn1, a, b => .and a (.not b)

/-- The lane bit of the value is the condition's operation on the lane bits. -/
theorem getLsbD_F (op : SOp) (a b : BitVec 32) {l : Nat} (hl : l < 32) (x y : BExpr) (ρ : Env)
    (ha : a.getLsbD l = x.eval ρ) (hb : b.getLsbD l = y.eval ρ) :
    (op.F a b).getLsbD l = (op.B x y).eval ρ := by
  cases op <;> simp only [F, B, BExpr.eval, BitVec.getLsbD_and, BitVec.getLsbD_or,
    BitVec.getLsbD_xor, BitVec.getLsbD_not, ha, hb, hl, decide_true, Bool.true_and]

end SOp

/-! ## The EXEC writers -/

/-- An instruction that writes EXEC. -/
inductive XK where
  /-- `v_cmpx_<p>_e32 a, c`: EXEC := EXEC ∧ `p a c` on each lane. -/
  | cmpx (p : CmpP) (a c : SrcK)
  /-- `s_and_not1_saveexec_b32 sD, S`: `s[D]` := EXEC, EXEC := `S` ∧ ¬EXEC. -/
  | saven1 (D : Nat) (S : SrcK)
  /-- `s_<op>_b32 exec_lo, a, c`. -/
  | sexec (op : SOp) (a c : SrcK)
  deriving DecidableEq, Repr

/-- The writes. -/
def XK.W : XK → WaveState cfg → List Write
  | .cmpx p a c => wCmpxF p.f a c
  | .saven1 D S => wSaveN1 D S
  | .sexec op a c => wExecOp op.F a c

/-! ## The items -/

/-- The mask cell of a compare or a `v_cndmask_b32`: VCC_LO (`none`) or `s[D]` (`some D`). -/
def mcell : Option Nat → Cell
  | none => .vccLo
  | some D => .sgpr D

/-- An item of a body with control flow. -/
inductive CI where
  | ti (i : TI)
  | smask (op : SOp) (n D : Nat) (a c : SrcK)
  | xe (n : Nat) (x : XK)
  /-- `s_cbranch_execz` of `n` words with SIMM16 `j` and target word `t`. -/
  | brz (n j t : Nat)
  /-- `v_cmp_<p>` of `n` words into the mask cell `mcell D`. -/
  | vcmp (p : CmpP) (n : Nat) (D : Option Nat) (a c : SrcK)
  /-- `v_cndmask_b32 v[r], a, c, mcell x` of `n` words. -/
  | cnd (n r : Nat) (a c : SrcK) (x : Option Nat)
  /-- `s_cmp_<p>_{i32,u32} a, c` (signed forms when `sg`) of `n` words: SCC := `p a c`. -/
  | scmp (p : CmpP) (sg : Bool) (n : Nat) (a c : SrcK)
  /-- A SALU operation `op` into `s[D]` that writes SCC (`SAOp`). -/
  | sarith (op : SAOp) (n D : Nat) (a c : SrcK)
  /-- A SOPP branch of class `cls` (`s_branch`, `s_cbranch_scc0`, `s_cbranch_scc1`) of `n` words
  with SIMM16 `j` and target word `t`. -/
  | brc (cls n j t : Nat)
  deriving DecidableEq, Repr

/-- The size in words. -/
def CI.size : CI → Nat
  | .ti i => i.size
  | .smask _ n .. => n
  | .xe n _ => n
  | .brz n .. => n
  | .vcmp _ n .. => n
  | .cnd n .. => n
  | .scmp _ _ n .. => n
  | .sarith _ n .. => n
  | .brc _ n .. => n

/-- **The fact of an item** at word `k` of `code` at `b`. -/
def CI.Ok (b : BitVec 64) (code : Array (BitVec 32)) (k : Nat) : CI → Prop
  | .ti i => TI.Ok b code k i
  | .smask op n D a c => InstOkW b code k n (wSalu (some D) op.c op.K a c) none
  | .xe n x => InstOkE b code k n x.W
  | .brz n j t => BrOkT b code k n j t
  | .vcmp p n D a c => InstOkW b code k n (wCmpF (mcell D) D.isNone p.f a c) none
  | .cnd n r a c x => InstOkW b code k n (wCnd r a c (mcell x)) none
  | .scmp p sg n a c => InstOkW b code k n (wSalu none true (scmpK p sg) a c) none
  | .sarith op n D a c => InstOkW b code k n (wSalu (some D) true op.K a c) none
  | .brc cls n j t => BrOkC b code k n j t cls

/-- The facts of a list of items from word `k`, ending at the code's end. -/
inductive CFacts (b : BitVec 64) (code : Array (BitVec 32)) : Nat → List CI → Prop
  | nil : CFacts b code code.size []
  | cons {k : Nat} {i : CI} {P : List CI} :
    CI.Ok b code k i → CFacts b code (k + i.size) P → CFacts b code k (i :: P)

/-! ## Skipping -/

/-- The total size of a list of items. -/
def sizeOf : List CI → Nat
  | [] => 0
  | i :: P => i.size + sizeOf P

/-- Split `P` after `m` words: the skipped items and the rest; `none` when `m` is not at the
start of an item. -/
def skipW : List CI → Nat → Option (List CI × List CI)
  | P, 0 => some ([], P)
  | [], _ + 1 => none
  | i :: P, m + 1 =>
    if 0 < i.size ∧ i.size ≤ m + 1 then
      match skipW P (m + 1 - i.size) with
      | some (Q, R) => some (i :: Q, R)
      | none => none
    else none

theorem skipW_spec : ∀ (P : List CI) (m : Nat) {Q R : List CI}, skipW P m = some (Q, R) →
    P = Q ++ R ∧ sizeOf Q = m
  | P, 0, Q, R, h => by
    simp only [skipW, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨rfl, rfl⟩
  | [], _ + 1, Q, R, h => by simp [skipW] at h
  | i :: P, m + 1, Q, R, h => by
    simp only [skipW] at h
    split at h
    · rename_i hc
      split at h
      · rename_i Q' R' hs
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨h1, h2⟩ := skipW_spec P _ hs
        refine ⟨by rw [h1]; rfl, ?_⟩
        simp only [sizeOf, h2]
        omega
      · cases h
    · cases h

/-- The facts of a list split after some items: the facts of the rest from its word. -/
theorem cfacts_append {b : BitVec 64} {code : Array (BitVec 32)} :
    ∀ (Q : List CI) {R : List CI} {k : Nat}, CFacts b code k (Q ++ R) → CFacts b code (k + sizeOf Q) R
  | [], R, k, h => by simpa [sizeOf] using h
  | i :: Q, R, k, h => by
    cases h with
    | cons hi hP =>
      have := cfacts_append Q hP
      simpa [sizeOf, Nat.add_assoc] using this

theorem CFacts.lt {b : BitVec 64} {code : Array (BitVec 32)} {k : Nat} {i : CI} {P : List CI}
    (h : CFacts b code k (i :: P)) (hs : 0 < i.size) : k < code.size := by
  have key : ∀ {k : Nat} {P : List CI}, CFacts b code k P → k + sizeOf P = code.size := by
    intro k P h
    induction h with
    | nil => rfl
    | cons _ _ ih => simp only [sizeOf] at ih ⊢; omega
  have := key h
  simp only [sizeOf] at this
  omega

end RjLLVM.Gen.CFG.Target
