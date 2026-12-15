-- SPDX-License-Identifier: MIT
import RjLLVM.Gen.CFG.Cond

/-!
# Loop folds: count forms, the arguments an expression reads, the join

A loop whose exit test compares an induction variable with a loop-invariant bound runs
`eqCount E` iterations for an expression `E` of the bound (`cntOf`). The two analyses (source
and target) describe the iteration `j` of a loop in the environment `ρ.iter a j`
(`arg accIx := a`, `arg idxIx := j`): the induction variable is `e0 ± arg idxIx`, the
accumulator is `arg accIx`.

* `LExpr.argsAll f e`: every argument leaf `arg i` of `e` has `f i`. Two environments that agree
  on the buffers, the lane and the arguments `f` admits give `e` the same value
  (`LExpr.eval_agree`). `noLV` admits every argument except the two placeholders of a loop
  (`accIx`, `idxIx`): an expression with `argsAll noLV` has the same value in every iteration.
* `cntOf c`: the continue test `c` of a loop (`A ≠ B`, `A <s B`, `A <u B`; one side
  `e0 ± arg idxIx`, the other side without placeholders) gives the count expression `E` and an
  upper bound of `eqCount E` (`cntOf_sound`): in iteration `j < eqCount E` the test holds exactly
  when `j + 1 < eqCount E`. A loop with a bound `n ≤ 0` (signed) runs once: for `A <s B` with
  `A = 1 + arg idxIx` the count is `smax B 1`.
* `joinF s t`: two values with the same folds (the same placeholder, ring-equal count, initial
  value and step) and joined bodies (`joinOk`) are equal in every environment (`joinF_sound`).
-/

set_option linter.deprecated false

namespace RjLLVM.Gen.CFG

open RjLLVM.Gen

/-! ## The arguments an expression reads -/

/-- Every argument leaf `arg i` has `f i`. -/
def _root_.RjLLVM.Gen.LExpr.argsAll (f : Nat → Bool) : LExpr → Bool
  | .arg i => f i
  | .buf _ | .lane | .const _ => true
  | .ac _ a b | .sub a b | .shlv a b | .lshrv a b | .ashrv a b => a.argsAll f && b.argsAll f
  | .not a | .shl a _ | .lshr a _ | .ashr a _ => a.argsAll f
  | .bld _ _ => false

/-- Every argument leaf of the condition has `f i`. -/
def BExpr.argsAll (f : Nat → Bool) : BExpr → Bool
  | .tt | .ff => true
  | .cmp _ a b => a.argsAll f && b.argsAll f
  | .not a => a.argsAll f
  | .and a b | .or a b | .xor a b => a.argsAll f && b.argsAll f

/-- Every argument leaf of the selected value has `f i`; no fold. -/
def CExpr.argsAll (f : Nat → Bool) : CExpr → Bool
  | .leaf e => e.argsAll f
  | .ite c a b => c.argsAll f && a.argsAll f && b.argsAll f
  | .unk => true
  | .fold .. => false

/-- Two environments agree on the buffers, the lane and the arguments that `f` admits. -/
structure EnvAgree (f : Nat → Bool) (ρ ρ' : Env) : Prop where
  buf : ρ.buf = ρ'.buf
  lane : ρ.lane = ρ'.lane
  arg : ∀ i, f i = true → ρ.arg i = ρ'.arg i
  bword : ρ.bword = ρ'.bword

theorem EnvAgree.refl (f : Nat → Bool) (ρ : Env) : EnvAgree f ρ ρ :=
  ⟨rfl, rfl, fun _ _ => rfl, rfl⟩

theorem EnvAgree.symm {f : Nat → Bool} {ρ ρ' : Env} (h : EnvAgree f ρ ρ') : EnvAgree f ρ' ρ :=
  ⟨h.buf.symm, h.lane.symm, fun i hi => (h.arg i hi).symm, h.bword.symm⟩

theorem EnvAgree.trans {f : Nat → Bool} {ρ ρ' ρ'' : Env} (h1 : EnvAgree f ρ ρ')
    (h2 : EnvAgree f ρ' ρ'') : EnvAgree f ρ ρ'' :=
  ⟨h1.buf.trans h2.buf, h1.lane.trans h2.lane, fun i hi => (h1.arg i hi).trans (h2.arg i hi),
    h1.bword.trans h2.bword⟩

theorem EnvAgree.mono {f g : Nat → Bool} {ρ ρ' : Env} (h : EnvAgree g ρ ρ')
    (hfg : ∀ i, f i = true → g i = true) : EnvAgree f ρ ρ' :=
  ⟨h.buf, h.lane, fun i hi => h.arg i (hfg i hi), h.bword⟩

theorem EnvAgree.setArg {f : Nat → Bool} (ρ : Env) {i : Nat} (hi : f i = false) (v : BitVec 32) :
    EnvAgree f ρ (ρ.setArg i v) :=
  ⟨rfl, rfl, fun k hk => by
    have : k ≠ i := by rintro rfl; rw [hi] at hk; cases hk
    simp [Env.setArg, this], rfl⟩

theorem _root_.RjLLVM.Gen.LExpr.eval_agree {f : Nat → Bool} {ρ ρ' : Env} (h : EnvAgree f ρ ρ') :
    ∀ {e : LExpr}, e.argsAll f = true → e.eval ρ = e.eval ρ'
  | .buf _, _ => by simp [LExpr.eval, h.buf]
  | .arg i, hf => h.arg i hf
  | .lane, _ => h.lane
  | .const _, _ => rfl
  | .bld _ _, hf => by simp [LExpr.argsAll] at hf
  | .ac _ a b, hf | .sub a b, hf | .shlv a b, hf | .lshrv a b, hf | .ashrv a b, hf => by
    simp only [LExpr.argsAll, Bool.and_eq_true] at hf
    simp only [LExpr.eval, LExpr.eval_agree h hf.1, LExpr.eval_agree h hf.2]
  | .not a, hf | .shl a _, hf | .lshr a _, hf | .ashr a _, hf => by
    simp only [LExpr.argsAll] at hf
    simp only [LExpr.eval, LExpr.eval_agree h hf]

theorem BExpr.eval_agree {f : Nat → Bool} {ρ ρ' : Env} (h : EnvAgree f ρ ρ') :
    ∀ {c : BExpr}, c.argsAll f = true → c.eval ρ = c.eval ρ'
  | .tt, _ | .ff, _ => rfl
  | .cmp _ a b, hf => by
    simp only [BExpr.argsAll, Bool.and_eq_true] at hf
    simp only [BExpr.eval, LExpr.eval_agree h hf.1, LExpr.eval_agree h hf.2]
  | .not a, hf => by
    simp only [BExpr.argsAll] at hf
    simp only [BExpr.eval, BExpr.eval_agree h hf]
  | .and a b, hf | .or a b, hf | .xor a b, hf => by
    simp only [BExpr.argsAll, Bool.and_eq_true] at hf
    simp only [BExpr.eval, BExpr.eval_agree h hf.1, BExpr.eval_agree h hf.2]

theorem CExpr.evalP_agree {f : Nat → Bool} {ρ ρ' : Env} (h : EnvAgree f ρ ρ') :
    ∀ {c : CExpr}, c.argsAll f = true → c.evalP ρ = c.evalP ρ'
  | .leaf e, hf => by simp only [CExpr.argsAll] at hf; simp [CExpr.evalP, LExpr.eval_agree h hf]
  | .unk, _ => rfl
  | .fold .., hf => by simp [CExpr.argsAll] at hf
  | .ite c a b, hf => by
    simp only [CExpr.argsAll, Bool.and_eq_true] at hf
    simp only [CExpr.evalP, BExpr.eval_agree h hf.1.1, CExpr.evalP_agree h hf.1.2,
      CExpr.evalP_agree h hf.2]

/-- Every argument except the placeholders of a loop. -/
def noLV (i : Nat) : Bool := i != accIx && i != idxIx

/-- The arguments below `n`. -/
def argLt (n : Nat) (i : Nat) : Bool := decide (i < n)

/-- An iteration's environment agrees with `ρ` outside the placeholders. -/
theorem agree_iter (ρ : Env) (a : BitVec 32) (j : Nat) : EnvAgree noLV ρ (ρ.iter a j) :=
  (EnvAgree.setArg ρ (by decide) a).trans (EnvAgree.setArg _ (by decide) _)

theorem iter_acc (ρ : Env) (a : BitVec 32) (j : Nat) : (ρ.iter a j).arg accIx = a := by
  simp [Env.iter, Env.setArg, accIx, idxIx]

theorem iter_idx (ρ : Env) (a : BitVec 32) (j : Nat) :
    (ρ.iter a j).arg idxIx = BitVec.ofNat 32 j := by
  simp [Env.iter, Env.setArg]

/-! ## Substitution -/

/-- `e` with every `arg i` replaced by `r`. -/
def _root_.RjLLVM.Gen.LExpr.subst : LExpr → Nat → LExpr → LExpr
  | .arg k, i, r => if k = i then r else .arg k
  | .buf b, _, _ => .buf b
  | .lane, _, _ => .lane
  | .const v, _, _ => .const v
  | .bld k c, _, _ => .bld k c
  | .ac o a b, i, r => .ac o (a.subst i r) (b.subst i r)
  | .sub a b, i, r => .sub (a.subst i r) (b.subst i r)
  | .shlv a b, i, r => .shlv (a.subst i r) (b.subst i r)
  | .lshrv a b, i, r => .lshrv (a.subst i r) (b.subst i r)
  | .ashrv a b, i, r => .ashrv (a.subst i r) (b.subst i r)
  | .not a, i, r => .not (a.subst i r)
  | .shl a k, i, r => .shl (a.subst i r) k
  | .lshr a k, i, r => .lshr (a.subst i r) k
  | .ashr a k, i, r => .ashr (a.subst i r) k

theorem _root_.RjLLVM.Gen.LExpr.eval_subst (ρ : Env) (i : Nat) (r : LExpr) :
    ∀ e : LExpr, (e.subst i r).eval ρ = e.eval (ρ.setArg i (r.eval ρ))
  | .arg k => by
    simp only [LExpr.subst]
    split
    · rename_i h; subst h; simp [LExpr.eval, Env.setArg]
    · rename_i h; simp [LExpr.eval, Env.setArg, h]
  | .buf _ | .lane | .const _ | .bld _ _ => rfl
  | .ac _ a b | .sub a b | .shlv a b | .lshrv a b | .ashrv a b => by
    simp only [LExpr.subst, LExpr.eval, LExpr.eval_subst ρ i r a, LExpr.eval_subst ρ i r b]
  | .not a | .shl a _ | .lshr a _ | .ashr a _ => by
    simp only [LExpr.subst, LExpr.eval, LExpr.eval_subst ρ i r a]

/-! ## Trip counts -/

theorem eqCount_pos (v : BitVec 32) : 1 ≤ eqCount v := by
  unfold eqCount; split <;> omega

theorem eqCount_le (v : BitVec 32) : eqCount v ≤ 2 ^ 32 := by
  unfold eqCount; split
  · exact Nat.le_refl _
  · exact Nat.le_of_lt v.isLt

/-- **The first iteration `j` with `j + 1 = v`** is the last one. -/
theorem eqCount_iff (v : BitVec 32) {j : Nat} (hj : j < eqCount v) :
    BitVec.ofNat 32 (j + 1) = v ↔ j + 1 = eqCount v := by
  have hv := v.isLt
  rw [← BitVec.toNat_inj, BitVec.toNat_ofNat]
  by_cases h0 : v.toNat = 0
  · have e : eqCount v = 2 ^ 32 := by simp [eqCount, h0]
    rw [e] at hj ⊢
    rw [h0]
    constructor
    · intro h; omega
    · intro h; rw [h]
  · have e : eqCount v = v.toNat := by simp [eqCount, h0]
    rw [e] at hj ⊢
    rw [Nat.mod_eq_of_lt (by omega)]

/-- The induction variable `e` as `e0 + arg idxIx` (`true`) or `e0 - arg idxIx` (`false`). -/
def affIdx (e : LExpr) : Option (LExpr × Bool) :=
  let e0 := e.subst idxIx (.const 0)
  if e0.argsAll noLV then
    if LExpr.beq (rnormE e) (rnormE (.ac .add e0 (.arg idxIx))) then some (e0, true)
    else if LExpr.beq (rnormE e) (rnormE (.sub e0 (.arg idxIx))) then some (e0, false)
    else none
  else none

theorem affIdx_sound {e e0 : LExpr} {s : Bool} (h : affIdx e = some (e0, s)) :
    e0.argsAll noLV = true ∧ ∀ ρ, e.eval ρ =
      if s then e0.eval ρ + ρ.arg idxIx else e0.eval ρ - ρ.arg idxIx := by
  unfold affIdx at h
  simp only at h
  split at h
  · rename_i hc
    refine ⟨?_, fun ρ => ?_⟩
    · split at h
      · cases h; exact hc
      · split at h
        · cases h; exact hc
        · cases h
    · split at h
      · rename_i hb
        cases h
        rw [← rnormE_sound ρ e, LExpr.eq_of_beq hb, rnormE_sound]
        rfl
      · split at h
        · rename_i hb
          cases h
          rw [← rnormE_sound ρ e, LExpr.eq_of_beq hb, rnormE_sound]
          rfl
        · cases h
  · cases h

/-- The kinds of continue tests. -/
inductive CK where
  | ne | slt | ult
  deriving DecidableEq, Repr

def CK.f : CK → BitVec 32 → BitVec 32 → Bool
  | .ne, a, b => !(a == b)
  | .slt, a, b => a.slt b
  | .ult, a, b => a.ult b

/-- The continue test of a condition: `A ≠ B`, `A <s B` or `A <u B`. -/
def contForm : BExpr → Option (CK × LExpr × LExpr)
  | .cmp .ne a b => some (.ne, a, b)
  | .cmp .slt a b => some (.slt, a, b)
  | .cmp .sgt a b => some (.slt, b, a)
  | .cmp .ult a b => some (.ult, a, b)
  | .cmp .ugt a b => some (.ult, b, a)
  | .not (.cmp .eq a b) => some (.ne, a, b)
  | .not (.cmp .sge a b) => some (.slt, a, b)
  | .not (.cmp .sle a b) => some (.slt, b, a)
  | .not (.cmp .uge a b) => some (.ult, a, b)
  | .not (.cmp .ule a b) => some (.ult, b, a)
  | _ => none

theorem contForm_sound {c : BExpr} {k : CK} {a b : LExpr} (h : contForm c = some (k, a, b))
    (ρ : Env) : c.eval ρ = k.f (a.eval ρ) (b.eval ρ) := by
  unfold contForm at h
  split at h <;> (try cases h) <;> simp [BExpr.eval, CmpP.f, CK.f]

/-! ### Bounds of a count -/

/-- Bounds `(lo, hi)` of the unsigned value in every environment: a constant, or `smax x c` with
`0 ≤ c < 2^31` (in `[c, 2^31 - 1]`). -/
def urange : LExpr → Nat × Nat
  | .const c => (c % 2 ^ 32, c % 2 ^ 32)
  | .ac .smax _ (.const c) => if c < 2 ^ 31 then (c, 2 ^ 31 - 1) else (0, 2 ^ 32 - 1)
  | .ac .smax (.const c) _ => if c < 2 ^ 31 then (c, 2 ^ 31 - 1) else (0, 2 ^ 32 - 1)
  | _ => (0, 2 ^ 32 - 1)

theorem smax_const_bounds (x : BitVec 32) {c : Nat} (hc : c < 2 ^ 31) :
    c ≤ (smaxV x (BitVec.ofNat 32 c)).toNat ∧ (smaxV x (BitVec.ofNat 32 c)).toNat ≤ 2 ^ 31 - 1 := by
  rw [smaxV_eq]
  have hx := x.isLt
  have hc' : (BitVec.ofNat 32 c).toNat = c := by simp; omega
  split
  · rename_i h
    simp only [BitVec.sle, decide_eq_true_eq] at h
    rw [BitVec.toInt_eq_toNat_cond, BitVec.toInt_eq_toNat_cond, hc'] at h
    split at h <;> split at h <;> omega
  · omega

theorem urange_sound (ρ : Env) (e : LExpr) :
    (urange e).1 ≤ (e.eval ρ).toNat ∧ (e.eval ρ).toNat ≤ (urange e).2 := by
  have hlt := (e.eval ρ).isLt
  unfold urange
  split
  next c => simp [LExpr.eval]
  next a c =>
    split
    · rename_i hc
      simpa [LExpr.eval, ACOp.f] using smax_const_bounds (a.eval ρ) hc
    · exact ⟨Nat.zero_le _, by omega⟩
  next c a _ =>
    split
    · rename_i hc
      have := smax_const_bounds (a.eval ρ) hc
      simpa [LExpr.eval, ACOp.f, smaxV_comm] using this
    · exact ⟨Nat.zero_le _, by omega⟩
  next => exact ⟨Nat.zero_le _, by omega⟩

/-- An upper bound of `eqCount E`. -/
def tripBound (E : LExpr) : Nat := if 1 ≤ (urange E).1 then (urange E).2 else 2 ^ 32

theorem eqCount_le_tripBound (ρ : Env) (E : LExpr) : eqCount (E.eval ρ) ≤ tripBound E := by
  have h := urange_sound ρ E
  have := eqCount_le (E.eval ρ)
  unfold tripBound eqCount at *
  split <;> split <;> omega

/-! ### The count forms -/

theorem slt_cont (A0 B : BitVec 32) (j : Nat) (hj : j < eqCount (smaxV B A0 - A0 + 1)) :
    (A0 + BitVec.ofNat 32 j).slt B = decide (j + 1 < eqCount (smaxV B A0 - A0 + 1)) := by
  have hx := A0.isLt
  have hy := B.isLt
  have ha := BitVec.toInt_eq_toNat_cond A0
  have hb := BitVec.toInt_eq_toNat_cond B
  have hs := BitVec.toInt_eq_toNat_cond (A0 + BitVec.ofNat 32 j)
  rw [smaxV_eq] at hj ⊢
  simp only [BitVec.sle, BitVec.slt] at hj ⊢
  rw [Bool.eq_iff_iff]
  simp only [decide_eq_true_eq]
  by_cases hle : A0.toInt ≤ B.toInt
  · simp only [hle, decide_true, ite_true] at hj ⊢
    unfold eqCount at hj ⊢
    simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat] at hj hs ⊢
    split at hj <;> simp_all <;> split at ha <;> split at hb <;> split at hs <;> omega
  · simp only [hle, decide_false, Bool.false_eq_true, ite_false] at hj ⊢
    have e1 : A0 - A0 + 1 = 1#32 := by simp
    have e2 : eqCount 1#32 = 1 := rfl
    rw [e1, e2] at hj ⊢
    have hj0 : j = 0 := by omega
    subst hj0
    simp only [BitVec.add_zero]
    omega

/-- The count of `A0 + j <s B` is at most `2^31 - A0` for `0 ≤ A0`. -/
theorem slt_count_le (A0 B : BitVec 32) (h : 2 * A0.toNat < 2 ^ 32) :
    eqCount (smaxV B A0 - A0 + 1) ≤ 2 ^ 31 - A0.toNat := by
  have hx := A0.isLt
  have hy := B.isLt
  have ha := BitVec.toInt_eq_toNat_cond A0
  have hb := BitVec.toInt_eq_toNat_cond B
  rw [smaxV_eq]
  simp only [BitVec.sle]
  by_cases hle : A0.toInt ≤ B.toInt
  · simp only [hle, decide_true, ite_true]
    have h1 : (1 : BitVec 32).toNat = 1 := rfl
    unfold eqCount
    simp only [BitVec.toNat_add, BitVec.toNat_sub, h1]
    split <;> split at ha <;> split at hb <;> omega
  · simp only [hle, decide_false, Bool.false_eq_true, ite_false]
    have e1 : A0 - A0 + 1 = 1#32 := by simp
    rw [e1]
    show 1 ≤ _
    omega

theorem ult_cont (A0 B : BitVec 32) (j : Nat) (hj : j < eqCount (umaxV B A0 - A0 + 1)) :
    (A0 + BitVec.ofNat 32 j).ult B = decide (j + 1 < eqCount (umaxV B A0 - A0 + 1)) := by
  have hx := A0.isLt
  have hy := B.isLt
  unfold umaxV at hj ⊢
  simp only [BitVec.ult] at hj ⊢
  rw [Bool.eq_iff_iff]
  simp only [decide_eq_true_eq]
  by_cases hle : B ≤ A0
  · simp only [hle, ite_true] at hj ⊢
    have e1 : A0 - A0 + 1 = 1#32 := by simp
    have e2 : eqCount 1#32 = 1 := rfl
    rw [e1, e2] at hj ⊢
    have hj0 : j = 0 := by omega
    subst hj0
    rw [BitVec.le_def] at hle
    simp only [BitVec.add_zero]
    omega
  · simp only [hle, ite_false] at hj ⊢
    rw [BitVec.le_def] at hle
    unfold eqCount at hj ⊢
    simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat] at hj ⊢
    split at hj <;> simp_all <;> omega

theorem ne_cont_add (a0 b : BitVec 32) (j : Nat) (hj : j < eqCount (b - a0 + 1)) :
    (!(a0 + BitVec.ofNat 32 j == b)) = decide (j + 1 < eqCount (b - a0 + 1)) := by
  have key : a0 + BitVec.ofNat 32 j = b ↔ BitVec.ofNat 32 (j + 1) = b - a0 + 1 := by
    constructor <;> intro h <;> bv_omega
  have := eqCount_iff (b - a0 + 1) hj
  rw [Bool.eq_iff_iff]
  simp only [Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq, decide_eq_true_eq, key, this]
  omega

theorem ne_cont_sub (a0 b : BitVec 32) (j : Nat) (hj : j < eqCount (a0 - b + 1)) :
    (!(a0 - BitVec.ofNat 32 j == b)) = decide (j + 1 < eqCount (a0 - b + 1)) := by
  have key : a0 - BitVec.ofNat 32 j = b ↔ BitVec.ofNat 32 (j + 1) = a0 - b + 1 := by
    constructor <;> intro h <;> bv_omega
  have := eqCount_iff (a0 - b + 1) hj
  rw [Bool.eq_iff_iff]
  simp only [Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq, decide_eq_true_eq, key, this]
  omega

/-- The count and its bound when the exit test is `a0 ± j = b` (`s`: `+`). -/
def neCnt (a0 : LExpr) (s : Bool) (b : LExpr) : LExpr × Nat :=
  let E : LExpr :=
    if s then
      if LExpr.beq (rnormE a0) (rnormE (.const 1)) then b else .ac .add (.sub b a0) (.const 1)
    else .ac .add (.sub a0 b) (.const 1)
  (E, tripBound E)

/-- The bound of a count `A0 + j <s B` from a ground `A0 ≥ 0`. -/
def sltBound (a0 : LExpr) : Nat :=
  if a0.isGround && decide (2 * (a0.eval env0).toNat < 2 ^ 32) then
    2 ^ 31 - (a0.eval env0).toNat
  else 2 ^ 32

/-- **The count of a loop** from its continue test `c`: the count expression `E` (the loop runs
`eqCount E` iterations) and an upper bound of the count. -/
def cntOf (c : BExpr) : Option (LExpr × Nat) :=
  match contForm c with
  | some (.ne, a, b) =>
    match affIdx a with
    | some (a0, s) => if b.argsAll noLV then some (neCnt a0 s b) else none
    | none =>
      match affIdx b with
      | some (b0, s) => if a.argsAll noLV then some (neCnt b0 s a) else none
      | none => none
  | some (.slt, a, b) =>
    match affIdx a with
    | some (a0, true) =>
      if b.argsAll noLV then some (.ac .add (.sub (.ac .smax b a0) a0) (.const 1), sltBound a0)
      else none
    | _ => none
  | some (.ult, a, b) =>
    match affIdx a with
    | some (a0, true) =>
      if b.argsAll noLV then some (.ac .add (.sub (.ac .umax b a0) a0) (.const 1), 2 ^ 32)
      else none
    | _ => none
  | none => none

/-- The semantics of a count result. -/
def CntOk (c : BExpr) (E : LExpr) (U : Nat) : Prop :=
  E.argsAll noLV = true ∧ ∀ ρ, eqCount (E.eval ρ) ≤ U ∧ ∀ a j, j < eqCount (E.eval ρ) →
    c.eval (ρ.iter a j) = decide (j + 1 < eqCount (E.eval ρ))

theorem neCnt_ok {c : BExpr} {a b a0 : LExpr} {s : Bool}
    (hc : ∀ ρ, c.eval ρ = !(a.eval ρ == b.eval ρ)) (ha : affIdx a = some (a0, s))
    (hb : b.argsAll noLV = true) : CntOk c (neCnt a0 s b).1 (neCnt a0 s b).2 := by
  obtain ⟨h0, hae⟩ := affIdx_sound ha
  have hcl : ∀ ρ x j, a0.eval (ρ.iter x j) = a0.eval ρ ∧ b.eval (ρ.iter x j) = b.eval ρ :=
    fun ρ x j => ⟨(LExpr.eval_agree (agree_iter ρ x j) h0).symm,
      (LExpr.eval_agree (agree_iter ρ x j) hb).symm⟩
  unfold neCnt
  simp only
  cases s with
  | true =>
    simp only [ite_true]
    split
    · rename_i h1
      have h1v : ∀ ρ, a0.eval ρ = 1#32 := fun ρ => by
        rw [← rnormE_sound ρ a0, LExpr.eq_of_beq h1, rnormE_sound]; rfl
      refine ⟨hb, fun ρ => ⟨eqCount_le_tripBound ρ b, fun x j hj => ?_⟩⟩
      rw [hc, hae, if_pos rfl, iter_idx, (hcl ρ x j).2, h1v]
      have e : b.eval ρ - 1#32 + 1 = b.eval ρ := by bv_omega
      have := ne_cont_add 1#32 (b.eval ρ) j (by rw [e]; exact hj)
      rw [e] at this
      exact this
    · refine ⟨by simp [LExpr.argsAll, hb, h0], fun ρ => ⟨eqCount_le_tripBound ρ _, fun x j hj => ?_⟩⟩
      rw [hc, hae, if_pos rfl, iter_idx, (hcl ρ x j).1, (hcl ρ x j).2]
      exact ne_cont_add _ _ j hj
  | false =>
    simp only [Bool.false_eq_true, ite_false]
    refine ⟨by simp [LExpr.argsAll, hb, h0], fun ρ => ⟨eqCount_le_tripBound ρ _, fun x j hj => ?_⟩⟩
    rw [hc, hae, if_neg (by simp), iter_idx, (hcl ρ x j).1, (hcl ρ x j).2]
    exact ne_cont_sub _ _ j hj

theorem cntOf_sound {c : BExpr} {E : LExpr} {U : Nat} (h : cntOf c = some (E, U)) :
    CntOk c E U := by
  unfold cntOf at h
  split at h
  · rename_i a b hf
    have hc : ∀ ρ, c.eval ρ = !(a.eval ρ == b.eval ρ) := fun ρ => by
      rw [contForm_sound hf]; rfl
    split at h
    · rename_i a0 s ha
      split at h
      · rename_i hb
        cases h
        exact neCnt_ok hc ha hb
      · cases h
    · split at h
      · rename_i b0 s hb'
        split at h
        · rename_i hb
          cases h
          refine neCnt_ok (a := b) (b := a) (fun ρ => ?_) hb' hb
          rw [hc ρ]
          by_cases heq : a.eval ρ = b.eval ρ
          · simp [heq]
          · have : b.eval ρ ≠ a.eval ρ := Ne.symm heq
            rw [beq_eq_false_iff_ne.mpr heq, beq_eq_false_iff_ne.mpr this]
        · cases h
      · cases h
  · rename_i a b hf
    split at h
    · rename_i a0 ha
      split at h
      · rename_i hb
        cases h
        obtain ⟨h0, hae⟩ := affIdx_sound ha
        refine ⟨by simp [LExpr.argsAll, hb, h0], fun ρ => ⟨?_, fun x j hj => ?_⟩⟩
        · unfold sltBound
          split
          · rename_i hg
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hg
            simp only [LExpr.eval, ACOp.f]
            rw [LExpr.eval_ground hg.1 ρ env0]
            have := slt_count_le (a0.eval env0) (b.eval ρ) hg.2
            have e : BitVec.ofNat 32 1 = 1#32 := rfl
            rw [e]
            exact this
          · exact eqCount_le _
        · rw [contForm_sound hf, hae, if_pos rfl, iter_idx,
            (LExpr.eval_agree (agree_iter ρ x j) h0).symm,
            (LExpr.eval_agree (agree_iter ρ x j) hb).symm]
          exact slt_cont _ _ j hj
      · cases h
    · cases h
  · rename_i a b hf
    split at h
    · rename_i a0 ha
      split at h
      · rename_i hb
        cases h
        obtain ⟨h0, hae⟩ := affIdx_sound ha
        refine ⟨by simp [LExpr.argsAll, hb, h0], fun ρ => ⟨eqCount_le _, fun x j hj => ?_⟩⟩
        rw [contForm_sound hf, hae, if_pos rfl, iter_idx,
          (LExpr.eval_agree (agree_iter ρ x j) h0).symm,
          (LExpr.eval_agree (agree_iter ρ x j) hb).symm]
        exact ult_cont _ _ j hj
      · cases h
    · cases h
  · cases h

/-! ## The join of two folds -/

/-- Two loop results with the same placeholder and ring-equal count, initial value and step. -/
def LoopBind.same (b b' : LoopBind) : Bool :=
  b.x == b'.x && LExpr.beq (rnormE b.cnt) (rnormE b'.cnt) &&
    LExpr.beq (rnormE b.init) (rnormE b'.init) && LExpr.beq (rnormE b.step) (rnormE b'.step)

theorem eval_eq_of_rnorm {a b : LExpr} (h : LExpr.beq (rnormE a) (rnormE b) = true) (ρ : Env) :
    a.eval ρ = b.eval ρ := by
  rw [← rnormE_sound ρ a, LExpr.eq_of_beq h, rnormE_sound]

theorem accAt_congr {s s' : LExpr} (h : ∀ ρ, s.eval ρ = s'.eval ρ) (ρ : Env) (a : BitVec 32) :
    ∀ n, accAt s ρ a n = accAt s' ρ a n
  | 0 => rfl
  | n + 1 => by simp only [accAt, accAt_congr h ρ a n, h]

theorem LoopBind.val_eq_of_same {b b' : LoopBind} (h : b.same b' = true) (ρ : Env) :
    b.x = b'.x ∧ b.val ρ = b'.val ρ := by
  simp only [LoopBind.same, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨hx, hc⟩, hi⟩, hs⟩ := h
  refine ⟨hx, ?_⟩
  unfold LoopBind.val
  rw [eval_eq_of_rnorm hc, eval_eq_of_rnorm hi, accAt_congr (eval_eq_of_rnorm hs)]

/-- **The join of two values with folds**: the same folds, then `joinOk`. -/
def joinF : CExpr → CExpr → Bool
  | .fold b s, .fold b' t => b.same b' && joinF s t
  | .fold .., _ => false
  | _, .fold .. => false
  | s, t => joinOk s t

theorem joinF_sound : ∀ {s t : CExpr}, joinF s t = true → ∀ ρ : Env,
    ∃ v, s.evalP ρ = some v ∧ t.evalP ρ = some v
  | .fold b s, .fold b' t, h, ρ => by
    simp only [joinF, Bool.and_eq_true] at h
    obtain ⟨hx, hv⟩ := LoopBind.val_eq_of_same h.1 ρ
    simp only [CExpr.evalP]
    rw [hx, hv]
    exact joinF_sound h.2 _
  | .fold .., .leaf _, h, _ | .fold .., .ite .., h, _ | .fold .., .unk, h, _ => by
    simp [joinF] at h
  | .leaf _, .fold .., h, _ | .ite .., .fold .., h, _ | .unk, .fold .., h, _ => by
    simp [joinF] at h
  | .leaf _, .leaf _, h, ρ | .leaf _, .ite .., h, ρ | .leaf _, .unk, h, ρ
  | .ite .., .leaf _, h, ρ | .ite .., .ite .., h, ρ | .ite .., .unk, h, ρ
  | .unk, .leaf _, h, ρ | .unk, .ite .., h, ρ | .unk, .unk, h, ρ => joinOk_sound h ρ

end RjLLVM.Gen.CFG
