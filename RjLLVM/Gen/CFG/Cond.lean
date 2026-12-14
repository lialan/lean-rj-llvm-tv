-- SPDX-License-Identifier: MIT
import RjLLVM.Gen.Ring
import RjLLVM.Gen.Spec

/-!
# Control flow: per-lane conditions and selected values

The straight-line class describes the value of one work-item as an `LExpr`. Control flow adds
two things:

* a per-lane condition (`BExpr`): an integer compare of two `LExpr`s (`icmp` in the source,
  `v_cmp_*` / `v_cmpx_*` on the machine), and the Boolean operations on conditions (the EXEC and
  lane-mask operations of the machine: `s_and_*`, `s_or_*`, `s_xor_*`, the save-EXEC forms);
* a per-lane value that depends on conditions (`CExpr`): a leaf `LExpr`, a selection
  `ite c a b` (the source's `select` and the join of two paths; on the machine, the value of a
  register after a write under an EXEC mask, or after `v_cndmask_b32`), or an unknown value
  (`unk`: a register that no instruction wrote; a memory word that no store wrote).

`CExpr.evalP ρ` is the value in the environment `ρ` of one lane, or `none` where the selection
reaches `unk`.

## Deciding facts about conditions

Each compare is read as a *literal*: a canonical atom (`Atom`: `a <u b`, `a <s b` or `a = b`, the
operands in ring normal form, `rnormE`) and a polarity. `c <u x` with a constant `c < 2^32 - 1`
is the negation of `x <u c + 1`, so the source's `i <u 16` and the machine's `15 <u i` give the
same atom.

A check over conditions enumerates every assignment of truth values to the atoms that the
conditions name (`allBools`, `asg`) and evaluates the conditions under each assignment
(`BExpr.evalA`, `CExpr.sel`). Every lane gives one of these assignments (`exists_asg`), so a
property that holds under every assignment holds in every lane:

* `taut as b`: `b` holds in every lane (`taut_sound`);
* `defOn as g v`: `v` is defined in every lane where `g` holds (`defOn_sound`);
* `joinOk s t`: `s` and `t` are defined and equal in every lane: under each assignment both
  select a leaf, and the two leaves have the same ring normal form (`joinOk_sound`).

An assignment that no lane gives (two atoms that contradict each other) can only make a check
fail; a failed check is not a counterexample. All functions are structurally recursive: the
kernel evaluates the checks (`decide`, `rfl`).
-/

namespace RjLLVM.Gen.CFG

open RjLLVM.Gen

/-! ## Compares -/

/-- The integer compare predicates (`icmp`, `v_cmp_*`), on 32-bit values. -/
inductive CmpP where
  | eq | ne | ult | ule | ugt | uge | slt | sle | sgt | sge
  deriving DecidableEq, Repr

/-- The value of a compare. -/
def CmpP.f : CmpP → BitVec 32 → BitVec 32 → Bool
  | .eq, a, b => a == b
  | .ne, a, b => !(a == b)
  | .ult, a, b => a.ult b
  | .ule, a, b => !(b.ult a)
  | .ugt, a, b => b.ult a
  | .uge, a, b => !(a.ult b)
  | .slt, a, b => a.slt b
  | .sle, a, b => !(b.slt a)
  | .sgt, a, b => b.slt a
  | .sge, a, b => !(a.slt b)

/-! ## Conditions -/

/-- A per-lane condition. -/
inductive BExpr where
  | tt
  | ff
  /-- The compare `p a b`. -/
  | cmp (p : CmpP) (a b : LExpr)
  | not (a : BExpr)
  | and (a b : BExpr)
  | or (a b : BExpr)
  | xor (a b : BExpr)
  deriving DecidableEq, Repr

/-- The value of a condition in one lane. -/
def BExpr.eval (ρ : Env) : BExpr → Bool
  | .tt => true
  | .ff => false
  | .cmp p a b => p.f (a.eval ρ) (b.eval ρ)
  | .not a => !(a.eval ρ)
  | .and a b => a.eval ρ && b.eval ρ
  | .or a b => a.eval ρ || b.eval ρ
  | .xor a b => Bool.xor (a.eval ρ) (b.eval ρ)

/-- Every leaf of the condition names a parameter of the right kind. -/
def BExpr.wf (ps : List Param) : BExpr → Bool
  | .tt | .ff => true
  | .cmp _ a b => a.wf ps && b.wf ps
  | .not a => a.wf ps
  | .and a b | .or a b | .xor a b => a.wf ps && b.wf ps

/-! ## Selected values -/

/-- A per-lane value that depends on conditions. -/
inductive CExpr where
  | leaf (e : LExpr)
  | ite (c : BExpr) (a b : CExpr)
  /-- An unknown value. -/
  | unk
  deriving DecidableEq, Repr

/-- The value in one lane, or `none` where the selection reaches `unk`. -/
def CExpr.evalP (ρ : Env) : CExpr → Option (BitVec 32)
  | .leaf e => some (e.eval ρ)
  | .ite c a b => if c.eval ρ then a.evalP ρ else b.evalP ρ
  | .unk => none

/-- The value in one lane, `0` where it is unknown. -/
def CExpr.eval (ρ : Env) (e : CExpr) : BitVec 32 := (e.evalP ρ).getD 0

/-- Every leaf names a parameter of the right kind. -/
def CExpr.wf (ps : List Param) : CExpr → Bool
  | .leaf e => e.wf ps
  | .ite c a b => c.wf ps && a.wf ps && b.wf ps
  | .unk => false

/-- `ite c a b`, or `a` when both arms are the same. -/
def CExpr.mkIte (c : BExpr) (a b : CExpr) : CExpr := if a = b then a else .ite c a b

theorem CExpr.evalP_mkIte (ρ : Env) (c : BExpr) (a b : CExpr) :
    (CExpr.mkIte c a b).evalP ρ = (CExpr.ite c a b).evalP ρ := by
  unfold CExpr.mkIte
  split
  · subst a; simp only [CExpr.evalP]; split <;> rfl
  · rfl

/-- An operation on the leaves of a selected value (a source that is `unk` gives `unk`). -/
def CExpr.map1 (f : LExpr → Option LExpr) : CExpr → Option CExpr
  | .leaf e => (f e).map .leaf
  | .ite c a b => do
    let a' ← a.map1 f
    let b' ← b.map1 f
    some (.ite c a' b')
  | .unk => some .unk

theorem CExpr.evalP_map1 {f : LExpr → Option LExpr} {F : BitVec 32 → BitVec 32} (ρ : Env)
    (hf : ∀ e e', f e = some e' → e'.eval ρ = F (e.eval ρ)) :
    ∀ {x y : CExpr}, x.map1 f = some y → ∀ v, y.evalP ρ = some v →
      ∃ u, x.evalP ρ = some u ∧ v = F u
  | .leaf e, y, h, v, hv => by
    simp only [CExpr.map1, Option.map_eq_some_iff] at h
    obtain ⟨e', he, rfl⟩ := h
    simp only [CExpr.evalP, Option.some.injEq] at hv
    exact ⟨_, rfl, by rw [← hv, hf e e' he]⟩
  | .ite c a b, y, h, v, hv => by
    simp only [CExpr.map1, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨a', ha, b', hb, rfl⟩ := h
    simp only [CExpr.evalP] at hv ⊢
    split at hv
    · rename_i hc; rw [if_pos hc]; exact CExpr.evalP_map1 ρ hf ha v hv
    · rename_i hc; rw [if_neg hc]; exact CExpr.evalP_map1 ρ hf hb v hv
  | .unk, y, h, v, hv => by
    simp only [CExpr.map1, Option.some.injEq] at h
    subst h
    cases hv

/-- A two-source operation on the leaves (the selections of the first source outside). -/
def CExpr.map2 (f : LExpr → LExpr → Option LExpr) : CExpr → CExpr → Option CExpr
  | .leaf e, y => y.map1 (f e)
  | .ite c a b, y => do
    let a' ← a.map2 f y
    let b' ← b.map2 f y
    some (.ite c a' b')
  | .unk, _ => some .unk

theorem CExpr.evalP_map2 {f : LExpr → LExpr → Option LExpr} {F : BitVec 32 → BitVec 32 → BitVec 32}
    (ρ : Env) (hf : ∀ e1 e2 e', f e1 e2 = some e' → e'.eval ρ = F (e1.eval ρ) (e2.eval ρ)) :
    ∀ {x y z : CExpr}, x.map2 f y = some z → ∀ v, z.evalP ρ = some v →
      ∃ u w, x.evalP ρ = some u ∧ y.evalP ρ = some w ∧ v = F u w
  | .leaf e, y, z, h, v, hv => by
    obtain ⟨w, hw, rfl⟩ := CExpr.evalP_map1 (F := F (e.eval ρ)) ρ (fun a b hab => hf e a b hab) h v hv
    exact ⟨_, w, rfl, hw, rfl⟩
  | .ite c a b, y, z, h, v, hv => by
    simp only [CExpr.map2, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨a', ha, b', hb, rfl⟩ := h
    simp only [CExpr.evalP] at hv ⊢
    split at hv
    · rename_i hc; rw [if_pos hc]; exact CExpr.evalP_map2 ρ hf ha v hv
    · rename_i hc; rw [if_neg hc]; exact CExpr.evalP_map2 ρ hf hb v hv
  | .unk, y, z, h, v, hv => by
    simp only [CExpr.map2, Option.some.injEq] at h
    subst h
    cases hv

/-- A three-source operation on the leaves. -/
def CExpr.map3 (f : LExpr → LExpr → LExpr → Option LExpr) : CExpr → CExpr → CExpr → Option CExpr
  | .leaf e, y, z => y.map2 (f e) z
  | .ite c a b, y, z => do
    let a' ← a.map3 f y z
    let b' ← b.map3 f y z
    some (.ite c a' b')
  | .unk, _, _ => some .unk

theorem CExpr.evalP_map3 {f : LExpr → LExpr → LExpr → Option LExpr}
    {F : BitVec 32 → BitVec 32 → BitVec 32 → BitVec 32} (ρ : Env)
    (hf : ∀ e1 e2 e3 e', f e1 e2 e3 = some e' → e'.eval ρ = F (e1.eval ρ) (e2.eval ρ) (e3.eval ρ)) :
    ∀ {x y z r : CExpr}, x.map3 f y z = some r → ∀ v, r.evalP ρ = some v →
      ∃ u w q, x.evalP ρ = some u ∧ y.evalP ρ = some w ∧ z.evalP ρ = some q ∧ v = F u w q
  | .leaf e, y, z, r, h, v, hv => by
    obtain ⟨w, q, hw, hq, rfl⟩ := CExpr.evalP_map2 (F := F (e.eval ρ)) ρ
      (fun a b c habc => hf e a b c habc) h v hv
    exact ⟨_, w, q, rfl, hw, hq, rfl⟩
  | .ite c a b, y, z, r, h, v, hv => by
    simp only [CExpr.map3, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨a', ha, b', hb, rfl⟩ := h
    simp only [CExpr.evalP] at hv ⊢
    split at hv
    · rename_i hc; rw [if_pos hc]; exact CExpr.evalP_map3 ρ hf ha v hv
    · rename_i hc; rw [if_neg hc]; exact CExpr.evalP_map3 ρ hf hb v hv
  | .unk, y, z, r, h, v, hv => by
    simp only [CExpr.map3, Option.some.injEq] at h
    subst h
    cases hv

/-! ## Atoms and literals -/

/-- The kinds of canonical atoms. -/
inductive AK where
  | ult | slt | eq
  deriving DecidableEq, Repr

/-- A canonical atom: `a <u b`, `a <s b` or `a = b`. -/
structure Atom where
  k : AK
  a : LExpr
  b : LExpr
  deriving DecidableEq, Repr

def AK.f : AK → BitVec 32 → BitVec 32 → Bool
  | .ult, a, b => a.ult b
  | .slt, a, b => a.slt b
  | .eq, a, b => a == b

def Atom.eval (ρ : Env) (x : Atom) : Bool := x.k.f (x.a.eval ρ) (x.b.eval ρ)

theorem _root_.RjLLVM.Gen.LExpr.beq_refl : ∀ e : LExpr, LExpr.beq e e = true
  | .buf _ | .arg _ | .const _ | .lane => by simp [LExpr.beq]
  | .ac o a b => by simp [LExpr.beq, LExpr.beq_refl a, LExpr.beq_refl b]
  | .sub a b => by simp [LExpr.beq, LExpr.beq_refl a, LExpr.beq_refl b]
  | .not a => by simp [LExpr.beq, LExpr.beq_refl a]
  | .shl a _ | .lshr a _ | .ashr a _ => by simp [LExpr.beq, LExpr.beq_refl a]
  | .shlv a b | .lshrv a b | .ashrv a b => by simp [LExpr.beq, LExpr.beq_refl a, LExpr.beq_refl b]

/-- Equality of atoms that the kernel evaluates. -/
def Atom.beq (x y : Atom) : Bool := x.k == y.k && LExpr.beq x.a y.a && LExpr.beq x.b y.b

theorem Atom.eq_of_beq {x y : Atom} (h : x.beq y = true) : x = y := by
  obtain ⟨k, a, b⟩ := x
  obtain ⟨k', a', b'⟩ := y
  simp only [Atom.beq, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨rfl, h1⟩, h2⟩ := h
  rw [LExpr.eq_of_beq h1, LExpr.eq_of_beq h2]

/-- `a <u b` as a literal; a constant left operand `c < 2^32 - 1` turns around:
`c <u b ⟺ ¬ (b <u c + 1)`. `neg`: the literal is the negation of the atom. -/
def ultLit (a b : LExpr) (neg : Bool) : Atom × Bool :=
  match a with
  | .const c =>
    if c % 2 ^ 32 + 1 < 2 ^ 32 then (⟨.ult, rnormE b, rnormE (.const (c % 2 ^ 32 + 1))⟩, !neg)
    else (⟨.ult, rnormE a, rnormE b⟩, neg)
  | _ => (⟨.ult, rnormE a, rnormE b⟩, neg)

/-- The literal of a compare: an atom and a polarity (`true`: the negation of the atom). -/
def lit : CmpP → LExpr → LExpr → Atom × Bool
  | .eq, a, b => (⟨.eq, rnormE a, rnormE b⟩, false)
  | .ne, a, b => (⟨.eq, rnormE a, rnormE b⟩, true)
  | .ult, a, b => ultLit a b false
  | .uge, a, b => ultLit a b true
  | .ugt, a, b => ultLit b a false
  | .ule, a, b => ultLit b a true
  | .slt, a, b => (⟨.slt, rnormE a, rnormE b⟩, false)
  | .sge, a, b => (⟨.slt, rnormE a, rnormE b⟩, true)
  | .sgt, a, b => (⟨.slt, rnormE b, rnormE a⟩, false)
  | .sle, a, b => (⟨.slt, rnormE b, rnormE a⟩, true)

theorem ult_const_turn (c : Nat) (hc : c % 2 ^ 32 + 1 < 2 ^ 32) (x : BitVec 32) :
    (BitVec.ofNat 32 c).ult x = !(x.ult (BitVec.ofNat 32 (c % 2 ^ 32 + 1))) := by
  simp only [BitVec.ult, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt hc]
  have := x.isLt
  by_cases h : c % 2 ^ 32 < x.toNat
  · simp [h, show ¬ x.toNat < c % 2 ^ 32 + 1 by omega]
  · simp [h, show x.toNat < c % 2 ^ 32 + 1 by omega]

theorem ultLit_sound (ρ : Env) (a b : LExpr) (neg : Bool) :
    Bool.xor (ultLit a b neg).2 ((ultLit a b neg).1.eval ρ) =
      Bool.xor neg ((a.eval ρ).ult (b.eval ρ)) := by
  unfold ultLit
  split
  · rename_i c
    split
    · rename_i hc
      simp only [Atom.eval, AK.f, rnormE_sound, LExpr.eval]
      rw [ult_const_turn c hc]
      cases neg <;> simp
    · simp [Atom.eval, AK.f, rnormE_sound]
  · simp [Atom.eval, AK.f, rnormE_sound]

/-- **A compare is its literal.** -/
theorem lit_sound (ρ : Env) (p : CmpP) (a b : LExpr) :
    Bool.xor (lit p a b).2 ((lit p a b).1.eval ρ) = p.f (a.eval ρ) (b.eval ρ) := by
  cases p <;> simp only [lit, CmpP.f]
  all_goals first
    | (rw [ultLit_sound]; simp)
    | simp [Atom.eval, AK.f, rnormE_sound]

/-! ## Evaluation under an assignment -/

/-- A condition under an assignment of the atoms. -/
def BExpr.evalA (α : Atom → Bool) : BExpr → Bool
  | .tt => true
  | .ff => false
  | .cmp p a b => Bool.xor (lit p a b).2 (α (lit p a b).1)
  | .not a => !(a.evalA α)
  | .and a b => a.evalA α && b.evalA α
  | .or a b => a.evalA α || b.evalA α
  | .xor a b => Bool.xor (a.evalA α) (b.evalA α)

/-- The atoms of a condition. -/
def BExpr.atoms : BExpr → List Atom
  | .tt | .ff => []
  | .cmp p a b => [(lit p a b).1]
  | .not a => a.atoms
  | .and a b | .or a b | .xor a b => a.atoms ++ b.atoms

/-- The leaf a selection reaches under an assignment (`none`: `unk`). -/
def CExpr.sel (α : Atom → Bool) : CExpr → Option LExpr
  | .leaf e => some e
  | .ite c a b => if c.evalA α then a.sel α else b.sel α
  | .unk => none

/-- The atoms of a selected value. -/
def CExpr.atoms : CExpr → List Atom
  | .leaf _ => []
  | .ite c a b => c.atoms ++ a.atoms ++ b.atoms
  | .unk => []

theorem BExpr.evalA_eq {α : Atom → Bool} {ρ : Env} :
    ∀ (b : BExpr), (∀ x ∈ b.atoms, α x = x.eval ρ) → b.evalA α = b.eval ρ
  | .tt, _ | .ff, _ => rfl
  | .cmp p a b, h => by
    simp only [BExpr.evalA, BExpr.eval]
    rw [h _ (by simp [BExpr.atoms]), lit_sound]
  | .not a, h => by
    simp only [BExpr.evalA, BExpr.eval]
    rw [BExpr.evalA_eq a h]
  | .and a b, h | .or a b, h | .xor a b, h => by
    simp only [BExpr.atoms, List.mem_append] at h
    simp only [BExpr.evalA, BExpr.eval]
    rw [BExpr.evalA_eq a (fun x hx => h x (.inl hx)), BExpr.evalA_eq b (fun x hx => h x (.inr hx))]

theorem CExpr.sel_eq {α : Atom → Bool} {ρ : Env} :
    ∀ (c : CExpr), (∀ x ∈ c.atoms, α x = x.eval ρ) → (c.sel α).map (LExpr.eval ρ) = c.evalP ρ
  | .leaf _, _ => rfl
  | .unk, _ => rfl
  | .ite c a b, h => by
    simp only [CExpr.atoms, List.mem_append] at h
    simp only [CExpr.sel, CExpr.evalP]
    rw [BExpr.evalA_eq c (fun x hx => h x (.inl (.inl hx)))]
    split
    · exact CExpr.sel_eq a (fun x hx => h x (.inl (.inr hx)))
    · exact CExpr.sel_eq b (fun x hx => h x (.inr hx))

/-! ## Assignments -/

/-- Every list of `n` Booleans. -/
def allBools : Nat → List (List Bool)
  | 0 => [[]]
  | n + 1 => (allBools n).flatMap fun l => [false :: l, true :: l]

theorem mem_allBools : ∀ (bs : List Bool), bs ∈ allBools bs.length
  | [] => by simp [allBools]
  | b :: bs => by
    simp only [allBools, List.length_cons, List.mem_flatMap, List.mem_cons, List.not_mem_nil,
      or_false]
    exact ⟨bs, mem_allBools bs, by cases b <;> simp⟩

/-- The position of an atom in a list (the length when it is absent). -/
def idxOf (x : Atom) : List Atom → Nat
  | [] => 0
  | y :: ys => if x.beq y then 0 else idxOf x ys + 1

/-- The assignment of the list `bs` to the atoms `as`. -/
def asg (as : List Atom) (bs : List Bool) (x : Atom) : Bool := bs.getD (idxOf x as) false

theorem asg_lane (ρ : Env) : ∀ (as : List Atom) (x : Atom), x ∈ as →
    asg as (as.map (Atom.eval ρ)) x = x.eval ρ
  | [], _, h => by cases h
  | y :: ys, x, h => by
    unfold asg idxOf
    split
    · rename_i hb
      rw [Atom.eq_of_beq hb]
      rfl
    · rename_i hb
      have hx : x ∈ ys := by
        rcases List.mem_cons.1 h with rfl | h
        · exfalso
          apply hb
          simp [Atom.beq, LExpr.beq_refl]
        · exact h
      have := asg_lane ρ ys x hx
      unfold asg at this
      simpa using this

/-- Every lane gives an assignment of the list. -/
theorem exists_asg (ρ : Env) (as : List Atom) :
    ∃ bs ∈ allBools as.length, ∀ x ∈ as, asg as bs x = x.eval ρ :=
  ⟨as.map (Atom.eval ρ), by simpa using mem_allBools (as.map (Atom.eval ρ)),
    fun x hx => asg_lane ρ as x hx⟩

/-! ## The checks -/

/-- `b` holds under every assignment of `as`. -/
def taut (as : List Atom) (b : BExpr) : Bool :=
  (allBools as.length).all fun bs => b.evalA (asg as bs)

/-- `v` is defined under every assignment of `as` where `g` holds. -/
def defOn (as : List Atom) (g : BExpr) (v : CExpr) : Bool :=
  (allBools as.length).all fun bs => !(g.evalA (asg as bs)) || (v.sel (asg as bs)).isSome

/-- `s` and `t` select leaves with the same ring normal form under every assignment. -/
def joinOk (s t : CExpr) : Bool :=
  let as := s.atoms ++ t.atoms
  (allBools as.length).all fun bs =>
    match s.sel (asg as bs), t.sel (asg as bs) with
    | some a, some b => LExpr.beq (rnormE a) (rnormE b)
    | _, _ => false

theorem taut_sound {as : List Atom} {b : BExpr} (h : taut as b = true)
    (hs : ∀ x ∈ b.atoms, x ∈ as) (ρ : Env) : b.eval ρ = true := by
  obtain ⟨bs, hbs, hα⟩ := exists_asg ρ as
  have := List.all_eq_true.1 h bs hbs
  rwa [BExpr.evalA_eq b (fun x hx => hα x (hs x hx))] at this

theorem defOn_sound {as : List Atom} {g : BExpr} {v : CExpr} (h : defOn as g v = true)
    (hg : ∀ x ∈ g.atoms, x ∈ as) (hv : ∀ x ∈ v.atoms, x ∈ as) (ρ : Env)
    (hgρ : g.eval ρ = true) : ∃ w, v.evalP ρ = some w := by
  obtain ⟨bs, hbs, hα⟩ := exists_asg ρ as
  have := List.all_eq_true.1 h bs hbs
  rw [BExpr.evalA_eq g (fun x hx => hα x (hg x hx)), hgρ] at this
  simp only [Bool.not_true, Bool.false_or, Option.isSome_iff_exists] at this
  obtain ⟨e, he⟩ := this
  have hs := CExpr.sel_eq (ρ := ρ) v (fun x hx => hα x (hv x hx))
  rw [he] at hs
  exact ⟨_, hs.symm⟩

/-- **The join of two selected values.** -/
theorem joinOk_sound {s t : CExpr} (h : joinOk s t = true) (ρ : Env) :
    ∃ v, s.evalP ρ = some v ∧ t.evalP ρ = some v := by
  obtain ⟨bs, hbs, hα⟩ := exists_asg ρ (s.atoms ++ t.atoms)
  have := List.all_eq_true.1 h bs hbs
  have hs := CExpr.sel_eq (ρ := ρ) s (fun x hx => hα x (List.mem_append_left _ hx))
  have ht := CExpr.sel_eq (ρ := ρ) t (fun x hx => hα x (List.mem_append_right _ hx))
  revert this hs ht
  generalize s.sel (asg (s.atoms ++ t.atoms) bs) = os
  generalize t.sel (asg (s.atoms ++ t.atoms) bs) = ot
  intro hc hs ht
  rcases os with _ | a <;> rcases ot with _ | b <;> simp only at hc
  · cases hc
  · cases hc
  · cases hc
  · simp only [Option.map_some] at hs ht
    refine ⟨a.eval ρ, hs.symm, ?_⟩
    rw [← ht, ← rnormE_sound ρ b, ← LExpr.eq_of_beq hc, rnormE_sound]

/-! ## Pruning -/

/-- `c` holds under every assignment of `as` where `g` holds. -/
def implies (as : List Atom) (g c : BExpr) : Bool :=
  (allBools as.length).all fun bs => !(g.evalA (asg as bs)) || c.evalA (asg as bs)

theorem implies_sound {as : List Atom} {g c : BExpr} (h : implies as g c = true)
    (hg : ∀ x ∈ g.atoms, x ∈ as) (hc : ∀ x ∈ c.atoms, x ∈ as) (ρ : Env)
    (hgρ : g.eval ρ = true) : c.eval ρ = true := by
  obtain ⟨bs, hbs, hα⟩ := exists_asg ρ as
  have := List.all_eq_true.1 h bs hbs
  rw [BExpr.evalA_eq g (fun x hx => hα x (hg x hx)), hgρ,
    BExpr.evalA_eq c (fun x hx => hα x (hc x hx))] at this
  simpa using this

/-- The selections of `e` that the condition `g` decides are replaced by the arm it selects. -/
def CExpr.prune (as : List Atom) : BExpr → CExpr → CExpr
  | g, .ite c a b =>
    if implies as g c then a.prune as g
    else if implies as g (.not c) then b.prune as g
    else .ite c (a.prune as (.and g c)) (b.prune as (.and g (.not c)))
  | _, e => e

/-- **Pruning keeps the value** on every lane where `g` holds. -/
theorem CExpr.evalP_prune {as : List Atom} {ρ : Env} :
    ∀ (g : BExpr) (e : CExpr), (∀ x ∈ g.atoms, x ∈ as) → (∀ x ∈ e.atoms, x ∈ as) →
      g.eval ρ = true → (e.prune as g).evalP ρ = e.evalP ρ
  | g, .leaf _, _, _, _ => rfl
  | g, .unk, _, _, _ => rfl
  | g, .ite c a b, hg, he, hgρ => by
    simp only [CExpr.atoms, List.mem_append] at he
    have hc : ∀ x ∈ c.atoms, x ∈ as := fun x hx => he x (.inl (.inl hx))
    have ha : ∀ x ∈ a.atoms, x ∈ as := fun x hx => he x (.inl (.inr hx))
    have hb : ∀ x ∈ b.atoms, x ∈ as := fun x hx => he x (.inr hx)
    simp only [CExpr.prune]
    split
    · rename_i h
      have := implies_sound h hg hc ρ hgρ
      simp only [CExpr.evalP, this, ite_true]
      exact CExpr.evalP_prune g a hg ha hgρ
    · split
      · rename_i _ h
        have := implies_sound h hg (by simpa [BExpr.atoms] using hc) ρ hgρ
        simp only [BExpr.eval, Bool.not_eq_true'] at this
        simp only [CExpr.evalP, this, Bool.false_eq_true, ite_false]
        exact CExpr.evalP_prune g b hg hb hgρ
      · simp only [CExpr.evalP]
        split
        · rename_i hcρ
          exact CExpr.evalP_prune (.and g c) a
            (by intro x hx; simp only [BExpr.atoms, List.mem_append] at hx
                exact hx.elim (hg x) (hc x)) ha
            (by simp [BExpr.eval, hgρ, hcρ])
        · rename_i hcρ
          exact CExpr.evalP_prune (.and g (.not c)) b
            (by intro x hx; simp only [BExpr.atoms, List.mem_append] at hx
                exact hx.elim (hg x) (hc x)) hb
            (by simp [BExpr.eval, hgρ, hcρ])

/-- `a ∧ b`, or `b` when `a` is `tt`. -/
def BExpr.mkAnd (a b : BExpr) : BExpr := if a = .tt then b else .and a b

theorem BExpr.eval_mkAnd (ρ : Env) (a b : BExpr) : (BExpr.mkAnd a b).eval ρ = (a.eval ρ && b.eval ρ) := by
  unfold BExpr.mkAnd
  split
  · rename_i h; subst h; simp [BExpr.eval]
  · rfl

end RjLLVM.Gen.CFG
