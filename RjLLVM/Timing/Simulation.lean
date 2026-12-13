-- SPDX-License-Identifier: MIT
import RjLLVM.Timing.Async

/-!
# The asynchronous machine refines the synchronous run (plan §4 C3; PR 06)

The synchronous reference is `trun` (`RjLLVM.Gen.Target.Prog`) on the body: `syncAt A σ0 j` is the
wave and bytes after the first `j` instructions. `Sim A σ0 st` relates a state `st` of the
asynchronous machine (`RjLLVM.Timing.Async`) to `syncAt A σ0 st.k`:

* `ready`: every register cell (not the PC) that no outstanding request writes is equal in the
  two states;
* `dst`: a cell of a destination of an outstanding request `p` still has its value before `p`'s
  issue, and the synchronous state has there the value that `p`'s synchronous step wrote (no
  later instruction writes it);
* `src`: the sources of `p` at its issue and, once captured, at its capture point (before it, in
  the current wave) are the synchronous sources of `p`;
* `memNoStore`, `memStore`, `memLoad`: the pending stores form an overlay on the synchronous
  memory: with no pending store the memories are equal; a pending store is the only outstanding
  request, the memory is the memory before it and the synchronous memory is the memory after it;
  while a load is pending the synchronous memory does not change;
* `pair`: in issue order, no two outstanding requests share a destination, a later request reads
  no destination of an earlier one, and a later request writes no source of an earlier one that
  is not captured.

`sim_step`: every step of the machine keeps `Sim`, under the `SafeIssue` of `async_safe`. An
`alu` or `req` step is one synchronous step (`k + 1`); `capture`, `complete`, `endp`, `idle` are
zero synchronous steps (`sim_step_sync`). The facts used are `decode_effects_sound`'s `dep`,
`frame`, `memDep`, `footDep` (`TI.dep`, `TI.frame`, `TI.ws_dep`, `TI.mem_dep`, `TI.ws_sub`) and the
fields of `SafeIssue`.

`async_refines_sync`: **every complete asynchronous run (`Halted`) ends in the state of the
synchronous run** `trun A.P σ0` of the whole body: the same value in every register cell other
than the PC, and the same memory bytes.
-/

set_option maxRecDepth 100000

namespace RjLLVM.Timing.Async

open RjIsa RjIsa.Machine RjIsa.Exec RjIsa.Mem RjIsa.Logic RjIsa.Logic.Cdna5
  RjIsa.Logic.Examples.Cdna5 RjIsa.Logic.Cdna5.Auto
open RjIsa.Logic.Cdna5.MemLift hiding cfg
open RjIsa.Logic.Cdna5.Lift
open RjLLVM.Gen.Target
open RjLLVM.Timing
open RjIsa.Operand (Write writeSet readLoc applyWrites)

attribute [local instance high] RjLLVM.ISA.fillRegs
set_option hygiene false in
local notation "cfg" => @WaveConfig.gfx1250R RjLLVM.ISA.fillRegs

/-! ## The synchronous reference -/

/-- The wave and bytes of the synchronous run after the first `j` body instructions. -/
def syncAt (A : WProg) (σ0 : WaveState cfg × Bytes) (j : Nat) : WaveState cfg × Bytes :=
  trun (A.P.take j) σ0

theorem trun_append : ∀ (l₁ l₂ : List TI) (x : WaveState cfg × Bytes),
    trun (l₁ ++ l₂) x = trun l₂ (trun l₁ x)
  | [], _, _ => rfl
  | i :: l₁, l₂, (s, M) => trun_append l₁ l₂ (i.wave s M, i.mem s M)

theorem syncAt_succ {A : WProg} {σ0 : WaveState cfg × Bytes} {j : Nat} {t : TI}
    (h : A.P[j]? = some t) :
    syncAt A σ0 (j + 1) =
      (t.wave (syncAt A σ0 j).1 (syncAt A σ0 j).2, t.mem (syncAt A σ0 j).1 (syncAt A σ0 j).2) := by
  have ht : A.P.take (j + 1) = A.P.take j ++ [t] := by rw [List.take_add_one, h]; rfl
  simp only [syncAt, ht, trun_append]
  rfl

theorem syncAt_length (A : WProg) (σ0 : WaveState cfg × Bytes) :
    syncAt A σ0 A.P.length = trun A.P σ0 := by
  simp [syncAt]

/-! ## Registers and cells -/

/-- Some register of `rs` contains the cell `x`. -/
def Covers (rs : List Reg) (x : Cell) : Prop := ∃ r ∈ rs, r.Has x

/-- No register of `a` is in `b`. -/
def Disj (a b : List Reg) : Prop := ∀ r ∈ a, r ∉ b

/-- Two waves agree on every register of `rs`. -/
def Agree (rs : List Reg) (s s' : WaveState cfg) : Prop := ∀ r ∈ rs, r.Agree s s'

theorem Reg.has_inj {r r' : Reg} {x : Cell} (h : r.Has x) (h' : r'.Has x) : r = r' := by
  cases r <;> cases r' <;> cases x <;> simp_all [Reg.Has]

theorem Reg.has_ne_pc {r : Reg} {x : Cell} (h : r.Has x) : x ≠ .pcLo ∧ x ≠ .pcHi := by
  cases r <;> cases x <;> simp_all [Reg.Has]

theorem not_covers_of_disj {a b : List Reg} {x : Cell} (h : Disj a b) (ha : Covers a x) :
    ¬ Covers b x := by
  rintro ⟨r', hr', hx'⟩
  obtain ⟨r, hr, hx⟩ := ha
  exact h r hr (Reg.has_inj hx hx' ▸ hr')

theorem covers_mono {a b : List Reg} (h : ∀ r ∈ a, r ∈ b) {x : Cell} (ha : Covers a x) :
    Covers b x := by
  obtain ⟨r, hr, hx⟩ := ha
  exact ⟨r, h r hr, hx⟩

theorem readCell_adv (s : WaveState cfg) (n : Nat) {x : Cell} (h1 : x ≠ .pcLo) (h2 : x ≠ .pcHi) :
    (issuePost s [] n).readCell x = s.readCell x := by
  rw [readCell_issuePost_eq s [] n h1 h2, cellAfter_nil]

theorem mem_of_not_store {t : TI} (h : t.kind ≠ .store) (s : WaveState cfg) (M : Bytes) :
    t.mem s M = M := by
  cases t <;> first | rfl | exact absurd rfl h

theorem not_mrd_of_alu {t : TI} (h : t.kind = .alu) (s : WaveState cfg) (a : Nat) : ¬ t.mrd s a := by
  cases t <;> first | exact id | cases h

/-! ## The relation -/

/-- Two outstanding requests in issue order (`p` before `q`). -/
def PendRel (p q : WPend) : Prop :=
  p.j < q.j ∧ Disj p.e.pw q.e.pw ∧ Disj p.e.pw q.e.rd ∧ (p.cap = none → Disj q.e.pw p.e.rd)

/-- **The simulation relation** of the asynchronous state `st` and the synchronous state
`syncAt A σ0 st.k` (module docstring). -/
structure Sim (A : WProg) (σ0 : WaveState cfg × Bytes) (st : WState) : Prop where
  kle : st.k ≤ A.P.length
  kend : st.ended = true → st.k = A.P.length
  pend : ∀ p ∈ st.out, p.j < st.k ∧ A.P[p.j]? = some p.t ∧ A.E[A.k0 + p.j]? = some p.e ∧
    p.t.kind ≠ .alu
  pair : st.out.Pairwise PendRel
  ready : ∀ x, x ≠ .pcLo → x ≠ .pcHi → (∀ p ∈ st.out, ¬ Covers p.e.pw x) →
    st.s.readCell x = (syncAt A σ0 st.k).1.readCell x
  dst : ∀ p ∈ st.out, ∀ x, Covers p.e.pw x →
    st.s.readCell x = (syncAt A σ0 p.j).1.readCell x ∧
      (syncAt A σ0 st.k).1.readCell x = (syncAt A σ0 (p.j + 1)).1.readCell x
  src : ∀ p ∈ st.out, Agree p.t.rd p.si (syncAt A σ0 p.j).1 ∧
    Agree p.t.rd (p.cap.getD st.s) (syncAt A σ0 p.j).1
  memNoStore : (∀ p ∈ st.out, p.t.kind ≠ .store) → st.M = (syncAt A σ0 st.k).2
  memStore : ∀ p ∈ st.out, p.t.kind = .store → st.out = [p] ∧ st.M = (syncAt A σ0 p.j).2 ∧
    (syncAt A σ0 st.k).2 = (syncAt A σ0 (p.j + 1)).2
  memLoad : ∀ p ∈ st.out, p.t.kind = .load → (syncAt A σ0 st.k).2 = (syncAt A σ0 p.j).2

theorem sim_init (A : WProg) (σ0 : WaveState cfg × Bytes) : Sim A σ0 (.init σ0) where
  kle := Nat.zero_le _
  kend h := by cases h
  pend _ h := by cases h
  pair := .nil
  ready _ _ _ _ := rfl
  dst _ h := by cases h
  src _ h := by cases h
  memNoStore _ := rfl
  memStore _ h := by cases h
  memLoad _ h := by cases h

/-! ## `SafeIssue` on the outstanding requests -/

/-- The fields of `SafeIssue` that the simulation uses, on the outstanding requests. -/
structure CSafe (e : Eff) (out : List WPend) : Prop where
  rd : ∀ r ∈ e.rd, ∀ p ∈ out, r ∉ p.e.pw
  wr : ∀ r ∈ e.wr ++ e.pw, ∀ p ∈ out, r ∉ p.e.pw
  src : ∀ r ∈ e.wr ++ e.pw, ∀ p ∈ out, p.cap = none → r ∉ p.e.rd
  mem : e.req = true → (e.mr || e.mw) = true → ∀ p ∈ out, (p.e.mr || p.e.mw) = true →
    (e.mw || p.e.mw) = false

theorem csafe_of {e : Eff} {base : List Pend} {k0 : Nat} {out : List WPend}
    (h : SafeIssue e (base ++ out.map (WPend.toPend k0))) : CSafe e out := by
  have hm : ∀ p ∈ out, WPend.toPend k0 p ∈ base ++ out.map (WPend.toPend k0) :=
    fun p hp => List.mem_append_right _ (List.mem_map_of_mem hp)
  refine ⟨fun r hr p hp => h.rd r hr _ (hm p hp), fun r hr p hp => h.wr r hr _ (hm p hp),
    fun r hr p hp hc => h.src r hr _ (hm p hp) (by simp [WPend.toPend, hc]),
    fun hreq hm' p hp hpm => h.mem hreq hm' _ (hm p hp) hpm⟩

/-! ## Lists -/

theorem eq_nil_nil_of_singleton {α : Type} {l₁ l₂ : List α} {p x : α} (h : l₁ ++ p :: l₂ = [x]) :
    l₁ = [] ∧ l₂ = [] := by
  have hl := congrArg List.length h
  simp only [List.length_append, List.length_cons, List.length_nil] at hl
  exact ⟨List.eq_nil_of_length_eq_zero (by omega), List.eq_nil_of_length_eq_zero (by omega)⟩

theorem pairwise_replace {α : Type} {R : α → α → Prop} {l₁ l₂ : List α} {p p' : α}
    (h : (l₁ ++ p :: l₂).Pairwise R) (h1 : ∀ a ∈ l₁, R a p → R a p')
    (h2 : ∀ b ∈ l₂, R p b → R p' b) : (l₁ ++ p' :: l₂).Pairwise R := by
  rw [List.pairwise_append, List.pairwise_cons] at h ⊢
  obtain ⟨hl1, ⟨hp, hl2⟩, hx⟩ := h
  refine ⟨hl1, ⟨fun b hb => h2 b hb (hp b hb), hl2⟩, fun a ha b hb => ?_⟩
  simp only [List.mem_cons] at hb
  rcases hb with rfl | hb
  · exact h1 a ha (hx a ha _ List.mem_cons_self)
  · exact hx a ha b (List.mem_cons_of_mem _ hb)

/-- Two different positions of a pairwise list are related one way or the other. -/
theorem pairwise_around {α : Type} {R : α → α → Prop} {l₁ l₂ : List α} {p : α}
    (h : (l₁ ++ p :: l₂).Pairwise R) : (∀ a ∈ l₁, R a p) ∧ (∀ b ∈ l₂, R p b) := by
  rw [List.pairwise_append, List.pairwise_cons] at h
  exact ⟨fun a ha => h.2.2 a ha p List.mem_cons_self, h.2.1.1⟩

theorem pairwise_remove {α : Type} {R : α → α → Prop} {l₁ l₂ : List α} {p : α}
    (h : (l₁ ++ p :: l₂).Pairwise R) : (l₁ ++ l₂).Pairwise R :=
  h.sublist (List.Sublist.append_left (List.sublist_cons_self _ _) _)

/-! ## Facts of outstanding requests -/

section Facts

variable {A : WProg} {σ0 : WaveState cfg × Bytes} {st : WState}

/-- An outstanding request is a memory request. -/
theorem pend_mem (hA : A.Ok) (hS : Sim A σ0 st) {p : WPend} (hp : p ∈ st.out) :
    (p.e.mr || p.e.mw) = true := by
  obtain ⟨-, ht, he, hk⟩ := hS.pend p hp
  have hc := hA.compat _ _ _ ht he
  cases hkd : p.t.kind with
  | alu => exact absurd hkd hk
  | load => simp [(compat_load hc hkd).2.1]
  | store => simp [(compat_store hc hkd).2.1]

theorem pend_rd (hA : A.Ok) (hS : Sim A σ0 st) {p : WPend} (hp : p ∈ st.out) :
    ∀ r ∈ p.t.rd, r ∈ p.e.rd := by
  obtain ⟨-, ht, he, -⟩ := hS.pend p hp
  exact compat_rd (hA.compat _ _ _ ht he)

theorem pend_wr (hA : A.Ok) (hS : Sim A σ0 st) {p : WPend} (hp : p ∈ st.out) :
    ∀ r ∈ p.t.wr, r ∈ p.e.pw := by
  obtain ⟨-, ht, he, hk⟩ := hS.pend p hp
  have hc := hA.compat _ _ _ ht he
  cases hkd : p.t.kind with
  | alu => exact absurd hkd hk
  | load => exact (compat_load hc hkd).2.2.2
  | store => exact (compat_store hc hkd).2.2

theorem pend_store_mw (hA : A.Ok) (hS : Sim A σ0 st) {p : WPend} (hp : p ∈ st.out)
    (hk : p.t.kind = .store) : p.e.mw = true := by
  obtain ⟨-, ht, he, -⟩ := hS.pend p hp
  exact (compat_store (hA.compat _ _ _ ht he) hk).2.1

end Facts

/-! ## One step -/

section Steps

variable {A : WProg} {σ0 : WaveState cfg × Bytes}

/-- The reads of an issue agree with the synchronous state. -/
theorem agree_issue {k : Nat} {s : WaveState cfg} {M : Bytes} {out : List WPend} {t : TI}
    {e : Eff} (hS : Sim A σ0 ⟨k, s, M, out, false⟩) (hc : CSafe e out)
    (hrd : ∀ r ∈ t.rd, r ∈ e.rd) : Agree t.rd s (syncAt A σ0 k).1 := by
  intro r hr x hx
  obtain ⟨h1, h2⟩ := Reg.has_ne_pc hx
  exact hS.ready x h1 h2 fun p hp ⟨r', hr', hx'⟩ =>
    hc.rd r (hrd r hr) p hp (Reg.has_inj hx hx' ▸ hr')

theorem sim_alu (hA : A.Ok) {k : Nat} {s : WaveState cfg} {M : Bytes} {out : List WPend}
    {t : TI} {e : Eff} (ht : A.P[k]? = some t) (he : A.E[A.k0 + k]? = some e)
    (hk : t.kind = .alu) (hc : CSafe e out) (hS : Sim A σ0 ⟨k, s, M, out, false⟩) :
    Sim A σ0 ⟨k + 1, t.wave s M, t.mem s M, out, false⟩ := by
  have hcp := hA.compat k t e ht he
  have hwr := (compat_alu hcp hk).2
  have hkl : k < A.P.length := (List.getElem?_eq_some_iff.1 ht).1
  have hsucc := syncAt_succ (σ0 := σ0) ht
  have hns : t.kind ≠ .store := by rw [hk]; decide
  have hmem : t.mem s M = M := mem_of_not_store hns s M
  have hmemS : (syncAt A σ0 (k + 1)).2 = (syncAt A σ0 k).2 := by
    rw [hsucc]; exact mem_of_not_store hns _ _
  have hag := agree_issue hS hc (compat_rd hcp)
  -- `t` writes no destination of an outstanding request
  have hnw : ∀ p ∈ out, ∀ x, Covers p.e.pw x → ∀ r ∈ t.wr, ¬ r.Has x := by
    intro p hp x hx r hr hrx
    exact not_covers_of_disj (fun r' hr' h' => hc.wr r' h' p hp hr') hx ⟨r, hwr r hr, hrx⟩
  -- and no source of an outstanding request that is not captured
  have hns' : ∀ p ∈ out, p.cap = none → ∀ x, Covers p.e.rd x → ∀ r ∈ t.wr, ¬ r.Has x := by
    intro p hp hcap x hx r hr hrx
    exact not_covers_of_disj (fun r' hr' h' => hc.src r' h' p hp hcap hr') hx ⟨r, hwr r hr, hrx⟩
  refine ⟨hkl, fun h => (by cases h), fun p hp => ?_, hS.pair, fun x h1 h2 hx => ?_,
    fun p hp x hx => ?_, fun p hp => ⟨(hS.src p hp).1, ?_⟩, fun hall => ?_,
    fun p hp hst => ?_, fun p hp hld => ?_⟩
  · obtain ⟨hj, h⟩ := hS.pend p hp
    exact ⟨Nat.lt_succ_of_lt hj, h⟩
  · show (t.wave s M).readCell x = (syncAt A σ0 (k + 1)).1.readCell x
    rw [hsucc]
    exact t.dep hag (fun a ha => absurd ha (not_mrd_of_alu hk s a)) h1 h2 (hS.ready x h1 h2 hx)
  · obtain ⟨hx1, hx2⟩ := hS.dst p hp x hx
    obtain ⟨r, hr, hrx⟩ := hx
    obtain ⟨h1, h2⟩ := Reg.has_ne_pc hrx
    refine ⟨?_, ?_⟩
    · show (t.wave s M).readCell x = _
      rw [t.frame s M h1 h2 (hnw p hp x ⟨r, hr, hrx⟩)]
      exact hx1
    · show (syncAt A σ0 (k + 1)).1.readCell x = _
      rw [hsucc, t.frame _ _ h1 h2 (hnw p hp x ⟨r, hr, hrx⟩)]
      exact hx2
  · have h0 := (hS.src p hp).2
    cases hcap : p.cap with
    | some sc => simpa [hcap] using h0
    | none =>
      simp only [hcap, Option.getD_none] at h0 ⊢
      intro r hr x hx
      obtain ⟨h1, h2⟩ := Reg.has_ne_pc hx
      rw [t.frame s M h1 h2 (hns' p hp hcap x ⟨r, pend_rd hA hS hp r hr, hx⟩)]
      exact h0 r hr x hx
  · show t.mem s M = (syncAt A σ0 (k + 1)).2
    rw [hmem, hmemS]
    exact hS.memNoStore hall
  · obtain ⟨h1, h2, h3⟩ := hS.memStore p hp hst
    exact ⟨h1, by rw [hmem]; exact h2, by rw [hmemS]; exact h3⟩
  · show (syncAt A σ0 (k + 1)).2 = _
    rw [hmemS]
    exact hS.memLoad p hp hld

theorem sim_req (hA : A.Ok) {k : Nat} {s : WaveState cfg} {M : Bytes} {out : List WPend}
    {t : TI} {e : Eff} (ht : A.P[k]? = some t) (he : A.E[A.k0 + k]? = some e)
    (hk : t.kind ≠ .alu) (hc : CSafe e out) (hS : Sim A σ0 ⟨k, s, M, out, false⟩) :
    Sim A σ0 ⟨k + 1, issuePost s [] t.size, M, out ++ [⟨k, t, e, s, none⟩], false⟩ := by
  have hcp := hA.compat k t e ht he
  have hkl : k < A.P.length := (List.getElem?_eq_some_iff.1 ht).1
  have hsucc := syncAt_succ (σ0 := σ0) ht
  have hwr : ∀ r ∈ t.wr, r ∈ e.pw := by
    cases hkd : t.kind with
    | alu => exact absurd hkd hk
    | load => exact (compat_load hcp hkd).2.2.2
    | store => exact (compat_store hcp hkd).2.2
  have hreq := compat_req hcp hk
  have hag := agree_issue hS hc (compat_rd hcp)
  let q : WPend := ⟨k, t, e, s, none⟩
  -- a destination of `q` is not a destination of an outstanding request
  have hq : ∀ p ∈ out, ∀ x, Covers p.e.pw x → ¬ Covers e.pw x := fun p hp x hx =>
    not_covers_of_disj (fun r hr h' => hc.wr r (List.mem_append_right _ h') p hp hr) hx
  have hmemb : ∀ p, p ∈ out ++ [q] → p ∈ out ∨ p = q := by
    intro p hp
    simp only [List.mem_append, List.mem_singleton] at hp
    exact hp
  -- the memory
  have hload : t.kind = .load → (∀ p ∈ out, p.t.kind ≠ .store) := by
    intro hkd p hp hst
    have hl := compat_load hcp hkd
    have := hc.mem hreq (by simp [hl.2.1]) p hp (pend_mem hA hS hp)
    rw [hl.2.2.1, pend_store_mw hA hS hp hst] at this
    cases this
  have hstore : t.kind = .store → out = [] := by
    intro hkd
    have hs := compat_store hcp hkd
    refine List.eq_nil_iff_forall_not_mem.2 fun p hp => ?_
    have := hc.mem hreq (by simp [hs.2.1]) p hp (pend_mem hA hS hp)
    rw [hs.2.1] at this
    cases this
  have hmemS : t.kind = .load → (syncAt A σ0 (k + 1)).2 = (syncAt A σ0 k).2 := by
    intro hkd
    rw [hsucc]; exact mem_of_not_store (by rw [hkd]; decide) _ _
  refine ⟨hkl, fun h => (by cases h), fun p hp => ?_, ?_, fun x h1 h2 hx => ?_,
    fun p hp x hx => ?_, fun p hp => ?_, fun hall => ?_, fun p hp hst => ?_, fun p hp hld => ?_⟩
  · rcases hmemb p hp with hp | rfl
    · obtain ⟨hj, h⟩ := hS.pend p hp
      exact ⟨Nat.lt_succ_of_lt hj, h⟩
    · exact ⟨Nat.lt_succ_self k, ht, he, hk⟩
  · rw [List.pairwise_append]
    refine ⟨hS.pair, List.pairwise_singleton _ _, fun p hp b hb => ?_⟩
    rw [List.mem_singleton] at hb
    subst hb
    exact ⟨(hS.pend p hp).1, fun r hr h' => hc.wr r (List.mem_append_right _ h') p hp hr,
      fun r hr h' => hc.rd r h' p hp hr,
      fun hcap r hr h' => hc.src r (List.mem_append_right _ hr) p hp hcap h'⟩
  · show (issuePost s [] t.size).readCell x = (syncAt A σ0 (k + 1)).1.readCell x
    rw [readCell_adv s _ h1 h2, hsucc,
      t.frame _ _ h1 h2 (fun r hr hrx => hx q (List.mem_append_right _ (List.mem_singleton_self _)) ⟨r, hwr r hr, hrx⟩)]
    exact hS.ready x h1 h2 fun p hp => hx p (List.mem_append_left _ hp)
  · obtain ⟨r0, hr0, hrx0⟩ := hx
    obtain ⟨h1, h2⟩ := Reg.has_ne_pc hrx0
    rw [show (⟨k + 1, issuePost s [] t.size, M, out ++ [q], false⟩ : WState).s.readCell x =
      s.readCell x from readCell_adv s _ h1 h2]
    rcases hmemb p hp with hp | rfl
    · obtain ⟨hx1, hx2⟩ := hS.dst p hp x ⟨r0, hr0, hrx0⟩
      refine ⟨hx1, ?_⟩
      show (syncAt A σ0 (k + 1)).1.readCell x = _
      rw [hsucc, t.frame _ _ h1 h2 (fun r hr hrx => hq p hp x ⟨r0, hr0, hrx0⟩ ⟨r, hwr r hr, hrx⟩)]
      exact hx2
    · refine ⟨hS.ready x h1 h2 fun p hp hcov => hq p hp x hcov ⟨r0, hr0, hrx0⟩, rfl⟩
  · rcases hmemb p hp with hp | rfl
    · refine ⟨(hS.src p hp).1, ?_⟩
      have h0 := (hS.src p hp).2
      cases hcap : p.cap with
      | some sc => simpa [hcap] using h0
      | none =>
        simp only [hcap, Option.getD_none] at h0 ⊢
        intro r hr x hx
        obtain ⟨h1, h2⟩ := Reg.has_ne_pc hx
        rw [readCell_adv s _ h1 h2]
        exact h0 r hr x hx
    · refine ⟨hag, ?_⟩
      intro r hr x hx
      obtain ⟨h1, h2⟩ := Reg.has_ne_pc hx
      show (issuePost s [] t.size).readCell x = _
      rw [readCell_adv s _ h1 h2]
      exact hag r hr x hx
  · have hkq : t.kind ≠ .store := hall q (List.mem_append_right _ (List.mem_singleton_self _))
    have hkd : t.kind = .load := by
      cases hkd : t.kind with
      | alu => exact absurd hkd hk
      | load => rfl
      | store => exact absurd hkd hkq
    show M = (syncAt A σ0 (k + 1)).2
    rw [hmemS hkd]
    exact hS.memNoStore (hload hkd)
  · rcases hmemb p hp with hp' | rfl
    · -- an outstanding store: the new request is a load, which no store allows
      have hkd : t.kind = .load := by
        cases hkd : t.kind with
        | alu => exact absurd hkd hk
        | load => rfl
        | store => rw [hstore hkd] at hp'; cases hp'
      exact absurd hst (hload hkd p hp')
    · refine ⟨by rw [hstore hst]; rfl, ?_, rfl⟩
      show M = (syncAt A σ0 k).2
      exact hS.memNoStore (by rw [hstore hst]; intro p hp; cases hp)
  · rcases hmemb p hp with hp | rfl
    · show (syncAt A σ0 (k + 1)).2 = _
      have hkd : t.kind = .load := by
        cases hkd : t.kind with
        | alu => exact absurd hkd hk
        | load => rfl
        | store => rw [hstore hkd] at hp; cases hp
      rw [hmemS hkd]
      exact hS.memLoad p hp hld
    · exact hmemS hld

theorem sim_endp {s : WaveState cfg} {M : Bytes} {out : List WPend}
    (hS : Sim A σ0 ⟨A.P.length, s, M, out, false⟩) : Sim A σ0 ⟨A.P.length, s, M, out, true⟩ :=
  ⟨hS.kle, fun _ => rfl, hS.pend, hS.pair, hS.ready, hS.dst, hS.src, hS.memNoStore, hS.memStore,
    hS.memLoad⟩

theorem sim_capture {k : Nat} {s : WaveState cfg} {M : Bytes} {ended : Bool}
    {l₁ l₂ : List WPend} {p : WPend} (hcap : p.cap = none)
    (hS : Sim A σ0 ⟨k, s, M, l₁ ++ p :: l₂, ended⟩) :
    Sim A σ0 ⟨k, s, M, l₁ ++ { p with cap := some s } :: l₂, ended⟩ := by
  let p' : WPend := { p with cap := some s }
  have hp : p ∈ l₁ ++ p :: l₂ := by simp
  have hnew : ∀ q, q ∈ l₁ ++ p' :: l₂ → q = p' ∨ q ∈ l₁ ++ p :: l₂ := by
    intro q hq
    simp only [List.mem_append, List.mem_cons] at hq ⊢
    rcases hq with hq | rfl | hq
    · exact .inr (.inl hq)
    · exact .inl rfl
    · exact .inr (.inr (.inr hq))
  have hold : ∀ q, q ∈ l₁ ++ p :: l₂ → q = p ∨ q ∈ l₁ ++ p' :: l₂ := by
    intro q hq
    simp only [List.mem_append, List.mem_cons] at hq ⊢
    rcases hq with hq | rfl | hq
    · exact .inr (.inl hq)
    · exact .inl rfl
    · exact .inr (.inr (.inr hq))
  refine ⟨hS.kle, hS.kend, fun q hq => ?_, ?_, fun x h1 h2 hx => ?_, fun q hq x hx => ?_,
    fun q hq => ?_, fun hall => ?_, fun q hq hst => ?_, fun q hq hld => ?_⟩
  · rcases hnew q hq with rfl | hq
    · exact hS.pend p hp
    · exact hS.pend q hq
  · exact pairwise_replace hS.pair (fun a _ h => h)
      (fun b _ h => ⟨h.1, h.2.1, h.2.2.1, fun hc => by cases hc⟩)
  · refine hS.ready x h1 h2 fun q hq => ?_
    rcases hold q hq with rfl | hq
    · exact hx p' (by simp [p'])
    · exact hx q hq
  · rcases hnew q hq with rfl | hq
    · exact hS.dst p hp x hx
    · exact hS.dst q hq x hx
  · rcases hnew q hq with rfl | hq
    · have h0 := hS.src p hp
      simp only [hcap, Option.getD_none] at h0
      exact ⟨h0.1, by simpa [p'] using h0.2⟩
    · exact hS.src q hq
  · refine hS.memNoStore fun q hq => ?_
    rcases hold q hq with rfl | hq
    · exact hall p' (by simp [p'])
    · exact hall q hq
  · have hq0 : ∃ q0 ∈ l₁ ++ p :: l₂, q0.t = q.t ∧ q0.j = q.j := by
      rcases hnew q hq with rfl | hq
      · exact ⟨p, hp, rfl, rfl⟩
      · exact ⟨q, hq, rfl, rfl⟩
    obtain ⟨q0, hq0, hqt, hqj⟩ := hq0
    obtain ⟨h1, h2, h3⟩ := hS.memStore q0 hq0 (hqt ▸ hst)
    have h1' : l₁ ++ p :: l₂ = [q0] := h1
    obtain ⟨rfl, rfl⟩ := eq_nil_nil_of_singleton h1'
    have hpq : p = q0 := by simpa using h1'
    have hqp : q = p' := by simpa using hq
    subst hpq hqp
    exact ⟨rfl, h2, h3⟩
  · rcases hnew q hq with rfl | hq
    · exact hS.memLoad p hp hld
    · exact hS.memLoad q hq hld

theorem sim_complete (hA : A.Ok) {k : Nat} {s : WaveState cfg} {M : Bytes} {ended : Bool}
    {l₁ l₂ : List WPend} {p : WPend} {sc : WaveState cfg} (hcap : p.cap = some sc)
    (hS : Sim A σ0 ⟨k, s, M, l₁ ++ p :: l₂, ended⟩) :
    Sim A σ0 ⟨k, applyWrites s (p.t.ws sc M), p.t.mem sc M, l₁ ++ l₂, ended⟩ := by
  have hp : p ∈ l₁ ++ p :: l₂ := by simp
  have hrest : ∀ q, q ∈ l₁ ++ l₂ → q ∈ l₁ ++ p :: l₂ := by
    intro q hq
    simp only [List.mem_append, List.mem_cons] at hq ⊢
    rcases hq with hq | hq
    · exact .inl hq
    · exact .inr (.inr hq)
  obtain ⟨hjk, ht, -, hk⟩ := hS.pend p hp
  have hsucc := syncAt_succ (σ0 := σ0) ht
  have hsc : Agree p.t.rd sc (syncAt A σ0 p.j).1 := by
    have := (hS.src p hp).2
    simpa [hcap] using this
  -- the memory of the completion is the memory before the request
  have hMj : M = (syncAt A σ0 p.j).2 := by
    cases hkd : p.t.kind with
    | alu => exact absurd hkd hk
    | store => exact (hS.memStore p hp hkd).2.1
    | load =>
      rw [← hS.memLoad p hp hkd]
      refine hS.memNoStore fun q hq hst => ?_
      obtain ⟨h1, -⟩ := hS.memStore q hq hst
      have h1' : l₁ ++ p :: l₂ = [q] := h1
      have : p = q := by rw [h1'] at hp; simpa using hp
      subst this
      rw [hkd] at hst
      cases hst
  have hW : p.t.ws sc M = p.t.ws (syncAt A σ0 p.j).1 (syncAt A σ0 p.j).2 :=
    p.t.ws_dep hsc fun a _ => by rw [hMj]
  have hM' : p.t.mem sc M = (syncAt A σ0 (p.j + 1)).2 := by
    rw [p.t.mem_dep hsc M, hMj, hsucc]
  -- the memory after the completion is the synchronous memory at `k`
  have hMk : p.t.mem sc M = (syncAt A σ0 k).2 := by
    rw [hM']
    cases hkd : p.t.kind with
    | alu => exact absurd hkd hk
    | store => exact (hS.memStore p hp hkd).2.2.symm
    | load =>
      rw [hS.memLoad p hp hkd, hsucc]
      exact mem_of_not_store (by rw [hkd]; decide) _ _
  -- the cells the completion writes are destinations of `p`
  have hwrote : ∀ x, ¬ Covers p.e.pw x →
      (applyWrites s (p.t.ws sc M)).readCell x = s.readCell x := by
    intro x hx
    rw [readCell_applyWrites_eq]
    refine cellAfter_frame x _ _ fun h => ?_
    obtain ⟨r, hr, hrx⟩ := p.t.ws_sub sc M h
    exact hx ⟨r, pend_wr hA hS hp r hr, hrx⟩
  have hdst : ∀ x, Covers p.e.pw x →
      (applyWrites s (p.t.ws sc M)).readCell x = (syncAt A σ0 k).1.readCell x := by
    intro x hx
    obtain ⟨r, hr, hrx⟩ := hx
    obtain ⟨h1, h2⟩ := Reg.has_ne_pc hrx
    obtain ⟨hx1, hx2⟩ := hS.dst p hp x ⟨r, hr, hrx⟩
    rw [readCell_applyWrites_eq, hx1, hW, hx2, hsucc]
    exact (p.t.readCell_wave _ _ h1 h2).symm
  have haround := pairwise_around hS.pair
  -- another outstanding request has no destination of `p`
  have hdisj : ∀ q ∈ l₁ ++ l₂, Disj p.e.pw q.e.pw := by
    intro q hq
    simp only [List.mem_append] at hq
    rcases hq with hq | hq
    · intro r hr h'
      exact (haround.1 q hq).2.1 r h' hr
    · exact (haround.2 q hq).2.1
  have hdisjs : ∀ q ∈ l₁ ++ l₂, q.cap = none → Disj p.e.pw q.e.rd := by
    intro q hq hqc
    simp only [List.mem_append] at hq
    rcases hq with hq | hq
    · exact (haround.1 q hq).2.2.2 hqc
    · exact (haround.2 q hq).2.2.1
  have hsingle : ∀ q ∈ l₁ ++ l₂, q.t.kind ≠ .store := by
    intro q hq hst
    obtain ⟨h1, -⟩ := hS.memStore q (hrest q hq) hst
    obtain ⟨rfl, rfl⟩ := eq_nil_nil_of_singleton (show l₁ ++ p :: l₂ = [q] from h1)
    cases hq
  refine ⟨hS.kle, hS.kend, fun q hq => hS.pend q (hrest q hq), pairwise_remove hS.pair,
    fun x h1 h2 hx => ?_, fun q hq x hx => ?_, fun q hq => ⟨(hS.src q (hrest q hq)).1, ?_⟩,
    fun _ => hMk, fun q hq hst => absurd hst (hsingle q hq), fun q hq hld =>
      hS.memLoad q (hrest q hq) hld⟩
  · by_cases hc : Covers p.e.pw x
    · exact hdst x hc
    · show (applyWrites s (p.t.ws sc M)).readCell x = _
      rw [hwrote x hc]
      refine hS.ready x h1 h2 fun q hq => ?_
      simp only [List.mem_append, List.mem_cons] at hq
      rcases hq with hq | rfl | hq
      · exact hx q (List.mem_append_left _ hq)
      · exact hc
      · exact hx q (List.mem_append_right _ hq)
  · show (applyWrites s (p.t.ws sc M)).readCell x = _ ∧ _
    rw [hwrote x (not_covers_of_disj (fun r hr h' => hdisj q hq r h' hr) hx)]
    exact hS.dst q (hrest q hq) x hx
  · have h0 := (hS.src q (hrest q hq)).2
    cases hqc : q.cap with
    | some sq => simpa [hqc] using h0
    | none =>
      simp only [hqc, Option.getD_none] at h0 ⊢
      intro r hr x hx
      rw [hwrote x (not_covers_of_disj (fun r' hr' h' => hdisjs q hq hqc r' h' hr')
        ⟨r, pend_rd hA hS (hrest q hq) r hr, hx⟩)]
      exact h0 r hr x hx

end Steps

/-! ## The simulation -/

section Main

variable {A : WProg} {base : List Pend} {σ0 : WaveState cfg × Bytes}

/-- **Every step keeps `Sim`**, given the `SafeIssue` of the next issue (`async_safe`). -/
theorem sim_step (hA : A.Ok) {st st' : WState} (hS : Sim A σ0 st)
    (hsafe : st.ended = false → ∀ e, A.E[A.k0 + st.k]? = some e →
      SafeIssue e (base ++ st.pends A.k0))
    (h : WStep A st st') : Sim A σ0 st' := by
  cases h with
  | alu ht he hk _ => exact sim_alu hA ht he hk (csafe_of (hsafe rfl _ he)) hS
  | req ht he hk _ => exact sim_req hA ht he hk (csafe_of (hsafe rfl _ he)) hS
  | endp => exact sim_endp hS
  | capture l₁ l₂ p hcap => exact sim_capture hcap hS
  | complete l₁ l₂ p sc hcap => exact sim_complete hA hcap hS
  | idle => exact hS

/-- **`Sim` holds in every reachable state** of a checked program. -/
theorem reach_sim (hA : A.Ok) (hb : BaseOk base)
    (hbase : Reach A.E ⟨A.k0, base, false⟩) (hsafe : ScoreboardSafe A.E) {st : WState}
    (h : WReach A σ0 st) : Sim A σ0 st := by
  induction h with
  | init => exact sim_init A σ0
  | step hr hs ih =>
    exact sim_step hA ih (fun hend _ he => async_safe hA hb hbase hsafe hr hend he) hs

/-- **Each step is zero or one synchronous step**: `k` stays or grows by one, and `Sim` relates
the new state to `syncAt A σ0 k'`. -/
theorem sim_step_sync {st st' : WState} (h : WStep A st st') : st'.k = st.k ∨ st'.k = st.k + 1 := by
  cases h <;> simp

/-- The footprint recorded at the issue is the synchronous footprint, and the footprint at the
capture point is the same. -/
theorem footprint_issue {st : WState} (hS : Sim A σ0 st) {p : WPend} (hp : p ∈ st.out) :
    p.mrd = p.t.mrd (syncAt A σ0 p.j).1 ∧ p.mwr = p.t.mwr (syncAt A σ0 p.j).1 ∧
      ∀ sc, p.cap = some sc → p.t.mrd sc = p.mrd ∧ p.t.mwr sc = p.mwr := by
  have hsi := (hS.src p hp).1
  obtain ⟨h1, h2⟩ := p.t.foot_dep hsi
  refine ⟨h1, h2, fun sc hsc => ?_⟩
  have hc := (hS.src p hp).2
  rw [hsc, Option.getD_some] at hc
  obtain ⟨h3, h4⟩ := p.t.foot_dep hc
  exact ⟨by rw [h3, mrd_si, h1], by rw [h4, mwr_si, h2]⟩
where
  mrd_si : p.mrd = p.t.mrd p.si := rfl
  mwr_si : p.mwr = p.t.mwr p.si := rfl

/-- **`AsyncRefinesSync`.** In a checked program, every complete asynchronous run (`Halted`)
ends in the state of the synchronous run `trun A.P σ0` of the whole body: every register cell
other than the PC has the same value, and the memory bytes are the same. -/
theorem async_refines_sync (hA : A.Ok) (hb : BaseOk base)
    (hbase : Reach A.E ⟨A.k0, base, false⟩) (hsafe : ScoreboardSafe A.E) {st : WState}
    (h : WReach A σ0 st) (hH : st.Halted) :
    (∀ x, x ≠ .pcLo → x ≠ .pcHi → st.s.readCell x = (trun A.P σ0).1.readCell x) ∧
      st.M = (trun A.P σ0).2 := by
  have hS := reach_sim hA hb hbase hsafe h
  obtain ⟨hend, hout⟩ := hH
  have hk := hS.kend hend
  rw [← syncAt_length, ← hk]
  refine ⟨fun x h1 h2 => hS.ready x h1 h2 fun p hp => (by rw [hout] at hp; cases hp),
    hS.memNoStore fun p hp => (by rw [hout] at hp; cases hp)⟩

end Main

end RjLLVM.Timing.Async
