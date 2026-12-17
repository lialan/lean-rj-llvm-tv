-- SPDX-License-Identifier: MIT
import RjLLVM.Timing.Simulation
import RjIsa.Logic.Cdna5.AsyncOps

/-!
# The lean-rj-isa asynchronous mode on the body, and its projection on `WStep`

lean-rj-isa has an asynchronous memory mode of one wave (`RjIsa.Machine.AsyncMode`): a request
stays outstanding after its issue, LOADcnt, STOREcnt, KMcnt and XCNT count the outstanding
requests, a capture point and a completion are separate steps, completions follow the order
classes, the waits block, and `s_endpgm` halts when every counter is zero. Each rule has a
rocjitsu citation or is in the list of the mode's assumptions (`AsyncMode.rules`,
`AsyncMode.assumed`). `RjIsa.Logic.Cdna5.AsyncOps` gives the operations of the gfx1250
instructions of the body and shows that the machine step is their synchronous run.

This module runs that mode on the body of an asynchronous program `A : WProg`:

* `isaOp t e`: the lean-rj-isa operation of body instruction `t` (`sloadOp`, `lloadOp`,
  `lstoreOp`, `aluOp`, `xwaitOp`); the wait thresholds of `s_wait_xcnt` (a `nop` of the body)
  are the decoded ones of the effect `e`. `isaProg A`: the operations of the body, then `endOp`.
* `isaOkB A`: for every body instruction, the request's counter, tokens and XCNT flag are those
  of its effect (the counter metadata of lean-rj-isa is the table's, `table_counter_meta`), every
  request is counted, and the wait of the operation implies the wait of the effect.
* `toW A st`: the `WState` of a state of the mode: the same index, wave, bytes and `ended`; an
  outstanding request keeps its index, its issue wave and its capture point, with the
  instruction and the effect of its index.

**Results.**

* `isa_step`: every step of the mode on `isaProg A` is a `WStep` of the projections.
* `isa_reach`: every reachable state projects to a reachable `WState` (`WReach`).
* `isa_safe`, `isa_refines_sync`: the safety of `async_safe` and the final state of
  `async_refines_sync` hold for every run of the mode.
* `isa_fair_halts`, `isa_can_halt`: lean-rj-isa's progress (`AsyncMode.fair_run_halts`,
  `AsyncMode.can_halt`) on `isaProg A`.

So the rules of `WStep` that the named assumptions A-ASYNC, A-CAPTURE, A-WAIT0 and A-END state
are properties of every run of the lean-rj-isa mode (`docs/timing.md` §7.5).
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
open RjIsa.Logic.Cdna5.AsyncOps (sloadOp lloadOp lstoreOp aluOp xwaitOp endOp reqOp reqOf guardOf)

attribute [local instance high] RjLLVM.ISA.fillRegs
set_option hygiene false in
local notation "cfg" => @WaveConfig.gfx1250R RjLLVM.ISA.fillRegs

/-! ## The operations of the body -/

/-- The lean-rj-isa counter of a table counter. -/
def _root_.RjLLVM.Timing.Ctr.isa : Ctr → AsyncMode.Counter
  | .km => .km
  | .load => .load
  | .store => .store

theorem _root_.RjLLVM.Timing.Ctr.isa_inj {a b : Ctr} (h : a.isa = b.isa) : a = b := by
  cases a <;> cases b <;> first | rfl | cases h

/-- **The lean-rj-isa operation of a body instruction** `t` with the effect `e`. -/
def isaOp (t : TI) (e : Eff) : AsyncMode.Op cfg :=
  match t with
  | .sload cls n D cnt S off => sloadOp cls n D cnt S (off : Int)
  | .lload n D S V => lloadOp n D S V 4 0
  | .lstore n S V R => lstoreOp 1545 n 1 S V R 4 0
  | .bload n D V R c => reqOp 1393 (some 0) n (fun s M => Buf.bloadW M s D V R c) fun _ M => M
  | .bstore n V R S c => reqOp 1399 (some 1) n (fun _ _ => [])
      fun s M => lstoreMem M (Buf.bmask s R V c) (Buf.baddr s R V c) 4 (laneByte s S)
  | .wait cls n imm => aluOp n (fun _ => []) (some (waitT cls imm))
  | .nop _ n =>
    match e.wait with
    | some (.x m) => xwaitOp n m
    | _ => aluOp n (fun _ => []) none
  | .smov D S => aluOp 1 (movW D S) none
  | .vmov n D a => aluOp n (wUnary D id a) none
  | .vbin op n D a c => aluOp n (op.W D a c) none
  | .vtern op n D a c d => aluOp n (wTernary D op.F a c d) none

/-- The operation of body index `j`. -/
def opAt (A : WProg) (j : Nat) : AsyncMode.Op cfg :=
  match A.P[j]?, A.E[A.k0 + j]? with
  | some t, some e => isaOp t e
  | _, _ => endOp

/-- **The lean-rj-isa program of the body**: its operations, then `s_endpgm`. -/
def isaProg (A : WProg) : List (AsyncMode.Op cfg) :=
  (List.range A.P.length).map (opAt A) ++ [endOp]

/-- The request of an operation agrees with the effect: counter, tokens, XCNT; it is counted. -/
def reqFit (b : AsyncMode.Body cfg) (e : Eff) : Bool :=
  match b with
  | .req r _ => r.ctr == e.ctr.map Ctr.isa && r.inc == e.inc && r.xc == e.xc && r.ctr.isSome &&
      decide (0 < r.inc)
  | _ => true

/-- The wait of an operation implies the wait of the effect. -/
def guardFit (g : AsyncMode.Guard) (e : Eff) : Bool :=
  match e.wait with
  | none => true
  | some (.ctr c m) =>
    match g with
    | .target T => decide (c.isa.target T < c.isa.max) && decide (c.isa.target T ≤ m)
    | _ => false
  | some (.x m) =>
    match g with
    | .xcnt m' => decide (m' ≤ m)
    | _ => false
  | some (.unknown _) => true

/-- The operation of `t` fits the effect `e`. -/
def isaFit (t : TI) (e : Eff) : Bool := reqFit (isaOp t e).body e && guardFit (isaOp t e).guard e

/-- **Every body operation fits its effect.** -/
def isaOkB (A : WProg) : Bool :=
  (List.range A.P.length).all fun j =>
    match A.P[j]?, A.E[A.k0 + j]? with
    | some t, some e => isaFit t e
    | _, _ => false

theorem isaFit_of {A : WProg} (h : isaOkB A = true) {j : Nat} {t : TI} {e : Eff}
    (ht : A.P[j]? = some t) (he : A.E[A.k0 + j]? = some e) : isaFit t e = true := by
  simp only [isaOkB, List.all_eq_true, List.mem_range] at h
  have := h j (List.getElem?_eq_some_iff.1 ht).1
  rw [ht, he] at this
  exact this

/-! ## The operations and the instructions -/

theorem isaOp_alu {t : TI} {e : Eff} {f : WaveState cfg → Bytes → WaveState cfg × Bytes}
    (h : (isaOp t e).body = .alu f) :
    t.kind = .alu ∧ ∀ s M, f s M = (t.wave s M, t.mem s M) := by
  cases t with
  | sload => simp [isaOp, sloadOp, reqOp] at h
  | lload => simp [isaOp, lloadOp, reqOp] at h
  | lstore => simp [isaOp, lstoreOp, reqOp] at h
  | bload => simp [isaOp, reqOp] at h
  | bstore => simp [isaOp, reqOp] at h
  | wait cls n imm =>
    simp only [isaOp, aluOp, AsyncMode.Body.alu.injEq] at h
    subst h
    exact ⟨rfl, fun _ _ => rfl⟩
  | nop cls n =>
    simp only [isaOp] at h
    split at h
    · simp only [xwaitOp, AsyncMode.Body.alu.injEq] at h
      subst h
      exact ⟨rfl, fun _ _ => rfl⟩
    · simp only [aluOp, AsyncMode.Body.alu.injEq] at h
      subst h
      exact ⟨rfl, fun _ _ => rfl⟩
  | smov D S =>
    simp only [isaOp, aluOp, AsyncMode.Body.alu.injEq] at h
    subst h
    exact ⟨rfl, fun _ _ => rfl⟩
  | vmov n D a =>
    simp only [isaOp, aluOp, AsyncMode.Body.alu.injEq] at h
    subst h
    exact ⟨rfl, fun _ _ => rfl⟩
  | vbin op n D a c =>
    simp only [isaOp, aluOp, AsyncMode.Body.alu.injEq] at h
    subst h
    exact ⟨rfl, fun _ _ => rfl⟩
  | vtern op n D a c d =>
    simp only [isaOp, aluOp, AsyncMode.Body.alu.injEq] at h
    subst h
    exact ⟨rfl, fun _ _ => rfl⟩

theorem isaOp_req {t : TI} {e : Eff} {r : AsyncMode.Req cfg} {adv : WaveState cfg → WaveState cfg}
    (h : (isaOp t e).body = .req r adv) :
    t.kind ≠ .alu ∧ adv = (fun s => issuePost s [] t.size) ∧ r.ws = t.ws ∧ r.mem = t.mem := by
  cases t with
  | sload cls n D cnt S off =>
    simp only [isaOp, sloadOp, reqOp, AsyncMode.Body.req.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨by simp [TI.kind], rfl, ?_, rfl⟩
    funext s M
    rfl
  | lload n D S V =>
    simp only [isaOp, lloadOp, reqOp, AsyncMode.Body.req.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨by simp [TI.kind], rfl, ?_, ?_⟩ <;> funext s M <;> rfl
  | lstore n S V R =>
    simp only [isaOp, lstoreOp, reqOp, AsyncMode.Body.req.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨by simp [TI.kind], rfl, ?_, ?_⟩ <;> funext s M <;> rfl
  | bload n D V R c =>
    simp only [isaOp, reqOp, AsyncMode.Body.req.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨by simp [TI.kind], rfl, ?_, ?_⟩ <;> funext s M <;> rfl
  | bstore n V R S c =>
    simp only [isaOp, reqOp, AsyncMode.Body.req.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨by simp [TI.kind], rfl, ?_, ?_⟩ <;> funext s M <;> rfl
  | wait => simp [isaOp, aluOp] at h
  | nop =>
    simp only [isaOp] at h
    split at h <;> simp [xwaitOp, aluOp] at h
  | smov => simp [isaOp, aluOp] at h
  | vmov => simp [isaOp, aluOp] at h
  | vbin => simp [isaOp, aluOp] at h
  | vtern => simp [isaOp, aluOp] at h

theorem isaOp_end (t : TI) (e : Eff) : (isaOp t e).body.isEnd = false := by
  cases t with
  | nop =>
    simp only [isaOp]
    split <;> rfl
  | _ => rfl

/-! ## The program -/

theorem isaProg_lt {A : WProg} {j : Nat} (hj : j < A.P.length) : (isaProg A)[j]? = some (opAt A j) := by
  rw [isaProg, List.getElem?_append_left (by simpa using hj), List.getElem?_map,
    List.getElem?_range hj]
  rfl

theorem isaProg_end (A : WProg) : (isaProg A)[A.P.length]? = some endOp := by
  rw [isaProg, List.getElem?_append_right (by simp)]
  simp

theorem isaProg_get {A : WProg} {j : Nat} {o : AsyncMode.Op cfg} (h : (isaProg A)[j]? = some o) :
    (j < A.P.length ∧ o = opAt A j) ∨ (j = A.P.length ∧ o = endOp) := by
  rcases Nat.lt_trichotomy j A.P.length with hj | rfl | hj
  · rw [isaProg_lt hj] at h
    exact .inl ⟨hj, (Option.some.inj h).symm⟩
  · rw [isaProg_end] at h
    exact .inr ⟨rfl, (Option.some.inj h).symm⟩
  · have : (isaProg A)[j]? = none := by
      rw [List.getElem?_eq_none_iff]
      simp [isaProg]
      omega
    rw [this] at h
    cases h

theorem opAt_eq {A : WProg} {j : Nat} {t : TI} {e : Eff} (ht : A.P[j]? = some t)
    (he : A.E[A.k0 + j]? = some e) : opAt A j = isaOp t e := by
  simp [opAt, ht, he]

/-- The program ends in `s_endpgm` after the body. -/
theorem isaProg_ends {A : WProg} (hA : A.Ok) : AsyncMode.Ends (isaProg A) A.P.length where
  body i hi := by
    obtain ⟨t, e, ht, he⟩ := hA.body i hi
    exact ⟨_, isaProg_lt hi, by rw [opAt_eq ht he]; exact isaOp_end t e⟩
  last := ⟨_, isaProg_end A⟩

/-- Every request of the program is counted. -/
theorem isaProg_counted {A : WProg} (hok : isaOkB A = true) : AsyncMode.Counted (isaProg A) := by
  intro i g r adv h
  rcases isaProg_get h with ⟨hi, ho⟩ | ⟨-, ho⟩
  · have hi' := hi
    unfold opAt at ho
    split at ho
    · rename_i t e ht he
      have hfit := isaFit_of hok ht he
      have hb : (isaOp t e).body = .req r adv := by rw [← ho]
      simp only [isaFit, hb, reqFit, Bool.and_eq_true, decide_eq_true_eq] at hfit
      exact ⟨hfit.1.1.2, hfit.1.2⟩
    · simp [endOp] at ho
  · simp [endOp] at ho

/-! ## The projection -/

/-- The outstanding request of the asynchronous machine of a request of the mode. -/
def toWP (A : WProg) (p : AsyncMode.Pend cfg) : WPend :=
  ⟨p.j, (A.P[p.j]?).getD (.nop 0 0), (A.E[A.k0 + p.j]?).getD {}, p.si, p.cap⟩

/-- **The projection** of a state of the mode. -/
def toW (A : WProg) (st : AsyncMode.State cfg) : WState :=
  ⟨st.k, st.s, st.M, st.out.map (toWP A), st.ended⟩

/-- An outstanding request is the request of its body instruction, with its effect's metadata. -/
def PendOk (A : WProg) (p : AsyncMode.Pend cfg) : Prop :=
  ∃ t e, A.P[p.j]? = some t ∧ A.E[A.k0 + p.j]? = some e ∧ p.r.ws = t.ws ∧ p.r.mem = t.mem ∧
    p.r.ctr = e.ctr.map Ctr.isa ∧ p.r.inc = e.inc ∧ p.r.xc = e.xc

/-- The invariant of the projection: every outstanding request is `PendOk`. -/
def IInv (A : WProg) (st : AsyncMode.State cfg) : Prop := ∀ p ∈ st.out, PendOk A p

theorem toWP_of {A : WProg} {p : AsyncMode.Pend cfg} {t : TI} {e : Eff} (ht : A.P[p.j]? = some t)
    (he : A.E[A.k0 + p.j]? = some e) : toWP A p = ⟨p.j, t, e, p.si, p.cap⟩ := by
  simp [toWP, ht, he]

theorem tokens_proj {A : WProg} (c : Ctr) : ∀ out : List (AsyncMode.Pend cfg), (∀ p ∈ out, PendOk A p) →
    tokens (((out.map (toWP A)).map (WPend.toPend A.k0)).map (·.req)) c = AsyncMode.count out c.isa
  | [], _ => rfl
  | p :: out, h => by
    have ih := tokens_proj c out fun q hq => h q (List.mem_cons_of_mem _ hq)
    obtain ⟨t, e, ht, he, -, -, hc, hi, -⟩ := h p List.mem_cons_self
    have hp : toWP A p = ⟨p.j, t, e, p.si, p.cap⟩ := toWP_of ht he
    simp only [tokens, AsyncMode.count, List.map_cons, List.filter_cons, hp, WPend.toPend,
      Eff.mkReq] at ih ⊢
    by_cases hx : e.ctr = some c
    · have hx' : p.r.ctr = some c.isa := by rw [hc, hx]; rfl
      simp only [hx, hx', beq_self_eq_true, ↓reduceIte, List.map_cons, List.sum_cons, hi]
      rw [ih]
    · have hx' : ¬ (p.r.ctr = some c.isa) := by
        rw [hc]
        intro h'
        cases hec : e.ctr with
        | none => rw [hec] at h'; cases h'
        | some c' =>
          rw [hec] at h' hx
          exact hx (by rw [Ctr.isa_inj (Option.some.inj h')])
      simp only [beq_iff_eq, hx, hx', ↓reduceIte]
      exact ih

theorem uncapturedX_proj {A : WProg} : ∀ out : List (AsyncMode.Pend cfg), (∀ p ∈ out, PendOk A p) →
    uncapturedX ((out.map (toWP A)).map (WPend.toPend A.k0)) = AsyncMode.xcount out
  | [], _ => rfl
  | p :: out, h => by
    have ih := uncapturedX_proj out fun q hq => h q (List.mem_cons_of_mem _ hq)
    obtain ⟨t, e, ht, he, -, -, -, -, hx⟩ := h p List.mem_cons_self
    have hp : toWP A p = ⟨p.j, t, e, p.si, p.cap⟩ := toWP_of ht he
    simp only [uncapturedX, AsyncMode.xcount, List.map_cons, List.filter_cons, hp,
      WPend.toPend, Eff.mkReq, List.map_map] at ih ⊢
    rw [hx]
    cases p.cap with
    | none =>
      simp only [Option.isSome_none, Bool.not_false, Bool.and_true, Option.isNone_none]
      split <;> simp_all
    | some _ =>
      simp only [Option.isSome_some, Bool.not_true, Bool.and_false, Option.isNone_some,
        Bool.false_eq_true, ↓reduceIte]
      exact ih

/-- **The wait of the operation implies the wait of the effect.** -/
theorem enabled_of_guard {A : WProg} {t : TI} {e : Eff} (hfit : isaFit t e = true)
    {out : List (AsyncMode.Pend cfg)} (hout : ∀ p ∈ out, PendOk A p)
    (hg : (isaOp t e).guard.Holds out) :
    e.Enabled ((out.map (toWP A)).map (WPend.toPend A.k0)) := by
  simp only [isaFit, Bool.and_eq_true] at hfit
  have hgf := hfit.2
  unfold Eff.Enabled
  unfold guardFit at hgf
  split
  · rename_i c m hw
    rw [hw] at hgf
    simp only at hgf
    split at hgf
    · rename_i T hT
      rw [hT] at hg
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hgf
      rw [tokens_proj c out hout]
      exact Nat.le_trans (hg c.isa hgf.1) hgf.2
    · cases hgf
  · rename_i m hw
    rw [hw] at hgf
    simp only at hgf
    split at hgf
    · rename_i m' hm
      rw [hm] at hg
      simp only [decide_eq_true_eq] at hgf
      rw [uncapturedX_proj out hout]
      exact Nat.le_trans hg hgf
    · cases hgf
  · trivial

/-- The end of the body: `s_endpgm`, whose effect has no wait. -/
theorem enabled_end {A : WProg} (hA : A.Ok) {e : Eff} (he : A.E[A.k0 + A.P.length]? = some e)
    (out : List Pend) : e.isEnd = true ∧ e.Enabled out := by
  obtain ⟨e', he', hend, -, hw⟩ := hA.endE
  rw [he] at he'
  cases he'
  refine ⟨hend, ?_⟩
  unfold Eff.Enabled
  rw [hw]
  trivial

theorem map_toWP_append (A : WProg) (l₁ l₂ : List (AsyncMode.Pend cfg)) (p : AsyncMode.Pend cfg) :
    (l₁ ++ p :: l₂).map (toWP A) = l₁.map (toWP A) ++ toWP A p :: l₂.map (toWP A) := by
  simp

/-- **One step of the mode is a step of `WStep`** on the projections, and keeps the invariant. -/
theorem isa_step {A : WProg} (hA : A.Ok) (hok : isaOkB A = true) {st st' : AsyncMode.State cfg}
    (hI : IInv A st) (h : AsyncMode.Step (isaProg A) st st') :
    IInv A st' ∧ WStep A (toW A st) (toW A st') := by
  cases h with
  | @alu k s M out g f ho hg =>
    refine ⟨hI, ?_⟩
    rcases isaProg_get ho with ⟨hk, ho'⟩ | ⟨-, ho'⟩
    · obtain ⟨t, e, ht, he⟩ := hA.body k hk
      rw [opAt_eq ht he] at ho'
      have hb : (isaOp t e).body = .alu f := by rw [← ho']
      have hgg : (isaOp t e).guard = g := by rw [← ho']
      obtain ⟨hkd, hf⟩ := isaOp_alu hb
      have hen := enabled_of_guard (isaFit_of hok ht he) hI (by rw [hgg]; exact hg)
      have := WStep.alu (A := A) (s := s) (M := M) (out := out.map (toWP A)) ht he hkd hen
      simpa [toW, hf] using this
    · simp [endOp] at ho'
  | @issue k s M out g r adv ho hg _ =>
    rcases isaProg_get ho with ⟨hk, ho'⟩ | ⟨-, ho'⟩
    · obtain ⟨t, e, ht, he⟩ := hA.body k hk
      rw [opAt_eq ht he] at ho'
      have hb : (isaOp t e).body = .req r adv := by rw [← ho']
      have hgg : (isaOp t e).guard = g := by rw [← ho']
      obtain ⟨hkd, hadv, hws, hmem⟩ := isaOp_req hb
      have hfit := isaFit_of hok ht he
      have hen := enabled_of_guard hfit hI (by rw [hgg]; exact hg)
      refine ⟨?_, ?_⟩
      · intro p hp
        simp only [List.mem_append, List.mem_singleton] at hp
        rcases hp with hp | rfl
        · exact hI p hp
        · simp only [isaFit, hb, reqFit, Bool.and_eq_true, beq_iff_eq] at hfit
          exact ⟨t, e, ht, he, hws, hmem, hfit.1.1.1.1.1, hfit.1.1.1.1.2, hfit.1.1.1.2⟩
      · have := WStep.req (A := A) (s := s) (M := M) (out := out.map (toWP A)) ht he hkd hen
        have hp : toWP A ⟨k, r, s, none⟩ = ⟨k, t, e, s, none⟩ := toWP_of ht he
        simpa [toW, hadv, hp] using this
    · simp [endOp] at ho'
  | @endpgm k s M out g ho hg =>
    refine ⟨hI, ?_⟩
    rcases isaProg_get ho with ⟨hk, ho'⟩ | ⟨rfl, -⟩
    · obtain ⟨t, e, ht, he⟩ := hA.body k hk
      rw [opAt_eq ht he] at ho'
      have := isaOp_end t e
      rw [← ho'] at this
      cases this
    · obtain ⟨e, he, -⟩ := hA.endE
      obtain ⟨hend, hen⟩ := enabled_end hA he ((out.map (toWP A)).map (WPend.toPend A.k0))
      exact WStep.endp he hend hen
  | @capture k s M ended l₁ l₂ p hp _ =>
    refine ⟨fun q hq => ?_, ?_⟩
    · simp only [List.mem_append, List.mem_cons] at hq
      rcases hq with hq | rfl | hq
      · exact hI q (by simp [hq])
      · exact hI p (by simp)
      · exact hI q (by simp [hq])
    · have := WStep.capture (A := A) (k := k) (s := s) (M := M) (ended := ended)
        (l₁.map (toWP A)) (l₂.map (toWP A)) (toWP A p) (by simpa [toWP] using hp)
      simpa [toW, toWP] using this
  | @complete k s M ended l₁ l₂ p sc hp _ =>
    refine ⟨fun q hq => ?_, ?_⟩
    · simp only [List.mem_append] at hq
      rcases hq with hq | hq
      · exact hI q (by simp [hq])
      · exact hI q (by simp [hq])
    · obtain ⟨t, e, ht, he, hws, hmem, -⟩ := hI p (by simp)
      have := WStep.complete (A := A) (k := k) (s := s) (M := M) (ended := ended)
        (l₁.map (toWP A)) (l₂.map (toWP A)) (toWP A p) sc (by simpa [toWP] using hp)
      rw [toWP_of ht he] at this
      simpa [toW, hws, hmem, toWP_of ht he] using this
  | idle => exact ⟨hI, .idle⟩

/-- **Every reachable state of the mode projects to a reachable state of `WStep`.** -/
theorem isa_reach {A : WProg} (hA : A.Ok) (hok : isaOkB A = true)
    {σ0 : WaveState cfg × Bytes} {st : AsyncMode.State cfg}
    (h : AsyncMode.Reach (isaProg A) σ0 st) : IInv A st ∧ WReach A σ0 (toW A st) := by
  induction h with
  | init => exact ⟨fun _ h => (by cases h), WReach.init⟩
  | step _ hs ih =>
    obtain ⟨hI', hw⟩ := isa_step hA hok ih.1 hs
    exact ⟨hI', .step ih.2 hw⟩

/-- **Safety for the mode.** -/
theorem isa_safe {A : WProg} (hA : A.Ok) (hok : isaOkB A = true) {base : List Pend}
    (hb : BaseOk base) (hbase : RjLLVM.Timing.Reach A.E ⟨A.k0, base, false⟩)
    (hsafe : ScoreboardSafe A.E) {σ0 : WaveState cfg × Bytes} {st : AsyncMode.State cfg}
    (h : AsyncMode.Reach (isaProg A) σ0 st) (hend : st.ended = false) {e : Eff}
    (he : A.E[A.k0 + st.k]? = some e) : SafeIssue e (base ++ (toW A st).pends A.k0) :=
  async_safe hA hb hbase hsafe (isa_reach hA hok h).2 hend he

/-- A halted state of the mode projects to a halted state. -/
theorem isa_halted {A : WProg} (hok : isaOkB A = true) {σ0 : WaveState cfg × Bytes}
    {st : AsyncMode.State cfg} (h : AsyncMode.Reach (isaProg A) σ0 st) (hH : st.Halted) :
    (toW A st).Halted :=
  ⟨hH.1, by simp [toW, AsyncMode.halted_out (isaProg_counted hok) h hH]⟩

/-- **Every halted run of the mode ends in the synchronous state** (`trun`). -/
theorem isa_refines_sync {A : WProg} (hA : A.Ok) (hok : isaOkB A = true) {base : List Pend}
    (hb : BaseOk base) (hbase : RjLLVM.Timing.Reach A.E ⟨A.k0, base, false⟩)
    (hsafe : ScoreboardSafe A.E) {σ0 : WaveState cfg × Bytes} {st : AsyncMode.State cfg}
    (h : AsyncMode.Reach (isaProg A) σ0 st) (hH : st.Halted) :
    (∀ x, x ≠ .pcLo → x ≠ .pcHi → st.s.readCell x = (trun A.P σ0).1.readCell x) ∧
      st.M = (trun A.P σ0).2 :=
  async_refines_sync hA hb hbase hsafe (isa_reach hA hok h).2 (isa_halted hok h hH)

/-- **Every fair run of the mode halts** (`AsyncMode.fair_run_halts`). -/
theorem isa_fair_halts {A : WProg} (hA : A.Ok) {σ0 : WaveState cfg × Bytes}
    {f : Nat → AsyncMode.State cfg} (hrun : AsyncMode.Run (isaProg A) σ0 f)
    (hfair : AsyncMode.Fair f) : ∃ n, (f n).Halted :=
  AsyncMode.fair_run_halts (isaProg_ends hA) hrun hfair

/-- **The mode can halt** (the synchronous schedule, `AsyncMode.can_halt`). -/
theorem isa_can_halt {A : WProg} (hA : A.Ok) (σ0 : WaveState cfg × Bytes) :
    ∃ st, AsyncMode.Reach (isaProg A) σ0 st ∧ st.Halted :=
  AsyncMode.can_halt (isaProg_ends hA) σ0

end RjLLVM.Timing.Async
