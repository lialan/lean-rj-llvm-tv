-- SPDX-License-Identifier: MIT
import RjLLVM.Timing.Check

/-!
# The concrete asynchronous wave machine (plan §4 C1.3, C3; PR 06)

lean-rj-isa completes every memory request in its issue step (`docs/timing.md` §1). This module
defines, in this repository, a wave machine whose memory requests stay outstanding after their
issue. It runs over the body of an elementwise kernel as the decoded instruction list
`P : List TI` (`RjLLVM.Gen.Target.Prog`), with the timing columns of the effect list
`E : List Eff` of the decoded text (`RjLLVM.Timing.DecodeEffects`, `RjLLVM.Timing.Check`); body
instruction `j` has the effect `E[k0 + j]`.

## The state (`WState`)

* `k`: the body index of the next instruction; `ended`: `s_endpgm` has issued;
* `s`, `M`: the wave and the memory bytes, of the types that `trun` uses;
* `out`: the outstanding requests (`WPend`), in issue order. A request records its body index,
  its instruction, its effect (registers `e.rd` read at the capture, registers `e.pw` written at
  the completion, memory read or write, counter), the wave at its issue (`si`: EXEC, the
  addresses and the memory footprint at the issue) and, once captured, the wave at the capture
  point (`cap`).

## The steps (`WStep`)

* `alu`: an instruction without a memory request applies its synchronous step `TI.wave`,
  `TI.mem`. A wait issues only when it is `Eff.Enabled` (assumption **A-WAIT0**: `s_wait_<c> n`
  continues when the tokens of counter `c` are at most `n`; `s_wait_xcnt n` when at most `n`
  XCNT-counted requests are not captured).
* `req`: a load or a store issues: the PC advances (`issuePost s [] n`), no register and no byte
  is written, and the request joins `out`, not captured.
* `capture`: an outstanding request reads its sources: it keeps the wave of this point
  (**A-CAPTURE**: one capture point between issue and completion, any time).
* `complete`: an outstanding captured request completes, in any order (**A-ASYNC**). A load
  writes its destination registers with `TI.ws` on the captured wave and the memory of the
  completion; a store writes its bytes `TI.mem` (the captured data, the memory of the
  completion). A store's bytes become visible at its completion (one of the points that
  **A-STORE-VIS** allows; the checker excludes every access of the wave that could see the
  bytes earlier, `SafeIssue.mem`).
* `endp`: `s_endpgm` issues after the last body instruction.
* `idle`: the wave does nothing for a step (it is not scheduled, or it stalls on a wait). No
  state changes. Because of `idle`, progress needs a fairness hypothesis
  (`RjLLVM.Timing.Async.Fair`, `RjLLVM.Timing.Completion`).

The machine is halted (`WState.Halted`) when `s_endpgm` has issued and no request is outstanding
(**A-END**: halt after the drain; every body request is counted, `WProg.Ok`).

The prologue of an elementwise kernel (`s_setreg_imm32_b32`, `s_mov_b64` of a constant,
`v_nop`, `global_prefetch_b8`) runs before the body in the synchronous model. In the abstract
model it is the prefix of `E` before `k0`: these instructions have no wait and only uncounted
requests without an XCNT flag, `prefixOkB`. A prefetch (of the prologue or of the body) issues no
request: it is the body instruction `TI.nop` (**A-PREFETCH**: no register, no byte, no counter,
no fault). The projection keeps the prefix's requests outstanding and not captured
(`prefixOut`).

## Projection and safety

`proj A base st` maps a state to the abstract `AsyncState` of `RjLLVM.Timing.Check`: the index
`k0 + k` (one more after `s_endpgm`), the prefix requests `base` followed by the outstanding
requests, and `ended`. `astep_proj`: every step is an `AStep` of `E` (an `issue`, a `capture` or
a `complete`) or leaves the projection unchanged (`idle`). `reach_proj`: every reachable state
projects to a reachable abstract state. With `check_sound` (`ScoreboardSafe E`), `async_safe`:
in every reachable state the next issue meets `SafeIssue` against the outstanding requests: no
read or write of a not-ready register, no write of a source that is not captured, no conflicting
memory access, no wait with a non-zero threshold on a request it covers. This uses no fairness.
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

/-! ## Instruction kinds and the compatibility of a `TI` with its effect -/

/-- The kind of a body instruction in the asynchronous machine. -/
inductive Kind where
  /-- No memory request: the synchronous step at the issue. -/
  | alu
  /-- A memory read with register destinations (`s_load_*`, `global_load_b32`). -/
  | load
  /-- A memory write (`global_store_b32`). -/
  | store
  deriving DecidableEq, Repr

/-- The kind of a body instruction. -/
def _root_.RjLLVM.Gen.Target.TI.kind : TI → Kind
  | .sload .. => .load
  | .lload .. => .load
  | .lstore .. => .store
  | .bload .. => .load
  | .bstore .. => .store
  | _ => .alu

/-- `a` is contained in `b`. -/
def subB (a b : List Reg) : Bool := a.all (· ∈ b)

/-- **The effect `e` over-approximates the instruction `t`**: `e` reads every register that `t`
reads; an ALU instruction has no request and its writes are in `e.wr ++ e.pw`; a load is a
memory read whose writes are in `e.pw` (written at the completion); a store is a memory write;
no body instruction is `s_endpgm`. -/
def compatTI (t : TI) (e : Eff) : Bool :=
  subB t.rd e.rd && !e.isEnd &&
    match t.kind with
    | .alu => !e.req && subB t.wr (e.wr ++ e.pw)
    | .load => e.req && e.mr && !e.mw && subB t.wr e.pw
    | .store => e.req && e.mw && subB t.wr e.pw

theorem compat_rd {t : TI} {e : Eff} (h : compatTI t e = true) : ∀ r ∈ t.rd, r ∈ e.rd := by
  simp only [compatTI, subB, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  exact h.1.1

theorem compat_end {t : TI} {e : Eff} (h : compatTI t e = true) : e.isEnd = false := by
  simp only [compatTI, Bool.and_eq_true, Bool.not_eq_true'] at h
  exact h.1.2

theorem compat_alu {t : TI} {e : Eff} (h : compatTI t e = true) (hk : t.kind = .alu) :
    e.req = false ∧ ∀ r ∈ t.wr, r ∈ e.wr ++ e.pw := by
  simp only [compatTI, hk, subB, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true,
    decide_eq_true_eq] at h
  exact h.2

theorem compat_load {t : TI} {e : Eff} (h : compatTI t e = true) (hk : t.kind = .load) :
    e.req = true ∧ e.mr = true ∧ e.mw = false ∧ ∀ r ∈ t.wr, r ∈ e.pw := by
  simp only [compatTI, hk, subB, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true,
    decide_eq_true_eq] at h
  exact ⟨h.2.1.1.1, h.2.1.1.2, h.2.1.2, h.2.2⟩

theorem compat_store {t : TI} {e : Eff} (h : compatTI t e = true) (hk : t.kind = .store) :
    e.req = true ∧ e.mw = true ∧ ∀ r ∈ t.wr, r ∈ e.pw := by
  simp only [compatTI, hk, subB, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  exact ⟨h.2.1.1, h.2.1.2, h.2.2⟩

/-- A request (load or store) issues a request and is not `s_endpgm`. -/
theorem compat_req {t : TI} {e : Eff} (h : compatTI t e = true) (hk : t.kind ≠ .alu) :
    e.req = true := by
  cases hkd : t.kind with
  | alu => exact absurd hkd hk
  | load => exact (compat_load h hkd).1
  | store => exact (compat_store h hkd).1

/-! ## Programs -/

/-- An asynchronous program: the body `P`, the effect list `E` of the whole decoded text, and
the index `k0` in `E` of the body's first instruction. -/
structure WProg where
  P : List TI
  E : List Eff
  k0 : Nat

/-- The body and the end of `A`, as a Boolean: every body instruction has a compatible effect,
and the effect after the body is `s_endpgm` (no request, no wait). -/
def WProg.okB (A : WProg) : Bool :=
  (List.range A.P.length).all (fun j =>
    match A.P[j]?, A.E[A.k0 + j]? with
    | some t, some e => compatTI t e
    | _, _ => false) &&
  match A.E[A.k0 + A.P.length]? with
  | some e => e.isEnd && !e.req && e.wait == none
  | none => false

/-- The body and the end of `A`. -/
structure WProg.Ok (A : WProg) : Prop where
  body : ∀ j < A.P.length, ∃ t e, A.P[j]? = some t ∧ A.E[A.k0 + j]? = some e
  compat : ∀ j t e, A.P[j]? = some t → A.E[A.k0 + j]? = some e → compatTI t e = true
  endE : ∃ e, A.E[A.k0 + A.P.length]? = some e ∧ e.isEnd = true ∧ e.req = false ∧ e.wait = none

theorem WProg.ok_of_okB {A : WProg} (h : A.okB = true) : A.Ok := by
  simp only [WProg.okB, Bool.and_eq_true, List.all_eq_true, List.mem_range] at h
  obtain ⟨hb, he⟩ := h
  refine ⟨fun j hj => ?_, fun j t e ht he' => ?_, ?_⟩
  · have := hb j hj
    split at this
    · rename_i t e ht he
      exact ⟨t, e, ht, he⟩
    · cases this
  · have hj : j < A.P.length := (List.getElem?_eq_some_iff.1 ht).1
    have := hb j hj
    rw [ht, he'] at this
    exact this
  · split at he
    · rename_i e hE
      simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at he
      exact ⟨e, hE, he.1.1, he.1.2, he.2⟩
    · cases he

/-- The requests that the prefix (the first `k0` effects, issued in order, nothing captured or
completed) leaves outstanding. -/
def issueAll : List Eff → Nat → List Pend → List Pend
  | [], _, out => out
  | e :: es, k, out => issueAll es (k + 1) (e.issueOut k out)

/-- The outstanding requests after the prefix of `A`. -/
def prefixOut (A : WProg) : List Pend := issueAll (A.E.take A.k0) 0 []

/-- The prefix of `A` as a Boolean: it is in `E`, it has no wait and no `s_endpgm`, and its
requests are uncounted without an XCNT flag. -/
def prefixOkB (A : WProg) : Bool :=
  decide (A.k0 ≤ A.E.length) &&
    (A.E.take A.k0).all fun e => e.wait == none && !e.isEnd && (!e.req || (e.ctr == none && !e.xc))

/-! ## The machine -/

/-- An outstanding request of the asynchronous machine. -/
structure WPend where
  /-- The body index of the issuing instruction. -/
  j : Nat
  t : TI
  e : Eff
  /-- The wave at the issue (EXEC, the addresses, the memory footprint `t.mrd si`, `t.mwr si`). -/
  si : WaveState cfg
  /-- The wave at the capture point, once captured. -/
  cap : Option (WaveState cfg)

/-- The abstract request of an outstanding request (`RjLLVM.Timing.Check.Pend`). -/
def WPend.toPend (k0 : Nat) (p : WPend) : Pend := ⟨p.e.mkReq (k0 + p.j), p.cap.isSome⟩

/-- The memory footprint recorded at the issue. -/
def WPend.mrd (p : WPend) : Nat → Prop := p.t.mrd p.si
def WPend.mwr (p : WPend) : Nat → Prop := p.t.mwr p.si

/-- A state of the asynchronous machine. -/
structure WState where
  k : Nat
  s : WaveState cfg
  M : Bytes
  out : List WPend
  ended : Bool

/-- The initial state at the body's entry wave and bytes `σ0`. -/
def WState.init (σ0 : WaveState cfg × Bytes) : WState := ⟨0, σ0.1, σ0.2, [], false⟩

/-- **Halted** (A-END): `s_endpgm` has issued and no request is outstanding. -/
def WState.Halted (st : WState) : Prop := st.ended = true ∧ st.out = []

/-- The abstract requests of the outstanding list. -/
def WState.pends (k0 : Nat) (st : WState) : List Pend := st.out.map (WPend.toPend k0)

/-- **One step of the asynchronous machine** (module docstring). -/
inductive WStep (A : WProg) : WState → WState → Prop
  | alu {k : Nat} {s : WaveState cfg} {M : Bytes} {out : List WPend} {t : TI} {e : Eff} :
      A.P[k]? = some t → A.E[A.k0 + k]? = some e → t.kind = .alu →
      e.Enabled (out.map (WPend.toPend A.k0)) →
      WStep A ⟨k, s, M, out, false⟩ ⟨k + 1, t.wave s M, t.mem s M, out, false⟩
  | req {k : Nat} {s : WaveState cfg} {M : Bytes} {out : List WPend} {t : TI} {e : Eff} :
      A.P[k]? = some t → A.E[A.k0 + k]? = some e → t.kind ≠ .alu →
      e.Enabled (out.map (WPend.toPend A.k0)) →
      WStep A ⟨k, s, M, out, false⟩
        ⟨k + 1, issuePost s [] t.size, M, out ++ [⟨k, t, e, s, none⟩], false⟩
  | endp {s : WaveState cfg} {M : Bytes} {out : List WPend} {e : Eff} :
      A.E[A.k0 + A.P.length]? = some e → e.isEnd = true →
      e.Enabled (out.map (WPend.toPend A.k0)) →
      WStep A ⟨A.P.length, s, M, out, false⟩ ⟨A.P.length, s, M, out, true⟩
  | capture {k : Nat} {s : WaveState cfg} {M : Bytes} {ended : Bool} (l₁ l₂ : List WPend)
      (p : WPend) : p.cap = none →
      WStep A ⟨k, s, M, l₁ ++ p :: l₂, ended⟩ ⟨k, s, M, l₁ ++ { p with cap := some s } :: l₂, ended⟩
  | complete {k : Nat} {s : WaveState cfg} {M : Bytes} {ended : Bool} (l₁ l₂ : List WPend)
      (p : WPend) (sc : WaveState cfg) : p.cap = some sc →
      WStep A ⟨k, s, M, l₁ ++ p :: l₂, ended⟩
        ⟨k, applyWrites s (p.t.ws sc M), p.t.mem sc M, l₁ ++ l₂, ended⟩
  | idle {st : WState} : WStep A st st

/-- The states of the machine from the entry wave and bytes `σ0`. -/
inductive WReach (A : WProg) (σ0 : WaveState cfg × Bytes) : WState → Prop
  | init : WReach A σ0 (.init σ0)
  | step {st st' : WState} : WReach A σ0 st → WStep A st st' → WReach A σ0 st'

/-- A run: an infinite sequence of steps from the initial state (`idle` is always a step). -/
def WRun (A : WProg) (σ0 : WaveState cfg × Bytes) (f : Nat → WState) : Prop :=
  f 0 = .init σ0 ∧ ∀ n, WStep A (f n) (f (n + 1))

/-- **Fairness** (the named hypothesis of progress; plan §4 C1.4):

* `complete`: every outstanding request is eventually captured and completed: its body index
  leaves `out`;
* `sched`: a wave that has not halted and has nothing in flight is eventually scheduled: some
  later step is not `idle`. -/
structure Fair (f : Nat → WState) : Prop where
  complete : ∀ n, ∀ p ∈ (f n).out, ∃ m, n ≤ m ∧ ∀ q ∈ (f m).out, q.j ≠ p.j
  sched : ∀ n, ¬ (f n).Halted → (f n).out = [] → ∃ m, n ≤ m ∧ f (m + 1) ≠ f m

/-! ## The projection on the abstract model -/

/-- The abstract state of a state: index `k0 + k` (one more after `s_endpgm`), the prefix
requests `base` and the outstanding ones. -/
def proj (A : WProg) (base : List Pend) (st : WState) : AsyncState :=
  ⟨A.k0 + st.k + (if st.ended then 1 else 0), base ++ st.pends A.k0, st.ended⟩

/-- The prefix requests: uncounted, without an XCNT flag. -/
def BaseOk (base : List Pend) : Prop := ∀ p ∈ base, p.req.ctr = none ∧ p.req.xc = false

theorem tokens_append (l l' : List Req) (c : Ctr) : tokens (l ++ l') c = tokens l c + tokens l' c := by
  simp [tokens, List.filter_append, List.map_append, List.sum_append]

theorem tokens_base {base : List Pend} (hb : BaseOk base) (c : Ctr) :
    tokens (base.map (·.req)) c = 0 := by
  induction base with
  | nil => rfl
  | cons p base ih =>
    have h1 := (hb p List.mem_cons_self).1
    have ih' := ih fun q hq => hb q (List.mem_cons_of_mem _ hq)
    simp only [tokens, List.map_cons, List.filter_cons, h1] at ih' ⊢
    simpa using ih'

theorem uncapturedX_append (l l' : List Pend) : uncapturedX (l ++ l') = uncapturedX l + uncapturedX l' := by
  simp [uncapturedX, List.filter_append]

theorem uncapturedX_base {base : List Pend} (hb : BaseOk base) : uncapturedX base = 0 := by
  induction base with
  | nil => rfl
  | cons p base ih =>
    have h1 := (hb p List.mem_cons_self).2
    have ih' := ih fun q hq => hb q (List.mem_cons_of_mem _ hq)
    simp only [uncapturedX, List.filter_cons, h1, Bool.false_and] at ih' ⊢
    simpa using ih'

/-- A wait enabled on the outstanding requests is enabled with the prefix requests too. -/
theorem enabled_base {base : List Pend} (hb : BaseOk base) {e : Eff} {l : List Pend}
    (h : e.Enabled l) : e.Enabled (base ++ l) := by
  unfold Eff.Enabled at h ⊢
  split
  · rename_i c n hw
    rw [hw] at h
    rw [List.map_append, tokens_append, tokens_base hb]
    simpa using h
  · rename_i n hw
    rw [hw] at h
    rw [uncapturedX_append, uncapturedX_base hb]
    simpa using h
  · trivial

theorem issueOut_false {e : Eff} (h : e.req = false) (k : Nat) (out : List Pend) :
    e.issueOut k out = out := by
  simp [Eff.issueOut, h]

/-- `endp` happens only at the end and `k` stays within the body. -/
structure Bounds (A : WProg) (st : WState) : Prop where
  kle : st.k ≤ A.P.length
  kend : st.ended = true → st.k = A.P.length

theorem bounds_init (A : WProg) (σ0 : WaveState cfg × Bytes) : Bounds A (.init σ0) :=
  ⟨Nat.zero_le _, fun h => by cases h⟩

theorem bounds_step {A : WProg} {st st' : WState} (hB : Bounds A st) (h : WStep A st st') :
    Bounds A st' := by
  cases h with
  | alu ht _ _ _ => exact ⟨(List.getElem?_eq_some_iff.1 ht).1, fun h => by cases h⟩
  | req ht _ _ _ => exact ⟨(List.getElem?_eq_some_iff.1 ht).1, fun h => by cases h⟩
  | endp _ _ _ => exact ⟨Nat.le_refl _, fun _ => rfl⟩
  | capture => exact ⟨hB.kle, hB.kend⟩
  | complete => exact ⟨hB.kle, hB.kend⟩
  | idle => exact hB

theorem bounds_reach {A : WProg} {σ0 : WaveState cfg × Bytes} {st : WState}
    (h : WReach A σ0 st) : Bounds A st := by
  induction h with
  | init => exact bounds_init A σ0
  | step _ hs ih => exact bounds_step ih hs

/-- **Projection of one step.** Every step is an `AStep` of the effect list (`issue`, `capture`
or `complete`), or leaves the projection unchanged (`idle`). -/
theorem astep_proj {A : WProg} (hA : A.Ok) {base : List Pend} (hb : BaseOk base)
    {st st' : WState} (h : WStep A st st') :
    RjLLVM.Timing.AStep A.E (proj A base st) (proj A base st') ∨ proj A base st = proj A base st' := by
  cases h with
  | @alu k s M out t e ht he hk hen =>
    left
    have hc := hA.compat k t e ht he
    have hreq := (compat_alu hc hk).1
    have hend := compat_end hc
    have h1 := RjLLVM.Timing.AStep.issue (P := A.E) (st := proj A base ⟨k, s, M, out, false⟩)
      (e := e) rfl (by simpa [proj] using he) (enabled_base hb hen)
    have h2 : proj A base ⟨k + 1, t.wave s M, t.mem s M, out, false⟩ =
        ⟨(proj A base ⟨k, s, M, out, false⟩).k + 1,
          e.issueOut (proj A base ⟨k, s, M, out, false⟩).k (proj A base ⟨k, s, M, out, false⟩).out,
          e.isEnd⟩ := by
      simp [proj, WState.pends, issueOut_false hreq, hend, Nat.add_assoc]
    rw [h2]; exact h1
  | @req k s M out t e ht he hk hen =>
    left
    have hc := hA.compat k t e ht he
    have hreq := compat_req hc hk
    have hend := compat_end hc
    have h1 := RjLLVM.Timing.AStep.issue (P := A.E) (st := proj A base ⟨k, s, M, out, false⟩)
      (e := e) rfl (by simpa [proj] using he) (enabled_base hb hen)
    have h2 : proj A base ⟨k + 1, issuePost s [] t.size, M, out ++ [⟨k, t, e, s, none⟩], false⟩ =
        ⟨(proj A base ⟨k, s, M, out, false⟩).k + 1,
          e.issueOut (proj A base ⟨k, s, M, out, false⟩).k (proj A base ⟨k, s, M, out, false⟩).out,
          e.isEnd⟩ := by
      simp [proj, WState.pends, Eff.issueOut, hreq, hend, Nat.add_assoc, WPend.toPend]
    rw [h2]; exact h1
  | @endp s M out e he hend hen =>
    left
    have := RjLLVM.Timing.AStep.issue (P := A.E) (st := proj A base ⟨A.P.length, s, M, out, false⟩)
      (e := e) rfl (by simpa [proj] using he) (enabled_base hb hen)
    obtain ⟨e', he', -, hreq, -⟩ := hA.endE
    rw [he] at he'
    cases he'
    have h2 : proj A base ⟨A.P.length, s, M, out, true⟩ =
        ⟨(proj A base ⟨A.P.length, s, M, out, false⟩).k + 1,
          e.issueOut (proj A base ⟨A.P.length, s, M, out, false⟩).k
            (proj A base ⟨A.P.length, s, M, out, false⟩).out, e.isEnd⟩ := by
      simp [proj, WState.pends, issueOut_false hreq, hend]
    rw [h2]; exact this
  | @capture k s M ended l₁ l₂ p hp =>
    left
    have := RjLLVM.Timing.AStep.capture (P := A.E) (k := A.k0 + k + (if ended then 1 else 0))
      (ended := ended) (base ++ l₁.map (WPend.toPend A.k0)) (l₂.map (WPend.toPend A.k0))
      (p.e.mkReq (A.k0 + p.j))
    simpa [proj, WState.pends, WPend.toPend, hp] using this
  | @complete k s M ended l₁ l₂ p sc hp =>
    left
    have := RjLLVM.Timing.AStep.complete (P := A.E) (k := A.k0 + k + (if ended then 1 else 0))
      (ended := ended) (base ++ l₁.map (WPend.toPend A.k0)) (l₂.map (WPend.toPend A.k0))
      (p.e.mkReq (A.k0 + p.j))
    simpa [proj, WState.pends, WPend.toPend, hp] using this
  | idle => right; rfl

/-- **Every reachable state projects to a reachable abstract state**, given that the prefix
reaches the projection of the initial state. -/
theorem reach_proj {A : WProg} (hA : A.Ok) {base : List Pend} (hb : BaseOk base)
    (hbase : RjLLVM.Timing.Reach A.E ⟨A.k0, base, false⟩) {σ0 : WaveState cfg × Bytes} {st : WState}
    (h : WReach A σ0 st) : RjLLVM.Timing.Reach A.E (proj A base st) := by
  induction h with
  | init => simpa [proj, WState.init, WState.pends] using hbase
  | step _ hs ih =>
    rcases astep_proj hA hb hs with h' | h'
    · exact .step ih h'
    · rw [← h']; exact ih

/-- **All prefixes are safe** (`AllPrefixesSafe`). Under `ScoreboardSafe E` (from
`check_sound`), in every reachable state before `s_endpgm`, the instruction at `k` meets
`SafeIssue` against the prefix requests and the outstanding requests. No fairness is used. -/
theorem async_safe {A : WProg} (hA : A.Ok) {base : List Pend} (hb : BaseOk base)
    (hbase : RjLLVM.Timing.Reach A.E ⟨A.k0, base, false⟩) (hsafe : ScoreboardSafe A.E)
    {σ0 : WaveState cfg × Bytes} {st : WState} (h : WReach A σ0 st) (hend : st.ended = false)
    {e : Eff} (he : A.E[A.k0 + st.k]? = some e) : SafeIssue e (base ++ st.pends A.k0) := by
  have hr := reach_proj hA hb hbase h
  have := hsafe _ hr (by simpa [proj] using hend) e (by simpa [proj, hend] using he)
  simpa [proj] using this

/-! ## The prefix -/

theorem issueAll_append (e : Eff) : ∀ (l : List Eff) (k : Nat) (out : List Pend),
    issueAll (l ++ [e]) k out = e.issueOut (k + l.length) (issueAll l k out)
  | [], k, out => rfl
  | x :: l, k, out => by
    simp only [List.cons_append, issueAll, List.length_cons]
    rw [issueAll_append e l (k + 1)]
    congr 1
    omega

/-- **The prefix reaches its projection.** -/
theorem reach_prefix {A : WProg} (h : prefixOkB A = true) :
    RjLLVM.Timing.Reach A.E ⟨A.k0, prefixOut A, false⟩ := by
  simp only [prefixOkB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨hk, hall⟩ := h
  suffices ∀ i ≤ A.k0, RjLLVM.Timing.Reach A.E ⟨i, issueAll (A.E.take i) 0 [], false⟩ from this _ (Nat.le_refl _)
  intro i hi
  induction i with
  | zero => exact .init
  | succ i ih =>
    have hiE : i < A.E.length := by omega
    have hget : A.E[i]? = some A.E[i] := List.getElem?_eq_getElem hiE
    have hmem : A.E[i] ∈ A.E.take A.k0 :=
      List.mem_iff_getElem.2 ⟨i, by simp; omega, by simp⟩
    have he := hall _ hmem
    simp only [beq_iff_eq, Bool.not_eq_true'] at he
    obtain ⟨⟨hw, hend⟩, -⟩ := he
    have hen : A.E[i].Enabled (issueAll (A.E.take i) 0 []) := by
      unfold Eff.Enabled; rw [hw]; trivial
    have := RjLLVM.Timing.AStep.issue (P := A.E) (st := ⟨i, issueAll (A.E.take i) 0 [], false⟩) rfl hget hen
    have ht : A.E.take (i + 1) = A.E.take i ++ [A.E[i]] := by
      rw [List.take_add_one, hget]; rfl
    rw [ht, issueAll_append, List.length_take, Nat.min_eq_left (Nat.le_of_lt hiE), Nat.zero_add]
    simpa [hend] using RjLLVM.Timing.Reach.step (ih (by omega)) this

/-- The prefix requests are uncounted and have no XCNT flag. -/
theorem baseOk_prefix {A : WProg} (h : prefixOkB A = true) : BaseOk (prefixOut A) := by
  simp only [prefixOkB, Bool.and_eq_true, List.all_eq_true] at h
  have hall := h.2
  suffices ∀ (l : List Eff) (k : Nat) (out : List Pend), (∀ e ∈ l, (!e.req || (e.ctr == none && !e.xc)) = true) →
      BaseOk out → BaseOk (issueAll l k out) from
    this _ 0 [] (fun e he => by
      exact (hall e he).2) (fun _ h => by cases h)
  intro l
  induction l with
  | nil => intro _ _ _ h; exact h
  | cons e l ih =>
    intro k out hl hout
    refine ih (k + 1) _ (fun x hx => hl x (List.mem_cons_of_mem _ hx)) fun p hp => ?_
    simp only [Eff.issueOut, List.mem_append] at hp
    rcases hp with hp | hp
    · exact hout p hp
    · split at hp
      · rename_i hreq
        simp only [List.mem_singleton] at hp
        subst hp
        have := hl e List.mem_cons_self
        simp only [hreq, Bool.not_true, Bool.false_or, Bool.and_eq_true, beq_iff_eq,
          Bool.not_eq_true'] at this
        exact this
      · cases hp

end RjLLVM.Timing.Async
