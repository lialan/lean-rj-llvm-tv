-- SPDX-License-Identifier: MIT
import RjLLVM.Timing.DecodeEffects

/-!
# The asynchronous state and the static scoreboard (plan §4 C1.3, C2)

## The asynchronous model, at the level of the effect summaries

A straight-line program is a list `P : List Eff` (`RjLLVM.Timing.DecodeEffects.effOf` of the
decoded text). Its asynchronous state `AsyncState` holds the index `k` of the next instruction,
the outstanding requests `out` (issued, not completed) and whether `s_endpgm` has issued. Each
outstanding request (`Pend`) has its counter and increment, its XCNT flag, its destination
registers (not ready until the completion: `AsyncState.notReady`), its source registers and
whether they are captured, and its memory effect (a store's bytes are not visible until the
completion: `AsyncState.invisible`). The counters are derived: `AsyncState.counter`.

`AStep P` has three kinds of step:

* `issue`: the instruction at `k` issues when its wait is satisfied (`Eff.Enabled`: the counter
  at most the threshold; for `s_wait_xcnt`, at most that many XCNT-counted requests with sources
  not captured); a request joins `out`, uncaptured;
* `capture`: any outstanding request reads its sources;
* `complete`: any captured outstanding request completes (any order: assumption A-ASYNC).

The wave halts (`AsyncState.Halted`) after `s_endpgm` when no counted request is outstanding
(A-END). rocjitsu's own runs are some of these runs: there every request is captured and
completed in its issue step.

## The abstract state and `pending_sound`

The checker runs the abstract transfer `absStep` over the list: a request joins the abstract
state with "sources maybe not captured"; `s_wait_<c> 0` removes the requests of counter `c`;
`s_wait_xcnt 0` marks the XCNT-counted requests captured; nothing else removes a request or
clears a flag (a non-zero threshold clears nothing). `pending_sound`: in every reachable state,
the outstanding requests are a sublist of the abstract state at `k`, and an uncaptured one is
marked "maybe not captured" there.

## The checker

`okAt A e` rejects, against every abstract request `a`:

* `readPending`: `e` reads a destination of `a`;
* `writePending`: `e` writes (now or at its completion) a destination of `a`;
* `overwriteUncaptured`: `e` writes a source of `a` while `a` may not have captured it;
* `memConflict`: `e` and `a` access memory and one of them writes (all footprints may overlap);
* `waitNonZero`: a wait with a non-zero threshold while a request it would have to cover is in
  the abstract state;

and, on its own, `unknownWait` (a wait the table does not cover), `counterOverflow` (a counter
could pass its maximum: saturation would break `s_wait_* 0`) and `xcntOverflow`.

`checkOk P : Bool` is the checker; `check_sound`: `checkOk P = true → ScoreboardSafe P`, the
property that every issue of every reachable state meets `SafeIssue`. A passing checker is
evidence for the scoreboard only: it upgrades no certificate (plan §4 C3).

`timing text` decodes a text, takes the effects and runs the checker: `ok`, `reject` (the word
offset of the first rejected instruction, with every violation there), or `notCovered` (a decode
failure, a class outside the table, a table row without evidence, a text that does not end at
its only `s_endpgm`): UNKNOWN, never a pass.
-/

namespace RjLLVM.Timing

/-! ## Requests and the asynchronous state -/

/-- An issued memory request. -/
structure Req where
  /-- The index of the issuing instruction in the program. -/
  pos : Nat
  ctr : Option Ctr
  inc : Nat
  xc : Bool
  /-- The destination registers: written at the completion. -/
  dst : List Reg
  /-- The source registers: read at the capture. -/
  src : List Reg
  mr : Bool
  mw : Bool
  deriving DecidableEq, Repr

/-- The request of an instruction issued at index `k`. -/
def Eff.mkReq (e : Eff) (k : Nat) : Req := ⟨k, e.ctr, e.inc, e.xc, e.pw, e.rd, e.mr, e.mw⟩

/-- An outstanding request and whether its sources are captured. -/
structure Pend where
  req : Req
  cap : Bool
  deriving DecidableEq, Repr

/-- The asynchronous state. -/
structure AsyncState where
  /-- The index of the next instruction to issue. -/
  k : Nat
  /-- The outstanding requests, in issue order. -/
  out : List Pend
  /-- `s_endpgm` has issued. -/
  ended : Bool
  deriving DecidableEq, Repr

/-- The tokens of counter `c` that the requests hold. -/
def tokens (rs : List Req) (c : Ctr) : Nat :=
  ((rs.filter (·.ctr == some c)).map (·.inc)).sum

/-- The value of counter `c`. -/
def AsyncState.counter (st : AsyncState) (c : Ctr) : Nat := tokens (st.out.map (·.req)) c

/-- The registers that are not ready: the destinations of the outstanding requests. -/
def AsyncState.notReady (st : AsyncState) : List Reg := st.out.flatMap (·.req.dst)

/-- The stores whose bytes are not yet visible. -/
def AsyncState.invisible (st : AsyncState) : List Req := (st.out.filter (·.req.mw)).map (·.req)

/-- The number of XCNT-counted requests whose sources are not captured. -/
def uncapturedX (out : List Pend) : Nat := (out.filter fun p => p.req.xc && !p.cap).length

/-- The instruction can issue: its wait is satisfied. -/
def Eff.Enabled (e : Eff) (out : List Pend) : Prop :=
  match e.wait with
  | some (.ctr c n) => tokens (out.map (·.req)) c ≤ n
  | some (.x n) => uncapturedX out ≤ n
  | _ => True

/-- The outstanding requests after the issue of `e` at index `k`. -/
def Eff.issueOut (e : Eff) (k : Nat) (out : List Pend) : List Pend :=
  out ++ (if e.req then [⟨e.mkReq k, false⟩] else [])

/-- One step of the asynchronous model. -/
inductive AStep (P : List Eff) : AsyncState → AsyncState → Prop
  | issue {st : AsyncState} {e : Eff} : st.ended = false → P[st.k]? = some e → e.Enabled st.out →
      AStep P st ⟨st.k + 1, e.issueOut st.k st.out, e.isEnd⟩
  | capture {k : Nat} {ended : Bool} (l₁ l₂ : List Pend) (r : Req) :
      AStep P ⟨k, l₁ ++ ⟨r, false⟩ :: l₂, ended⟩ ⟨k, l₁ ++ ⟨r, true⟩ :: l₂, ended⟩
  | complete {k : Nat} {ended : Bool} (l₁ l₂ : List Pend) (r : Req) :
      AStep P ⟨k, l₁ ++ ⟨r, true⟩ :: l₂, ended⟩ ⟨k, l₁ ++ l₂, ended⟩

/-- The initial state: nothing issued, nothing outstanding. -/
def AsyncState.init : AsyncState := ⟨0, [], false⟩

/-- The states the model reaches from the initial state. -/
inductive Reach (P : List Eff) : AsyncState → Prop
  | init : Reach P .init
  | step {st st' : AsyncState} : Reach P st → AStep P st st' → Reach P st'

/-- The wave has halted: `s_endpgm` issued and no counted request is outstanding (A-END). -/
def AsyncState.Halted (st : AsyncState) : Prop := st.ended = true ∧ ∀ p ∈ st.out, p.req.ctr = none

/-! ## The abstract state -/

/-- The abstract state: the requests that may be outstanding, each with "its sources may not be
captured". -/
abbrev AbsState := List (Req × Bool)

/-- The abstract effect of a wait. -/
def absWait (A : AbsState) : Option WaitK → AbsState
  | some (.ctr c 0) => A.filter fun a => a.1.ctr != some c
  | some (.x 0) => A.map fun a => if a.1.xc then (a.1, false) else a
  | _ => A

/-- The abstract transfer of the instruction `e` at index `k`. -/
def absStep (A : AbsState) (k : Nat) (e : Eff) : AbsState :=
  absWait A e.wait ++ (if e.req then [(e.mkReq k, true)] else [])

/-- The abstract transfer over a list, from index `k`. -/
def absRun : List Eff → Nat → AbsState → AbsState
  | [], _, A => A
  | e :: P, k, A => absRun P (k + 1) (absStep A k e)

/-- The abstract state before the instruction at index `k`. -/
def absAt (P : List Eff) (k : Nat) : AbsState := absRun (P.take k) 0 []

/-- The relation of a concrete outstanding list to an abstract state. -/
structure Sim (out : List Pend) (A : AbsState) : Prop where
  sub : (out.map (·.req)).Sublist (A.map (·.1))
  cap : ∀ p ∈ out, p.cap = false → (p.req, true) ∈ A

/-- Every counted instruction increments its counter. -/
def WF (P : List Eff) : Prop := ∀ e ∈ P, e.ctr.isSome = true → 0 < e.inc

/-! ## `pending_sound` -/

theorem absRun_append (e : Eff) : ∀ (l : List Eff) (j : Nat) (A : AbsState),
    absRun (l ++ [e]) j A = absStep (absRun l j A) (j + l.length) e
  | [], j, A => rfl
  | x :: l, j, A => by
    simp only [List.cons_append, absRun, List.length_cons]
    rw [absRun_append e l (j + 1)]
    congr 1
    omega

theorem absAt_succ {P : List Eff} {k : Nat} {e : Eff} (h : P[k]? = some e) :
    absAt P (k + 1) = absStep (absAt P k) k e := by
  have hk : k < P.length := (List.getElem?_eq_some_iff.1 h).1
  have ht : P.take (k + 1) = P.take k ++ [e] := by
    rw [List.take_add_one, h]
    rfl
  rw [absAt, ht, absRun_append, absAt, List.length_take, Nat.min_eq_left (Nat.le_of_lt hk),
    Nat.zero_add]

theorem mem_le_sum {x : Nat} : ∀ {l : List Nat}, x ∈ l → x ≤ l.sum
  | _ :: l, .head _ => by simp only [List.sum_cons]; omega
  | y :: l, .tail _ h => by simp only [List.sum_cons]; have := mem_le_sum h; omega

theorem tokens_eq_zero {rs : List Req} {c : Ctr} (hinc : ∀ r ∈ rs, r.ctr.isSome = true → 0 < r.inc)
    (h : tokens rs c ≤ 0) : ∀ r ∈ rs, r.ctr ≠ some c := by
  intro r hr hc
  have hpos := hinc r hr (by rw [hc]; rfl)
  have hmem : r.inc ∈ (rs.filter (·.ctr == some c)).map (·.inc) :=
    List.mem_map.2 ⟨r, List.mem_filter.2 ⟨hr, by simp [hc]⟩, rfl⟩
  have := mem_le_sum hmem
  simp only [tokens] at h
  omega

theorem filter_map_fst (A : AbsState) (f : Req → Bool) :
    (A.filter fun a => f a.1).map (·.1) = (A.map (·.1)).filter f := by
  induction A with
  | nil => rfl
  | cons a A ih =>
    by_cases h : f a.1 = true
    · simp [h, ih]
    · simp [h, ih]

theorem map_fst_flag (A : AbsState) :
    (A.map fun a => if a.1.xc then (a.1, false) else a).map (·.1) = A.map (·.1) := by
  induction A with
  | nil => rfl
  | cons a A ih =>
    simp only [List.map_cons, ih]
    split <;> rfl

/-- The wait of an issued instruction keeps the relation. -/
theorem sim_wait {out : List Pend} {A : AbsState} {e : Eff} (hS : Sim out A)
    (hinc : ∀ p ∈ out, p.req.ctr.isSome = true → 0 < p.req.inc) (hen : e.Enabled out) :
    Sim out (absWait A e.wait) := by
  unfold Eff.Enabled at hen
  rcases hw : e.wait with _ | ⟨c, _ | n⟩ | ⟨_ | n⟩ | c
  · exact hS
  · rw [hw] at hen
    have hno := tokens_eq_zero (fun r hr => by
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hr
      exact hinc p hp) hen
    refine ⟨?_, fun p hp hc => ?_⟩
    · simp only [absWait]
      rw [filter_map_fst A (fun r => r.ctr != some c)]
      have : (out.map (·.req)).filter (fun r => r.ctr != some c) = out.map (·.req) :=
        List.filter_eq_self.2 fun r hr => by simp [hno r hr]
      rw [← this]
      exact hS.sub.filter _
    · simp only [absWait]
      exact List.mem_filter.2 ⟨hS.cap p hp hc, by simp [hno p.req (List.mem_map_of_mem hp)]⟩
  · exact hS
  · rw [hw] at hen
    have hall : ∀ p ∈ out, p.req.xc = true → p.cap = true := by
      intro p hp hx
      cases hc : p.cap
      · have : p ∈ out.filter fun p => p.req.xc && !p.cap :=
          List.mem_filter.2 ⟨hp, by simp [hx, hc]⟩
        have := List.length_pos_of_mem this
        simp only [uncapturedX] at hen
        omega
      · rfl
    refine ⟨?_, fun p hp hc => ?_⟩
    · simp only [absWait]
      rw [map_fst_flag]
      exact hS.sub
    · simp only [absWait]
      have hx : p.req.xc = false := by
        cases hxc : p.req.xc
        · rfl
        · rw [hall p hp hxc] at hc; cases hc
      exact List.mem_map.2 ⟨(p.req, true), hS.cap p hp hc, by simp [hx]⟩
  · exact hS
  · exact hS

/-- **`pending_sound`**: in every reachable state of a well-formed straight-line program, the
outstanding requests are a sublist of the abstract state before the next instruction, and an
uncaptured one is there marked "maybe not captured". -/
theorem pending_sound {P : List Eff} (hwf : WF P) {st : AsyncState} (h : Reach P st) :
    st.k ≤ P.length ∧ Sim st.out (absAt P st.k) ∧
      ∀ p ∈ st.out, p.req.ctr.isSome = true → 0 < p.req.inc := by
  induction h with
  | init => exact ⟨Nat.zero_le _, ⟨List.Sublist.slnil, fun _ h => (by cases h)⟩, fun _ h => (by cases h)⟩
  | @step s0 s1 _ hs ih =>
    obtain ⟨hk, hS, hinc⟩ := ih
    cases hs with
    | @issue _ e hend he hen =>
      have hkl : s0.k < P.length := (List.getElem?_eq_some_iff.1 he).1
      have heP : e ∈ P := List.mem_of_getElem? he
      refine ⟨hkl, ?_, ?_⟩
      · show Sim (e.issueOut s0.k s0.out) (absAt P (s0.k + 1))
        rw [absAt_succ he]
        have hW := sim_wait hS hinc hen
        refine ⟨?_, fun p hp hc => ?_⟩
        · simp only [Eff.issueOut, absStep, List.map_append]
          refine hW.sub.append ?_
          split <;> simp
        · simp only [Eff.issueOut, List.mem_append] at hp
          rcases hp with hp | hp
          · exact List.mem_append_left _ (hW.cap p hp hc)
          · split at hp
            · rename_i hr
              simp only [List.mem_singleton] at hp
              subst hp
              simp [absStep, hr]
            · cases hp
      · intro p hp hc
        simp only [Eff.issueOut, List.mem_append] at hp
        rcases hp with hp | hp
        · exact hinc p hp hc
        · split at hp
          · simp only [List.mem_singleton] at hp
            subst hp
            exact hwf e heP hc
          · cases hp
    | capture l₁ l₂ r =>
      refine ⟨hk, ⟨by simpa using hS.sub, fun p hp hc => ?_⟩, fun p hp hc => ?_⟩
      · simp only [List.mem_append, List.mem_cons] at hp
        rcases hp with hp | rfl | hp
        · exact hS.cap p (by simp [hp]) hc
        · cases hc
        · exact hS.cap p (by simp [hp]) hc
      · simp only [List.mem_append, List.mem_cons] at hp
        rcases hp with hp | rfl | hp
        · exact hinc p (by simp [hp]) hc
        · exact hinc ⟨r, false⟩ (by simp) hc
        · exact hinc p (by simp [hp]) hc
    | complete l₁ l₂ r =>
      refine ⟨hk, ⟨?_, fun p hp hc => ?_⟩, fun p hp hc => ?_⟩
      · refine List.Sublist.trans ?_ hS.sub
        simp only [List.map_append, List.map_cons]
        exact List.Sublist.append_left (List.sublist_cons_self _ _) _
      · simp only [List.mem_append] at hp
        rcases hp with hp | hp
        · exact hS.cap p (by simp [hp]) hc
        · exact hS.cap p (by simp [hp]) hc
      · simp only [List.mem_append] at hp
        rcases hp with hp | hp
        · exact hinc p (by simp [hp]) hc
        · exact hinc p (by simp [hp]) hc

/-- Every register that is not ready is a destination of an abstract request. -/
theorem notReady_sound {P : List Eff} (hwf : WF P) {st : AsyncState} (h : Reach P st) :
    ∀ r ∈ st.notReady, ∃ a ∈ absAt P st.k, r ∈ a.1.dst := by
  intro r hr
  obtain ⟨p, hp, hr⟩ := List.mem_flatMap.1 hr
  obtain ⟨a, ha, he⟩ := List.mem_map.1 ((pending_sound hwf h).2.1.sub.subset (List.mem_map_of_mem hp))
  exact ⟨a, ha, he ▸ hr⟩

theorem tokens_sublist {rs rs' : List Req} (h : rs.Sublist rs') (c : Ctr) :
    tokens rs c ≤ tokens rs' c := by
  induction h with
  | slnil => exact Nat.le_refl _
  | cons a _ ih =>
    by_cases hc : a.ctr = some c <;> simp [tokens, hc] at ih ⊢ <;> omega
  | cons_cons a _ ih =>
    by_cases hc : a.ctr = some c <;> simp [tokens, hc] at ih ⊢ <;> omega

/-- Every counter is at most its abstract bound. -/
theorem counter_sound {P : List Eff} (hwf : WF P) {st : AsyncState} (h : Reach P st) (c : Ctr) :
    st.counter c ≤ tokens ((absAt P st.k).map (·.1)) c :=
  tokens_sublist (pending_sound hwf h).2.1.sub c

/-! ## The checker -/

/-- The abstract request `a` is left alone by the wait of `e`: a non-zero threshold is only
accepted when `a` is not a request the wait would cover. -/
def waitOk (e : Eff) (a : Req × Bool) : Bool :=
  match e.wait with
  | some (.ctr c n) => n == 0 || a.1.ctr != some c
  | some (.x n) => n == 0 || !(a.1.xc && a.2)
  | _ => true

/-- `e` has no hazard with the abstract request `a`. -/
def okWith (e : Eff) (a : Req × Bool) : Bool :=
  !(e.rd.any (· ∈ a.1.dst)) &&
  !((e.wr ++ e.pw).any (· ∈ a.1.dst)) &&
  !(a.2 && (e.wr ++ e.pw).any (· ∈ a.1.src)) &&
  !(e.req && (e.mr || e.mw) && (a.1.mr || a.1.mw) && (e.mw || a.1.mw)) &&
  waitOk e a

/-- The wait of `e` is one the table covers. -/
def knownWait (e : Eff) : Bool :=
  match e.wait with
  | some (.unknown _) => false
  | _ => true

/-- The issue of `e` keeps its counter at or below the maximum. -/
def ctrOk (A : AbsState) (e : Eff) : Bool :=
  match e.ctr with
  | some c => !e.req || tokens (A.map (·.1)) c + e.inc ≤ c.max
  | none => true

/-- The issue of `e` keeps XCNT at or below the maximum. -/
def xOk (A : AbsState) (e : Eff) : Bool :=
  !(e.req && e.xc) || ((A.map (·.1)).filter (·.xc)).length + 1 ≤ xcntMax

/-- **The check of one instruction** against the abstract state before it. -/
def okAt (A : AbsState) (e : Eff) : Bool :=
  A.all (okWith e) && knownWait e && ctrOk A e && xOk A e

/-- The rule of a violation. -/
inductive Rule where
  | readPending
  | writePending
  | overwriteUncaptured
  | memConflict
  | waitNonZero
  | unknownWait
  | counterOverflow
  | xcntOverflow
  deriving DecidableEq, Repr

/-- A violation: the rule, the register (if any) and the index of the abstract request (if any). -/
structure Violation where
  rule : Rule
  reg : Option Reg := none
  against : Option Nat := none
  deriving DecidableEq, Repr

/-- The violations of `e` with the abstract request `a` (the report of `okWith`). -/
def violationsWith (e : Eff) (a : Req × Bool) : List Violation :=
  (e.rd.filter (· ∈ a.1.dst)).map (fun r => ⟨.readPending, some r, some a.1.pos⟩) ++
  ((e.wr ++ e.pw).filter (· ∈ a.1.dst)).map (fun r => ⟨.writePending, some r, some a.1.pos⟩) ++
  (if a.2 then ((e.wr ++ e.pw).filter (· ∈ a.1.src)).map
    (fun r => ⟨.overwriteUncaptured, some r, some a.1.pos⟩) else []) ++
  (if e.req && (e.mr || e.mw) && (a.1.mr || a.1.mw) && (e.mw || a.1.mw) then
    [⟨.memConflict, none, some a.1.pos⟩] else []) ++
  (if waitOk e a then [] else [⟨.waitNonZero, none, some a.1.pos⟩])

/-- The violations of `e` against the abstract state `A` (the report of `okAt`). -/
def violations (A : AbsState) (e : Eff) : List Violation :=
  A.flatMap (violationsWith e) ++
  (if knownWait e then [] else [⟨.unknownWait, none, none⟩]) ++
  (if ctrOk A e then [] else [⟨.counterOverflow, none, none⟩]) ++
  (if xOk A e then [] else [⟨.xcntOverflow, none, none⟩])

/-- The checker over the list from index `k`: `none` when every instruction passes, else the
index of the first that fails and its violations. -/
def checkFrom : List Eff → Nat → AbsState → Option (Nat × List Violation)
  | [], _, _ => none
  | e :: P, k, A =>
    if okAt A e then checkFrom P (k + 1) (absStep A k e) else some (k, violations A e)

/-- Every counted instruction increments its counter (`WF` as a Boolean). -/
def wfB (P : List Eff) : Bool := P.all fun e => e.ctr.isNone || decide (0 < e.inc)

/-- The program ends at its only `s_endpgm`. -/
def endShape (P : List Eff) : Bool :=
  match P.getLast? with
  | some e => e.isEnd && P.dropLast.all (fun e => !e.isEnd)
  | none => false

/-- **The checker**: well-formed, ends at its only `s_endpgm`, and every instruction passes. -/
def checkOk (P : List Eff) : Bool := wfB P && endShape P && (checkFrom P 0 []).isNone

/-! ## Soundness -/

/-- What the checker guarantees of one issue against the concrete outstanding requests. -/
structure SafeIssue (e : Eff) (out : List Pend) : Prop where
  /-- No read of a register that is not ready. -/
  rd : ∀ r ∈ e.rd, ∀ p ∈ out, r ∉ p.req.dst
  /-- No write of a register that is not ready. -/
  wr : ∀ r ∈ e.wr ++ e.pw, ∀ p ∈ out, r ∉ p.req.dst
  /-- No write of a source that an outstanding request has not captured. -/
  src : ∀ r ∈ e.wr ++ e.pw, ∀ p ∈ out, p.cap = false → r ∉ p.req.src
  /-- No memory access that conflicts with an outstanding one. -/
  mem : e.req = true → (e.mr || e.mw) = true → ∀ p ∈ out, (p.req.mr || p.req.mw) = true →
    (e.mw || p.req.mw) = false
  /-- A wait with a non-zero threshold has nothing outstanding to cover. -/
  waitCtr : ∀ c n, e.wait = some (.ctr c n) → n ≠ 0 → ∀ p ∈ out, p.req.ctr ≠ some c
  waitX : ∀ n, e.wait = some (.x n) → n ≠ 0 → ∀ p ∈ out, p.req.xc = true → p.cap = true
  /-- Every wait is one the table covers. -/
  known : ∀ c, e.wait ≠ some (.unknown c)
  /-- No counter passes its maximum. -/
  ctr : ∀ c, e.req = true → e.ctr = some c → tokens (out.map (·.req)) c + e.inc ≤ c.max
  x : e.req = true → e.xc = true → uncapturedX out + 1 ≤ xcntMax

/-- Every issue of every reachable state is safe. -/
def ScoreboardSafe (P : List Eff) : Prop :=
  ∀ st, Reach P st → st.ended = false → ∀ e, P[st.k]? = some e → SafeIssue e st.out

theorem wf_of_wfB {P : List Eff} (h : wfB P = true) : WF P := by
  intro e he hc
  have := List.all_eq_true.1 h e he
  simp only [Bool.or_eq_true, decide_eq_true_eq] at this
  rcases this with h' | h'
  · rw [Option.isNone_iff_eq_none] at h'
    rw [h'] at hc
    cases hc
  · exact h'

theorem checkFrom_none : ∀ (P : List Eff) (j : Nat) (A : AbsState), checkFrom P j A = none →
    ∀ k e, P[k]? = some e → okAt (absRun (P.take k) j A) e = true
  | [], _, _, _, k, e, he => by simp at he
  | x :: P, j, A, h, k, e, he => by
    simp only [checkFrom] at h
    split at h
    · rename_i hok
      cases k with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at he
        subst he
        exact hok
      | succ k =>
        simp only [List.getElem?_cons_succ] at he
        exact checkFrom_none P (j + 1) (absStep A j x) h k e he
    · cases h

theorem uncapturedX_le : ∀ out : List Pend, uncapturedX out ≤ ((out.map (·.req)).filter (·.xc)).length
  | [] => Nat.le_refl _
  | p :: out => by
    have ih := uncapturedX_le out
    simp only [uncapturedX] at ih ⊢
    cases hx : p.req.xc <;> cases hc : p.cap <;> simp [hx, hc] <;> omega

theorem okAt_safe {A : AbsState} {e : Eff} {out : List Pend} (hS : Sim out A)
    (h : okAt A e = true) : SafeIssue e out := by
  simp only [okAt, Bool.and_eq_true] at h
  obtain ⟨⟨⟨hall, hknown⟩, hctr⟩, hx⟩ := h
  have hw : ∀ p ∈ out, ∃ a ∈ A, a.1 = p.req ∧ okWith e a = true := by
    intro p hp
    obtain ⟨a, ha, he⟩ := List.mem_map.1 (hS.sub.subset (List.mem_map_of_mem hp))
    exact ⟨a, ha, he, List.all_eq_true.1 hall a ha⟩
  have hwc : ∀ p ∈ out, p.cap = false → okWith e (p.req, true) = true :=
    fun p hp hc => List.all_eq_true.1 hall _ (hS.cap p hp hc)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro r hr p hp hd
    obtain ⟨a, -, ha, hok⟩ := hw p hp
    rw [← ha] at hd
    simp only [okWith, Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false] at hok
    exact absurd (decide_eq_true hd) (by simpa using hok.1.1.1.1 r hr)
  · intro r hr p hp hd
    obtain ⟨a, -, ha, hok⟩ := hw p hp
    rw [← ha] at hd
    simp only [okWith, Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false] at hok
    exact absurd (decide_eq_true hd) (by simpa using hok.1.1.1.2 r hr)
  · intro r hr p hp hc hd
    have hok := hwc p hp hc
    simp only [okWith, Bool.and_eq_true, Bool.not_eq_true'] at hok
    have h3 := hok.1.1.2
    simp only [Bool.true_and, List.any_eq_false] at h3
    exact absurd (decide_eq_true hd) (by simpa using h3 r hr)
  · intro hreq hm p hp hpm
    obtain ⟨a, -, ha, hok⟩ := hw p hp
    rw [← ha] at hpm ⊢
    simp only [okWith, Bool.and_eq_true, Bool.not_eq_true'] at hok
    have h4 := hok.1.2
    rw [hreq, hm, hpm] at h4
    simpa using h4
  · intro c n hwt hn p hp hc
    obtain ⟨a, -, ha, hok⟩ := hw p hp
    rw [← ha] at hc
    simp only [okWith, Bool.and_eq_true] at hok
    have h5 := hok.2
    simp only [waitOk, hwt] at h5
    simp [hn, hc] at h5
  · intro n hwt hn p hp hxc
    cases hc : p.cap
    · have hok := hwc p hp hc
      simp only [okWith, Bool.and_eq_true] at hok
      have h5 := hok.2
      simp only [waitOk, hwt] at h5
      simp [hn, hxc] at h5
    · rfl
  · intro c hc
    simp only [knownWait, hc] at hknown
    cases hknown
  · intro c hreq hc
    simp only [ctrOk, hc, hreq, Bool.not_true, Bool.false_or, decide_eq_true_eq] at hctr
    exact Nat.le_trans (Nat.add_le_add_right (tokens_sublist hS.sub c) _) hctr
  · intro hreq hxc
    simp only [xOk, hreq, hxc, Bool.and_self, Bool.not_true, Bool.false_or,
      decide_eq_true_eq] at hx
    refine Nat.le_trans (Nat.add_le_add_right ?_ 1) hx
    exact Nat.le_trans (uncapturedX_le out) (hS.sub.filter _).length_le

/-- **`check_sound`**: a program the checker accepts is scoreboard-safe: in every reachable
state of the asynchronous model, the next issue reads and writes no register that is not ready,
writes no source that is not captured, makes no conflicting memory access, waits with a non-zero
threshold only on nothing, makes no unknown wait and keeps every counter at or below its
maximum. -/
theorem check_sound {P : List Eff} (h : checkOk P = true) : ScoreboardSafe P := by
  simp only [checkOk, Bool.and_eq_true, Option.isNone_iff_eq_none] at h
  obtain ⟨⟨hwf, -⟩, hc⟩ := h
  intro st hr _ e he
  obtain ⟨-, hS, -⟩ := pending_sound (wf_of_wfB hwf) hr
  exact okAt_safe hS (checkFrom_none P 0 [] hc st.k e he)

/-- A program the checker accepts ends at its only `s_endpgm`. -/
theorem check_end {P : List Eff} (h : checkOk P = true) : endShape P = true := by
  simp only [checkOk, Bool.and_eq_true] at h
  exact h.1.2

/-! ## The text -/

/-- The verdict on a text. -/
inductive Verdict where
  /-- The checker accepts the text. -/
  | ok
  /-- The instruction at word `word` fails with these violations (`against`: the word offset of
  the issuing instruction of the request). -/
  | reject (word : Nat) (vs : List Violation)
  /-- UNKNOWN: the text is outside what the checker covers (`word`: where). -/
  | notCovered (word : Nat) (why : String)
  deriving DecidableEq, Repr

/-- The effects of a decoded text, or where a class has no evidenced row. -/
def effects : List DI → Except Gap (List Eff)
  | [] => .ok []
  | d :: ds =>
    match effOf d with
    | none => .error (d.k, s!"class {d.cls}: no evidenced row of the timing table")
    | some e => (effects ds).map (e :: ·)

/-- The word offset of the instruction at index `i`. -/
def wordAt (ds : List DI) (i : Nat) : Nat := ((ds[i]?).map (·.k)).getD 0

/-- **The verdict on a text**. -/
def timing (text : Array (BitVec 32)) : Verdict :=
  match decodeText text with
  | .error (k, why) => .notCovered k why
  | .ok ds =>
    match effects ds with
    | .error (k, why) => .notCovered k why
    | .ok P =>
      if !wfB P then .notCovered 0 "an increment of 0"
      else if !endShape P then .notCovered 0 "the text does not end at its only s_endpgm"
      else
        match checkFrom P 0 [] with
        | none => .ok
        | some (i, vs) =>
          .reject (wordAt ds i) (vs.map fun v => { v with against := v.against.map (wordAt ds) })

/-- The checker's Boolean on a text. -/
def timingOk (text : Array (BitVec 32)) : Bool := timing text == .ok

/-- **A text the checker accepts** decodes to a list whose effects are scoreboard-safe and end at
the only `s_endpgm`. -/
theorem timing_sound {text : Array (BitVec 32)} (h : timingOk text = true) :
    ∃ ds P, decodeText text = .ok ds ∧ effects ds = .ok P ∧ checkOk P = true ∧
      ScoreboardSafe P := by
  simp only [timingOk, beq_iff_eq] at h
  cases hd : decodeText text with
  | error g =>
    obtain ⟨k, why⟩ := g
    simp [timing, hd] at h
  | ok ds =>
    cases hP : effects ds with
    | error g =>
      obtain ⟨k, why⟩ := g
      simp [timing, hd, hP] at h
    | ok P =>
      have hok : checkOk P = true := by
        rcases hc : checkFrom P 0 [] with _ | ⟨i, vs⟩ <;> cases hw : wfB P <;>
          cases he : endShape P <;> simp_all [timing, checkOk]
      exact ⟨ds, P, rfl, hP, hok, check_sound hok⟩

/-! ## Reports -/

/-- A register as text. -/
def Reg.render : Reg → String
  | .s k => s!"s{k}"
  | .v r => s!"v{r}"
  | .exec => "exec"
  | .mode => "mode"
  | .scc => "scc"

/-- A rule as text. -/
def Rule.render : Rule → String
  | .readPending => "readPending"
  | .writePending => "writePending"
  | .overwriteUncaptured => "overwriteUncaptured"
  | .memConflict => "memConflict"
  | .waitNonZero => "waitNonZero"
  | .unknownWait => "unknownWait"
  | .counterOverflow => "counterOverflow"
  | .xcntOverflow => "xcntOverflow"

/-- An address as text. -/
def hexAddr (a : Nat) : String := "0x" ++ String.ofList (Nat.toDigits 16 a)

/-- A violation as text, the text at `entry`: `rule[:register][@address of the request]`. -/
def Violation.render (entry : Nat) (v : Violation) : String :=
  v.rule.render ++ (match v.reg with | some r => ":" ++ r.render | none => "") ++
    (match v.against with | some w => "@" ++ hexAddr (entry + 4 * w) | none => "")

/-- The verdict as one line, the text at `entry` (`scripts/test_timing.sh`). -/
def Verdict.render (entry : Nat) : Verdict → String
  | .ok => "ok"
  | .reject w vs => "reject " ++ hexAddr (entry + 4 * w) ++ " " ++
      " ".intercalate (vs.map (Violation.render entry))
  | .notCovered w why => "notCovered " ++ hexAddr (entry + 4 * w) ++ " " ++ why

end RjLLVM.Timing
