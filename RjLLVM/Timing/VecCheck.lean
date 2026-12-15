-- SPDX-License-Identifier: MIT
import RjLLVM.Timing.Check

/-!
# The static scoreboard for the vector classes: in-order VMEM completion

`RjLLVM.Timing.Check` lets the outstanding requests complete in any order (assumption A-ASYNC).
So it accepts a wait with a non-zero threshold only when no request of its counter can be
outstanding (`waitNonZero`), and it rejects two outstanding stores (`memConflict`). The kernels
of the vector class (sub-dword loads, `v_pk_max_i16`, `v_cvt_*`, two stores) wait with
`s_wait_loadcnt N`, `N > 0`, and end with two stores. This module checks them in a model with
the completion order of the table's `order` column (`Order.inOrder`):

* a request of a row with `order = .inOrder` (the global loads on LOADcnt, the global stores on
  STOREcnt, completion class `.vmem` of lean-rj-isa's issue metadata: `table_inOrder_meta`)
  completes only when no older outstanding request of its class (in order, same counter)
  remains (`VStep.complete`). This is rule R-ORDER of lean-rj-isa's asynchronous mode
  (`RjIsa/Machine/AsyncMode.lean:188-191, 240-243, 299-301`, cited to rocjitsu), stated by
  LLVM's gfx125x memory model (`llvm/docs/AMDGPUUsage.md:14425-14426`);
* every other request completes in any order (as in `Check`).

## The decoder (`vDecodeText`)

The classes of `vecClasses` (`global_load_u8/u16/b32`, `global_store_b16/b32/b96/b128` in SADDR
mode with or without `scale_offset` and with any offset field, `v_pk_max_i16`,
`v_cvt_f32_ubyte0..3`, `v_cvt_u32_u16` with a `.l` source) take their registers from the decoded
fields here (`vecRegs`): a store reads all its data VGPRs (`v[DATA .. DATA+n-1]`), a load writes
its whole destination VGPR. Every other class goes through `classifyX` and `effOf` of
`RjLLVM.Timing.DecodeEffects`, unchanged. The timing columns come from the table row
(`vEffRow`); a class without an evidenced row, or an operand outside the supported set, gives
UNKNOWN (`notCovered`).

## The abstract state and the checker

As in `Check`, with two changes:

* `s_wait_<c> N`, `N > 0`: when every abstract request of counter `c` is in order, the request
  `a` stays only if the tokens of the requests of `c` issued at or after `a` are at most `N`
  (`vAbsWait`); the older ones have completed. When a request of `c` is not in order, nothing is
  removed and the checker reports `waitNonZero` against it;
* two stores of one in-order class do not conflict (`vMemClash`): their bytes become visible in
  issue order (R-ORDER; consecutive stores to one address are processed in program order,
  `AMDGPUUsage.md:14436-14438`).

`vcheck_sound`: `vCheckOk P = true → VScoreboardSafe P`: every issue of every reachable state of
the ordered model `VStep` meets `VSafeIssue`. The invariant (`vpending_sound`) adds to the one of
`check_sound` that the outstanding requests of one in-order class are closed upwards: an
outstanding request has every younger abstract request of its class outstanding too.

A passing check upgrades no certificate. Level 2 (checked-async) does not cover these classes
(`docs/timing.md`).
-/

set_option maxRecDepth 100000

namespace RjLLVM.Timing

open RjIsa RjIsa.Exec

/-! ## The decoder of the vector classes -/

/-- The classes whose registers `vecRegs` takes from the decoded fields. -/
def vecClasses : List Nat :=
  [1535, 1537, 1539, 1544, 1545, 1547, 1548, 307, 308, 309, 310, 382, 1168]

/-- The registers of a VALU source operand: a VGPR (32 bits, or the low half `.l` of `v0`-`v127`
of a 16-bit source), an SGPR `s0`-`s105` of at most 32 bits, an inline constant or a literal;
`none` otherwise (VCC, EXEC, M0, DPP, a 64-bit operand, a high half). -/
def vSrcRegs (o : Operand.Cdna5.Opnd) : Option (List Reg) :=
  match Operand.Cdna5.staticVgprOffset o.type o.ev with
  | some r =>
    if o.size = 32 then some [.v r]
    else if o.size = 16 ∧ r < 128 ∧ o.byteMask = 3 then some [.v r]
    else none
  | none =>
    if o.size > 32 then none
    else if o.type.isImmediate then some []
    else if o.ev < sgprTop then some [.s o.ev]
    else if (128 ≤ o.ev ∧ o.ev ≤ 208) ∨ (240 ≤ o.ev ∧ o.ev ≤ 248) ∨ o.ev = 255 then some []
    else none

/-- The VGPR of a 32-bit VGPR destination. -/
def vDstReg (o : Operand.Cdna5.Opnd) : Option Nat :=
  if o.type = .vgpr ∧ o.size = 32 then Operand.Cdna5.staticVgprOffset o.type o.ev else none

/-- The VGPRs `v[R .. R+n-1]`. -/
def vregs (R n : Nat) : List Reg := (List.range n).map fun i => .v (R + i)

/-- The registers (read, written) of an instruction of `vecClasses` of `n` words; `none`
outside the supported forms. A global access needs SADDR mode (`s[SADDR:SADDR+1]` below
`sgprTop`, so not `NULL`): it reads one VGPR offset. -/
def vecRegs (d : Decode.Cdna5.DecodedInst) (n : Nat) : Option (List Reg × List Reg) :=
  let i := Step.Cdna5.instOfDecoded d
  let F := Mem.Cdna5.Flat.Fields.ofWords d.words
  let mem (data wr : List Reg) : Option (List Reg × List Reg) :=
    if n = 3 ∧ F.saddr + 1 < sgprTop then
      some ([.exec, .s F.saddr, .s (F.saddr + 1), .v F.vaddr] ++ data ++ [.mode], wr)
    else none
  match d.cls with
  | 1535 | 1537 | 1539 => mem [] [.v F.vdst]
  | 1544 | 1545 => mem [.v F.vsrc] []
  | 1547 => mem (vregs F.vsrc 3) []
  | 1548 => mem (vregs F.vsrc 4) []
  | 307 | 308 | 309 | 310 | 382 => do
    let D ← vDstReg (Cdna5.opnd i.dsts 0)
    let a ← vSrcRegs (Cdna5.opnd i.srcs 0)
    some (.exec :: a ++ [.mode], [.v D])
  | 1168 => do
    let D ← vDstReg (Cdna5.opnd i.dsts 0)
    let a ← vSrcRegs (Cdna5.opnd i.srcs 0)
    let b ← vSrcRegs (Cdna5.opnd i.srcs 1)
    some (.exec :: a ++ b ++ [.mode], [.v D])
  | _ => none

/-- The effect summary with the completion order of the row. -/
structure VEff where
  e : Eff
  /-- The request completes in issue order within its class (`Order.inOrder`). -/
  ord : Bool
  deriving DecidableEq, Repr

/-- The in-order flag of a class's row. -/
def ordOf (cls : Nat) : Bool := (rowOf cls).any (·.order == .inOrder)

/-- The effect of an instruction of class `cls` with SOPP immediate `imm` and the registers
`rw`: the timing columns of the evidenced row (as `effOf`). -/
def vEffRow (cls imm : Nat) (rw : List Reg × List Reg) : Option VEff :=
  match rowOf cls with
  | none => none
  | some row =>
    if row.evidenced then
      let async := row.writeback == .completion
      some ⟨{ rd := rw.1
              wr := if async then [] else rw.2
              pw := if async then rw.2 else []
              req := row.capture != .none
              ctr := row.counter.map (·.1)
              inc := (row.counter.map (·.2)).getD 0
              xc := row.capture == .xcnt
              mr := row.mem == .read
              mw := row.mem == .write
              wait := row.wait.map (WaitSpec.on imm)
              isEnd := row.ends }, row.order == .inOrder⟩
    else none

/-- The effect of the decoded instruction `d` of `n` words at word `k`. -/
def vEffOf (d : Decode.Cdna5.DecodedInst) (k n : Nat) : Except Gap VEff :=
  let imm := (d.words.getD 0 0).toNat % 65536
  if d.cls ∈ vecClasses then
    match vecRegs d n with
    | none => .error (k, s!"class {d.cls} ({d.mnemonic}): an operand outside the supported set")
    | some rw =>
      match vEffRow d.cls imm rw with
      | none => .error (k, s!"class {d.cls}: no evidenced row of the timing table")
      | some v => .ok v
  else
    match classifyX d n with
    | none => .error (k, s!"class {d.cls} ({d.mnemonic}) is not in the supported set")
    | some op =>
      match effOf ⟨k, d.cls, n, imm, op⟩ with
      | none => .error (k, s!"class {d.cls}: no evidenced row of the timing table")
      | some e => .ok ⟨e, ordOf d.cls⟩

/-- Decode from word `k`: the word offset and effect of each instruction. -/
def vDecodeFrom (text : Array (BitVec 32)) : Nat → Nat → Except Gap (List (Nat × VEff))
  | 0, k => .error (k, "out of fuel")
  | fuel + 1, k =>
    if k = text.size then .ok []
    else if text.size < k then .error (k, "an instruction runs past the text")
    else
      match Decode.Cdna5.decodeWindow Decode.Cdna5.gfx1250Features (text.extract k text.size) with
      | .ok (d, n) =>
        if n = 0 then .error (k, "an empty instruction")
        else do
          let v ← vEffOf d k n
          let P ← vDecodeFrom text fuel (k + n)
          pure ((k, v) :: P)
      | .error e => .error (k, s!"decode failure: {e}")

/-- The text as a list of (word offset, effect). -/
def vDecodeText (text : Array (BitVec 32)) : Except Gap (List (Nat × VEff)) :=
  vDecodeFrom text (text.size + 1) 0

/-! ## Requests and the ordered asynchronous state -/

/-- An issued memory request. -/
structure VReq where
  pos : Nat
  ctr : Option Ctr
  inc : Nat
  xc : Bool
  ord : Bool
  dst : List Reg
  src : List Reg
  mr : Bool
  mw : Bool
  deriving DecidableEq, Repr

/-- The request of an instruction issued at index `k`. -/
def VEff.mkReq (v : VEff) (k : Nat) : VReq :=
  ⟨k, v.e.ctr, v.e.inc, v.e.xc, v.ord, v.e.pw, v.e.rd, v.e.mr, v.e.mw⟩

/-- Two requests of one in-order class: both in order, on one counter. -/
def VReq.same (a b : VReq) : Bool := a.ord && b.ord && a.ctr.isSome && a.ctr == b.ctr

/-- An outstanding request and whether its sources are captured. -/
structure VPend where
  req : VReq
  cap : Bool
  deriving DecidableEq, Repr

/-- The state of the ordered model. -/
structure VAState where
  k : Nat
  out : List VPend
  ended : Bool
  deriving DecidableEq, Repr

/-- The tokens of counter `c` that the requests hold. -/
def vtokens : List VReq → Ctr → Nat
  | [], _ => 0
  | r :: rs, c => (if r.ctr = some c then r.inc else 0) + vtokens rs c

/-- The number of XCNT-counted requests whose sources are not captured. -/
def vuncapX : List VPend → Nat
  | [] => 0
  | p :: out => (if p.req.xc = true ∧ p.cap = false then 1 else 0) + vuncapX out

/-- The instruction can issue: its wait is satisfied. -/
def VEff.Enabled (v : VEff) (out : List VPend) : Prop :=
  match v.e.wait with
  | some (.ctr c n) => vtokens (out.map (·.req)) c ≤ n
  | some (.x n) => vuncapX out ≤ n
  | _ => True

/-- The outstanding requests after the issue of `v` at index `k`. -/
def VEff.issueOut (v : VEff) (k : Nat) (out : List VPend) : List VPend :=
  out ++ (if v.e.req then [⟨v.mkReq k, false⟩] else [])

/-- One step of the ordered model: as `AStep`, but a request completes only when no older
outstanding request of its in-order class remains (R-ORDER). -/
inductive VStep (P : List VEff) : VAState → VAState → Prop
  | issue {st : VAState} {v : VEff} : st.ended = false → P[st.k]? = some v → v.Enabled st.out →
      VStep P st ⟨st.k + 1, v.issueOut st.k st.out, v.e.isEnd⟩
  | capture {k : Nat} {ended : Bool} (l₁ l₂ : List VPend) (r : VReq) :
      VStep P ⟨k, l₁ ++ ⟨r, false⟩ :: l₂, ended⟩ ⟨k, l₁ ++ ⟨r, true⟩ :: l₂, ended⟩
  | complete {k : Nat} {ended : Bool} (l₁ l₂ : List VPend) (r : VReq) :
      (∀ q ∈ l₁, q.req.same r = false) →
      VStep P ⟨k, l₁ ++ ⟨r, true⟩ :: l₂, ended⟩ ⟨k, l₁ ++ l₂, ended⟩

/-- The states the ordered model reaches. -/
inductive VReach (P : List VEff) : VAState → Prop
  | init : VReach P ⟨0, [], false⟩
  | step {st st' : VAState} : VReach P st → VStep P st st' → VReach P st'

/-! ## The abstract state -/

/-- The requests that may be outstanding, each with "its sources may not be captured". -/
abbrev VAbs := List (VReq × Bool)

/-- Every abstract request of counter `c` is in order. -/
def allOrd (A : VAbs) (c : Ctr) : Bool := A.all fun a => a.1.ctr != some c || a.1.ord

/-- The tokens of counter `c` of the abstract requests issued at or after index `p`. -/
def sufTok (A : VAbs) (c : Ctr) (p : Nat) : Nat :=
  vtokens ((A.map (·.1)).filter fun b => decide (p ≤ b.pos)) c

/-- The request `b` stays after the wait `s_wait_<c> n` on `A`. -/
def keepC (A : VAbs) (c : Ctr) (n : Nat) (b : VReq) : Bool :=
  b.ctr != some c || (n != 0 && (!allOrd A c || decide (sufTok A c b.pos ≤ n)))

/-- The abstract effect of a wait. -/
def vAbsWait (A : VAbs) : Option WaitK → VAbs
  | some (.ctr c n) => A.filter fun a => keepC A c n a.1
  | some (.x 0) => A.map fun a => if a.1.xc then (a.1, false) else a
  | _ => A

/-- The abstract transfer of `v` at index `k`. -/
def vAbsStep (A : VAbs) (k : Nat) (v : VEff) : VAbs :=
  vAbsWait A v.e.wait ++ (if v.e.req then [(v.mkReq k, true)] else [])

/-- The abstract transfer over a list, from index `k`. -/
def vAbsRun : List VEff → Nat → VAbs → VAbs
  | [], _, A => A
  | v :: P, k, A => vAbsRun P (k + 1) (vAbsStep A k v)

/-- The abstract state before the instruction at index `k`. -/
def vAbsAt (P : List VEff) (k : Nat) : VAbs := vAbsRun (P.take k) 0 []

/-! ## The checker -/

/-- A wait with a non-zero threshold covers only in-order requests of its counter. -/
def vWaitOk (v : VEff) (a : VReq × Bool) : Bool :=
  match v.e.wait with
  | some (.ctr c n) => n == 0 || a.1.ctr != some c || a.1.ord
  | some (.x n) => n == 0 || !(a.1.xc && a.2)
  | _ => true

/-- `v` is a request of the in-order class of `a`. -/
def vSameE (v : VEff) (a : VReq) : Bool := v.ord && a.ord && v.e.ctr.isSome && v.e.ctr == a.ctr

/-- `v` and `a` access memory and one writes, unless both are stores of one in-order class. -/
def vMemClash (v : VEff) (a : VReq) : Bool :=
  v.e.req && (v.e.mr || v.e.mw) && (a.mr || a.mw) && (v.e.mw || a.mw) &&
    !(v.e.mw && a.mw && vSameE v a)

/-- `v` has no hazard with the abstract request `a`. -/
def vOkWith (v : VEff) (a : VReq × Bool) : Bool :=
  !(v.e.rd.any (· ∈ a.1.dst)) &&
  !((v.e.wr ++ v.e.pw).any (· ∈ a.1.dst)) &&
  !(a.2 && (v.e.wr ++ v.e.pw).any (· ∈ a.1.src)) &&
  !(vMemClash v a.1) &&
  vWaitOk v a

/-- The issue of `v` keeps its counter at or below the maximum. -/
def vCtrOk (A : VAbs) (v : VEff) : Bool :=
  match v.e.ctr with
  | some c => !v.e.req || vtokens (A.map (·.1)) c + v.e.inc ≤ c.max
  | none => true

/-- The issue of `v` keeps XCNT at or below the maximum. -/
def vXOk (A : VAbs) (v : VEff) : Bool :=
  !(v.e.req && v.e.xc) || ((A.map (·.1)).filter (·.xc)).length + 1 ≤ xcntMax

/-- **The check of one instruction** against the abstract state before it. -/
def vOkAt (A : VAbs) (v : VEff) : Bool :=
  A.all (vOkWith v) && knownWait v.e && vCtrOk A v && vXOk A v

/-- The violations of `v` with `a` (the report of `vOkWith`). -/
def vViolationsWith (v : VEff) (a : VReq × Bool) : List Violation :=
  (v.e.rd.filter (· ∈ a.1.dst)).map (fun r => ⟨.readPending, some r, some a.1.pos⟩) ++
  ((v.e.wr ++ v.e.pw).filter (· ∈ a.1.dst)).map (fun r => ⟨.writePending, some r, some a.1.pos⟩) ++
  (if a.2 then ((v.e.wr ++ v.e.pw).filter (· ∈ a.1.src)).map
    (fun r => ⟨.overwriteUncaptured, some r, some a.1.pos⟩) else []) ++
  (if vMemClash v a.1 then [⟨.memConflict, none, some a.1.pos⟩] else []) ++
  (if vWaitOk v a then [] else [⟨.waitNonZero, none, some a.1.pos⟩])

/-- The violations of `v` against `A` (the report of `vOkAt`). -/
def vViolations (A : VAbs) (v : VEff) : List Violation :=
  A.flatMap (vViolationsWith v) ++
  (if knownWait v.e then [] else [⟨.unknownWait, none, none⟩]) ++
  (if vCtrOk A v then [] else [⟨.counterOverflow, none, none⟩]) ++
  (if vXOk A v then [] else [⟨.xcntOverflow, none, none⟩])

/-- The checker over the list from index `k`. -/
def vCheckFrom : List VEff → Nat → VAbs → Option (Nat × List Violation)
  | [], _, _ => none
  | v :: P, k, A =>
    if vOkAt A v then vCheckFrom P (k + 1) (vAbsStep A k v) else some (k, vViolations A v)

/-- Every counted instruction increments its counter. -/
def vWfB (P : List VEff) : Bool := P.all fun v => v.e.ctr.isNone || decide (0 < v.e.inc)

/-- The program ends at its only `s_endpgm`. -/
def vEndShape (P : List VEff) : Bool :=
  match P.getLast? with
  | some v => v.e.isEnd && P.dropLast.all (fun v => !v.e.isEnd)
  | none => false

/-- **The checker**. -/
def vCheckOk (P : List VEff) : Bool := vWfB P && vEndShape P && (vCheckFrom P 0 []).isNone

/-! ## Soundness -/

/-- What the checker guarantees of one issue against the outstanding requests. -/
structure VSafeIssue (v : VEff) (out : List VPend) : Prop where
  /-- No read of a register that is not ready. -/
  rd : ∀ r ∈ v.e.rd, ∀ p ∈ out, r ∉ p.req.dst
  /-- No write of a register that is not ready. -/
  wr : ∀ r ∈ v.e.wr ++ v.e.pw, ∀ p ∈ out, r ∉ p.req.dst
  /-- No write of a source that an outstanding request has not captured. -/
  src : ∀ r ∈ v.e.wr ++ v.e.pw, ∀ p ∈ out, p.cap = false → r ∉ p.req.src
  /-- No memory access that conflicts with an outstanding one; two stores of one in-order class
  do not conflict (their bytes become visible in issue order). -/
  mem : v.e.req = true → (v.e.mr || v.e.mw) = true → ∀ p ∈ out, (p.req.mr || p.req.mw) = true →
    (v.e.mw || p.req.mw) = false ∨ (v.e.mw = true ∧ p.req.mw = true ∧ vSameE v p.req = true)
  /-- A wait with a non-zero threshold has only in-order requests of its counter outstanding. -/
  waitCtr : ∀ c n, v.e.wait = some (.ctr c n) → n ≠ 0 → ∀ p ∈ out, p.req.ctr = some c →
    p.req.ord = true
  waitX : ∀ n, v.e.wait = some (.x n) → n ≠ 0 → ∀ p ∈ out, p.req.xc = true → p.cap = true
  /-- Every wait is one the table covers. -/
  known : ∀ c, v.e.wait ≠ some (.unknown c)
  /-- No counter passes its maximum. -/
  ctr : ∀ c, v.e.req = true → v.e.ctr = some c → vtokens (out.map (·.req)) c + v.e.inc ≤ c.max
  x : v.e.req = true → v.e.xc = true → vuncapX out + 1 ≤ xcntMax

/-- Every issue of every reachable state of the ordered model is safe. -/
def VScoreboardSafe (P : List VEff) : Prop :=
  ∀ st, VReach P st → st.ended = false → ∀ v, P[st.k]? = some v → VSafeIssue v st.out

/-! ### Lemmas on token counts -/

theorem vtokens_append (l₁ l₂ : List VReq) (c : Ctr) :
    vtokens (l₁ ++ l₂) c = vtokens l₁ c + vtokens l₂ c := by
  induction l₁ with
  | nil => simp [vtokens]
  | cons r l ih => simp only [List.cons_append, vtokens, ih]; omega

theorem vtokens_sublist {rs rs' : List VReq} (h : rs.Sublist rs') (c : Ctr) :
    vtokens rs c ≤ vtokens rs' c := by
  induction h with
  | slnil => exact Nat.le_refl _
  | cons a _ ih => simp only [vtokens]; omega
  | cons_cons a _ ih => simp only [vtokens]; omega

theorem vtokens_erase {c : Ctr} {a : VReq} (ha : a.ctr = some c) :
    ∀ {M : List VReq}, a ∈ M → vtokens M c = a.inc + vtokens (M.erase a) c
  | b :: M, h => by
    by_cases hb : b = a
    · subst hb
      simp [vtokens, ha]
    · have hm : a ∈ M := by
        rcases List.mem_cons.1 h with h | h
        · exact absurd h.symm hb
        · exact h
      have hne : (b == a) = false := by simpa using hb
      rw [List.erase_cons]
      simp only [hne, Bool.false_eq_true, ↓reduceIte, vtokens]
      rw [vtokens_erase ha hm]
      omega

/-- A duplicate-free list whose requests of counter `c` are all in `M` holds at most the tokens
of `M`. -/
theorem vtokens_le_of_sub (c : Ctr) :
    ∀ (L M : List VReq), L.Nodup → (∀ b ∈ L, b.ctr = some c → b ∈ M) →
      vtokens L c ≤ vtokens M c
  | [], _, _, _ => Nat.zero_le _
  | a :: L, M, hn, h => by
    have hn' := List.nodup_cons.1 hn
    by_cases ha : a.ctr = some c
    · have haM := h a List.mem_cons_self ha
      rw [vtokens_erase ha haM]
      simp only [vtokens, ha, ↓reduceIte]
      have := vtokens_le_of_sub c L (M.erase a) hn'.2 fun b hb hc =>
        (List.mem_erase_of_ne (fun he => hn'.1 (by rw [← he]; exact hb))).2 (h b (List.mem_cons_of_mem _ hb) hc)
      omega
    · simp only [vtokens, ha, ↓reduceIte, Nat.zero_add]
      exact vtokens_le_of_sub c L M hn'.2 fun b hb hc => h b (List.mem_cons_of_mem _ hb) hc

theorem vtokens_eq_zero {rs : List VReq} {c : Ctr} (hinc : ∀ r ∈ rs, r.ctr.isSome = true → 0 < r.inc)
    (h : vtokens rs c ≤ 0) : ∀ r ∈ rs, r.ctr ≠ some c := by
  induction rs with
  | nil => intro r hr; cases hr
  | cons a rs ih =>
    intro r hr hc
    simp only [vtokens] at h
    rcases List.mem_cons.1 hr with rfl | hr
    · have := hinc r List.mem_cons_self (by rw [hc]; rfl)
      simp [hc] at h
      omega
    · exact ih (fun r hr => hinc r (List.mem_cons_of_mem _ hr)) (by omega) r hr hc

theorem vuncapX_le : ∀ out : List VPend, vuncapX out ≤ ((out.map (·.req)).filter (·.xc)).length
  | [] => Nat.le_refl _
  | p :: out => by
    have ih := vuncapX_le out
    simp only [vuncapX, List.map_cons, List.filter_cons]
    cases hx : p.req.xc <;> cases hc : p.cap <;> simp <;> omega

theorem vuncapX_pos {out : List VPend} {p : VPend} (hp : p ∈ out) (hx : p.req.xc = true)
    (hc : p.cap = false) : 0 < vuncapX out := by
  induction out with
  | nil => cases hp
  | cons q out ih =>
    simp only [vuncapX]
    rcases List.mem_cons.1 hp with rfl | hp
    · simp only [hx, hc, and_self, ↓reduceIte]; omega
    · have := ih hp; omega

/-! ### The order of the abstract state -/

/-- The abstract requests are in strictly increasing issue index, all below `k`. -/
def Ordered (A : VAbs) (k : Nat) : Prop :=
  (A.map (·.1)).Pairwise (fun a b => a.pos < b.pos) ∧ ∀ a ∈ A, a.1.pos < k

theorem keep_map_fst (A : VAbs) (f : VReq → Bool) :
    (A.filter fun a => f a.1).map (·.1) = (A.map (·.1)).filter f := by
  induction A with
  | nil => rfl
  | cons a A ih =>
    by_cases h : f a.1 = true
    · simp [h, ih]
    · simp [h, ih]

theorem flag_map_fst (A : VAbs) :
    (A.map fun a => if a.1.xc then (a.1, false) else a).map (·.1) = A.map (·.1) := by
  induction A with
  | nil => rfl
  | cons a A ih =>
    simp only [List.map_cons, ih]
    split <;> rfl

/-- The wait keeps a sublist of the abstract requests. -/
theorem vAbsWait_sub (A : VAbs) (w : Option WaitK) :
    ((vAbsWait A w).map (·.1)).Sublist (A.map (·.1)) := by
  rcases w with _ | ⟨c, n⟩ | ⟨_ | n⟩ | c
  · exact List.Sublist.refl _
  · simp only [vAbsWait]
    rw [keep_map_fst A (keepC A c n)]
    exact List.filter_sublist
  · simp only [vAbsWait]
    rw [flag_map_fst]
    exact List.Sublist.refl _
  · exact List.Sublist.refl _
  · exact List.Sublist.refl _

theorem vAbsWait_mem {A : VAbs} {w : Option WaitK} {b : VReq}
    (h : b ∈ (vAbsWait A w).map (·.1)) : b ∈ A.map (·.1) :=
  (vAbsWait_sub A w).subset h

theorem ordered_step {A : VAbs} {k : Nat} (h : Ordered A k) (v : VEff) :
    Ordered (vAbsStep A k v) (k + 1) := by
  have hW : Ordered (vAbsWait A v.e.wait) k :=
    ⟨h.1.sublist (vAbsWait_sub A v.e.wait), fun a ha => by
      have : a.1 ∈ A.map (·.1) := vAbsWait_mem (List.mem_map_of_mem ha)
      obtain ⟨b, hb, he⟩ := List.mem_map.1 this
      have := h.2 b hb
      rw [he] at this
      exact this⟩
  refine ⟨?_, fun a ha => ?_⟩
  · simp only [vAbsStep, List.map_append]
    refine List.pairwise_append.2 ⟨hW.1, ?_, fun a ha b hb => ?_⟩
    · split <;> simp
    · split at hb
      · simp only [List.map_cons, List.map_nil, List.mem_singleton] at hb
        subst hb
        obtain ⟨a', ha', rfl⟩ := List.mem_map.1 ha
        exact hW.2 a' ha'
      · cases hb
  · simp only [vAbsStep, List.mem_append] at ha
    rcases ha with ha | ha
    · have := hW.2 a ha; omega
    · split at ha
      · simp only [List.mem_singleton] at ha
        subst ha
        simp [VEff.mkReq]
      · cases ha

theorem ordered_run : ∀ (l : List VEff) (j : Nat) (A : VAbs), Ordered A j →
    Ordered (vAbsRun l j A) (j + l.length)
  | [], j, A, h => h
  | v :: l, j, A, h => by
    have := ordered_run l (j + 1) _ (ordered_step h v)
    simp only [vAbsRun, List.length_cons]
    rw [show j + (l.length + 1) = j + 1 + l.length by omega]
    exact this

theorem ordered_at (P : List VEff) (k : Nat) : Ordered (vAbsAt P k) k := by
  have h := ordered_run (P.take k) 0 [] ⟨List.Pairwise.nil, fun a ha => by cases ha⟩
  refine ⟨h.1, fun a ha => ?_⟩
  have := h.2 a ha
  simp only [List.length_take] at this
  omega

theorem vAbsRun_append (v : VEff) : ∀ (l : List VEff) (j : Nat) (A : VAbs),
    vAbsRun (l ++ [v]) j A = vAbsStep (vAbsRun l j A) (j + l.length) v
  | [], j, A => rfl
  | x :: l, j, A => by
    simp only [List.cons_append, vAbsRun, List.length_cons]
    rw [vAbsRun_append v l (j + 1)]
    congr 1
    omega

theorem vAbsAt_succ {P : List VEff} {k : Nat} {v : VEff} (h : P[k]? = some v) :
    vAbsAt P (k + 1) = vAbsStep (vAbsAt P k) k v := by
  have hk : k < P.length := (List.getElem?_eq_some_iff.1 h).1
  have ht : P.take (k + 1) = P.take k ++ [v] := by
    rw [List.take_add_one, h]
    rfl
  rw [vAbsAt, ht, vAbsRun_append, vAbsAt, List.length_take, Nat.min_eq_left (Nat.le_of_lt hk),
    Nat.zero_add]

/-- Two requests of a strictly ordered list with one index are equal. -/
theorem eq_of_pos {L : List VReq} (h : L.Pairwise (fun a b => a.pos < b.pos)) {a b : VReq}
    (ha : a ∈ L) (hb : b ∈ L) (hp : a.pos = b.pos) : a = b := by
  induction L with
  | nil => cases ha
  | cons x L ih =>
    obtain ⟨hx, hL⟩ := List.pairwise_cons.1 h
    rcases List.mem_cons.1 ha with rfl | ha' <;> rcases List.mem_cons.1 hb with rfl | hb'
    · rfl
    · have := hx b hb'; omega
    · have := hx a ha'; omega
    · exact ih hL ha' hb'

theorem nodup_of_ordered {L : List VReq} (h : L.Pairwise (fun a b => a.pos < b.pos)) : L.Nodup :=
  h.imp fun hab he => by subst he; omega

/-! ### `vpending_sound` -/

/-- The relation of the outstanding requests to an abstract state. -/
structure VSim (out : List VPend) (A : VAbs) : Prop where
  sub : (out.map (·.req)).Sublist (A.map (·.1))
  cap : ∀ p ∈ out, p.cap = false → (p.req, true) ∈ A
  /-- The outstanding requests of an in-order class are closed upwards in `A`. -/
  close : ∀ q ∈ out.map (·.req), ∀ b ∈ A.map (·.1), q.same b = true → q.pos < b.pos →
    b ∈ out.map (·.req)

/-- Every counted instruction increments its counter. -/
def VWF (P : List VEff) : Prop := ∀ v ∈ P, v.e.ctr.isSome = true → 0 < v.e.inc

theorem same_symm_ctr {a b : VReq} (h : a.same b = true) : a.ctr = b.ctr ∧ a.ord = true ∧
    b.ord = true ∧ a.ctr.isSome = true := by
  simp only [VReq.same, Bool.and_eq_true, beq_iff_eq] at h
  exact ⟨h.2, h.1.1.1, h.1.1.2, h.1.2⟩

/-- The wait of an issued instruction keeps the relation. -/
theorem vsim_wait {out : List VPend} {A : VAbs} {k : Nat} {v : VEff} (hS : VSim out A)
    (hO : Ordered A k) (hinc : ∀ p ∈ out, p.req.ctr.isSome = true → 0 < p.req.inc)
    (hen : v.Enabled out) : VSim out (vAbsWait A v.e.wait) := by
  unfold VEff.Enabled at hen
  rcases hw : v.e.wait with _ | ⟨c, n⟩ | ⟨_ | n⟩ | c
  · simpa [vAbsWait] using hS
  · rw [hw] at hen
    -- every outstanding request stays
    have hkeep : ∀ q ∈ out.map (·.req), keepC A c n q = true := by
      intro q hq
      simp only [keepC, Bool.or_eq_true, bne_iff_ne, ne_eq, Bool.and_eq_true, Bool.not_eq_true',
        decide_eq_true_eq]
      by_cases hc : q.ctr = some c
      · right
        by_cases hn : n = 0
        · subst hn
          exact absurd hc (vtokens_eq_zero (fun r hr => by
            obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hr
            exact hinc p hp) hen q hq)
        · refine ⟨by simpa using hn, ?_⟩
          cases ha : allOrd A c
          · simp
          · right
            have hqA : q ∈ A.map (·.1) := hS.sub.subset hq
            have hord : ∀ b ∈ A.map (·.1), b.ctr = some c → b.ord = true := by
              intro b hb hbc
              obtain ⟨a, haA, rfl⟩ := List.mem_map.1 hb
              have := List.all_eq_true.1 ha a haA
              simpa [hbc] using this
            refine Nat.le_trans (vtokens_le_of_sub c _ _ ?_ fun b hb hbc => ?_) hen
            · exact nodup_of_ordered (hO.1.sublist List.filter_sublist)
            · obtain ⟨hbA, hle⟩ := List.mem_filter.1 hb
              have hle : q.pos ≤ b.pos := by simpa using hle
              rcases Nat.lt_or_eq_of_le hle with hlt | heq
              · refine hS.close q hq b hbA ?_ hlt
                simp [VReq.same, hord q hqA hc, hord b hbA hbc, hc, hbc]
              · rw [← eq_of_pos hO.1 hqA hbA heq]
                exact hq
      · left; exact hc
    refine ⟨?_, fun p hp hc => ?_, fun q hq b hb hs hlt => ?_⟩
    · simp only [vAbsWait]
      rw [keep_map_fst A (keepC A c n)]
      have : (out.map (·.req)).filter (keepC A c n) = out.map (·.req) :=
        List.filter_eq_self.2 hkeep
      rw [← this]
      exact hS.sub.filter _
    · simp only [vAbsWait]
      exact List.mem_filter.2 ⟨hS.cap p hp hc, hkeep p.req (List.mem_map_of_mem hp)⟩
    · exact hS.close q hq b (vAbsWait_mem (w := some (.ctr c n)) hb) hs hlt
  · rw [hw] at hen
    have hall : ∀ p ∈ out, p.req.xc = true → p.cap = true := by
      intro p hp hx
      cases hc : p.cap
      · have := vuncapX_pos hp hx hc; omega
      · rfl
    refine ⟨?_, fun p hp hc => ?_, fun q hq b hb hs hlt => ?_⟩
    · simp only [vAbsWait]
      rw [flag_map_fst]
      exact hS.sub
    · simp only [vAbsWait]
      have hx : p.req.xc = false := by
        cases hxc : p.req.xc
        · rfl
        · rw [hall p hp hxc] at hc; cases hc
      exact List.mem_map.2 ⟨(p.req, true), hS.cap p hp hc, by simp [hx]⟩
    · simp only [vAbsWait, flag_map_fst] at hb
      exact hS.close q hq b hb hs hlt
  · simpa [vAbsWait] using hS
  · simpa [vAbsWait] using hS

/-- **`vpending_sound`**: in every reachable state of the ordered model, the outstanding requests
are related (`VSim`) to the abstract state before the next instruction. -/
theorem vpending_sound {P : List VEff} (hwf : VWF P) {st : VAState} (h : VReach P st) :
    st.k ≤ P.length ∧ VSim st.out (vAbsAt P st.k) ∧
      ∀ p ∈ st.out, p.req.ctr.isSome = true → 0 < p.req.inc := by
  induction h with
  | init =>
    exact ⟨Nat.zero_le _, ⟨List.Sublist.slnil, fun _ h => (by cases h), fun _ h => (by cases h)⟩,
      fun _ h => (by cases h)⟩
  | @step s0 s1 hr hs ih =>
    obtain ⟨hk, hS, hinc⟩ := ih
    cases hs with
    | @issue _ v hend he hen =>
      have hkl : s0.k < P.length := (List.getElem?_eq_some_iff.1 he).1
      have hvP : v ∈ P := List.mem_of_getElem? he
      have hO := ordered_at P s0.k
      have hW := vsim_wait hS hO hinc hen
      refine ⟨hkl, ?_, ?_⟩
      · show VSim (v.issueOut s0.k s0.out) (vAbsAt P (s0.k + 1))
        rw [vAbsAt_succ he]
        refine ⟨?_, fun p hp hc => ?_, fun q hq b hb hs hlt => ?_⟩
        · simp only [VEff.issueOut, vAbsStep, List.map_append]
          refine hW.sub.append ?_
          split <;> simp
        · simp only [VEff.issueOut, List.mem_append] at hp
          rcases hp with hp | hp
          · exact List.mem_append_left _ (hW.cap p hp hc)
          · split at hp
            · rename_i hr
              simp only [List.mem_singleton] at hp
              subst hp
              simp [vAbsStep, hr]
            · cases hp
        · simp only [VEff.issueOut, List.map_append, List.mem_append]
          simp only [VEff.issueOut, vAbsStep, List.map_append, List.mem_append] at hq hb
          -- the abstract requests of the wait are below `s0.k`
          have hlow : ∀ b ∈ (vAbsWait (vAbsAt P s0.k) v.e.wait).map (·.1), b.pos < s0.k := by
            intro b hb
            obtain ⟨a, ha, rfl⟩ := List.mem_map.1 (vAbsWait_mem hb)
            exact hO.2 a ha
          rcases hb with hb | hb
          · rcases hq with hq | hq
            · exact .inl (hW.close q hq b hb hs hlt)
            · split at hq
              · simp only [List.map_cons, List.map_nil, List.mem_singleton] at hq
                subst hq
                have := hlow b hb
                simp [VEff.mkReq] at hlt
                omega
              · cases hq
          · right
            split at hb
            · rename_i hr
              simp only [List.map_cons, List.map_nil, List.mem_singleton] at hb
              subst hb
              simp [hr]
            · cases hb
      · intro p hp hc
        simp only [VEff.issueOut, List.mem_append] at hp
        rcases hp with hp | hp
        · exact hinc p hp hc
        · split at hp
          · simp only [List.mem_singleton] at hp
            subst hp
            exact hwf v hvP hc
          · cases hp
    | capture l₁ l₂ r =>
      have hm : (l₁ ++ (⟨r, true⟩ : VPend) :: l₂).map (·.req) =
          (l₁ ++ (⟨r, false⟩ : VPend) :: l₂).map (·.req) := by simp
      refine ⟨hk, ⟨by rw [hm]; exact hS.sub, fun p hp hc => ?_, fun q hq b hb hs hlt => ?_⟩,
        fun p hp hc => ?_⟩
      · simp only [List.mem_append, List.mem_cons] at hp
        rcases hp with hp | rfl | hp
        · exact hS.cap p (by simp [hp]) hc
        · cases hc
        · exact hS.cap p (by simp [hp]) hc
      · rw [hm] at hq ⊢
        exact hS.close q hq b hb hs hlt
      · simp only [List.mem_append, List.mem_cons] at hp
        rcases hp with hp | rfl | hp
        · exact hinc p (by simp [hp]) hc
        · exact hinc ⟨r, false⟩ (by simp) hc
        · exact hinc p (by simp [hp]) hc
    | complete l₁ l₂ r hord =>
      refine ⟨hk, ⟨?_, fun p hp hc => ?_, fun q hq b hb hs hlt => ?_⟩, fun p hp hc => ?_⟩
      · refine List.Sublist.trans ?_ hS.sub
        simp only [List.map_append, List.map_cons]
        exact List.Sublist.append_left (List.sublist_cons_self _ _) _
      · simp only [List.mem_append] at hp
        rcases hp with hp | hp
        · exact hS.cap p (by simp [hp]) hc
        · exact hS.cap p (by simp [hp]) hc
      · have hq' : q ∈ (l₁ ++ (⟨r, true⟩ : VPend) :: l₂).map (·.req) := by
          simp only [List.map_append, List.mem_append] at hq ⊢
          rcases hq with hq | hq
          · exact .inl hq
          · exact .inr (by simp [hq])
        have hb' := hS.close q hq' b hb hs hlt
        simp only [List.map_append, List.map_cons, List.mem_append, List.mem_cons] at hb' ⊢
        rcases hb' with hb' | rfl | hb'
        · exact .inl hb'
        · -- `b` is the completing request `r`: `q` is older and of its class
          exfalso
          simp only [List.map_append, List.mem_append] at hq
          rcases hq with hq | hq
          · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hq
            rw [hord p hp] at hs
            cases hs
          · -- `q` is younger than `r` in the outstanding list
            have hpw : ((l₁ ++ (⟨b, true⟩ : VPend) :: l₂).map (·.req)).Pairwise
                (fun a c => a.pos < c.pos) := (ordered_at P _).1.sublist hS.sub
            simp only [List.map_append, List.map_cons, List.pairwise_append,
              List.pairwise_cons] at hpw
            have := hpw.2.1.1 q hq
            omega
        · exact .inr hb'
      · simp only [List.mem_append] at hp
        rcases hp with hp | hp
        · exact hinc p (by simp [hp]) hc
        · exact hinc p (by simp [hp]) hc

theorem vwf_of_wfB {P : List VEff} (h : vWfB P = true) : VWF P := by
  intro v hv hc
  have := List.all_eq_true.1 h v hv
  simp only [Bool.or_eq_true, decide_eq_true_eq] at this
  rcases this with h' | h'
  · rw [Option.isNone_iff_eq_none] at h'
    rw [h'] at hc
    cases hc
  · exact h'

theorem vCheckFrom_none : ∀ (P : List VEff) (j : Nat) (A : VAbs), vCheckFrom P j A = none →
    ∀ k v, P[k]? = some v → vOkAt (vAbsRun (P.take k) j A) v = true
  | [], _, _, _, k, v, hv => by simp at hv
  | x :: P, j, A, h, k, v, hv => by
    simp only [vCheckFrom] at h
    split at h
    · rename_i hok
      cases k with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hv
        subst hv
        exact hok
      | succ k =>
        simp only [List.getElem?_cons_succ] at hv
        exact vCheckFrom_none P (j + 1) (vAbsStep A j x) h k v hv
    · cases h

theorem vokAt_safe {A : VAbs} {v : VEff} {out : List VPend} (hS : VSim out A)
    (h : vOkAt A v = true) : VSafeIssue v out := by
  simp only [vOkAt, Bool.and_eq_true] at h
  obtain ⟨⟨⟨hall, hknown⟩, hctr⟩, hx⟩ := h
  have hw : ∀ p ∈ out, ∃ a ∈ A, a.1 = p.req ∧ vOkWith v a = true := by
    intro p hp
    obtain ⟨a, ha, he⟩ := List.mem_map.1 (hS.sub.subset (List.mem_map_of_mem hp))
    exact ⟨a, ha, he, List.all_eq_true.1 hall a ha⟩
  have hwc : ∀ p ∈ out, p.cap = false → vOkWith v (p.req, true) = true :=
    fun p hp hc => List.all_eq_true.1 hall _ (hS.cap p hp hc)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro r hr p hp hd
    obtain ⟨a, -, ha, hok⟩ := hw p hp
    rw [← ha] at hd
    simp only [vOkWith, Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false] at hok
    exact absurd (decide_eq_true hd) (by simpa using hok.1.1.1.1 r hr)
  · intro r hr p hp hd
    obtain ⟨a, -, ha, hok⟩ := hw p hp
    rw [← ha] at hd
    simp only [vOkWith, Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false] at hok
    exact absurd (decide_eq_true hd) (by simpa using hok.1.1.1.2 r hr)
  · intro r hr p hp hc hd
    have hok := hwc p hp hc
    simp only [vOkWith, Bool.and_eq_true, Bool.not_eq_true'] at hok
    have h3 := hok.1.1.2
    simp only [Bool.true_and, List.any_eq_false] at h3
    exact absurd (decide_eq_true hd) (by simpa using h3 r hr)
  · intro hreq hm p hp hpm
    obtain ⟨a, -, ha, hok⟩ := hw p hp
    rw [← ha] at hpm ⊢
    simp only [vOkWith, Bool.and_eq_true, Bool.not_eq_true'] at hok
    have h4 := hok.1.2
    simp only [vMemClash, hreq, hm, hpm, Bool.true_and, Bool.and_eq_false_imp,
      Bool.not_eq_eq_eq_not, Bool.not_false] at h4
    cases hmw : (v.e.mw || a.1.mw)
    · exact .inl rfl
    · right
      have := h4 hmw
      simp only [Bool.and_eq_true] at this
      exact ⟨this.1.1, this.1.2, this.2⟩
  · intro c n hwt hn p hp hc
    obtain ⟨a, -, ha, hok⟩ := hw p hp
    rw [← ha] at hc ⊢
    simp only [vOkWith, Bool.and_eq_true] at hok
    have h5 := hok.2
    simp only [vWaitOk, hwt] at h5
    simpa [hn, hc] using h5
  · intro n hwt hn p hp hxc
    cases hc : p.cap
    · have hok := hwc p hp hc
      simp only [vOkWith, Bool.and_eq_true] at hok
      have h5 := hok.2
      simp only [vWaitOk, hwt] at h5
      simp [hn, hxc] at h5
    · rfl
  · intro c hc
    simp only [knownWait, hc] at hknown
    cases hknown
  · intro c hreq hc
    simp only [vCtrOk, hc, hreq, Bool.not_true, Bool.false_or, decide_eq_true_eq] at hctr
    exact Nat.le_trans (Nat.add_le_add_right (vtokens_sublist hS.sub c) _) hctr
  · intro hreq hxc
    simp only [vXOk, hreq, hxc, Bool.and_self, Bool.not_true, Bool.false_or,
      decide_eq_true_eq] at hx
    refine Nat.le_trans (Nat.add_le_add_right ?_ 1) hx
    exact Nat.le_trans (vuncapX_le out) (hS.sub.filter _).length_le

/-- **`vcheck_sound`**: a program the checker accepts is scoreboard-safe in the ordered model. -/
theorem vcheck_sound {P : List VEff} (h : vCheckOk P = true) : VScoreboardSafe P := by
  simp only [vCheckOk, Bool.and_eq_true, Option.isNone_iff_eq_none] at h
  obtain ⟨⟨hwf, -⟩, hc⟩ := h
  intro st hr _ v hv
  obtain ⟨-, hS, -⟩ := vpending_sound (vwf_of_wfB hwf) hr
  exact vokAt_safe hS (vCheckFrom_none P 0 [] hc st.k v hv)

/-! ## The verdict on a text -/

/-- **The verdict on a text** in the ordered model (`Verdict` of `Check`). -/
def vtiming (text : Array (BitVec 32)) : Verdict :=
  match vDecodeText text with
  | .error (k, why) => .notCovered k why
  | .ok ks =>
    let P := ks.map (·.2)
    let wordAt (i : Nat) : Nat := ((ks[i]?).map (·.1)).getD 0
    if !vWfB P then .notCovered 0 "an increment of 0"
    else if !vEndShape P then .notCovered 0 "the text does not end at its only s_endpgm"
    else
      match vCheckFrom P 0 [] with
      | none => .ok
      | some (i, vs) =>
        .reject (wordAt i) (vs.map fun v => { v with against := v.against.map wordAt })

/-- The checker's Boolean on a text. -/
def vtimingOk (text : Array (BitVec 32)) : Bool := vtiming text == .ok

/-- **A text the checker accepts** decodes to effects that are scoreboard-safe in the ordered
model and end at the only `s_endpgm`. -/
theorem vtiming_sound {text : Array (BitVec 32)} (h : vtimingOk text = true) :
    ∃ ks, vDecodeText text = .ok ks ∧ vCheckOk (ks.map (·.2)) = true ∧
      VScoreboardSafe (ks.map (·.2)) := by
  simp only [vtimingOk, beq_iff_eq] at h
  cases hd : vDecodeText text with
  | error g =>
    obtain ⟨k, why⟩ := g
    simp [vtiming, hd] at h
  | ok ks =>
    have hok : vCheckOk (ks.map (·.2)) = true := by
      rcases hc : vCheckFrom (ks.map (·.2)) 0 [] with _ | ⟨i, vs⟩ <;>
        cases hw : vWfB (ks.map (·.2)) <;> cases he : vEndShape (ks.map (·.2)) <;>
        simp_all [vtiming, vCheckOk]
    exact ⟨ks, rfl, hok, vcheck_sound hok⟩

end RjLLVM.Timing
