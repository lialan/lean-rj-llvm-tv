-- SPDX-License-Identifier: MIT
import RjLLVM.Timing.Completion

/-!
# The timing table agrees with the target analysis (PR 06 audit)

`WProg.okB` and `asyncOkB` (`RjLLVM.Timing.Async`, `RjLLVM.Timing.Completion`) check, kernel by
kernel, that each body instruction `t : TI` is compatible with the effect `e` of its decoded
instruction (`compatTI t e`). This module proves the check once for every instruction.

## The classes

`tiClasses` lists each class that `classify` (`RjLLVM.Gen.Target.Analyze`) accepts, with the kind
(`TI.kind`) of the `TI` that it gives, except the buffer classes 1393 and 1399
(`buffer_load_b32`, `buffer_store_b32`), which have no row: `classifyX` refuses them
(`classifyX_nobuf`). `classify_clsOk`: outside the buffer classes, `classify` gives a `TI` only
for these pairs. `table_fits` (by `decide`): the timing-table row of each class has the columns of its
kind (`kindFit`): no `s_endpgm`; an ALU class has no request; a load has a request, reads memory
and writes its registers at the completion; a store has a request and writes memory.

## The compatibility

* `compat_classify`: if `classify` gives `t` and the table gives the effect `e` of the decoded
  instruction of the same class with operation `.ti t`, then `compatTI t e`.
* `compat_needs_class`: the form `∀ d t e, d.op = .ti t → effOf d = some e → compatTI t e` is
  false, because a `DI` value can pair any class with any operation. `decodeText` makes only
  well-formed `DI` values (`DI.Wf`, `decodeText_wf`).
* `opMatch_compat`: for a well-formed `DI`, `opMatch d t` and `effOf d = some e` give
  `compatTI t e`. This includes the `s_wait_xcnt` of class 173, which decodes as `waitX`.

## What follows for a text

`body_ok`: if the text decodes (`decodeText`), its effects are `E` (`effects`) and the body
operations match `P` (`bodyOpsB`), then `WProg.Ok` holds when the effect after the body is
`s_endpgm`. `okB_eq_end`: under the same hypotheses, `WProg.okB` is its end check only: the
`compatTI` part of `okB` is always true. The other parts of `asyncOkB` (`timingOk`, `prefixOkB`,
`bodyOpsB` and the end) do not follow from the analysis: they stay per-kernel checks.
-/

set_option maxRecDepth 100000

namespace RjLLVM.Timing.Async

open RjIsa
open RjLLVM.Gen.Target
open RjLLVM.Timing

/-! ## The classes of the target analysis -/

/-- The ALU classes that `classify` accepts: the waits and no-ops (the prefetches included),
`s_mov_b64`, the VALU classes of the fixtures and of the coverage extension (`v_bitop3_b32`
included), the VOPD class 0 (`v_dual_*`), and the SALU classes of `SOp` (`SOp.classes`). -/
def aluClasses : List Nat :=
  [171, 175, 141, 143, 173, 1602, 1507, 288, 2, 292, 589, 599, 836, 837, 810, 750, 755, 597, 753,
   598, 754, 587, 748, 588, 749, 957, 584, 745, 585, 746, 586, 747, 577, 738, 578, 739, 579, 740,
   580, 741, 338, 665, 619, 839, 818, 838, 824, 825, 776, 850, 849, 852, 851, 790, 789, 809, 0] ++
  SOp.classes

/-- The classes that `classify` accepts, with the kind of the `TI` that it gives. -/
def tiClasses : List (Nat × Kind) :=
  [(1539, .load), (1545, .store), (263, .load), (264, .load), (265, .load), (266, .load),
   (268, .load)] ++ aluClasses.map fun c => (c, Kind.alu)

/-- The class `c` can give the instruction `t`. -/
def _root_.RjLLVM.Gen.Target.TI.clsOk (c : Nat) (t : TI) : Bool := (c, t.kind) ∈ tiClasses

theorem smemCnt_cls {c cnt : Nat} (h : smemCnt c = some cnt) :
    c = 263 ∨ c = 264 ∨ c = 265 ∨ c = 266 ∨ c = 268 := by
  unfold smemCnt at h
  split at h <;> simp_all

theorem alu_mem {c : Nat} {t : TI} (hk : t.kind = .alu) (hc : c ∈ aluClasses) :
    t.clsOk c = true := by
  simp only [TI.clsOk, hk, tiClasses, decide_eq_true_eq]
  exact List.mem_append_right _ (List.mem_map_of_mem hc)

theorem bind_alu {α : Type} {o : Option α} {f : α → Option TI} {t : TI}
    (hf : ∀ x u, f x = some u → u.kind = .alu) (h : o.bind f = some t) : t.kind = .alu := by
  cases o with
  | none => cases h
  | some x => exact hf x t h

theorem classifyD_alu {d : Decode.Cdna5.DecodedInst} {n : Nat} {t : TI}
    (h : classifyD d n = some t) : t.kind = .alu := by
  unfold classifyD at h
  refine bind_alu (fun _ _ h => ?_) h; refine bind_alu (fun _ _ h => ?_) h
  refine bind_alu (fun _ _ h => ?_) h; refine bind_alu (fun _ _ h => ?_) h
  refine bind_alu (fun _ _ h => ?_) h; refine bind_alu (fun _ _ h => ?_) h
  refine bind_alu (fun _ _ h => ?_) h; refine bind_alu (fun _ _ h => ?_) h
  cases h; rfl

/-- **`classify` gives a `TI` only for the pairs of `tiClasses`.** -/
theorem classify_clsOk {d : Decode.Cdna5.DecodedInst} {n : Nat} {t : TI}
    (h : classify d n = some t) (hb : d.cls ≠ 1393 ∧ d.cls ≠ 1399) : t.clsOk d.cls = true := by
  unfold classify at h
  split at h
  case h_88 => rename_i hc; exact absurd hc hb.1
  case h_89 => rename_i hc; exact absurd hc hb.2
  case h_90 =>
    rename_i hc
    rw [hc]
    exact alu_mem (classifyD_alu h) (by decide)
  case h_91 =>
    simp only at h
    cases hcnt : smemCnt d.cls with
    | none => simp [hcnt] at h
    | some cnt =>
      simp only [hcnt] at h
      split at h
      · cases h
        rcases smemCnt_cls hcnt with hc | hc | hc | hc | hc <;>
          simp [hc, TI.clsOk, TI.kind, tiClasses]
      · cases h
  case h_86 =>
    rename_i hc
    rw [hc]
    simp only at h
    split at h
    · cases h; simp [TI.clsOk, TI.kind, tiClasses]
    · cases h
  case h_87 =>
    rename_i hc
    rw [hc]
    simp only at h
    split at h
    · cases h; simp [TI.clsOk, TI.kind, tiClasses]
    · cases h
  all_goals
    rename_i hc
    rw [hc]
    refine alu_mem ?_ (by decide)
    -- the four binds of the SALU and two-source VALU arms end in `some (.vbin ..)`
    first
      | (refine bind_alu (fun _ _ h => ?_) h; refine bind_alu (fun _ _ h => ?_) h
         refine bind_alu (fun _ _ h => ?_) h; refine bind_alu (fun _ _ h => ?_) h
         cases h; rfl)
      -- the SALU arm: three binds, then the second source or the constant 0
      | (refine bind_alu (fun _ _ h => ?_) h; refine bind_alu (fun _ _ h => ?_) h
         refine bind_alu (fun _ _ h => ?_) h
         simp only at h
         split at h
         · exact bind_alu (fun _ _ h => by cases h; rfl) h
         · cases h; rfl)
      | (cases t <;> first
          | rfl
          | (simp_all [Option.bind_eq_some_iff, VUn.ofCls, VTern.ofCls]; done)
          | (rw [hc] at h; split at h <;> simp_all [Option.bind_eq_some_iff]))

/-! ## The table rows of the classes -/

/-- The columns of a row that the kind `k` needs (`compatTI`). -/
def kindFit (k : Kind) (row : Row) : Bool :=
  !row.ends &&
    match k with
    | .alu => row.capture == .none
    | .load => row.capture != .none && row.mem == .read && row.writeback == .completion
    | .store => row.capture != .none && row.mem == .write && row.writeback == .completion

/-- **The timing table agrees with the target analysis**: every class of `tiClasses` has a row,
and the row has the columns of the kind. -/
theorem table_fits :
    tiClasses.all (fun ck => match rowOf ck.1 with
      | some row => kindFit ck.2 row
      | none => false) = true := by
  decide

theorem fit_of_clsOk {c : Nat} {t : TI} (h : t.clsOk c = true) {row : Row}
    (hr : rowOf c = some row) : kindFit t.kind row = true := by
  have := List.all_eq_true.1 table_fits (c, t.kind) (by simpa [TI.clsOk] using h)
  simpa [hr] using this

/-! ## The effect of a decoded instruction -/

theorem subB_of {a b : List Reg} (h : ∀ r ∈ a, r ∈ b) : subB a b = true := by
  simp only [subB, List.all_eq_true, decide_eq_true_eq]
  exact h

/-- The effect of a decoded instruction other than an unknown wait, from its row. -/
theorem effOf_row {d : DI} {e : Eff} (hop : ∀ c, d.op ≠ .waitUnknown c)
    (he : effOf d = some e) :
    ∃ row, rowOf d.cls = some row ∧ e.rd = d.op.rd ∧
      e.wr = (if row.writeback == .completion then [] else d.op.wr) ∧
      e.pw = (if row.writeback == .completion then d.op.wr else []) ∧
      e.req = (row.capture != .none) ∧ e.mr = (row.mem == .read) ∧
      e.mw = (row.mem == .write) ∧ e.isEnd = row.ends := by
  unfold effOf at he
  split at he
  · rename_i c hc
    exact absurd hc (hop c)
  · split at he
    · cases he
    · rename_i row hrow
      split at he
      · cases he
        exact ⟨row, hrow, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · cases he

/-- The compatibility from the row: `t` reads and writes within the operation's registers, and
the row has the columns of `t`'s kind. -/
theorem compat_of_row {d : DI} {t : TI} {e : Eff} (hop : ∀ c, d.op ≠ .waitUnknown c)
    (hrd : ∀ r ∈ t.rd, r ∈ d.op.rd) (hwr : ∀ r ∈ t.wr, r ∈ d.op.wr)
    (hfit : ∀ row, rowOf d.cls = some row → kindFit t.kind row = true)
    (he : effOf d = some e) : compatTI t e = true := by
  obtain ⟨row, hrow, erd, ewr, epw, ereq, emr, emw, eend⟩ := effOf_row hop he
  have hf := hfit row hrow
  have h1 : subB t.rd e.rd = true := subB_of fun r hr => erd ▸ hrd r hr
  have hw : subB t.wr (e.wr ++ e.pw) = true := subB_of fun r hr => by
    rw [ewr, epw]
    split <;> simp [hwr r hr]
  have hp : row.writeback = .completion → subB t.wr e.pw = true := fun hc =>
    subB_of fun r hr => by
      rw [epw, hc]
      simpa using hwr r hr
  unfold compatTI
  rw [h1, eend]
  unfold kindFit at hf
  cases hk : t.kind <;> simp only [hk, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq,
    bne_iff_ne, ne_eq] at hf
  · simp [ereq, hf.1, hf.2, hw]
  · simp [ereq, emr, emw, hf.1, hf.2.1.1, hf.2.1.2, hp hf.2.2]
  · simp [ereq, emw, hf.1, hf.2.1.1, hf.2.1.2, hp hf.2.2]

/-- **The compatibility of the target analysis with the timing table**: if `classify` gives `t`
for a decoded instruction and the table gives the effect `e` of the `DI` of its class with the
operation `.ti t`, then `compatTI t e`. -/
theorem compat_classify {dec : Decode.Cdna5.DecodedInst} {n : Nat} {t : TI}
    (hc : classify dec n = some t) (hb : dec.cls ≠ 1393 ∧ dec.cls ≠ 1399) (k imm : Nat) {e : Eff}
    (he : effOf ⟨k, dec.cls, n, imm, .ti t⟩ = some e) : compatTI t e = true :=
  compat_of_row (d := ⟨k, dec.cls, n, imm, .ti t⟩) (fun _ h => by cases h)
    (t.rd_sub_op) (fun _ h => h) (fun _ hr => fit_of_clsOk (classify_clsOk hc hb) hr) he

/-- The same for a `DI` whose class can give its operation. -/
theorem compat_of_clsOk {d : DI} {t : TI} {e : Eff} (hop : d.op = .ti t)
    (hc : t.clsOk d.cls = true) (he : effOf d = some e) : compatTI t e = true :=
  compat_of_row (by rw [hop]; intro _ h; cases h) (by rw [hop]; exact t.rd_sub_op)
    (by rw [hop]; exact fun _ h => h) (fun _ hr => fit_of_clsOk hc hr) he


/-! ## Decoded texts -/

/-- A decoded instruction as `decodeText` makes it: the class of a body operation can give the
operation, and `waitX` has class 173. -/
def _root_.RjLLVM.Timing.DI.Wf (d : DI) : Prop :=
  (∀ t, d.op = .ti t → t.clsOk d.cls = true) ∧ (∀ i, d.op = .waitX i → d.cls = 173)

/-- A body operation of `classifyX` is the `TI` of `classify`. -/
theorem classifyX_ti {dec : Decode.Cdna5.DecodedInst} {n : Nat} {t : TI}
    (h : classifyX dec n = some (.ti t)) : classify dec n = some t := by
  unfold classifyX at h
  split at h
  all_goals (try simp only at h); (repeat' (split at h)) <;> simp_all

/-- `classifyX` gives no operation of the buffer classes 1393 and 1399. -/
theorem classifyX_nobuf {dec : Decode.Cdna5.DecodedInst} {n : Nat} {op : Op}
    (h : classifyX dec n = some op) : dec.cls ≠ 1393 ∧ dec.cls ≠ 1399 := by
  unfold classifyX at h
  split at h <;> simp_all

/-- `classifyX` gives `waitX` only for class 173. -/
theorem classifyX_waitX {dec : Decode.Cdna5.DecodedInst} {n i : Nat}
    (h : classifyX dec n = some (.waitX i)) : dec.cls = 173 := by
  unfold classifyX at h
  split at h
  all_goals (try simp only at h); (repeat' (split at h)) <;> simp_all

theorem classifyX_wf {dec : Decode.Cdna5.DecodedInst} {n : Nat} {op : Op}
    (h : classifyX dec n = some op) (k imm : Nat) : DI.Wf ⟨k, dec.cls, n, imm, op⟩ := by
  refine ⟨fun t ht => ?_, fun i hi => ?_⟩
  · simp only at ht
    subst ht
    exact classify_clsOk (classifyX_ti h) (classifyX_nobuf h)
  · simp only at hi ⊢
    subst hi
    exact classifyX_waitX h

theorem decodeFrom_wf {text : Array (BitVec 32)} :
    ∀ {fuel k : Nat} {ds : List DI}, RjLLVM.Timing.decodeFrom text fuel k = .ok ds →
      ∀ d ∈ ds, d.Wf
  | 0, k, ds, h => by simp [RjLLVM.Timing.decodeFrom] at h
  | fuel + 1, k, ds, h => by
    unfold RjLLVM.Timing.decodeFrom at h
    split at h
    · cases h
      simp
    · split at h
      · cases h
      · split at h
        · rename_i dec n _
          split at h
          · cases h
          · split at h
            · cases h
            · rename_i op hop
              cases hP : RjLLVM.Timing.decodeFrom text fuel (k + n) with
              | error e => simp [hP, bind, Except.bind] at h
              | ok P =>
                simp only [hP, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at h
                subst h
                intro d hd
                rcases List.mem_cons.1 hd with rfl | hd
                · exact classifyX_wf hop _ _
                · exact decodeFrom_wf hP d hd
        · cases h

/-- **`decodeText` makes only well-formed `DI` values.** -/
theorem decodeText_wf {text : Array (BitVec 32)} {ds : List DI} (h : decodeText text = .ok ds) :
    ∀ d ∈ ds, d.Wf :=
  decodeFrom_wf h

/-- The effects of a list: one per instruction, `effOf` of it. -/
theorem effects_get : ∀ {ds : List DI} {E : List Eff}, effects ds = .ok E →
    E.length = ds.length ∧ ∀ (i : Nat) d, ds[i]? = some d → ∃ e, E[i]? = some e ∧ effOf d = some e
  | [], E, h => by
    simp only [effects, Except.ok.injEq] at h
    subst h
    simp
  | d :: ds, E, h => by
    unfold effects at h
    split at h
    · cases h
    · rename_i e he
      cases hr : effects ds with
      | error g => simp [hr, Except.map] at h
      | ok E' =>
        simp only [hr, Except.map, Except.ok.injEq] at h
        subst h
        obtain ⟨hl, hg⟩ := effects_get hr
        refine ⟨by simp [hl], fun i d' hd' => ?_⟩
        cases i with
        | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hd' ⊢
          subst hd'
          exact ⟨e, rfl, he⟩
        | succ i =>
          simp only [List.getElem?_cons_succ] at hd' ⊢
          exact hg i d' hd'

/-- **`opMatch` and the effect give the compatibility**, for a well-formed `DI` (this includes
the `waitX` of class 173 and the body `nop` of class 173). -/
theorem opMatch_compat {d : DI} {t : TI} {e : Eff} (hw : d.Wf) (hm : opMatch d t = true)
    (he : effOf d = some e) : compatTI t e = true := by
  unfold opMatch at hm
  simp only [Bool.and_eq_true] at hm
  obtain ⟨-, hm⟩ := hm
  split at hm
  · rename_i t' hop
    have : t' = t := by simpa using hm
    subst this
    exact compat_of_clsOk hop (hw.1 _ hop) he
  · rename_i i hop
    split at hm
    · rename_i n
      have hc := hw.2 i hop
      exact compat_of_row (by rw [hop]; intro _ h; cases h) (fun _ h => by simp [TI.rd] at h)
        (fun _ h => by simp [TI.wr] at h)
        (fun _ hr => fit_of_clsOk (by simp [hc, TI.clsOk, TI.kind, tiClasses, aluClasses]) hr) he
    · cases hm
  · cases hm

/-! ## What follows for a text -/

theorem body_get {ds : List DI} {E : List Eff} {k0 : Nat} {P : List TI}
    (hE : effects ds = .ok E) (hops : bodyOpsB ds k0 P = true) {j : Nat} {t : TI}
    (ht : P[j]? = some t) :
    ∃ d e, ds[k0 + j]? = some d ∧ opMatch d t = true ∧ E[k0 + j]? = some e ∧ effOf d = some e := by
  have hj : j < P.length := (List.getElem?_eq_some_iff.1 ht).1
  have hb := List.all_eq_true.1 hops j (List.mem_range.2 hj)
  simp only [ht] at hb
  split at hb
  · rename_i d t' hd ht'
    cases ht'
    obtain ⟨e, he, hef⟩ := (effects_get hE).2 _ _ hd
    exact ⟨d, e, hd, hb, he, hef⟩
  · cases hb

/-- **The `compatTI` part of `WProg.Ok` for a decoded text**: it follows from the decoding, the
effects and `bodyOpsB`, for every kernel. -/
theorem body_compat {text : Array (BitVec 32)} {ds : List DI} {E : List Eff} {k0 : Nat}
    {P : List TI} (hd : decodeText text = .ok ds) (hE : effects ds = .ok E)
    (hops : bodyOpsB ds k0 P = true) :
    ∀ j t e, P[j]? = some t → E[k0 + j]? = some e → compatTI t e = true := by
  intro j t e ht he
  obtain ⟨d, e', hdj, hm, he', hef⟩ := body_get hE hops ht
  rw [he] at he'
  cases he'
  exact opMatch_compat (decodeText_wf hd d (List.mem_of_getElem? hdj)) hm hef

/-- **`WProg.Ok` for a decoded text** from `bodyOpsB` and the end: the body and `compatTI`
parts follow. -/
theorem body_ok {text : Array (BitVec 32)} {ds : List DI} {E : List Eff} {k0 : Nat}
    {P : List TI} (hd : decodeText text = .ok ds) (hE : effects ds = .ok E)
    (hops : bodyOpsB ds k0 P = true)
    (hend : ∃ e, E[k0 + P.length]? = some e ∧ e.isEnd = true ∧ e.req = false ∧ e.wait = none) :
    (WProg.mk P E k0).Ok := by
  refine ⟨fun j hj => ?_, body_compat hd hE hops, hend⟩
  obtain ⟨t, ht⟩ : ∃ t, P[j]? = some t := ⟨P[j], List.getElem?_eq_getElem hj⟩
  obtain ⟨-, e, -, -, he, -⟩ := body_get hE hops ht
  exact ⟨t, e, ht, he⟩

/-- **`WProg.okB` is its end check** for a decoded text whose body operations match `P`: the
`compatTI` part of `okB` is always true. -/
theorem okB_eq_end {text : Array (BitVec 32)} {ds : List DI} {E : List Eff} {k0 : Nat}
    {P : List TI} (hd : decodeText text = .ok ds) (hE : effects ds = .ok E)
    (hops : bodyOpsB ds k0 P = true) :
    (WProg.mk P E k0).okB =
      match E[k0 + P.length]? with
      | some e => e.isEnd && !e.req && e.wait == none
      | none => false := by
  unfold WProg.okB
  rw [List.all_eq_true.2 (fun j hj => ?_), Bool.true_and]
  · rfl
  · have hj := List.mem_range.1 hj
    obtain ⟨t, ht⟩ : ∃ t, P[j]? = some t := ⟨P[j], List.getElem?_eq_getElem hj⟩
    obtain ⟨-, e, -, -, he, -⟩ := body_get hE hops ht
    simp only [ht, he]
    exact body_compat hd hE hops j t e ht he

/-- **The form without the class is false**: a `DI` value can pair class 292 (`v_mov_b32`, no
request) with a `global_load_b32` operation. `decodeText` never makes such a value
(`decodeText_wf`). -/
theorem compat_needs_class :
    ¬ ∀ (d : DI) (t : TI) (e : Eff), d.op = .ti t → effOf d = some e → compatTI t e = true := by
  intro h
  have hd : (effOf ⟨0, 292, 3, 0, .ti (.lload 3 1 0 0)⟩).map (compatTI (.lload 3 1 0 0)) =
      some false := by decide
  cases he : effOf ⟨0, 292, 3, 0, .ti (.lload 3 1 0 0)⟩ with
  | none => rw [he] at hd; cases hd
  | some e =>
    rw [he, Option.map_some, h _ _ e rfl he] at hd
    cases hd

end RjLLVM.Timing.Async
