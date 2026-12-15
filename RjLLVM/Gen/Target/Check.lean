-- SPDX-License-Identifier: MIT
import RjLLVM.Gen.Target.Facts
import RjLLVM.Gen.Target.Analyze

/-!
# Elementwise kernels, target side: the facts of a body by one evaluation

`BodyFacts b body 0 P` (one `TI.Ok` per instruction) follows from one equation that the kernel
checks by evaluation (`facts_of_check`):

* `factsB body 0 P = true`: a Boolean check of every instruction (`tiB`). For each kind of `TI`
  it checks the premises of the kind's lemma of `RjLLVM.Gen.Target.Facts` that are decidable:
  the decode, the bounds, the class, the decoded fields and operands, the modifier fields.
* `semL body 0 P = semR body 0 P`: the premises that are equalities of functions (of the read
  locations or of the wave state), for the kinds where no lemma derives them from Boolean
  checks: the run of a scalar load (`TI.sload`), the reads and writes of `s_mov_b64`
  (`TI.smov`). Each side is a list of values of `Sem` (a type with a value); the kernel compares
  them by evaluation, as `kernel_rfl` closes each premise in `tgt_facts`.

The premises that are equalities of functions for the other kinds follow from lemmas that hold
for every instruction of the class (`vbin_form`, `specBody_inst`, `wait_form`, ...), proved once
here, and from Boolean checks on the decoded instruction.

The tactic `tgt_facts` proves the first by `decide +kernel` and the second by `kernel_rfl`;
`tgt_fact` does the same for one instruction (`tiB_sound`). `tgt_check` proves
`tgtAnalyze ps body = some r` and the facts together (`tgt_facts_of_check`): one `decide +kernel`
on both Booleans decodes each instruction once.

Adding a kind: one case of `tiB` and of `semL1`/`semR1` (if it has premises that are equalities
of functions), and one soundness lemma `*B_sound` used in `tiB_sound`.
-/

set_option maxRecDepth 100000

namespace RjLLVM.Gen.Target

open RjIsa RjIsa.Machine RjIsa.Exec RjIsa.Mem RjIsa.Logic RjIsa.Logic.Cdna5
  RjIsa.Logic.Examples.Cdna5 RjIsa.Logic.Cdna5.Auto
open RjIsa.Logic.Cdna5.MemLift hiding cfg
open RjLLVM.ISA
open RjIsa.Logic.Cdna5.Lift
open RjIsa.Operand (ownsVgpr)
open RjIsa.Exec.Cdna5 (Src)
open RjIsa.Exec.Cdna5.Vint (Spec Shape)
open RjIsa.Exec.Hand.Cdna5.Vint (specBody specForm runShape slotSrc evalMods bytesEval)

attribute [local instance high] RjLLVM.ISA.fillRegs
set_option hygiene false in
local notation "cfg" => @WaveConfig.gfx1250R RjLLVM.ISA.fillRegs

namespace Check

/-! ## Decode and bounds -/

/-- The decode of the window at word `k` is `d` with `n` words. -/
def decB (code : Array (BitVec 32)) (k : Nat) (d : Decode.Cdna5.DecodedInst) (n : Nat) : Bool :=
  match Decode.Cdna5.decodeWindow Decode.Cdna5.gfx1250Features (code.extract k code.size) with
  | .ok (d', m) => d' == d && m == n
  | .error _ => false

theorem decB_sound {code : Array (BitVec 32)} {k : Nat} {d : Decode.Cdna5.DecodedInst} {n : Nat}
    (h : decB code k d n = true) :
    Decode.Cdna5.decodeWindow Decode.Cdna5.gfx1250Features (code.extract k code.size) =
      .ok (d, n) := by
  unfold decB at h
  split at h
  · rename_i d' m he
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    rw [he, h.1, h.2]
  · cases h

/-- The checks every kind makes: the decode at word `k` is `d` with `n` words, `k` is inside the
code, the code has fewer than `2 ^ 32` words, `d` has `n` words. -/
def baseB (code : Array (BitVec 32)) (k : Nat) (d : Decode.Cdna5.DecodedInst) (n : Nat) : Bool :=
  decB code k d n && decide (k < code.size) && decide (code.size < 2 ^ 32) && d.words.size == n

/-- What `baseB` checks. -/
structure Base (code : Array (BitVec 32)) (k : Nat) (d : Decode.Cdna5.DecodedInst) (n : Nat) :
    Prop where
  dec : Decode.Cdna5.decodeWindow Decode.Cdna5.gfx1250Features (code.extract k code.size) =
    .ok (d, n)
  hk : k < code.size
  hs : code.size < 2 ^ 32
  hsz : d.words.size = n

theorem baseB_sound {code : Array (BitVec 32)} {k : Nat} {d : Decode.Cdna5.DecodedInst} {n : Nat}
    (h : baseB code k d n = true) : Base code k d n := by
  simp only [baseB, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  exact ⟨decB_sound h.1.1.1, h.1.1.2, h.1.2, h.2⟩

/-! ## Constant sources -/

theorem resolveSrcScalarP_inline {ev : Nat} (h1 : 128 ≤ ev) (h2 : ev ≤ 208) :
    RjIsa.Operand.resolveSrcScalarP cfg ev Operand.Cdna5.m0Ev =
      pure (RjIsa.Operand.inlineInt32 ev, []) := by
  have hfam : (cfg).family = .cdna5 := rfl
  have hl : IsaFamily.cdna5.usesLegacyFlatScratchSgprs = false := rfl
  have a2 : (ev == 106) = false := by simp; omega
  have a3 : (ev == 107) = false := by simp; omega
  have a5 : (ev == 124) = false := by simp; omega
  have a6 : (ev == 125) = false := by simp; omega
  have a7 : (ev == 126) = false := by simp; omega
  have a8 : (ev == 127) = false := by simp; omega
  have a9 : (decide (128 ≤ ev) && decide (ev ≤ 208)) = true := by simp; omega
  unfold RjIsa.Operand.resolveSrcScalarP
  simp only [hfam, hl, RjIsa.Operand.scalarSelectorIsNull, RjIsa.Operand.Sel.sgprLast,
    RjIsa.Operand.Sel.vccLo, RjIsa.Operand.Sel.vccHi, RjIsa.Operand.Sel.ttmpFirst,
    RjIsa.Operand.Sel.ttmpLast, RjIsa.Operand.Sel.modernNull, Operand.Cdna5.m0Ev,
    RjIsa.Operand.Sel.modernM0, RjIsa.Operand.Sel.execLo, RjIsa.Operand.Sel.execHi,
    show ¬ ev ≤ 105 by omega, a2, a3, a5, a6, a7, a8, a9, Bool.false_and, ↓reduceIte,
    Bool.false_eq_true]
  split
  · rename_i h; simp only [Bool.and_eq_true] at h; have := of_decide_eq_true h.2; omega
  · rfl

/-- A constant source operand: an inline integer (encodings 128-208) of type `src`, `ssrc` or
`srcSimple` (the VOPD3 sources), or a 32-bit literal (`simm32`); `v` is its value. -/
def constB (o : Operand.Cdna5.Opnd) (v : BitVec 32) : Bool :=
  o.readsValue && o.size == 32 && o.lit64 == none &&
    (((o.type == .src || o.type == .ssrc || o.type == .srcSimple) && decide (128 ≤ o.ev) &&
        decide (o.ev ≤ 208) &&
        RjIsa.Operand.inlineInt32 o.ev == v) ||
      (o.type == .simm32 && BitVec.ofNat 32 o.ev == v))

theorem constB_cases {o : Operand.Cdna5.Opnd} {v : BitVec 32} (h : constB o v = true) :
    o.readsValue = true ∧ o.size = 32 ∧ o.lit64 = none ∧
      (((o.type = .src ∨ o.type = .ssrc ∨ o.type = .srcSimple) ∧ 128 ≤ o.ev ∧ o.ev ≤ 208 ∧
        RjIsa.Operand.inlineInt32 o.ev = v) ∨
       (o.type = .simm32 ∧ BitVec.ofNat 32 o.ev = v)) := by
  simp only [constB, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq,
    or_assoc] at h
  obtain ⟨⟨⟨hr, hs⟩, hl⟩, h⟩ := h
  refine ⟨hr, hs, hl, ?_⟩
  rcases h with ⟨⟨⟨ht, h1⟩, h2⟩, hv⟩ | ⟨ht, hv⟩
  · exact .inl ⟨ht, h1, h2, hv⟩
  · exact .inr ⟨ht, hv⟩

/-- The lane read of a constant source is its value, on every state. -/
theorem readLane32P_const {o : Operand.Cdna5.Opnd} {v : BitVec 32} (h : constB o v = true)
    (l : Nat) (g : RjIsa.Operand.Loc → BitVec 64) :
    (Operand.Cdna5.readLane32P cfg o l).run g = (v, []) := by
  obtain ⟨hr, hs, _, h⟩ := constB_cases h
  have hps : Operand.Cdna5.packedSrc o = none := by simp [Operand.Cdna5.packedSrc, hs]
  have hpd : Operand.Cdna5.packedDst o = none := by simp [Operand.Cdna5.packedDst, hs]
  rcases h with ⟨ht, h1, h2, hv⟩ | ⟨ht, hv⟩
  · have hst : Operand.Cdna5.staticVgprOffset o.type o.ev = none := by
      rcases ht with ht | ht | ht <;>
        simp [Operand.Cdna5.staticVgprOffset, ht, Operand.Cdna5.OprType.isVgprOnly,
          Operand.Cdna5.OprType.isImmediate] <;> omega
    have him : o.type.isImmediate = false := by
      rcases ht with ht | ht | ht <;> simp [ht, Operand.Cdna5.OprType.isImmediate]
    simp [Operand.Cdna5.readLane32P, Operand.Cdna5.simdVgprBaseP,
      Operand.Cdna5.resolvedVgprOffsetExecP, Operand.Cdna5.readLaneExecP,
      Operand.Cdna5.resolvedVgprOffsetP, hr, hps, hpd, hst, him, hs,
      resolveSrcScalarP_inline h1 h2, hv]
  · have hst : Operand.Cdna5.staticVgprOffset o.type o.ev = none := by
      simp [Operand.Cdna5.staticVgprOffset, ht, Operand.Cdna5.OprType.isVgprOnly,
        Operand.Cdna5.OprType.isImmediate]
    have him : o.type.isImmediate = true := by simp [ht, Operand.Cdna5.OprType.isImmediate]
    simp [Operand.Cdna5.readLane32P, Operand.Cdna5.simdVgprBaseP,
      Operand.Cdna5.resolvedVgprOffsetExecP, Operand.Cdna5.readLaneExecP,
      Operand.Cdna5.resolvedVgprOffsetP, hr, hps, hpd, hst, him, hv]

/-- The scalar read of a constant source is its value, on every state. -/
theorem readScalar32P_const {o : Operand.Cdna5.Opnd} {v : BitVec 32} (h : constB o v = true)
    (g : RjIsa.Operand.Loc → BitVec 64) :
    (Operand.Cdna5.readScalar32P cfg o).run g = (v, []) := by
  obtain ⟨hr, hs, hl, h⟩ := constB_cases h
  have hps : Operand.Cdna5.packedSrc o = none := by simp [Operand.Cdna5.packedSrc, hs]
  have hpd : Operand.Cdna5.packedDst o = none := by simp [Operand.Cdna5.packedDst, hs]
  rcases h with ⟨ht, h1, h2, hv⟩ | ⟨ht, hv⟩
  · have hst : Operand.Cdna5.staticVgprOffset o.type o.ev = none := by
      rcases ht with ht | ht | ht <;>
        simp [Operand.Cdna5.staticVgprOffset, ht, Operand.Cdna5.OprType.isVgprOnly,
          Operand.Cdna5.OprType.isImmediate] <;> omega
    have him : o.type.isImmediate = false := by
      rcases ht with ht | ht | ht <;> simp [ht, Operand.Cdna5.OprType.isImmediate]
    unfold Operand.Cdna5.readScalar32P
    split <;> simp [Operand.Cdna5.simdVgprBaseP,
      Operand.Cdna5.resolvedVgprOffsetExecP, Operand.Cdna5.readScalarExecP,
      Operand.Cdna5.resolvedVgprOffsetP, hr, hps, hpd, hst, him, hs, hl,
      resolveSrcScalarP_inline h1 h2, hv]
  · have hst : Operand.Cdna5.staticVgprOffset o.type o.ev = none := by
      simp [Operand.Cdna5.staticVgprOffset, ht, Operand.Cdna5.OprType.isVgprOnly,
        Operand.Cdna5.OprType.isImmediate]
    have him : o.type.isImmediate = true := by simp [ht, Operand.Cdna5.OprType.isImmediate]
    unfold Operand.Cdna5.readScalar32P
    split <;> simp [Operand.Cdna5.simdVgprBaseP,
      Operand.Cdna5.resolvedVgprOffsetExecP, Operand.Cdna5.readScalarExecP,
      Operand.Cdna5.resolvedVgprOffsetP, hr, hps, hpd, hst, him, hl, hv]

/-- A VALU source operand read as `k`: a register (`srcK?`), or a constant (`constB`). -/
def srcB (o : Operand.Cdna5.Opnd) : SrcK → Bool
  | .const v => srcK? o == some (.const v) || constB o v
  | k => srcK? o == some k

theorem srcB_sound {o : Operand.Cdna5.Opnd} {k : SrcK} (h : srcB o k = true) : SrcIs o k := by
  cases k with
  | const v =>
    simp only [srcB, Bool.or_eq_true, beq_iff_eq] at h
    rcases h with h | h
    · exact srcIs_reg h
    · exact srcIs_const (readLane32P_const h)
  | _ => simp only [srcB, beq_iff_eq] at h; exact srcIs_reg h

/-- A SALU source operand read as `k`: an SGPR (`ssrcOf?`), a constant (`constB`), or
`exec_lo` (`execLoSrc`). -/
def ssrcB (o : Operand.Cdna5.Opnd) : SrcK → Bool
  | .sgpr r => ssrcOf? o == some r
  | .const v => constB o v
  | .execLo => execLoSrc o
  | .vgpr _ => false

theorem ssrcB_sound {o : Operand.Cdna5.Opnd} {k : SrcK} (h : ssrcB o k = true) : SSrc o k := by
  cases k with
  | sgpr r => simp only [ssrcB, beq_iff_eq] at h; exact sSrc_sgpr h
  | const v => exact sSrc_const (readScalar32P_const h)
  | execLo => exact sSrc_execLo h
  | vgpr => cases h

/-! ## VALU: `v_mov_b32`, one-, two- and three-source operations

A VINT class runs its descriptor's shape on the decoded operands when the instruction is not on
the DPP path (`specBody_inst`). The checks: the shape of the class's descriptor, no DPP, a zero
modifier word, full byte selects, unstaged sources, the destination VGPR and the sources. The
class's descriptor and its `rj_arith` entry are fixed per operation (`vbin_form`,
`vbin_mirror`, ...). -/

/-- The VINT descriptor of a class. -/
def vintSpec? (c : Nat) : Option Spec := (Families.Cdna5.Gen.VintIndex.bucket (c / 32)).lookup c

/-- The `rj_arith` entry of a one-source shape. -/
def unM : Shape → Option RjArith.Mirror
  | .unary m .. => some m
  | _ => none

/-- The `rj_arith` entry of a two-source shape. -/
def binM : Shape → Option RjArith.Mirror
  | .binary m .. => some m
  | _ => none

/-- The `rj_arith` entry of a three-source shape. -/
def ternM : Shape → Option RjArith.Mirror
  | .ternary m .. => some m
  | _ => none

theorem specBody_inst {s : Spec} {d : Decode.Cdna5.DecodedInst}
    (h : Hand.Cdna5.Dpp.isModifierPath d = false) :
    specBody s cfg (Step.Cdna5.instOfDecoded d) =
      runShape s.shape RjIsa.Exec.Cdna5.Dpp.Ctx.plain s.entry cfg d
      (Src.ofList (Step.Cdna5.instOfDecoded d).srcs) (Step.Cdna5.instOfDecoded d).dsts :=
  RjIsa.Verify.Cdna5Vint.specBody_off_modifier s cfg (Step.Cdna5.instOfDecoded d) h

theorem src_eta {s : Src} (h : s.staged.isNone = true) : s = { o := s.o } := by
  cases s with | mk o st => cases st <;> simp_all

/-- The slot `x` of the decoded instruction `d` (sources unstaged). -/
abbrev slotOf (d : Decode.Cdna5.DecodedInst) (x : RjIsa.Exec.Cdna5.Vint.Slot) : Src :=
  slotSrc (Src.ofList (Step.Cdna5.instOfDecoded d).srcs) (Step.Cdna5.instOfDecoded d).dsts x

/-- The modifier word of the decoded instruction `d`. -/
abbrev modsOf (d : Decode.Cdna5.DecodedInst) (ts : List RjIsa.Exec.Cdna5.Vint.Term) : BitVec 64 :=
  evalMods d (Src.ofList (Step.Cdna5.instOfDecoded d).srcs) (Step.Cdna5.instOfDecoded d).dsts ts

/-- A source slot: unstaged, read as `k`. -/
def slotB (d : Decode.Cdna5.DecodedInst) (x : RjIsa.Exec.Cdna5.Vint.Slot) (k : SrcK) : Bool :=
  (slotOf d x).staged.isNone && srcB (slotOf d x).o k

theorem slotB_sound {d : Decode.Cdna5.DecodedInst} {x : RjIsa.Exec.Cdna5.Vint.Slot} {k : SrcK}
    (h : slotB d x k = true) : slotOf d x = { o := (slotOf d x).o } ∧ SrcIs (slotOf d x).o k := by
  simp only [slotB, Bool.and_eq_true] at h
  exact ⟨src_eta h.1, srcB_sound h.2⟩

/-- A one-source VALU instruction of class `cls` (`n` words at word `k`) into `vD` from `a`. -/
def vunB (code : Array (BitVec 32)) (k cls n D : Nat) (a : SrcK) : Bool :=
  let d := dOf cls code k n
  baseB code k d n && PlainAlu cls && !Hand.Cdna5.Dpp.isModifierPath d &&
  match vintSpec? cls with
  | some s =>
    match s.shape with
    | .unary _ mods dd sa aB dB =>
      modsOf d mods == 0 && bytesEval d 0 aB == 0xF && bytesEval d 0 dB == 0xF &&
        vgprOf? (slotOf d dd).o == some D && slotB d sa a
    | _ => false
  | none => false

theorem vunB_sound {code : Array (BitVec 32)} {k cls n D : Nat} {a : SrcK} {m : RjArith.Mirror}
    {F : BitVec 32 → BitVec 32} (hm : MirrorU m F)
    (hf : Table.forms5 cls = (vintSpec? cls).map specForm)
    (hmir : (vintSpec? cls).bind (fun s => unM s.shape) = some m)
    (h : vunB code k cls n D a = true) (b : BitVec 64) :
    InstOk b code k n (wUnary D F a) := by
  unfold vunB at h
  simp only [Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at h
  obtain ⟨⟨⟨hb, hp⟩, hmod⟩, h⟩ := h
  have B := baseB_sound hb
  generalize hd : dOf cls code k n = d at h B hmod
  have hcls : d.cls = cls := by rw [← hd]
  cases hs : vintSpec? cls with
  | none => rw [hs] at h; cases h
  | some s =>
    rw [hs] at h hf hmir
    dsimp only at h
    simp only [Option.map_some, Option.bind_some] at hf hmir
    cases hsh : s.shape
    case unary m' mods dd sa aB dB =>
      rw [hsh] at h hmir
      dsimp only at h
      simp only [unM, Option.some.injEq] at hmir
      subst hmir
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨⟨⟨⟨hmv, haB⟩, hdB⟩, hdst⟩, ha⟩ := h
      obtain ⟨hsa, ha⟩ := slotB_sound ha
      have hbody : specBody s cfg (Step.Cdna5.instOfDecoded d) =
          Glue.Cdna5.executeUnary32 cfg s.entry m' (cfg).arithmeticFlags 0 (slotOf d dd).o
            { o := (slotOf d sa).o } 0xF 0xF := by
        rw [specBody_inst hmod, hsh]
        show Glue.Cdna5.executeUnary32 _ _ _ _ (modsOf d mods) _ _ (bytesEval _ (modsOf d mods) aB)
          (bytesEval _ (modsOf d mods) dB) = _
        rw [hmv, haB, hdB, ← hsa]
      exact instOk_unary (d := d) (f := specForm s) (bd := specBody s) (by rw [hcls]; exact hp)
        B.hk B.hs B.dec B.hsz (by rw [hcls]; exact hf) rfl rfl hm hbody hdst ha
    all_goals (rw [hsh] at h; dsimp only at h; cases h)

/-- A two-source VALU instruction of class `cls` into `vD` from `a`, `c`. -/
def vbinB (code : Array (BitVec 32)) (k cls n D : Nat) (a c : SrcK) : Bool :=
  let d := dOf cls code k n
  baseB code k d n && PlainAlu cls && !Hand.Cdna5.Dpp.isModifierPath d &&
  match vintSpec? cls with
  | some s =>
    match s.shape with
    | .binary _ mods dd sa sb dB aB pres =>
      modsOf d mods == 0 && bytesEval d 0 dB == 0xF && bytesEval d 0 aB == 0xF && !pres &&
        vgprOf? (slotOf d dd).o == some D && slotB d sa a && slotB d sb c
    | _ => false
  | none => false

theorem vbinB_sound {code : Array (BitVec 32)} {k cls n D : Nat} {a c : SrcK}
    {m : RjArith.Mirror} {F : BitVec 32 → BitVec 32 → BitVec 32} (hm : MirrorB m F)
    (hf : Table.forms5 cls = (vintSpec? cls).map specForm)
    (hmir : (vintSpec? cls).bind (fun s => binM s.shape) = some m)
    (h : vbinB code k cls n D a c = true) (b : BitVec 64) :
    InstOk b code k n (wBinary D F a c) := by
  unfold vbinB at h
  simp only [Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at h
  obtain ⟨⟨⟨hb, hp⟩, hmod⟩, h⟩ := h
  have B := baseB_sound hb
  generalize hd : dOf cls code k n = d at h B hmod
  have hcls : d.cls = cls := by rw [← hd]
  cases hs : vintSpec? cls with
  | none => rw [hs] at h; cases h
  | some s =>
    rw [hs] at h hf hmir
    dsimp only at h
    simp only [Option.map_some, Option.bind_some] at hf hmir
    cases hsh : s.shape
    case binary m' mods dd sa sb dB aB pres =>
      rw [hsh] at h hmir
      dsimp only at h
      simp only [binM, Option.some.injEq] at hmir
      subst hmir
      simp only [Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true, beq_iff_eq] at h
      obtain ⟨⟨⟨⟨⟨⟨hmv, hdB⟩, haB⟩, hpres⟩, hdst⟩, ha⟩, hc⟩ := h
      obtain ⟨hsa, ha⟩ := slotB_sound ha
      obtain ⟨hsb, hc⟩ := slotB_sound hc
      have hbody : specBody s cfg (Step.Cdna5.instOfDecoded d) =
          Glue.Cdna5.executeBinary32 cfg s.entry m' (cfg).arithmeticFlags 0 (slotOf d dd).o
            { o := (slotOf d sa).o } { o := (slotOf d sb).o } 0xF 0xF false := by
        rw [specBody_inst hmod, hsh]
        show Glue.Cdna5.executeBinary32 _ _ _ _ (modsOf d mods) _ _ _
          (bytesEval _ (modsOf d mods) dB) (bytesEval _ (modsOf d mods) aB) pres = _
        rw [hmv, hdB, haB, hpres, ← hsa, ← hsb]
      exact instOk_binary (d := d) (f := specForm s) (bd := specBody s) (by rw [hcls]; exact hp)
        B.hk B.hs B.dec B.hsz (by rw [hcls]; exact hf) rfl rfl hm hbody hdst ha hc
    all_goals (rw [hsh] at h; dsimp only at h; cases h)

/-- A three-source VALU instruction of class `cls` with the modifier word `mv` (the truth table
of `v_bitop3_b32`, else 0) into `vD` from `a`, `c`, `e`. -/
def vternB (code : Array (BitVec 32)) (k cls : Nat) (mv : BitVec 64) (n D : Nat) (a c e : SrcK) :
    Bool :=
  let d := dOf cls code k n
  baseB code k d n && PlainAlu cls && !Hand.Cdna5.Dpp.isModifierPath d &&
  match vintSpec? cls with
  | some s =>
    match s.shape with
    | .ternary _ mods dd sa sb sc aB bB =>
      modsOf d mods == mv && bytesEval d mv aB == 0xF && bytesEval d mv bB == 0xF &&
        vgprOf? (slotOf d dd).o == some D && slotB d sa a && slotB d sb c && slotB d sc e
    | _ => false
  | none => false

theorem vternB_sound {code : Array (BitVec 32)} {k cls n D : Nat} {mv : BitVec 64} {a c e : SrcK}
    {m : RjArith.Mirror} {F : BitVec 32 → BitVec 32 → BitVec 32 → BitVec 32}
    (hm : MirrorT m mv F)
    (hf : Table.forms5 cls = (vintSpec? cls).map specForm)
    (hmir : (vintSpec? cls).bind (fun s => ternM s.shape) = some m)
    (h : vternB code k cls mv n D a c e = true) (b : BitVec 64) :
    InstOk b code k n (wTernary D F a c e) := by
  unfold vternB at h
  simp only [Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at h
  obtain ⟨⟨⟨hb, hp⟩, hmod⟩, h⟩ := h
  have B := baseB_sound hb
  generalize hd : dOf cls code k n = d at h B hmod
  have hcls : d.cls = cls := by rw [← hd]
  cases hs : vintSpec? cls with
  | none => rw [hs] at h; cases h
  | some s =>
    rw [hs] at h hf hmir
    dsimp only at h
    simp only [Option.map_some, Option.bind_some] at hf hmir
    cases hsh : s.shape
    case ternary m' mods dd sa sb sc aB bB =>
      rw [hsh] at h hmir
      dsimp only at h
      simp only [ternM, Option.some.injEq] at hmir
      subst hmir
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨⟨⟨⟨⟨⟨hmv, haB⟩, hbB⟩, hdst⟩, ha⟩, hc⟩, he⟩ := h
      obtain ⟨hsa, ha⟩ := slotB_sound ha
      obtain ⟨hsb, hc⟩ := slotB_sound hc
      obtain ⟨hsc, he⟩ := slotB_sound he
      have hbody : specBody s cfg (Step.Cdna5.instOfDecoded d) =
          Glue.Cdna5.executeTernary32 cfg s.entry m' (cfg).arithmeticFlags mv (slotOf d dd).o
            { o := (slotOf d sa).o } { o := (slotOf d sb).o } { o := (slotOf d sc).o } 0xF 0xF := by
        rw [specBody_inst hmod, hsh]
        show Glue.Cdna5.executeTernary32 _ _ _ _ (modsOf d mods) _ _ _ _
          (bytesEval _ (modsOf d mods) aB) (bytesEval _ (modsOf d mods) bB) = _
        rw [hmv, haB, hbB, ← hsa, ← hsb, ← hsc]
      exact instOk_ternary (d := d) (f := specForm s) (bd := specBody s) (by rw [hcls]; exact hp)
        B.hk B.hs B.dec B.hsz (by rw [hcls]; exact hf) rfl rfl hm hbody hdst ha hc he
    all_goals (rw [hsh] at h; dsimp only at h; cases h)

/-! ### The descriptors of the operations -/

theorem vmov_form : Table.forms5 292 = (vintSpec? 292).map specForm := by kernel_rfl
theorem vmov_mirror :
    (vintSpec? 292).bind (fun s => unM s.shape) = some RjArith.Api.rj_arith_v_mov_b32_w32 := by
  kernel_rfl

theorem vun_form (op : VUn) : Table.forms5 op.cls = (vintSpec? op.cls).map specForm := by
  cases op <;> kernel_rfl
theorem vun_mirror (op : VUn) : (vintSpec? op.cls).bind (fun s => unM s.shape) = some op.m := by
  cases op <;> kernel_rfl

theorem vbin_form (op : VBin) : Table.forms5 op.cls = (vintSpec? op.cls).map specForm := by
  cases op with | mk o v => cases o <;> cases v <;> kernel_rfl
theorem vbin_mirror (op : VBin) : (vintSpec? op.cls).bind (fun s => binM s.shape) = some op.m := by
  cases op with | mk o v => cases o <;> cases v <;> kernel_rfl

theorem vtern_form (op : VTern) : Table.forms5 op.cls = (vintSpec? op.cls).map specForm := by
  cases op <;> kernel_rfl
theorem vtern_mirror (op : VTern) :
    (vintSpec? op.cls).bind (fun s => ternM s.shape) = some op.m := by
  cases op <;> kernel_rfl

/-! ## VOPD: `v_dual_*`

A VOPD instruction (class 0) runs `Glue.Cdna5.Vopd.pair` on its words (`vopd_form`). The checks:
the decode, `PlainAlu`, the decode-time operand check `invalidOperands` false, and for each slot
its opcode, a 32-bit destination VGPR, its sources, and for BITOP2 the truth table
(`dslotB`). `Dual.instOk_dual` gives the writes `Dual.wDual`: both slots read their sources on the
state before the pair. -/

/-- The form of class 0: `Vopd::execute_impl` (`Glue.Cdna5.Vopd.pair`) on the words. -/
theorem vopd_form : Table.forms5 0 = RjIsa.Exec.Families.Cdna5.Vopd.table 0 := by kernel_rfl

theorem bitop2_mask (t : BitVec 8) : t.setWidth 64 &&& ~~~RjArith.Int.bitop3TableMask = 0 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_setWidth, BitVec.getLsbD_not,
    RjArith.Int.bitop3TableMask]
  by_cases h8 : i < 8
  · have key : ∀ i < 8, (255#64).getLsbD i = true := by decide
    simp [key i h8]
  · simp [BitVec.getLsbD_of_ge t i (by omega)]

/-- The decoded checks of one VOPD slot `x` as the operation `o` into `vD` from `a`, `c`: the
opcode, a 32-bit slot, the destination VGPR, the sources (a move reads no `src1`: `c` is
`.const 0`), and for BITOP2 the truth table `src2_imm`. -/
def dslotB (x : RjIsa.Exec.Cdna5.Vopd.Slot) (o : DOp) (D : Nat) (a c : SrcK) : Bool :=
  x.op == o.code && !x.wide && vgprOf? x.dst == some D && srcB x.src0 a &&
    match o with
    | .mov => c == .const 0
    | .bitop2 t => BitVec.ofNat 64 x.imm == t.setWidth 64 && srcB x.src1 c
    | _ => srcB x.src1 c

theorem dslotB_sound {x : RjIsa.Exec.Cdna5.Vopd.Slot} {o : DOp} {D : Nat} {a c : SrcK}
    (h : dslotB x o D a c = true) : Dual.SlotOkR x D o.F a c := by
  unfold dslotB at h
  simp only [Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨hop, hw⟩, hd⟩, ha⟩, hc⟩ := h
  have ha' := srcB_sound ha
  cases o with
  | mov =>
    simp only [beq_iff_eq] at hc
    subst hc
    exact Dual.slotOkR_mov hop hw hd ha'
  | add => exact Dual.slotOkR_int (Dual.runSlotR_add · · hop) mirrorD_add hw hd ha' (srcB_sound hc)
  | sub => exact Dual.slotOkR_int (Dual.runSlotR_sub · · hop) mirrorD_sub hw hd ha' (srcB_sound hc)
  | lshlrev =>
    exact Dual.slotOkR_int (Dual.runSlotR_lshlrev · · hop) mirrorD_lshlrev hw hd ha' (srcB_sound hc)
  | lshrrev =>
    exact Dual.slotOkR_int (Dual.runSlotR_lshrrev · · hop) mirrorD_lshrrev hw hd ha' (srcB_sound hc)
  | ashrrev =>
    exact Dual.slotOkR_int (Dual.runSlotR_ashrrev · · hop) mirrorD_ashrrev hw hd ha' (srcB_sound hc)
  | maxI => exact Dual.slotOkR_int (Dual.runSlotR_max · · hop) mirrorD_max hw hd ha' (srcB_sound hc)
  | minI => exact Dual.slotOkR_int (Dual.runSlotR_min · · hop) mirrorD_min hw hd ha' (srcB_sound hc)
  | bitop2 t =>
    simp only [Bool.and_eq_true, beq_iff_eq] at hc
    exact Dual.slotOkR_int (fun e st => by rw [Dual.runSlotR_bitop2 e st hop, hc.1])
      (mirrorD_bitop2 _ (bitop2_mask t) (VTern.bitop3_mods t) (VTern.bitop3_hi t)) hw hd ha'
      (srcB_sound hc.2)

/-- A VOPD instruction (`n` words at word `k`): slot X `x` into `vDX` from `aX`, `cX`, slot Y
`y` into `vDY` from `aY`, `cY`. -/
def vdualB (code : Array (BitVec 32)) (k : Nat) (x y : DOp) (n DX DY : Nat) (aX cX aY cY : SrcK) :
    Bool :=
  let d := dOf 0 code k n
  baseB code k d n && PlainAlu 0 && !Glue.Cdna5.Vopd.invalidOperands d.words &&
    dslotB (Glue.Cdna5.Vopd.slots d.words).1 x DX aX cX &&
    dslotB (Glue.Cdna5.Vopd.slots d.words).2 y DY aY cY

theorem vdualB_sound {code : Array (BitVec 32)} {k : Nat} {x y : DOp} {n DX DY : Nat}
    {aX cX aY cY : SrcK} (h : vdualB code k x y n DX DY aX cX aY cY = true) (b : BitVec 64) :
    InstOk b code k n (Dual.wDual DX x.F aX cX DY y.F aY cY) := by
  unfold vdualB at h
  simp only [Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at h
  obtain ⟨⟨⟨⟨hb, hp⟩, hinv⟩, hx⟩, hy⟩ := h
  have B := baseB_sound hb
  exact Dual.instOk_dual (d := dOf 0 code k n) hp B.hk B.hs B.dec B.hsz vopd_form rfl rfl rfl hinv
    (dslotB_sound hx) (dslotB_sound hy)

/-! ## Waits and instructions without writes

The body of a wait class is `sWaitSopp cls (simm i)` and that of a no-write class is empty, for
every instruction of the class (`wait_run`, `nop_run`, one evaluation per class). The checks:
the class, no TTMP destination (`lockedBody` then does not restore SCC), the immediate. -/

/-- The body of a class's form, when it is a body kernel. -/
def bodyOf? (c : Nat) : Option (WaveConfig → Cdna5.Inst → Body) :=
  match Table.forms5 c with
  | some f =>
    match f.kernel with
    | .body bd => some bd
    | .full _ => none
  | none => none

theorem bodyOf?_spec {c : Nat} {bd : WaveConfig → Cdna5.Inst → Body} (h : bodyOf? c = some bd) :
    ∃ f, Table.forms5 c = some f ∧ f.kernel = .body bd := by
  unfold bodyOf? at h
  split at h
  · rename_i f hf
    split at h
    · rename_i bd' hk
      cases h
      exact ⟨f, hf, hk⟩
    · cases h
  · cases h

/-- The run of a class's body on the instruction `i` and the read locations `g`. -/
def runOf (c : Nat) (i : Cdna5.Inst) (g : RjIsa.Operand.Loc → BitVec 64) :
    Option (Except Gap Result) :=
  (bodyOf? c).map fun bd => (ExceptT.run (bd cfg i)).run g

theorem bodyRun_of_runOf {d : Decode.Cdna5.DecodedInst} {r : Result}
    (hn : noTtmp (Step.Cdna5.instOfDecoded d).dsts = true)
    (h : ∀ g, runOf d.cls (Step.Cdna5.instOfDecoded d) g = some (.ok r)) (s : WaveState cfg) :
    bodyRun d s = .ok r := by
  have h := h (Operand.readLoc s)
  unfold runOf at h
  cases hb : bodyOf? d.cls with
  | none => rw [hb] at h; cases h
  | some bd =>
    rw [hb] at h
    simp only [Option.map_some, Option.some.injEq] at h
    obtain ⟨f, hf, hk⟩ := bodyOf?_spec hb
    exact bodyRun_of_noTtmp hf hk hn h

/-- The wait classes: `s_wait_loadcnt`, `s_wait_kmcnt`. -/
def waitClasses : List Nat := [171, 175]

theorem wait_run {c : Nat} (hc : c ∈ waitClasses) (i : Cdna5.Inst)
    (g : RjIsa.Operand.Loc → BitVec 64) :
    runOf c i g = some (.ok { writes := [], events :=
      [.waitFor (waitT c (Families.Cdna5.Sctrl.simm i))] }) := by
  simp only [waitClasses, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl <;> kernel_rfl

/-- A wait of class `cls` with the immediate `imm`. -/
def waitB (code : Array (BitVec 32)) (k cls n imm : Nat) : Bool :=
  let d := dOf cls code k n
  baseB code k d n && PlainAlu cls && waitClasses.contains cls &&
    noTtmp (Step.Cdna5.instOfDecoded d).dsts &&
    Families.Cdna5.Sctrl.simm (Step.Cdna5.instOfDecoded d) == imm

theorem waitB_sound {code : Array (BitVec 32)} {k cls n imm : Nat}
    (h : waitB code k cls n imm = true) (b : BitVec 64) : TI.Ok b code k (.wait cls n imm) := by
  simp only [waitB, Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem] at h
  obtain ⟨⟨⟨⟨hb, hp⟩, hc⟩, hn⟩, hi⟩ := h
  have B := baseB_sound hb
  refine wait_ok hp B.hk B.hs B.dec B.hsz (bodyRun_of_runOf hn fun g => ?_)
  rw [wait_run hc, hi]

/-- The classes without writes or wait target: `s_clause`, `s_delay_alu`, `s_wait_xcnt`,
`global_prefetch_b8`, `flat_prefetch_b8`, `s_prefetch_data`. -/
def nopClasses : List Nat := [141, 143, 173, 1602, 1507, 288]

theorem nop_run {c : Nat} (hc : c ∈ nopClasses) (i : Cdna5.Inst)
    (g : RjIsa.Operand.Loc → BitVec 64) :
    runOf c i g = some (.ok { writes := [] }) := by
  simp only [nopClasses, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl <;> kernel_rfl

/-- An instruction of class `cls` without writes or wait target. -/
def nopB (code : Array (BitVec 32)) (k cls n : Nat) : Bool :=
  let d := dOf cls code k n
  baseB code k d n && PlainAlu cls && nopClasses.contains cls &&
    noTtmp (Step.Cdna5.instOfDecoded d).dsts

theorem nopB_sound {code : Array (BitVec 32)} {k cls n : Nat}
    (h : nopB code k cls n = true) (b : BitVec 64) : TI.Ok b code k (.nop cls n) := by
  simp only [nopB, Bool.and_eq_true, List.contains_iff_mem] at h
  obtain ⟨⟨⟨hb, hp⟩, hc⟩, hn⟩ := h
  have B := baseB_sound hb
  exact nop_ok hp B.hk B.hs B.dec B.hsz (bodyRun_of_runOf hn fun g => nop_run hc _ g)

/-! ## Per-lane loads and stores -/

/-- The SADDR fields name an SGPR pair the wave owns (`SaddrOkL`). -/
def saddrB (F : Mem.Cdna5.Flat.Fields) : Bool :=
  decide (F.saddr ≤ RjIsa.Operand.Sel.modernNull) && F.saddr != RjIsa.Operand.Sel.modernNull &&
    decide (Glue.Mem.resolveScalarStorageRange cfg F.saddr 2 = some ⟨.sgpr, F.saddr, 2⟩) &&
    RjIsa.Operand.ownsSgpr cfg F.saddr 2

theorem saddrB_sound {F : Mem.Cdna5.Flat.Fields} (h : saddrB F = true) :
    @SaddrOkL RjLLVM.ISA.fillRegs F := by
  simp only [saddrB, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq] at h
  exact @SaddrOkL.mk RjLLVM.ISA.fillRegs F h.1.1.1 h.1.1.2 h.1.2 h.2

/-- The memory form of `global_load_b32`. -/
theorem lload_form : Table.forms5 1539 =
    some (Mem.Cdna5.memForm "global_load_b32" ((gloadSpec "global_load_b32").body {})) := by
  kernel_rfl

/-- The memory form of `global_store_b32`. -/
theorem lstore_form : Table.forms5 1545 =
    some (Mem.Cdna5.memForm "global_store_b32" ((gstoreSpec "global_store_b32" 1).body {})) := by
  kernel_rfl

/-- `global_load_b32 vD, vV, s[S:S+1] scale_offset` (class 1539). -/
def lloadB (code : Array (BitVec 32)) (k n D S V : Nat) : Bool :=
  let d := dOf 1539 code k n
  let F := Mem.Cdna5.Flat.Fields.ofWords d.words
  baseB code k d n && Machine.Cdna5.isMemClass 1539 &&
    decide ((Mem.Cdna5.Issue.metaOf (Step.Cdna5.instOfDecoded d)).map
      (fun v => (v.addressing, v.info.tokens)) = some (.global, [.loadcnt])) &&
    saddrB F && ownsVgpr cfg F.vaddr 1 && ownsVgpr cfg F.vdst 1 && F.vdst == D &&
    decide (D < 1024) && F.saddr == S && F.vaddr == V && scaleOf F 1 == 4 &&
    Mem.Cdna5.Flat.signedIoffset F == 0

theorem lloadB_sound {code : Array (BitVec 32)} {k n D S V : Nat}
    (h : lloadB code k n D S V = true) (b : BitVec 64) : TI.Ok b code k (.lload n D S V) := by
  simp only [lloadB, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hb, hm⟩, hmeta⟩, hF⟩, hoV⟩, hoD⟩, hD⟩, hD'⟩, hS⟩, hV⟩, hsc⟩, hI⟩ := h
  have B := baseB_sound hb
  exact lload_ok B.hk B.dec B.hsz hm lload_form hmeta (saddrB_sound hF) hoV hoD hD hD' hS hV hsc hI

/-- `global_store_b32 vV, vR, s[S:S+1] scale_offset` (class 1545). -/
def lstoreB (code : Array (BitVec 32)) (k n S V R : Nat) : Bool :=
  let d := dOf 1545 code k n
  let F := Mem.Cdna5.Flat.Fields.ofWords d.words
  baseB code k d n && Machine.Cdna5.isMemClass 1545 &&
    decide ((Mem.Cdna5.Issue.metaOf (Step.Cdna5.instOfDecoded d)).map
      (fun v => (v.addressing, v.info.tokens)) = some (.global, [.storecnt])) &&
    saddrB F && ownsVgpr cfg F.vaddr 1 && ownsVgpr cfg F.vsrc 1 && F.saddr == S &&
    F.vaddr == V && F.vsrc == R && scaleOf F 1 == 4 && Mem.Cdna5.Flat.signedIoffset F == 0

theorem lstoreB_sound {code : Array (BitVec 32)} {k n S V R : Nat}
    (h : lstoreB code k n S V R = true) (b : BitVec 64) : TI.Ok b code k (.lstore n S V R) := by
  simp only [lstoreB, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hb, hm⟩, hmeta⟩, hF⟩, hoV⟩, hoR⟩, hS⟩, hV⟩, hR⟩, hsc⟩, hI⟩ := h
  have B := baseB_sound hb
  exact lstore_ok B.hk B.dec B.hsz hm lstore_form hmeta (saddrB_sound hF) hoV hoR hS hV hR hsc hI

/-! ## Buffer loads and stores -/

/-- The V# SGPRs `s[R:R+3]` resolve and the wave owns them (`Buf.RsrcOk`). -/
def rsrcB (R : Nat) : Bool :=
  R != 104 &&
    decide (Glue.Mem.resolveScalarStorageRange cfg R 4 = some ⟨.sgpr, R, 4⟩) &&
    decide (Glue.Mem.resolveScalarStorageRange cfg R 1 = some ⟨.sgpr, R, 1⟩) &&
    decide (Glue.Mem.resolveScalarStorageRange cfg (R + 1) 1 = some ⟨.sgpr, R + 1, 1⟩) &&
    decide (Glue.Mem.resolveScalarStorageRange cfg (R + 2) 1 = some ⟨.sgpr, R + 2, 1⟩) &&
    decide (Glue.Mem.resolveScalarStorageRange cfg (R + 3) 1 = some ⟨.sgpr, R + 3, 1⟩) &&
    RjIsa.Operand.ownsSgpr cfg R 1 && RjIsa.Operand.ownsSgpr cfg (R + 1) 1 &&
    RjIsa.Operand.ownsSgpr cfg (R + 2) 1 && RjIsa.Operand.ownsSgpr cfg (R + 3) 1

theorem rsrcB_sound {R : Nat} (h : rsrcB R = true) : @Buf.RsrcOk RjLLVM.ISA.fillRegs R := by
  simp only [rsrcB, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hne, h4⟩, h0⟩, h1⟩, h2⟩, h3⟩, o0⟩, o1⟩, o2⟩, o3⟩ := h
  exact @Buf.RsrcOk.mk RjLLVM.ISA.fillRegs R hne h4 h0 h1 h2 h3 o0 o1 o2 o3

/-- The fields of a buffer access: SOFFSET `null`, `offen`, no `idxen`, the V# and the VGPR
offset (`Buf.FieldsOk`). -/
def bfieldsB (F : Mem.Cdna5.Vbuffer.Fields) : Bool :=
  !Mem.Cdna5.hasSmemOffset F.soffset && F.offen && !F.idxen && rsrcB F.rsrc &&
    ownsVgpr cfg F.vaddr 1

theorem bfieldsB_sound {F : Mem.Cdna5.Vbuffer.Fields} (h : bfieldsB F = true) :
    @Buf.FieldsOk RjLLVM.ISA.fillRegs F := by
  simp only [bfieldsB, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at h
  exact @Buf.FieldsOk.mk RjLLVM.ISA.fillRegs F h.1.1.1.1 h.1.1.1.2 h.1.1.2 (rsrcB_sound h.1.2) h.2

/-- The memory form of `buffer_load_b32`. -/
theorem bload_form : Table.forms5 1393 =
    some (Mem.Cdna5.memForm "buffer_load_b32" (Mem.Cdna5.Vbuffer.load 4 1 id)) := by
  kernel_rfl

/-- The memory form of `buffer_store_b32`. -/
theorem bstore_form : Table.forms5 1399 =
    some (Mem.Cdna5.memForm "buffer_store_b32" (Mem.Cdna5.Vbuffer.store 4 1)) := by
  kernel_rfl

/-- `buffer_load_b32 vD, vV, s[R:R+3], null offen offset:c` (class 1393). -/
def bloadB (code : Array (BitVec 32)) (k n D V R c : Nat) : Bool :=
  let d := dOf 1393 code k n
  let F := bfOf 1393 code k n
  baseB code k d n && Machine.Cdna5.isMemClass 1393 &&
    decide ((Mem.Cdna5.Issue.metaOf (Step.Cdna5.instOfDecoded d)).map
      (fun v => (v.addressing, v.info.tokens)) = some (.buffer, [.loadcnt])) &&
    bfieldsB F && ownsVgpr cfg F.vdata 1 && F.vdata == D && decide (D < 1024) && F.vaddr == V &&
    F.rsrc == R && F.ioffset == c && decide (c < 2 ^ 23)

theorem bloadB_sound {code : Array (BitVec 32)} {k n D V R c : Nat}
    (h : bloadB code k n D V R c = true) (b : BitVec 64) : TI.Ok b code k (.bload n D V R c) := by
  simp only [bloadB, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hb, hm⟩, hmeta⟩, hF⟩, hoD⟩, hD⟩, hD'⟩, hV⟩, hR⟩, hc⟩, hc'⟩ := h
  have B := baseB_sound hb
  exact bload_ok B.hk B.dec B.hsz hm bload_form hmeta (bfieldsB_sound hF) hoD hD hD' hV hR hc hc'

/-- `buffer_store_b32 vS, vV, s[R:R+3], null offen offset:c` (class 1399). -/
def bstoreB (code : Array (BitVec 32)) (k n V R S c : Nat) : Bool :=
  let d := dOf 1399 code k n
  let F := bfOf 1399 code k n
  baseB code k d n && Machine.Cdna5.isMemClass 1399 &&
    decide ((Mem.Cdna5.Issue.metaOf (Step.Cdna5.instOfDecoded d)).map
      (fun v => (v.addressing, v.info.tokens)) = some (.buffer, [.storecnt])) &&
    bfieldsB F && ownsVgpr cfg F.vdata 1 && F.vaddr == V && F.rsrc == R && F.vdata == S &&
    F.ioffset == c && decide (c < 2 ^ 23)

theorem bstoreB_sound {code : Array (BitVec 32)} {k n V R S c : Nat}
    (h : bstoreB code k n V R S c = true) (b : BitVec 64) : TI.Ok b code k (.bstore n V R S c) := by
  simp only [bstoreB, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hb, hm⟩, hmeta⟩, hF⟩, hoS⟩, hV⟩, hR⟩, hS⟩, hc⟩, hc'⟩ := h
  have B := baseB_sound hb
  exact bstore_ok B.hk B.dec B.hsz hm bstore_form hmeta (bfieldsB_sound hF) hoS hV hR hS hc hc'

/-! ## SALU operations (SCC written when the shape writes it)

A generated SALU class runs its entry's spec on the operands its slots pick (`genForm`), for
every instruction of the class. The checks: the operands do not cross a register region, no
TTMP destination, the spec's shape, the sources, the destination. -/

/-- The generated SALU entry of a class. -/
def saluEntry? (c : Nat) : Option Exec.Cdna5.Salu.Entry :=
  RjIsa.Exec.Gen.Cdna5.Salu.entries.find? (·.cls == c)

theorem salu_form (op : SOp) :
    Table.forms5 op.cls = (saluEntry? op.cls).map Families.Cdna5.Salu.genForm := by
  cases op <;> kernel_rfl

theorem salu_mirror (op : SOp) : (saluEntry? op.cls).map (·.spec.mirror) = some op.m := by
  cases op <;> kernel_rfl

/-- The operands an entry's slots pick from the instruction `i`. -/
abbrev saluOps (e : Exec.Cdna5.Salu.Entry) (i : Cdna5.Inst) : List Operand.Cdna5.Opnd :=
  e.ops.map (Exec.Cdna5.Salu.Slot.pick i.srcs i.dsts)

/-- A SALU operation `op` into `sD` from `a` (and `c` when it has two sources), SCC when its
shape writes it. -/
def saluB (code : Array (BitVec 32)) (k : Nat) (op : SOp) (n D : Nat) (a c : SrcK) : Bool :=
  let d := dOf op.cls code k n
  let i := Step.Cdna5.instOfDecoded d
  baseB code k d n && PlainAlu op.cls && noTtmp i.dsts &&
  match saluEntry? op.cls with
  | some e =>
    !((saluOps e i).any fun o => RjIsa.Operand.scalarPairCrossesRegion cfg o.ev) &&
      shapeOf e.spec == some op.sh && ssrcB (Exec.Cdna5.Salu.opAt (saluOps e i) 0) a &&
      (!op.sh.twoSrc || ssrcB (Exec.Cdna5.Salu.opAt (saluOps e i) 1) c) &&
      op.sh.dstOf (saluOps e i) == some D
  | none => false

theorem saluB_sound {code : Array (BitVec 32)} {k : Nat} {op : SOp} {n D : Nat} {a c : SrcK}
    (h : saluB code k op n D a c = true) (b : BitVec 64) :
    TI.Ok b code k (.vbin (.s op) n D a c) := by
  unfold saluB at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨hb, hp⟩, hn⟩, h⟩ := h
  have B := baseB_sound hb
  have hf := salu_form op
  have hm := salu_mirror op
  cases he : saluEntry? op.cls with
  | none => rw [he] at h; cases h
  | some e =>
    rw [he] at h hf hm
    dsimp only at h
    simp only [Option.map_some, Option.some.injEq] at hf hm
    simp only [Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true, beq_iff_eq,
      Bool.or_eq_true, Bool.not_eq_true'] at h
    obtain ⟨⟨⟨⟨hx, hsh⟩, ha⟩, hc⟩, hdst⟩ := h
    refine salu_ok (f := Families.Cdna5.Salu.genForm e) (sp := e.spec) hp B.hk B.hs B.dec B.hsz hf
      rfl rfl hx hn hsh hm (ssrcB_sound ha) (fun h2 => ?_) hdst
    rcases hc with hc | hc
    · rw [hc] at h2; cases h2
    · exact ssrcB_sound hc

/-! ## Scalar loads

The decoded checks of an `s_load`; the run of its body (an equality of functions of the read
locations) is in `semL1`/`semR1`. -/

/-- The name of the `s_load` class `c` (`smemCnt`). -/
def sloadName : Nat → String
  | 263 => "s_load_b32"
  | 264 => "s_load_b64"
  | 265 => "s_load_b128"
  | 266 => "s_load_b256"
  | 268 => "s_load_b96"
  | _ => ""

theorem sload_form {c cnt : Nat} (h : smemCnt c = some cnt) :
    Table.forms5 c = some (Mem.Cdna5.memForm (sloadName c) (Mem.Cdna5.Smem.load cnt 4 false)) := by
  unfold smemCnt at h
  split at h <;> cases h <;> kernel_rfl

/-- The memory type of the decoded instruction `d` (`s_load`). -/
abbrev sloadMt (d : Decode.Cdna5.DecodedInst) : Mtype :=
  let G := Mem.Cdna5.Smem.Fields.ofInst (Step.Cdna5.instOfDecoded d)
  Mem.Cdna5.mtypeFromFlagsGfx12 G.scope G.th

/-- The run of the body of an `s_load` of `cnt` dwords on the read locations. -/
abbrev sloadRun (d : Decode.Cdna5.DecodedInst) (cnt : Nat) :
    (Operand.Loc → BitVec 64) → Except Gap Mem.Cdna5.Res :=
  fun g => (ExceptT.run (Mem.Cdna5.Smem.load cnt 4 false cfg (Step.Cdna5.instOfDecoded d))).run g

/-- What the run of an `s_load` must be. -/
abbrev sloadRunR (d : Decode.Cdna5.DecodedInst) (D cnt S off : Nat) :
    (Operand.Loc → BitVec 64) → Except Gap Mem.Cdna5.Res :=
  fun g => .ok
    { result := { writes := [] },
      req := some (.scalar (sloadReq D cnt (sloadMt d) (sA S (off : Int) g))) }

/-- The decoded checks of `s_load` of class `cls` (`cnt` dwords into `s[D ..]`). -/
def sloadB (code : Array (BitVec 32)) (k cls n D cnt : Nat) : Bool :=
  let d := dOf cls code k n
  baseB code k d n && Machine.Cdna5.isMemClass cls && smemCnt cls == some cnt &&
    (match Mem.Cdna5.Issue.metaOf (Step.Cdna5.instOfDecoded d) with
     | some vt => kmTok vt.info.tokens
     | none => false) &&
    RjIsa.Operand.ownsSgpr cfg D cnt && decide (cnt ≤ 16) &&
    decide (∀ i < cnt, (Cell.sgpr (D + i)).InBounds cfg)

theorem sloadB_sound {code : Array (BitVec 32)} {k cls n D cnt S off : Nat}
    (h : sloadB code k cls n D cnt = true)
    (hrun : sloadRun (dOf cls code k n) cnt = sloadRunR (dOf cls code k n) D cnt S off)
    (b : BitVec 64) : TI.Ok b code k (.sload cls n D cnt S off) := by
  simp only [sloadB, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨hb, hm⟩, hc⟩, hmeta⟩, ho⟩, hsm⟩, hinb⟩ := h
  have B := baseB_sound hb
  split at hmeta
  · rename_i vt hvt
    exact sload_ok B.hk ⟨sloadName cls, sloadMt (dOf cls code k n), vt, B.dec, B.hsz, hm,
      sload_form hc, hvt, hmeta, fun g => congrFun hrun g⟩ ho hsm hinb
  · cases hmeta

/-! ## `s_mov_b64`

The decoded checks; the body, the reads and the writes (equalities of functions) are in
`semL1`/`semR1`. -/

/-- The decoded checks of `s_mov_b64 s[D:D+1], s[S:S+1]`. -/
def smovB (code : Array (BitVec 32)) (k D : Nat) : Bool :=
  let d := dOf 2 code k 1
  let i := Step.Cdna5.instOfDecoded d
  baseB code k d 1 &&
    !((movOps d).any fun o => RjIsa.Operand.scalarPairCrossesRegion cfg o.ev) &&
    noTtmp i.dsts && (RjIsa.Step.Cdna5.staticUb i).isEmpty && decide (D + 1 ≤ 101)

/-- The reads of `s_mov_b64` (`movOps`). -/
abbrev movReads (d : Decode.Cdna5.DecodedInst) :
    (Operand.Loc → BitVec 64) → List (BitVec 64) × List Operand.Write :=
  fun g =>
    (Glue.Cdna5.Scalar.readIns cfg (movOps d) RjIsa.Exec.Gen.Cdna5.Salu.sMovB64Sop1.ins).run g

abbrev movReadsR (S : Nat) : (Operand.Loc → BitVec 64) → List (BitVec 64) × List Operand.Write :=
  fun g => ([pack (cellOf g (.sgpr (S + 1))) (cellOf g (.sgpr S)), 0], [])

/-- The writes of `s_mov_b64` (`movOps`). -/
abbrev movWrites (d : Decode.Cdna5.DecodedInst) :
    (Operand.Loc → BitVec 64) → (String → BitVec 64) → List Operand.Write :=
  fun g v => (Glue.Cdna5.Scalar.writeOuts cfg (movOps d) v
    RjIsa.Exec.Gen.Cdna5.Salu.sMovB64Sop1.outs).run g

abbrev movWritesR (D : Nat) :
    (Operand.Loc → BitVec 64) → (String → BitVec 64) → List Operand.Write :=
  fun _ v =>
    [.word (.sgpr D) ((v "d").setWidth 32), .word (.sgpr (D + 1)) ((v "d" >>> 32).setWidth 32)]

theorem smovB_sound {code : Array (BitVec 32)} {k D S : Nat} (h : smovB code k D = true)
    (hbody : RjLLVM.Fill.movBody cfg (Step.Cdna5.instOfDecoded (dOf 2 code k 1)) =
      Glue.Cdna5.Scalar.runForm cfg RjIsa.Exec.Gen.Cdna5.Salu.sMovB64Sop1 (movOps (dOf 2 code k 1)))
    (hreads : movReads (dOf 2 code k 1) = movReadsR S)
    (hwrites : movWrites (dOf 2 code k 1) = movWritesR D)
    (b : BitVec 64) : TI.Ok b code k (.smov D S) := by
  simp only [smovB, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true,
    List.isEmpty_iff, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hb, hx⟩, hn⟩, hub⟩, hD⟩ := h
  have B := baseB_sound hb
  exact smov_ok B.hk B.hs B.dec B.hsz hbody hx (fun g => congrFun hreads g)
    (fun g v => congrFun (congrFun hwrites g) v) hn hub hD

/-! ## One instruction, a body -/

/-- The decoded checks of one instruction at word `k`. -/
def tiB (code : Array (BitVec 32)) (k : Nat) : TI → Bool
  | .sload cls n D cnt _ _ => sloadB code k cls n D cnt
  | .wait cls n imm => waitB code k cls n imm
  | .nop cls n => nopB code k cls n
  | .smov D _ => smovB code k D
  | .vmov n D a => vunB code k 292 n D a
  | .vbin (.bin op) n D a c => vbinB code k op.cls n D a c
  | .vbin (.un op) n D a _ => vunB code k op.cls n D a
  | .vbin (.s op) n D a c => saluB code k op n D a c
  | .vbin (.dual x y DY aY cY) n D a c => vdualB code k x y n D DY a c aY cY
  | .vtern op n D a c e => vternB code k op.cls op.mv n D a c e
  | .lload n D S V => lloadB code k n D S V
  | .lstore n S V R => lstoreB code k n S V R
  | .bload n D V R c => bloadB code k n D V R c
  | .bstore n V R S c => bstoreB code k n V R S c

/-- A value of some type: one side of a premise that is an equality (of functions). -/
abbrev Sem : Type 1 := (α : Type) × α

/-- The left sides of the premises of one instruction that are equalities of functions. -/
def semL1 (code : Array (BitVec 32)) (k : Nat) : TI → List Sem
  | .sload cls n _ cnt _ _ => [⟨_, sloadRun (dOf cls code k n) cnt⟩]
  | .smov _ _ => [⟨_, RjLLVM.Fill.movBody cfg (Step.Cdna5.instOfDecoded (dOf 2 code k 1))⟩,
      ⟨_, movReads (dOf 2 code k 1)⟩, ⟨_, movWrites (dOf 2 code k 1)⟩]
  | _ => []

/-- The right sides (`semL1`). -/
def semR1 (code : Array (BitVec 32)) (k : Nat) : TI → List Sem
  | .sload cls n D cnt S off => [⟨_, sloadRunR (dOf cls code k n) D cnt S off⟩]
  | .smov D S => [⟨_, Glue.Cdna5.Scalar.runForm cfg RjIsa.Exec.Gen.Cdna5.Salu.sMovB64Sop1
        (movOps (dOf 2 code k 1))⟩, ⟨_, movReadsR S⟩, ⟨_, movWritesR D⟩]
  | _ => []

theorem semL1_length (code : Array (BitVec 32)) (k : Nat) (i : TI) :
    (semL1 code k i).length = (semR1 code k i).length := by
  cases i <;> simp only [semL1, semR1, List.length_cons, List.length_nil]

theorem sem_eq {α : Type} {x y : α} (h : (⟨α, x⟩ : Sem) = ⟨α, y⟩) : x = y :=
  eq_of_heq (Sigma.mk.inj h).2

theorem tiB_sound {code : Array (BitVec 32)} {k : Nat} {i : TI} (h : tiB code k i = true)
    (hs : semL1 code k i = semR1 code k i) (b : BitVec 64) : TI.Ok b code k i := by
  cases i with
  | sload cls n D cnt S off =>
    simp only [semL1, semR1, List.cons.injEq, and_true] at hs
    exact sloadB_sound h (sem_eq hs) b
  | wait => exact waitB_sound h b
  | nop => exact nopB_sound h b
  | smov D S =>
    simp only [semL1, semR1, List.cons.injEq, and_true] at hs
    exact smovB_sound h (sem_eq hs.1) (sem_eq hs.2.1) (sem_eq hs.2.2) b
  | vmov n D a => exact (vunB_sound mirrorU_mov vmov_form vmov_mirror h b).w
  | vbin op n D a c =>
    cases op with
    | bin op => exact (vbinB_sound op.mirror (vbin_form op) (vbin_mirror op) h b).w
    | un op => exact (vunB_sound op.mirror (vun_form op) (vun_mirror op) h b).w
    | s op => exact saluB_sound h b
    | dual x y DY aY cY => exact (vdualB_sound h b).w
  | vtern op n D a c e => exact (vternB_sound op.mirror (vtern_form op) (vtern_mirror op) h b).w
  | lload => exact lloadB_sound h b
  | lstore => exact lstoreB_sound h b
  | bload => exact bloadB_sound h b
  | bstore => exact bstoreB_sound h b

/-- **The decoded checks of a body** from word `k`: each instruction (`tiB`), and the list ends
at the end of the code. -/
def factsB (code : Array (BitVec 32)) : Nat → List TI → Bool
  | k, [] => k == code.size
  | k, i :: P => tiB code k i && factsB code (k + i.size) P

/-- The left sides of the premises of a body that are equalities of functions (`semL1`). -/
def semL (code : Array (BitVec 32)) : Nat → List TI → List Sem
  | _, [] => []
  | k, i :: P => semL1 code k i ++ semL code (k + i.size) P

/-- The right sides (`semL`). -/
def semR (code : Array (BitVec 32)) : Nat → List TI → List Sem
  | _, [] => []
  | k, i :: P => semR1 code k i ++ semR code (k + i.size) P

/-- **The facts of a body from two evaluations**: the decoded checks (`factsB`), and the
premises that are equalities of functions (`semL`, `semR`). -/
theorem facts_of_check {code : Array (BitVec 32)} {k : Nat} {P : List TI}
    (h : factsB code k P = true) (hs : semL code k P = semR code k P) (b : BitVec 64) :
    BodyFacts b code k P := by
  induction P generalizing k with
  | nil =>
    simp only [factsB, beq_iff_eq] at h
    subst h
    exact .nil
  | cons i P ih =>
    simp only [factsB, Bool.and_eq_true] at h
    simp only [semL, semR] at hs
    obtain ⟨h1, h2⟩ := List.append_inj hs (semL1_length code k i)
    exact .cons (tiB_sound h.1 h1 b) (ih h.2 h2)

/-- **The analysis and the facts of a body from two evaluations**: `tgtAnalyze ps body = some r`
and the decoded checks of `r.prog` in one Boolean (one kernel evaluation decodes each window
once for both), and the premises that are equalities of functions (`semL`, `semR`). -/
theorem tgt_facts_of_check {ps : List Param} {code : Array (BitVec 32)} {r : TgtResult}
    (h : (decide (tgtAnalyze ps code = some r) && factsB code 0 r.prog) = true)
    (hs : semL code 0 r.prog = semR code 0 r.prog) :
    tgtAnalyze ps code = some r ∧ ∀ b, BodyFacts b code 0 r.prog := by
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1, facts_of_check h.2 hs⟩

end Check

/-! ## The tactics -/

/-- **The fact of one instruction** `TI.Ok b code k i` (`Check.tiB_sound`): the decoded checks
`Check.tiB code k i = true` by `decide +kernel`, and the premises that are equalities of
functions `Check.semL1 code k i = Check.semR1 code k i` by `kernel_rfl`. A fact that does not
hold makes the tactic fail. -/
macro "tgt_fact" : tactic => `(tactic| (
  refine Check.tiB_sound ?h ?hs _
  case h => decide +kernel
  case hs => kernel_rfl))

/-- **The facts of a body**: `∀ b, BodyFacts b body 0 P` for a concrete body and list `P`
(`Check.facts_of_check`): the decoded checks of all instructions and the end of the body
(`Check.factsB`) by one `decide +kernel`, and the premises that are equalities of functions
(`Check.semL`, `Check.semR`) by one `kernel_rfl`. A fact that does not hold (a decoded field that
differs from `P`'s) makes the tactic fail; nothing is assumed. -/
macro "tgt_facts" : tactic => `(tactic| (
  intro b
  refine Check.facts_of_check ?h ?hs b
  case h => decide +kernel
  case hs => kernel_rfl))

/-- **The analysis and the facts of a body**: `tgtAnalyze ps body = some r ∧ ∀ b, BodyFacts b body
0 r.prog` (`Check.tgt_facts_of_check`): the analysis and the decoded checks by one
`decide +kernel`, which decodes each instruction once for both, and the premises that are
equalities of functions by one `kernel_rfl`. -/
macro "tgt_check" : tactic => `(tactic| (
  refine Check.tgt_facts_of_check ?h ?hs
  case h => decide +kernel
  case hs => kernel_rfl))

end RjLLVM.Gen.Target
