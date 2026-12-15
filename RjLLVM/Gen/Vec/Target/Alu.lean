-- SPDX-License-Identifier: MIT
import RjLLVM.Gen.Vec.Target.Defs
import RjLLVM.Gen.Vec.Target.F32
import RjLLVM.Gen.Target.Check
import RjIsa.Logic.Cdna5.Auto.Vfp

/-!
# The vector class, target side: the VALU operations

The issue step of the three VALU operations of the vector kernels, in the form of
`RjLLVM.Gen.Target.Check` (a Boolean check of the decoded instruction at word `k`, which the
kernel evaluates, and its soundness lemma). lean-rj-isa has no mirror lemmas for them
(`tools/isadiff/auto5.py` does not cover them), so the entry facts are proved here.

* `pkmaxB`/`pkmaxB_sound`: `v_pk_max_i16 vD, a, c` (VOP3P, class 1168) with the decoded default
  modifiers (`op_sel` 0, `op_sel_hi` 3, `neg` 0, `neg_hi` 0, `clamp` 0) is `wBinary D pkMaxLane`.
  The class is a VFP body (`Gen.Cdna5.Vfp.vPkMaxI16Vop3p`): `binary32` (`exec_vfpBinary32`) of
  `rj_arith_v_pk_max_i16_w32` (`mirrorVB_pkmax`, from `RjArith.Int.Int16.arithmetic_lift`).
* `cvtu16B`/`cvtu16B_sound`: `v_cvt_u32_u16_e32 vD, vS.l` (VOP1 true16, class 382) is
  `wUnary D cvtU16Lane`. The VINT shape reads the source with the byte selection `0x3`
  (`vunB` accepts only `0xF`): `exec_unaryB`/`instOk_unaryB` take any selection that the lane
  function ignores (`cvtU16Lane_bytes`); the entry is `mirrorU_cvtu16`.
* `cvtbyteB`/`cvtbyteB_sound`: `v_cvt_f32_ubyteN_e32 vD, a` (VOP1, class `307 + N`, `N < 4`) is
  `wUnary D (f32Byte N)` on the waves whose MODE is `bodyMode` (`InstOkM`). The class is a VFP
  body with the DPP16/DPP8 dispatch (`kernelOf_off`) whose tail computes the entry's flags from
  MODE (`ubyteTail`, `ubyteFlags`) and runs `unary32` on byte `N` of the source
  (`exec_vfpUnary32`); the entry (`ubyteM N`) is `mirrorVU_ubyte`, from
  `RjLLVM.Gen.Vec.Target.cvtByteW32_bodyMode`.

Sources are any `SrcK` that `srcB` accepts (VGPRs, SGPRs, inline constants and literals). The
VFP operand lemmas of `RjIsa.Logic.Cdna5.Auto.Vfp` are stated for `WaveConfig.gfx1250Full`; this
file restates the ones it needs for the configuration of the kernels (`*R`).
-/

set_option maxRecDepth 100000

namespace RjLLVM.Gen.Vec.Target

open RjIsa RjIsa.Machine RjIsa.Exec RjIsa.Logic RjIsa.Logic.Cdna5 RjIsa.Logic.Cdna5.Auto
open RjIsa.Logic.Examples.Cdna5 RjIsa.Exec.Cdna5 RjIsa.Operand.Cdna5 RjIsa.Exec.Hand.Cdna5
open RjIsa.Exec.Cdna5 (Src)
open RjIsa.Exec.Cdna5.Vint (Spec Shape)
open RjIsa.Exec.Hand.Cdna5.Vint (specBody specForm runShape slotSrc evalMods bytesEval)
open RjIsa.Operand (Rd Write failed execMaskP readLoc)
open RjLLVM.Gen.Target RjLLVM.Gen.Target.Check
open RjIsa.Exec.Cdna5.Vfp (Call outCauses32 statusWords vgprs32 w1)
open RjLLVM.Gen.Vec (VBin)

set_option warn.classDefReducibility false
attribute [local instance high] RjLLVM.ISA.fillRegs
set_option hygiene false in
local notation "cfg" => @WaveConfig.gfx1250R RjLLVM.ISA.fillRegs

/-! ## `execute_unary32` with a source byte selection (VINT) -/

section
variable {s : WaveState cfg}

/-- The source of `execute_unary32` with the byte selection `aB`: the lanes of `srcInput32P`,
masked to the selected bytes when the source is SIMD-capable. -/
theorem srcInputBytes_run (a : Src) (e : BitVec 64) (aB : BitVec 4)
    (g : RjIsa.Operand.Loc → BitVec 64) :
    (srcInput32BytesP cfg a e aB).run g =
      if srcSimdCapable cfg a && aB != 0xF then
        (fun l => ((srcInput32P cfg a e).run g).1 l &&& RjIsa.Operand.byteBitMask aB,
          ((srcInput32P cfg a e).run g).2)
      else (srcInput32P cfg a e).run g := by
  unfold srcInput32BytesP
  simp only [Rd.run_bind, Rd.run_pure']

/-- `execute_unary32` of a lane-wise entry whose lane function ignores the bytes outside `aB`:
`F` of the source on the EXEC lanes of the destination. -/
theorem exec_unaryB (hb : s.vgprMsbMode = 0) (hwm : execOf s &&& s.vgprWriteMaskView = execOf s)
    {name : String} {m : RjArith.Mirror} {F : BitVec 32 → BitVec 32} {aB : BitVec 4}
    (hF : ∀ x, F (x &&& RjIsa.Operand.byteBitMask aB) = F x)
    {dst a : Opnd} {r : Nat}
    {va : Nat → BitVec 32} (hd : vgprOf? dst = some r) (ha : LaneSrc s a va) (hm : MirrorU m F) :
    (ExceptT.run (Glue.Cdna5.executeUnary32 cfg name m (cfg).arithmeticFlags 0 dst { o := a } aB
      0xF)).run (readLoc s) =
        .ok { writes := vWrites r (execOf s) (fun l => F (va l)) (List.range 32) } := by
  have hex : (execMaskP cfg).run (readLoc s) = execOf s := rfl
  by_cases h0 : execOf s = 0
  · have hz : vWrites r (execOf s) (fun l => F (va l)) (List.range 32) = [] :=
      vWrites_zero _ _ _ _ fun l => by rw [h0]; simp
    rw [hz]
    unfold Glue.Cdna5.executeUnary32
    simp only [run_bindX, run_liftRd, hex, h0]
    rfl
  · have h0' : (execOf s == 0) = false := by simpa using h0
    obtain ⟨hw1, hw2⟩ := srcInput_lane ha (execOf s)
    generalize hva : (srcInput32P cfg { o := a } (execOf s)).run (readLoc s) = va' at hw1 hw2
    obtain ⟨va', wa⟩ := va'
    simp only at hw1 hw2
    subst hw1
    have hsel : ∃ vs : Nat → BitVec 32,
        (srcInput32BytesP cfg { o := a } (execOf s) aB).run (readLoc s) = (vs, []) ∧
          ∀ l < 32, (execOf s).getLsbD l = true → F (vs l) = F (va l) := by
      rw [srcInputBytes_run, hva]
      split
      · exact ⟨_, rfl, fun l hl he => by show F (va' l &&& _) = _; rw [hF, hw2 l hl he]⟩
      · exact ⟨_, rfl, fun l hl he => by show F (va' l) = _; rw [hw2 l hl he]⟩
    obtain ⟨vs, hvs, hvl⟩ := hsel
    generalize hD : (Glue.Cdna5.bulkWritableP cfg dst 1).run (readLoc s) = D
    have hx : (if D then execOf s &&& s.vgprWriteMaskView else execOf s) = execOf s := by
      cases D <;> simp [hwm]
    have hm' := hm (execOf s) zeroLanes vs (execOf_lt s) (setWidth_ne (execOf_lt s) h0)
    unfold Glue.Cdna5.executeUnary32 Glue.Cdna5.vector32ResultP
    simp only [run_bindX, run_liftRd, hex, h0', Bool.false_eq_true, ↓reduceIte, hvs,
      failed_nil, hD, RjIsa.Operand.vgprWriteMaskP_run_state, hx, Bool.not_false,
      Rd.run_pure', run_pureX, bm15, Bool.true_and, Bool.true_or, Option.getD_none]
    rw [callMirror_ok hm']
    have hv : vWrites r (execOf s &&& s.vgprWriteMaskView)
        (outLane (RjArith.Lane.out1 "d" (RjArith.Vgpr.mapExec (BitVec.setWidth 32 (execOf s))
          (vgprOf32 zeroLanes) fun i => F ((vgprOf32 vs)[i]))) "d") (List.range 32) =
        vWrites r (execOf s) (fun l => F (va l)) (List.range 32) := by
      rw [hwm]
      apply vWrites_congr
      intro l hl he
      have hl' : l < 32 := List.mem_range.mp hl
      rw [Examples.Cdna5.outLane_out1, lane_mapExec _ _ _ hl', setWidth_getLsbD hl', he,
        ← hvl l hl' he]
      simp [vgprOf32]
    have hws : (if D = true then writeLanes32P cfg dst (execOf s)
        (outLane (RjArith.Lane.out1 "d" (RjArith.Vgpr.mapExec (BitVec.setWidth 32 (execOf s))
          (vgprOf32 zeroLanes) fun i => F ((vgprOf32 vs)[i]))) "d")
      else Glue.Cdna5.writeLanesBytesP cfg dst (execOf s)
        (outLane (RjArith.Lane.out1 "d" (RjArith.Vgpr.mapExec (BitVec.setWidth 32 (execOf s))
          (vgprOf32 zeroLanes) fun i => F ((vgprOf32 vs)[i]))) "d") 15).run (readLoc s) =
        vWrites r (execOf s) (fun l => F (va l)) (List.range 32) := by
      cases D
      · simp only [Bool.false_eq_true, ↓reduceIte, writeLanesBytesP_vgpr hb hd]
        exact hv
      · simp only [↓reduceIte, writeLanes32P_vgpr hb hd]
        exact hv
    simp only [run_bindX, run_liftRd, run_pureX, hws, List.nil_append]

end

/-- An `execute_unary32` instruction with the source bytes `aB` of a lane-wise entry whose lane
function ignores the other bytes. -/
theorem instOk_unaryB {b : BitVec 64} {code : Array (BitVec 32)} {k n : Nat}
    {d : Decode.Cdna5.DecodedInst} {f : Cdna5.Form} {bd : WaveConfig → Cdna5.Inst → Body}
    {name : String} {m : RjArith.Mirror} {F : BitVec 32 → BitVec 32} {aB : BitVec 4}
    {dst a : Opnd} {r : Nat} {ka : SrcK}
    (hp : PlainAlu d.cls = true) (hk : k < code.size) (hs : code.size < 2 ^ 32)
    (hd : Decode.Cdna5.decodeWindow Decode.Cdna5.gfx1250Features (code.extract k code.size) =
      .ok (d, n))
    (hsz : d.words.size = n) (hf : Table.forms5 d.cls = some f) (hkern : f.kernel = .body bd)
    (hsalu : f.isSalu = false) (hm : MirrorU m F)
    (hF : ∀ x, F (x &&& RjIsa.Operand.byteBitMask aB) = F x)
    (hbody : bd cfg (Step.Cdna5.instOfDecoded d) =
      Glue.Cdna5.executeUnary32 cfg name m (cfg).arithmeticFlags 0 dst { o := a } aB 0xF)
    (hdst : vgprOf? dst = some r) (ha : SrcIs a ka) :
    InstOk b code k n (wUnary r F ka) :=
  instOk_of_body hp hk hs hd hsz
    (fun s hr => bodyRun_of hf hkern hsalu (by
      rw [hbody]
      exact exec_unaryB hr.bank hr.wmEq hF hdst (laneSrc_srcIs hr.bank ha) hm))
    (plain_wUnary (vgprOf?_lt hdst) F ka)

/-! ## `v_cvt_u32_u16_e32 vD, vS.l` (class 382) -/

theorem cvtu16_form : Table.forms5 382 = (vintSpec? 382).map specForm := by kernel_rfl
theorem cvtu16_mirror :
    (vintSpec? 382).bind (fun s => unM s.shape) = some RjArith.Api.rj_arith_v_cvt_u32_u16_w32 := by
  kernel_rfl

theorem cvtU16Lane_and (x : BitVec 32) : cvtU16Lane x = x &&& 65535#32 := by
  apply BitVec.eq_of_toNat_eq
  simp [cvtU16Lane, BitVec.toNat_and]
  rw [show (65535 : Nat) = 2 ^ 16 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  omega

theorem mirrorU_cvtu16 : MirrorU RjArith.Api.rj_arith_v_cvt_u32_u16_w32 cvtU16Lane := by
  intro e d a he hne
  mirror_unfold [RjArith.Api.rj_arith_v_cvt_u32_u16_w32, readExec32 he, hne]
  simp only [cvtU16Lane_and]
  rfl

theorem cvtU16Lane_bytes (x : BitVec 32) :
    cvtU16Lane (x &&& RjIsa.Operand.byteBitMask 3) = cvtU16Lane x := by
  rw [show RjIsa.Operand.byteBitMask 3 = 65535#32 by decide, cvtU16Lane_and, cvtU16Lane_and,
    BitVec.and_assoc, BitVec.and_self]

/-- `v_cvt_u32_u16_e32 vD, a` (class 382, `n` words at word `k`) with the low half of its source
(`.l`: the byte selection `0x3`), into `vD`. -/
def cvtu16B (code : Array (BitVec 32)) (k n D : Nat) (a : SrcK) : Bool :=
  let d := dOf 382 code k n
  baseB code k d n && PlainAlu 382 && !Hand.Cdna5.Dpp.isModifierPath d &&
  match vintSpec? 382 with
  | some s =>
    match s.shape with
    | .unary _ mods dd sa aB dB =>
      modsOf d mods == 0 && bytesEval d 0 aB == 0x3 && bytesEval d 0 dB == 0xF &&
        vgprOf? (slotOf d dd).o == some D && slotB d sa a
    | _ => false
  | none => false

theorem cvtu16B_sound {code : Array (BitVec 32)} {k n D : Nat} {a : SrcK}
    (h : cvtu16B code k n D a = true) (b : BitVec 64) :
    InstOk b code k n (wUnary D cvtU16Lane a) := by
  have hf := cvtu16_form
  have hmir := cvtu16_mirror
  unfold cvtu16B at h
  simp only [Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at h
  obtain ⟨⟨⟨hb, hp⟩, hmod⟩, h⟩ := h
  have B := baseB_sound hb
  generalize hd : dOf 382 code k n = d at h B hmod
  have hcls : d.cls = 382 := by rw [← hd]
  cases hs : vintSpec? 382 with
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
          Glue.Cdna5.executeUnary32 cfg s.entry RjArith.Api.rj_arith_v_cvt_u32_u16_w32
            (cfg).arithmeticFlags 0 (slotOf d dd).o { o := (slotOf d sa).o } 0x3 0xF := by
        rw [specBody_inst hmod, hsh]
        show Glue.Cdna5.executeUnary32 _ _ _ _ (modsOf d mods) _ _ (bytesEval _ (modsOf d mods) aB)
          (bytesEval _ (modsOf d mods) dB) = _
        rw [hmv, haB, hdB, ← hsa]
      exact instOk_unaryB (d := d) (f := specForm s) (bd := specBody s) (by rw [hcls]; exact hp)
        B.hk B.hs B.dec B.hsz (by rw [hcls]; exact hf) rfl rfl mirrorU_cvtu16 cvtU16Lane_bytes
        hbody hdst ha
    all_goals (rw [hsh] at h; dsimp only at h; cases h)

/-! ## The VFP helpers `binary32` and `unary32` on a `fillRegs` wave

`RjIsa.Logic.Cdna5.Auto.Vfp` proves its operand lemmas for `WaveConfig.gfx1250Full`; the copies
below (`*R`) are the same proofs for the configuration of this file. -/

section
variable {s : WaveState cfg}

theorem readLanesAux_maskR {o : Opnd} {v : Nat → BitVec 32} (h : LaneSrc s o v) (m : BitVec 64) :
    ∀ ls : List Nat, (readLanesAux cfg o m ls).run (readLoc s) =
      (fun k => if k ∈ ls ∧ m.getLsbD k = true then v k else 0, [])
  | [] => by simp [readLanesAux]
  | l :: ls => by
    have ih := readLanesAux_maskR h m ls
    have e : (readLanesAux cfg o m (l :: ls)).run (readLoc s) =
        (fun k => if k = l then (if m.getLsbD l = true then v l else 0)
          else (if k ∈ ls ∧ m.getLsbD k = true then v k else 0), []) := by
      by_cases hl : m.getLsbD l = true
      · simp [readLanesAux, hl, h l, ih]
      · simp [readLanesAux, hl, ih]
    rw [e]
    congr 1
    funext k
    by_cases hk : k = l
    · subst hk; simp
    · simp [hk]

theorem srcInput_maskR {o : Opnd} {v : Nat → BitVec 32} (h : LaneSrc s o v) (m : BitVec 64) :
    (srcInput32P cfg { o } m).run (readLoc s) = (maskL m v, []) := by
  by_cases hm : m = 0
  · subst hm
    simp only [srcInput32P, vectorInput32P, beq_self_eq_true, ↓reduceIte, Rd.run_pure',
      Prod.mk.injEq, and_true]
    funext k
    simp [maskL]
  · have hm' : (m == 0) = false := by simpa using hm
    simp only [srcInput32P, vectorInput32P, hm', Bool.false_eq_true, ↓reduceIte]
    rw [readLanesAux_maskR h m]
    simp only [Prod.mk.injEq, and_true]
    funext k
    simp [maskL, show (cfg).lanes = 32 from rfl]

theorem simdBase_vgprR (hb : s.vgprMsbMode = 0) {o : Opnd} {r : Nat} (h : vgprOf? o = some r) :
    (simdVgprBaseP cfg o true).run (readLoc s) = some r := by
  obtain ⟨hr, -, -, hp, hpd, hoff, -⟩ := vgprOf?_spec h
  simp [simdVgprBaseP, resolvedVgprOffsetExecP, hr, hp, hpd, resolvedVgprOffsetP, hoff,
    RjIsa.Operand.Cdna5.applyGprIdxP_run_cdna5 (c := cfg) rfl,
    RjIsa.Operand.Cdna5.vgprMsbForRoleP_run, msb0 hb]

end

theorem regWords32_oneR (r : Nat) (M : BitVec 64) (val : Nat → Nat → BitVec 32) :
    RjIsa.Exec.Cdna5.Vfp.regWords32 cfg r M val 1 = vWrites r M (val 0) (List.range 32) := by
  simp [RjIsa.Exec.Cdna5.Vfp.regWords32, vWrites, show (cfg).lanes = 32 from rfl]

theorem regs32_oneR (r : Nat) (g : RjIsa.Operand.Loc → BitVec 64) :
    (RjIsa.Exec.Cdna5.Vfp.regs32 cfg r 1).run g =
      [(RjIsa.Exec.Cdna5.Vfp.regLanes r (List.range 32)).run g] := by
  simp [RjIsa.Exec.Cdna5.Vfp.regs32, show (cfg).lanes = 32 from rfl]

/-- An instruction whose body yields `W s` without ALU causes or events on every `Ready` state
(`RjIsa.Logic.Cdna5.Auto.instOk_of_run` for this configuration). -/
theorem instOk_of_runR {b : BitVec 64} {code : Array (BitVec 32)} {k n : Nat}
    {d : Decode.Cdna5.DecodedInst} {W : WaveState cfg → List Write}
    (hp : PlainAlu d.cls = true) (hk : k < code.size) (hs : code.size < 2 ^ 32)
    (hd : Decode.Cdna5.decodeWindow Decode.Cdna5.gfx1250Features (code.extract k code.size) =
      .ok (d, n))
    (hsz : d.words.size = n)
    (hb : ∀ s : WaveState cfg, Ready s → ∃ res : Result, bodyRun d s = .ok res ∧
      res.writes = W s ∧ res.causes = 0 ∧ res.events = [])
    (hw : ∀ s : WaveState cfg, PlainW (W s)) : InstOk b code k n W := by
  refine ⟨hk, fun s hr hpc => ⟨hw s, ?_⟩⟩
  obtain ⟨res, hrun, hwr, hc, he⟩ := hb s hr
  have hok : BodyOk d s := BodyOk.of_run hrun hc he (hwr ▸ hw s)
  rw [step_alu hp hr (by rw [hpc]; exact Examples.V5.fetch_at b code k hk hs) hd hsz hok,
    writesOf_of_run hrun, hwr]

/-- `instOk_of_runR` on the waves whose MODE is `m`. -/
theorem instOkM_of_run {b : BitVec 64} {code : Array (BitVec 32)} {k n : Nat}
    {d : Decode.Cdna5.DecodedInst} {W : WaveState cfg → List Write} {m : BitVec 32}
    (hp : PlainAlu d.cls = true) (hk : k < code.size) (hs : code.size < 2 ^ 32)
    (hd : Decode.Cdna5.decodeWindow Decode.Cdna5.gfx1250Features (code.extract k code.size) =
      .ok (d, n))
    (hsz : d.words.size = n)
    (hb : ∀ s : WaveState cfg, Ready s → s.mode = m → ∃ res : Result, bodyRun d s = .ok res ∧
      res.writes = W s ∧ res.causes = 0 ∧ res.events = [])
    (hw : ∀ s : WaveState cfg, PlainW (W s)) : InstOkM b code k n W m := by
  refine ⟨hk, fun s hr hm hpc => ⟨hw s, ?_⟩⟩
  obtain ⟨res, hrun, hwr, hc, he⟩ := hb s hr hm
  have hok : BodyOk d s := BodyOk.of_run hrun hc he (hwr ▸ hw s)
  rw [step_alu hp hr (by rw [hpc]; exact Examples.V5.fetch_at b code k hk hs) hd hsz hok,
    writesOf_of_run hrun, hwr]

/-- A two-source entry called by `binary32` (modifier word 0, flags `flags`) whose `d` on the
EXEC lanes is `F a b`, whatever the destination's old value. -/
def MirrorVB (m : RjArith.Mirror) (flags : BitVec 64) (F : BitVec 32 → BitVec 32 → BitVec 32) :
    Prop :=
  ∀ (e : BitVec 64) (d va vb : Nat → BitVec 32), e.toNat < 2 ^ 32 → e.setWidth 32 ≠ 0#32 →
    ∃ out, m (vfpFrame 0 flags e d va vb) = .ok out ∧
      ∀ l < 32, e.getLsbD l = true → outLane out "d" l = F (va l) (vb l)

/-- The call frame of a `unary32` entry call (modifier word 0). -/
def vfpFrame1 (flags e : BitVec 64) (d va : Nat → BitVec 32) : RjArith.Frame :=
  .complete flags (some 0) (some e.toNat)
    ([("d", vgprs32 [d])] ++ [("a", w1 va)] ++ [] ++ statusWords ++ [("mode", .ofWord (0 : BitVec 64))])

/-- A one-source entry called by `unary32` (modifier word 0, flags `flags`) whose `d` on the EXEC
lanes is `F a`, whatever the destination's old value. -/
def MirrorVU (m : RjArith.Mirror) (flags : BitVec 64) (F : BitVec 32 → BitVec 32) : Prop :=
  ∀ (e : BitVec 64) (d va : Nat → BitVec 32), e.toNat < 2 ^ 32 → e.setWidth 32 ≠ 0#32 →
    ∃ out, m (vfpFrame1 flags e d va) = .ok out ∧
      ∀ l < 32, e.getLsbD l = true → outLane out "d" l = F (va l)

section
variable {s : WaveState cfg}

/-- `binary32` without modifiers and packed signs, whole-word sources and destination: `F` of the
sources on the EXEC lanes of the destination VGPR. -/
theorem exec_vfpBinary32 (hb : s.vgprMsbMode = 0)
    (hwm : execOf s &&& s.vgprWriteMaskView = execOf s)
    {name : String} {m : RjArith.Mirror} {flags : BitVec 64}
    {F : BitVec 32 → BitVec 32 → BitVec 32} {dst a b : Opnd} {r : Nat}
    {va vb : Nat → BitVec 32} (hd : vgprOf? dst = some r) (ha : LaneSrc s a va)
    (hbs : LaneSrc s b vb) (hm : MirrorVB m flags F) :
    ∃ res : Result, (ExceptT.run (Glue.Cdna5.Vfp.binary32 cfg ⟨name, m⟩ flags 0 dst { o := a }
      { o := b } 0xF 0 0xF false)).run (readLoc s) = .ok res ∧
      res.writes = vWrites r (execOf s) (fun l => F (va l) (vb l)) (List.range 32) ∧
      res.causes = 0 ∧ res.events = [] := by
  have hex : (execMaskP cfg).run (readLoc s) = execOf s := rfl
  by_cases h0 : execOf s = 0
  · refine ⟨{ writes := [] }, ?_, ?_, rfl, rfl⟩
    · unfold Glue.Cdna5.Vfp.binary32
      simp only [run_bindX, run_liftRd, hex, h0, beq_self_eq_true, ↓reduceIte]
      rfl
    · exact (vWrites_zero _ _ _ _ fun l => by rw [h0]; simp).symm
  have h0' : (execOf s == 0) = false := by simpa using h0
  unfold Glue.Cdna5.Vfp.binary32
  simp only [run_bindX, run_liftRd, hex, h0', Bool.false_eq_true, ↓reduceIte,
    Glue.Cdna5.Vfp.vin32, bm15, srcInput_maskR ha, srcInput_maskR hbs, List.append_nil,
    show ((0 : BitVec 32) != 0) = false from rfl, Bool.true_or]
  have hw32 : ((cfg).waveSize != .w32) = false := rfl
  unfold Glue.Cdna5.Vfp.runCall Glue.Cdna5.Vfp.publish
  generalize hD : (Glue.Cdna5.bulkWritableP cfg dst 1).run (readLoc s) = D
  simp only [run_bindX, run_liftRd, hw32, Bool.false_eq_true, ↓reduceIte, failed_nil, bm15,
    Bool.true_or, Bool.true_and, hD, simdBase_vgprR hb hd, Option.getD_some]
  cases D
  · obtain ⟨out, hout, hl⟩ := hm (execOf s) (fun _ => 0) (maskL (execOf s) va)
      (maskL (execOf s) vb) (execOf_lt s) (setWidth_ne (execOf_lt s) h0)
    simp only [Bool.false_eq_true, ↓reduceIte, run_bindX, run_pureX, Cdna5.Vfp.Call.initD,
      Cdna5.Vfp.invoke]
    erw [callMirror_ok hout]
    simp only [failed_nil, Bool.false_eq_true, ↓reduceIte, run_bindX, run_liftRd,
      writeLanesBytesP_vgpr hb hd, hwm, run_pureX, Examples.Cdna5.failed_vWrites, Bool.not_false,
      beq_self_eq_true, List.nil_append, List.append_nil, Bool.false_and]
    refine ⟨_, rfl, ?_, rfl, rfl⟩
    apply vWrites_congr
    intro l hl' he
    have hl'' := List.mem_range.1 hl'
    rw [outLaneReg_zero, hl l hl'' he]
    simp [maskL, hl'', he]
  · obtain ⟨out, hout, hl⟩ := hm (execOf s)
      ((RjIsa.Exec.Cdna5.Vfp.regLanes r (List.range 32)).run (readLoc s))
      (maskL (execOf s) va) (maskL (execOf s) vb) (execOf_lt s) (setWidth_ne (execOf_lt s) h0)
    simp only [↓reduceIte, run_bindX, run_liftRd, RjIsa.Operand.vgprWriteMaskP_run_state, hwm,
      regs32_oneR, Cdna5.Vfp.Call.initD, Cdna5.Vfp.invoke]
    erw [callMirror_ok hout]
    simp only [run_pureX, regWords32_oneR, Examples.Cdna5.failed_vWrites, Bool.not_false,
      ↓reduceIte, beq_self_eq_true, List.nil_append, List.append_nil, Bool.false_and,
      Bool.false_eq_true]
    refine ⟨_, rfl, ?_, rfl, rfl⟩
    apply vWrites_congr
    intro l hl' he
    have hl'' := List.mem_range.1 hl'
    rw [outLaneReg_zero, hl l hl'' he]
    simp [maskL, hl'', he]

/-- `unary32` without modifiers, with the source bytes `bm` (not all four) and a whole-word
destination, of an entry whose lane function ignores the other bytes: `F` of the source on the
EXEC lanes of the destination VGPR. -/
theorem exec_vfpUnary32 (hb : s.vgprMsbMode = 0)
    (hwm : execOf s &&& s.vgprWriteMaskView = execOf s)
    {name : String} {m : RjArith.Mirror} {flags : BitVec 64} {F : BitVec 32 → BitVec 32}
    {bm : BitVec 4} (hbm : (bm == 0xF) = false)
    (hF : ∀ x, F (x &&& RjIsa.Operand.byteBitMask bm) = F x)
    {dst a : Opnd} {r : Nat} {va : Nat → BitVec 32} (hd : vgprOf? dst = some r)
    (ha : LaneSrc s a va) (hm : MirrorVU m flags F) :
    ∃ res : Result, (ExceptT.run (Glue.Cdna5.Vfp.unary32 cfg ⟨name, m⟩ flags 0 dst { o := a }
      bm 0xF)).run (readLoc s) = .ok res ∧
      res.writes = vWrites r (execOf s) (fun l => F (va l)) (List.range 32) ∧
      res.causes = 0 ∧ res.events = [] := by
  have hex : (execMaskP cfg).run (readLoc s) = execOf s := rfl
  by_cases h0 : execOf s = 0
  · refine ⟨{ writes := [] }, ?_, ?_, rfl, rfl⟩
    · unfold Glue.Cdna5.Vfp.unary32
      simp only [run_bindX, run_liftRd, hex, h0, beq_self_eq_true, ↓reduceIte]
      rfl
    · exact (vWrites_zero _ _ _ _ fun l => by rw [h0]; simp).symm
  have h0' : (execOf s == 0) = false := by simpa using h0
  have hsel : ∃ vs : Nat → BitVec 32,
      (Glue.Cdna5.Vfp.vin32 cfg { o := a } (execOf s) bm).run (readLoc s) = (vs, []) ∧
        ∀ l < 32, (execOf s).getLsbD l = true → F (vs l) = F (va l) := by
    simp only [Glue.Cdna5.Vfp.vin32, hbm, Bool.false_eq_true, ↓reduceIte]
    rw [srcInputBytes_run, srcInput_maskR ha]
    have hml : ∀ l < 32, (execOf s).getLsbD l = true → maskL (execOf s) va l = va l :=
      fun l hl he => by simp [maskL, hl, he]
    split
    · exact ⟨_, rfl, fun l hl he => by
        show F (maskL (execOf s) va l &&& _) = _
        rw [hF, hml l hl he]⟩
    · exact ⟨_, rfl, fun l hl he => by
        show F (maskL (execOf s) va l) = _
        rw [hml l hl he]⟩
  obtain ⟨vs, hvs, hvl⟩ := hsel
  unfold Glue.Cdna5.Vfp.unary32
  simp only [run_bindX, run_liftRd, hex, h0', Bool.false_eq_true, ↓reduceIte, hvs, bm15]
  have hw32 : ((cfg).waveSize != .w32) = false := rfl
  unfold Glue.Cdna5.Vfp.runCall Glue.Cdna5.Vfp.publish
  generalize hD : (Glue.Cdna5.bulkWritableP cfg dst 1).run (readLoc s) = D
  simp only [run_bindX, run_liftRd, hw32, Bool.false_eq_true, ↓reduceIte, failed_nil, bm15,
    Bool.true_or, Bool.true_and, hD, simdBase_vgprR hb hd, Option.getD_some]
  cases D
  · obtain ⟨out, hout, hl⟩ := hm (execOf s) (fun _ => 0) vs (execOf_lt s)
      (setWidth_ne (execOf_lt s) h0)
    simp only [Bool.false_eq_true, ↓reduceIte, run_bindX, run_pureX, Cdna5.Vfp.Call.initD,
      Cdna5.Vfp.invoke]
    erw [callMirror_ok hout]
    simp only [failed_nil, Bool.false_eq_true, ↓reduceIte, run_bindX, run_liftRd,
      writeLanesBytesP_vgpr hb hd, hwm, run_pureX, Examples.Cdna5.failed_vWrites, Bool.not_false,
      beq_self_eq_true, List.nil_append, List.append_nil, Bool.false_and]
    refine ⟨_, rfl, ?_, rfl, rfl⟩
    apply vWrites_congr
    intro l hl' he
    have hl'' := List.mem_range.1 hl'
    rw [outLaneReg_zero, hl l hl'' he, hvl l hl'' he]
  · obtain ⟨out, hout, hl⟩ := hm (execOf s)
      ((RjIsa.Exec.Cdna5.Vfp.regLanes r (List.range 32)).run (readLoc s)) vs (execOf_lt s)
      (setWidth_ne (execOf_lt s) h0)
    simp only [↓reduceIte, run_bindX, run_liftRd, RjIsa.Operand.vgprWriteMaskP_run_state, hwm,
      regs32_oneR, Cdna5.Vfp.Call.initD, Cdna5.Vfp.invoke]
    erw [callMirror_ok hout]
    simp only [run_pureX, regWords32_oneR, Examples.Cdna5.failed_vWrites, Bool.not_false,
      ↓reduceIte, beq_self_eq_true, List.nil_append, List.append_nil, Bool.false_and,
      Bool.false_eq_true]
    refine ⟨_, rfl, ?_, rfl, rfl⟩
    apply vWrites_congr
    intro l hl' he
    have hl'' := List.mem_range.1 hl'
    rw [outLaneReg_zero, hl l hl'' he, hvl l hl'' he]

end

/-! ## The decoded operands of a VFP class body -/

/-- Source `j` of the decoded instruction `d` as the generated VFP bodies read it. -/
abbrev vsrc (d : Decode.Cdna5.DecodedInst) (j : Nat) : Src :=
  srcAt (Src.ofList (Step.Cdna5.instOfDecoded d).srcs) j

/-- The destination of the decoded instruction `d` as the generated VFP bodies read it. -/
abbrev vdst (d : Decode.Cdna5.DecodedInst) : Opnd := opnd (Step.Cdna5.instOfDecoded d).dsts 0

/-- Source `j`: unstaged, read as `k`. -/
def vsrcB (d : Decode.Cdna5.DecodedInst) (j : Nat) (k : SrcK) : Bool :=
  (vsrc d j).staged.isNone && srcB (vsrc d j).o k

theorem vsrcB_sound {d : Decode.Cdna5.DecodedInst} {j : Nat} {k : SrcK} (h : vsrcB d j k = true) :
    vsrc d j = { o := (vsrc d j).o } ∧ SrcIs (vsrc d j).o k := by
  simp only [vsrcB, Bool.and_eq_true] at h
  exact ⟨src_eta h.1, srcB_sound h.2⟩

/-! ## `v_pk_max_i16 vD, a, c` (VOP3P, class 1168) -/

theorem pkmax_form : Table.forms5 1168 = some (Families.Cdna5.Vfp.valu "v_pk_max_i16" fun c i =>
    Glue.Cdna5.Vfp.kernelOf c i "v_pk_max_i16" .none {} Gen.Cdna5.Vfp.vPkMaxI16Vop3p) := by
  kernel_rfl

theorem setWidth_signExtend16 (a : BitVec 16) : (a.signExtend 64).setWidth 16 = a := by
  ext i hi
  simp [BitVec.getElem_setWidth, BitVec.getLsbD_signExtend, hi]
  omega

/-- The signed 16-bit maximum of lean-rj-arith (no CLAMP) is `VBin.f .smax`. Proved without
`RjArith.Int.Int16.element_minmax`, whose `bv_decide` proof adds a native-evaluation axiom. -/
theorem element_max (a b : BitVec 16) :
    RjArith.Int.Int16.element .max true false a b = VBin.f .smax a b := by
  simp only [RjArith.Int.Int16.element, RjArith.Int.Int16.widen, ↓reduceIte,
    RjArith.Int.ArithBits.smaximum, VBin.f, BitVec.slt, BitVec.sle,
    BitVec.toInt_signExtend_of_le (show 16 ≤ 64 by omega)]
  by_cases h : a.toInt < b.toInt
  · simp [h, show ¬ b.toInt ≤ a.toInt by omega, setWidth_signExtend16]
  · simp [h, show b.toInt ≤ a.toInt by omega, setWidth_signExtend16]

theorem halfOf_lo (a : BitVec 32) : RjArith.Float.Half.halfOf a false = a.extractLsb' 0 16 := by
  apply BitVec.eq_of_toNat_eq
  simp [RjArith.Float.Half.halfOf]

theorem halfOf_hi (a : BitVec 32) : RjArith.Float.Half.halfOf a true = a.extractLsb' 16 16 := by
  apply BitVec.eq_of_toNat_eq
  simp [RjArith.Float.Half.halfOf, Nat.shiftRight_eq_div_pow]

/-- The packed signed maximum without half selectors and CLAMP is `pkMaxLane`. -/
theorem pkMax_lane (a b : BitVec 32) :
    RjArith.Int.Int16.lane .max true true 0#64 a b = pkMaxLane a b := by
  simp only [RjArith.Int.Int16.lane, BitVec.zero_and, ↓reduceIte,
    show ((0#64) != (0 : BitVec 64)) = false from rfl,
    show ((0#64) == (0 : BitVec 64)) = true from rfl,
    halfOf_lo, halfOf_hi, element_max, pkMaxLane]

theorem mirrorVB_pkmax :
    MirrorVB RjArith.Api.rj_arith_v_pk_max_i16_w32 (cfg).arithmeticFlags pkMaxLane := by
  intro e d va vb he _
  have hrun : RjArith.Api.rj_arith_v_pk_max_i16_w32 (vfpFrame 0 (cfg).arithmeticFlags e d va vb) =
      .ok (RjArith.MirrorOut.vgpr "d" .int (RjArith.Vgpr.mapExec (e.setWidth 32) (vgprOf32 d)
        fun i => pkMaxLane ((vgprOf32 va)[i]) ((vgprOf32 vb)[i]))) := by
    simp only [vfpFrame, w1, vgprs32_one]
    frame_simp [RjArith.Api.rj_arith_v_pk_max_i16_w32, readExec32 he, lookupStatus,
      RjArith.Api.IntegerArith.vop2, RjArith.Api.IntegerArith.prologue, flags5]
    rw [RjArith.Int.Int16.arithmetic_lift _ _ _ _ _ _ _ _ _ (by decide) (by simp [validate0])]
    simp only [↓reduceIte, RjArith.Int.Int16.selectorMode, pkMax_lane]
    rfl
  refine ⟨_, hrun, fun l hl hel => ?_⟩
  rw [outLane_vgprOut, lane_mapExec _ _ _ hl]
  simp [vgprOf32, hl, hel]

/-- `v_pk_max_i16 vD, a, c` (class 1168, `n` words at word `k`) with the decoded default
modifiers (`op_sel:[0,0]`, `op_sel_hi:[1,1]`, no `neg_lo`/`neg_hi`, no `clamp`). -/
def pkmaxB (code : Array (BitVec 32)) (k n D : Nat) (a c : SrcK) : Bool :=
  let d := dOf 1168 code k n
  baseB code k d n && PlainAlu 1168 && d.get "clamp" == 0 && d.get "opsel" == 0 &&
    d.get "opsel_hi" == 3 && d.get "neg" == 0 && d.get "neg_hi" == 0 &&
    vgprOf? (vdst d) == some D && vsrcB d 0 a && vsrcB d 1 c

/-- The body of class 1168 with the default modifiers: `binary32` without modifiers and packed
signs. -/
theorem pkmax_body {d : Decode.Cdna5.DecodedInst} (h1 : d.get "clamp" = 0) (h2 : d.get "opsel" = 0)
    (h3 : d.get "opsel_hi" = 3) (h4 : d.get "neg" = 0) (h5 : d.get "neg_hi" = 0) :
    Glue.Cdna5.Vfp.kernelOf cfg (Step.Cdna5.instOfDecoded d) "v_pk_max_i16" .none {}
        Gen.Cdna5.Vfp.vPkMaxI16Vop3p =
      Glue.Cdna5.Vfp.binary32 cfg ⟨"rj_arith_v_pk_max_i16_w32", RjArith.Api.rj_arith_v_pk_max_i16_w32⟩
        (cfg).arithmeticFlags 0 (vdst d) (vsrc d 0) (vsrc d 1) 0xF 0 0xF false := by
  have e : ({ cls := (Step.Cdna5.instOfDecoded d).cls, words := (Step.Cdna5.instOfDecoded d).words } :
      Decode.Cdna5.DecodedInst) = d := rfl
  show Gen.Cdna5.Vfp.vPkMaxI16Vop3p cfg (Step.Cdna5.instOfDecoded d) Dpp.Ctx.plain
    (Src.ofList (Step.Cdna5.instOfDecoded d).srcs) = _
  simp only [Gen.Cdna5.Vfp.vPkMaxI16Vop3p, Cdna5.Vfp.fld, e, h1, h2, h3, h4, h5]
  rfl

theorem pkmaxB_sound {code : Array (BitVec 32)} {k n D : Nat} {a c : SrcK}
    (h : pkmaxB code k n D a c = true) (b : BitVec 64) :
    InstOk b code k n (wBinary D pkMaxLane a c) := by
  unfold pkmaxB at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hb, hp⟩, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, hdst⟩, ha⟩, hc⟩ := h
  have B := baseB_sound hb
  generalize hd : dOf 1168 code k n = d at B h1 h2 h3 h4 h5 hdst ha hc
  have hcls : d.cls = 1168 := by rw [← hd]
  obtain ⟨hsa, ha⟩ := vsrcB_sound ha
  obtain ⟨hsc, hc⟩ := vsrcB_sound hc
  refine instOk_of_runR (d := d) (by rw [hcls]; exact hp) B.hk B.hs B.dec B.hsz
    (fun s hr => ?_) (plain_wBinary (vgprOf?_lt hdst) _ a c)
  have hbody := pkmax_body h1 h2 h3 h4 h5
  rw [hsa, hsc] at hbody
  obtain ⟨res, hrun, hw, hc', he⟩ := exec_vfpBinary32 (name := "rj_arith_v_pk_max_i16_w32")
    hr.bank hr.wmEq hdst (laneSrc_srcIs hr.bank ha) (laneSrc_srcIs hr.bank hc) mirrorVB_pkmax
  refine ⟨res, bodyRun_of (by rw [hcls]; exact pkmax_form) rfl rfl ?_, hw, hc', he⟩
  rw [hbody]
  exact hrun

/-! ## `v_cvt_f32_ubyteN_e32 vD, a` (VOP1, classes 307-310) -/

/-- The tail of `v_cvt_f32_ubyteN_e32` (`RjIsa.Exec.Gen.Cdna5.Vfp.vCvtF32Ubyte0Vop1`, ...): the
flags from MODE (`ubyteFlags`), then `unary32` with the source bytes `bm`. -/
def ubyteTail (name : String) (m : RjArith.Mirror) (bm : BitVec 4) (dst : Opnd) (src : Src) :
    Body :=
  liftRd (RjIsa.Operand.getCell .mode) >>= fun gmode =>
    Glue.Cdna5.Vfp.unary32 cfg ⟨name, m⟩ (ubyteFlags gmode) 0 dst src bm 0xF

/-- The kernel of an entry `rj_arith_v_cvt_f32_ubyteN_w32_gfx12`. -/
def ubyteM (N : Nat) : RjArith.Mirror := fun f => do
  let inst ← f.instructionFlags
  let exec ← f.exec 32
  let d ← f.vgpr "d" 32
  let a ← f.vgpr "a" 32
  RjArith.Api.ConversionBasic.out f exec .f32 [0] false (fun _ => true) none
    fun flags exec => RjArith.Amdgpu.Conversion.cvtByteW32 .gfx12 (.ubyte N) flags inst exec d a

theorem ubyteM_0 : RjArith.Api.rj_arith_v_cvt_f32_ubyte0_w32_gfx12 = ubyteM 0 := rfl
theorem ubyteM_1 : RjArith.Api.rj_arith_v_cvt_f32_ubyte1_w32_gfx12 = ubyteM 1 := rfl
theorem ubyteM_2 : RjArith.Api.rj_arith_v_cvt_f32_ubyte2_w32_gfx12 = ubyteM 2 := rfl
theorem ubyteM_3 : RjArith.Api.rj_arith_v_cvt_f32_ubyte3_w32_gfx12 = ubyteM 3 := rfl

theorem mirrorVU_ubyte (N : Nat) : MirrorVU (ubyteM N) (ubyteFlags bodyMode) (f32Byte N) := by
  intro e d va he _
  simp only [vfpFrame1, w1, vgprs32_one]
  frame_simp [ubyteM, readExec32 he, lookupStatus, RjArith.Api.ConversionBasic.out]
  erw [cvtByteW32_bodyMode]
  refine ⟨_, rfl, fun l hl hel => ?_⟩
  simp only [outLane, outVgpr?, List.findSome?_cons, beq_self_eq_true,
    ↓reduceIte, show (0 < 1) = True from by decide, dite_true]
  show (RjArith.Vgpr.mapExec _ _ _).lane l = _
  rw [lane_mapExec _ _ _ hl]
  simp [vgprOf32, hl, hel]

/-- `f32Byte N` reads only byte `N`: a mask that keeps it does not change the result. -/
theorem f32Byte_and (N : Nat) (x M : BitVec 32) (hM : ∀ i < 8, M.getLsbD (8 * N + i) = true) :
    f32Byte N (x &&& M) = f32Byte N x := by
  unfold f32Byte
  congr 2
  apply Nat.eq_of_testBit_eq
  intro i
  rw [show (256 : Nat) = 2 ^ 8 from rfl, Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow,
    Nat.testBit_div_two_pow, Nat.testBit_div_two_pow]
  by_cases hi : i < 8
  · simp only [hi, decide_true, Bool.true_and, BitVec.testBit_toNat, BitVec.getLsbD_and]
    rw [show i + 8 * N = 8 * N + i by omega, hM i hi, Bool.and_true]
  · simp [hi]

theorem f32Byte_bytes0 (x : BitVec 32) :
    f32Byte 0 (x &&& RjIsa.Operand.byteBitMask 1) = f32Byte 0 x :=
  f32Byte_and 0 x _ (by decide)
theorem f32Byte_bytes1 (x : BitVec 32) :
    f32Byte 1 (x &&& RjIsa.Operand.byteBitMask 2) = f32Byte 1 x :=
  f32Byte_and 1 x _ (by decide)
theorem f32Byte_bytes2 (x : BitVec 32) :
    f32Byte 2 (x &&& RjIsa.Operand.byteBitMask 4) = f32Byte 2 x :=
  f32Byte_and 2 x _ (by decide)
theorem f32Byte_bytes3 (x : BitVec 32) :
    f32Byte 3 (x &&& RjIsa.Operand.byteBitMask 8) = f32Byte 3 x :=
  f32Byte_and 3 x _ (by decide)

/-- The form of a `v_cvt_f32_ubyteN_e32` class: the modifier dispatch (DPP16/DPP8) of `tail`. -/
abbrev ubyteForm (name : String) (tail : WaveConfig → Inst → Dpp.Ctx → List Src → Body) :
    Cdna5.Form :=
  Families.Cdna5.Vfp.valu name fun c i => Glue.Cdna5.Vfp.kernelOf c i name .dual {} tail

theorem ubyte0_form : Table.forms5 307 =
    some (ubyteForm "v_cvt_f32_ubyte0_e32" Gen.Cdna5.Vfp.vCvtF32Ubyte0Vop1) := by kernel_rfl
theorem ubyte1_form : Table.forms5 308 =
    some (ubyteForm "v_cvt_f32_ubyte1_e32" Gen.Cdna5.Vfp.vCvtF32Ubyte1Vop1) := by kernel_rfl
theorem ubyte2_form : Table.forms5 309 =
    some (ubyteForm "v_cvt_f32_ubyte2_e32" Gen.Cdna5.Vfp.vCvtF32Ubyte2Vop1) := by kernel_rfl
theorem ubyte3_form : Table.forms5 310 =
    some (ubyteForm "v_cvt_f32_ubyte3_e32" Gen.Cdna5.Vfp.vCvtF32Ubyte3Vop1) := by kernel_rfl

theorem ubyte0_tail (i : Inst) :
    Gen.Cdna5.Vfp.vCvtF32Ubyte0Vop1 cfg i Dpp.Ctx.plain (Src.ofList i.srcs) =
      ubyteTail "rj_arith_v_cvt_f32_ubyte0_w32_gfx12" (ubyteM 0) 1 (opnd i.dsts 0)
        (srcAt (Src.ofList i.srcs) 0) := rfl
theorem ubyte1_tail (i : Inst) :
    Gen.Cdna5.Vfp.vCvtF32Ubyte1Vop1 cfg i Dpp.Ctx.plain (Src.ofList i.srcs) =
      ubyteTail "rj_arith_v_cvt_f32_ubyte1_w32_gfx12" (ubyteM 1) 2 (opnd i.dsts 0)
        (srcAt (Src.ofList i.srcs) 0) := rfl
theorem ubyte2_tail (i : Inst) :
    Gen.Cdna5.Vfp.vCvtF32Ubyte2Vop1 cfg i Dpp.Ctx.plain (Src.ofList i.srcs) =
      ubyteTail "rj_arith_v_cvt_f32_ubyte2_w32_gfx12" (ubyteM 2) 4 (opnd i.dsts 0)
        (srcAt (Src.ofList i.srcs) 0) := rfl
theorem ubyte3_tail (i : Inst) :
    Gen.Cdna5.Vfp.vCvtF32Ubyte3Vop1 cfg i Dpp.Ctx.plain (Src.ofList i.srcs) =
      ubyteTail "rj_arith_v_cvt_f32_ubyte3_w32_gfx12" (ubyteM 3) 8 (opnd i.dsts 0)
        (srcAt (Src.ofList i.srcs) 0) := rfl

section
variable {s : WaveState cfg}

/-- The tail on a wave whose MODE is `bodyMode`: `f32Byte N` of the source on the EXEC lanes. -/
theorem exec_ubyteTail (hb : s.vgprMsbMode = 0)
    (hwm : execOf s &&& s.vgprWriteMaskView = execOf s) (hmode : s.mode = bodyMode)
    {name : String} {m : RjArith.Mirror} {F : BitVec 32 → BitVec 32}
    {bm : BitVec 4} (hbm : (bm == 0xF) = false)
    (hF : ∀ x, F (x &&& RjIsa.Operand.byteBitMask bm) = F x)
    {dst a : Opnd} {r : Nat} {va : Nat → BitVec 32} (hd : vgprOf? dst = some r)
    (ha : LaneSrc s a va) (hm : MirrorVU m (ubyteFlags bodyMode) F) :
    ∃ res : Result, (ExceptT.run (ubyteTail name m bm dst { o := a })).run (readLoc s) = .ok res ∧
      res.writes = vWrites r (execOf s) (fun l => F (va l)) (List.range 32) ∧
      res.causes = 0 ∧ res.events = [] := by
  unfold ubyteTail
  simp only [run_bindX, run_liftRd, RjIsa.Operand.getCell_run,
    show s.readCell .mode = bodyMode from hmode]
  exact exec_vfpUnary32 hb hwm hbm hF hd ha hm

end

/-- The checks of a `v_cvt_f32_ubyteN_e32 vD, a` instruction of class `cls`: the decode, no DPP,
the destination VGPR `vD` and the source `a`. -/
def ubyteCoreB (code : Array (BitVec 32)) (k cls n D : Nat) (a : SrcK) : Bool :=
  let d := dOf cls code k n
  baseB code k d n && PlainAlu cls && !Hand.Cdna5.Dpp.isModifierPath d &&
    vgprOf? (vdst d) == some D && vsrcB d 0 a

theorem ubyteCoreB_sound {code : Array (BitVec 32)} {k cls n D : Nat} {a : SrcK} {name nm : String}
    {tail : WaveConfig → Inst → Dpp.Ctx → List Src → Body} {m : RjArith.Mirror} {N : Nat}
    {bm : BitVec 4} (hform : Table.forms5 cls = some (ubyteForm name tail))
    (htail : ∀ i : Inst, tail cfg i Dpp.Ctx.plain (Src.ofList i.srcs) =
      ubyteTail nm m bm (opnd i.dsts 0) (srcAt (Src.ofList i.srcs) 0))
    (hm : MirrorVU m (ubyteFlags bodyMode) (f32Byte N)) (hbm : (bm == 0xF) = false)
    (hF : ∀ x, f32Byte N (x &&& RjIsa.Operand.byteBitMask bm) = f32Byte N x)
    (h : ubyteCoreB code k cls n D a = true) (b : BitVec 64) :
    InstOkM b code k n (wUnary D (f32Byte N) a) bodyMode := by
  unfold ubyteCoreB at h
  simp only [Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨hb, hp⟩, hmod⟩, hdst⟩, ha⟩ := h
  have B := baseB_sound hb
  generalize hd : dOf cls code k n = d at B hmod hdst ha
  have hcls : d.cls = cls := by rw [← hd]
  obtain ⟨hsa, ha⟩ := vsrcB_sound ha
  refine instOkM_of_run (d := d) (by rw [hcls]; exact hp) B.hk B.hs B.dec B.hsz
    (fun s hr hmode => ?_) (plain_wUnary (vgprOf?_lt hdst) _ a)
  obtain ⟨res, hrun, hw, hc', he⟩ := exec_ubyteTail (name := nm) hr.bank hr.wmEq hmode hbm hF
    hdst (laneSrc_srcIs hr.bank ha) hm
  refine ⟨res, bodyRun_of (by rw [hcls]; exact hform) rfl rfl ?_, hw, hc', he⟩
  show (ExceptT.run (Glue.Cdna5.Vfp.kernelOf cfg (Step.Cdna5.instOfDecoded d) name .dual {}
    tail)).run (readLoc s) = _
  rw [kernelOf_off _ _ _ _ _ _ _ _ _ hmod rfl rfl rfl, htail]
  show (ExceptT.run (ubyteTail nm m bm (vdst d) (vsrc d 0))).run (readLoc s) = _
  rw [hsa]
  exact hrun

/-- `v_cvt_f32_ubyteN_e32 vD, a` (class `307 + N`, `N < 4`, `n` words at word `k`) into `vD`. -/
def cvtbyteB (code : Array (BitVec 32)) (k N n D : Nat) (a : SrcK) : Bool :=
  decide (N < 4) && ubyteCoreB code k (307 + N) n D a

theorem cvtbyteB_sound {code : Array (BitVec 32)} {k N n D : Nat} {a : SrcK}
    (h : cvtbyteB code k N n D a = true) (b : BitVec 64) :
    InstOkM b code k n (wUnary D (f32Byte N) a) bodyMode := by
  simp only [cvtbyteB, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hN, h⟩ := h
  match N, hN, h with
  | 0, _, h =>
    exact ubyteCoreB_sound ubyte0_form ubyte0_tail (mirrorVU_ubyte 0) (by decide) f32Byte_bytes0
      h b
  | 1, _, h =>
    exact ubyteCoreB_sound ubyte1_form ubyte1_tail (mirrorVU_ubyte 1) (by decide) f32Byte_bytes1
      h b
  | 2, _, h =>
    exact ubyteCoreB_sound ubyte2_form ubyte2_tail (mirrorVU_ubyte 2) (by decide) f32Byte_bytes2
      h b
  | 3, _, h =>
    exact ubyteCoreB_sound ubyte3_form ubyte3_tail (mirrorVU_ubyte 3) (by decide) f32Byte_bytes3
      h b

end RjLLVM.Gen.Vec.Target
