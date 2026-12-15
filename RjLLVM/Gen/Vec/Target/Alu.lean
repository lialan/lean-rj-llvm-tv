-- SPDX-License-Identifier: MIT
import RjLLVM.Gen.Vec.Target.Defs
import RjLLVM.Gen.Target.Check
import RjIsa.Logic.Cdna5.Auto.Vfp

/-!
# The vector class, target side: the VALU operations

PLACEHOLDER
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

end RjLLVM.Gen.Vec.Target
