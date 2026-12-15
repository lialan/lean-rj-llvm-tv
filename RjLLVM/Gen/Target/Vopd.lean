-- SPDX-License-Identifier: MIT
import RjIsa.Logic.Cdna5.Auto.Vopd
import RjIsa.Logic.Cdna5.Auto.Bitop2

/-!
# The VOPD pair at any register counts

`RjIsa.Logic.Cdna5.Auto.Vopd` proves the `InstOk` of a VOPD instruction (`instOk_vopd`) on the
wave configuration `gfx1250Full`. The kernels of this library run at the launch's register counts
(`RjLLVM.ISA.fillRegs`), so this module states the same steps for every `Gfx1250Regs`. It takes the
lane facts of the slot entries from lean-rj-isa (`MirrorDU`, `MirrorDB`, `mirrorD_*`: a slot entry
does not depend on the register counts, only on the CU flags, which are the same for every
count, `arith_eq`) and repeats the operand and pair steps of `Auto.Vopd` with the configuration
as a parameter:

* `SlotOkR x r F a b`: slot `x` writes VGPR `r` with `F` of the sources `a`, `b` on the EXEC lanes
  (`Auto.SlotOk` at any counts); `slotOkR_int`, `slotOkR_mov`;
* `exec_pairR`: `Glue.Cdna5.Vopd.pair` on a ready wave gives the writes `wDual` (X's lane writes,
  then Y's, every source read on the state before the pair) when the operand check
  `invalidOperands` is false;
* `instOk_dual`: the `InstOk` of the instruction.

Y reads its sources from the state before the pair, so a Y source that names X's destination
reads its old value: both lists of `wDual` are functions of the same state `s`.
-/

set_option maxRecDepth 100000

namespace RjLLVM.Gen.Target.Dual

open RjIsa RjIsa.Exec RjIsa.Exec.Cdna5 RjIsa.Operand.Cdna5 RjIsa.Exec.Hand.Cdna5
open RjIsa.Logic RjIsa.Logic.Cdna5 RjIsa.Logic.Examples.Cdna5 RjIsa.Logic.Cdna5.Auto
open RjIsa.Operand (Rd Write failed execMaskP vgprWriteMaskP readLoc getCell)
open RjIsa.Exec.Cdna5.Vopd (Slot v32 statusOut dWord)
open RjIsa.Glue.Cdna5.Vopd (slots runSlot dualPair pair invalidOperands commit)

variable [Gfx1250Regs]

set_option hygiene false in
local notation "cfgR" => WaveConfig.gfx1250R

/-- The CU flags do not depend on the register counts. -/
theorem arith_eq : (cfgR).arithmeticFlags = WaveConfig.gfx1250Full.arithmeticFlags := rfl

/-- The writes of a VOPD pair: slot X (`Fx` of `ax`, `bx` into VGPR `rx`) on the EXEC lanes, then
slot Y; both read their sources on the state `s` before the pair. -/
def wDual (rx : Nat) (Fx : BitVec 32 → BitVec 32 → BitVec 32) (ax bx : SrcK) (ry : Nat)
    (Fy : BitVec 32 → BitVec 32 → BitVec 32) (ay by' : SrcK) (s : WaveState cfgR) :
    List Write :=
  wBinary rx Fx ax bx s ++ wBinary ry Fy ay by' s

theorem plain_wDual {rx ry : Nat} (hx : rx < 1024) (hy : ry < 1024)
    (Fx Fy : BitVec 32 → BitVec 32 → BitVec 32) (ax bx ay by' : SrcK) (s : WaveState cfgR) :
    PlainW (wDual rx Fx ax bx ry Fy ay by' s) :=
  plainW_append (plain_wBinary hx _ _ _ s) (plain_wBinary hy _ _ _ s)

/-! ## Source reads -/

section
variable {s : WaveState cfgR}

theorem readLanesAux_maskR {o : Opnd} {v : Nat → BitVec 32} (h : LaneSrc s o v) (m : BitVec 64) :
    ∀ ls : List Nat, (readLanesAux cfgR o m ls).run (readLoc s) =
      (fun k => if k ∈ ls ∧ m.getLsbD k = true then v k else 0, [])
  | [] => by simp [readLanesAux]
  | l :: ls => by
    have ih := readLanesAux_maskR h m ls
    have e : (readLanesAux cfgR o m (l :: ls)).run (readLoc s) =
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

/-- `vectorInput32P` of a source whose lanes are `v`: the lanes of the mask, 0 elsewhere. -/
theorem vin_maskR {o : Opnd} {v : Nat → BitVec 32} (h : LaneSrc s o v) (m : BitVec 64) :
    (vectorInput32P cfgR o m).run (readLoc s) = (maskL m v, []) := by
  by_cases hm : m = 0
  · subst hm
    simp only [vectorInput32P, beq_self_eq_true, ↓reduceIte, Rd.run_pure', Prod.mk.injEq,
      and_true]
    funext k
    simp [maskL]
  · have hm' : (m == 0) = false := by simpa using hm
    simp only [vectorInput32P, hm', Bool.false_eq_true, ↓reduceIte]
    rw [readLanesAux_maskR h m]
    simp only [Prod.mk.injEq, and_true]
    funext k
    simp [maskL, show (cfgR).lanes = 32 from rfl]

end

/-! ## Slots -/

/-- The integer slots of `runSlot`: MODE is read, then `a`, `b`, then the entry. -/
def intSlotR (name : String) (m : RjArith.Mirror) (mods : BitVec 64) (x : Slot) (e : BitVec 64)
    (st : BitVec 32) : BodyM (List Write × Option RjArith.MirrorOut) := do
  let _ ← liftRd (getCell .mode)
  let (a, wa) ← liftRd (vectorInput32P cfgR x.src0 e)
  let (b, wb) ← liftRd (vectorInput32P cfgR x.src1 e)
  RjIsa.Exec.Cdna5.Vopd.call name m (cfgR).arithmeticFlags mods e st
    [("d", v32 fun _ => 0), ("a", v32 a), ("b", v32 b)] (wa ++ wb)

/-- The move slot of `runSlot`: MODE is read, then `a`, then the entry. -/
def movSlotR (x : Slot) (e : BitVec 64) (st : BitVec 32) :
    BodyM (List Write × Option RjArith.MirrorOut) := do
  let _ ← liftRd (getCell .mode)
  let (a, wa) ← liftRd (vectorInput32P cfgR x.src0 e)
  RjIsa.Exec.Cdna5.Vopd.call "rj_arith_v_dual_mov_b32_w32" RjArith.Api.rj_arith_v_dual_mov_b32_w32
    (cfgR).arithmeticFlags 0 e st [("d", v32 fun _ => 0), ("a", v32 a)] wa

/-- Select the case of `runSlot`'s opcode switch. -/
macro "slot_caseR" hop:term : tactic => `(tactic| (
  simp only [runSlot, $hop:term, Glue.Cdna5.Vopd.opFmacF32, Glue.Cdna5.Vopd.opFmaakF32,
    Glue.Cdna5.Vopd.opFmamkF32, Glue.Cdna5.Vopd.opMulF32, Glue.Cdna5.Vopd.opAddF32,
    Glue.Cdna5.Vopd.opSubF32, Glue.Cdna5.Vopd.opSubrevF32, Glue.Cdna5.Vopd.opMulDx9ZeroF32,
    Glue.Cdna5.Vopd.opMovB32, Glue.Cdna5.Vopd.opCndmaskB32, Glue.Cdna5.Vopd.opMaxNumF32,
    Glue.Cdna5.Vopd.opMinNumF32, Glue.Cdna5.Vopd.opAddNcU32, Glue.Cdna5.Vopd.opLshlrevB32,
    Glue.Cdna5.Vopd.opBitop2B32, Glue.Cdna5.Vopd.opFmaF32, Glue.Cdna5.Vopd.opSubNcU32,
    Glue.Cdna5.Vopd.opLshrrevB32, Glue.Cdna5.Vopd.opAshrrevI32, Glue.Cdna5.Vopd.opMaxI32,
    Glue.Cdna5.Vopd.opMinI32, Glue.Cdna5.Vopd.opFmaF64, Glue.Cdna5.Vopd.opAddF64,
    Glue.Cdna5.Vopd.opMulF64, Glue.Cdna5.Vopd.opMaxNumF64, Glue.Cdna5.Vopd.opMinNumF64,
    Nat.reduceBEq, ↓reduceIte, Bool.false_eq_true]
  rfl))

section
variable {x : Slot} (e : BitVec 64) (st : BitVec 32)

theorem runSlotR_mov (hop : x.op = Glue.Cdna5.Vopd.opMovB32) :
    runSlot cfgR x e st = movSlotR x e st := by slot_caseR hop

theorem runSlotR_add (hop : x.op = Glue.Cdna5.Vopd.opAddNcU32) :
    runSlot cfgR x e st = intSlotR "rj_arith_v_dual_add_nc_u32_w32"
      RjArith.Api.rj_arith_v_dual_add_nc_u32_w32 0 x e st := by slot_caseR hop

theorem runSlotR_lshlrev (hop : x.op = Glue.Cdna5.Vopd.opLshlrevB32) :
    runSlot cfgR x e st = intSlotR "rj_arith_v_dual_lshlrev_b32_w32"
      RjArith.Api.rj_arith_v_dual_lshlrev_b32_w32 0 x e st := by slot_caseR hop

theorem runSlotR_bitop2 (hop : x.op = Glue.Cdna5.Vopd.opBitop2B32) :
    runSlot cfgR x e st = intSlotR "rj_arith_v_dual_bitop2_b32_w32"
      RjArith.Api.rj_arith_v_dual_bitop2_b32_w32 (BitVec.ofNat 64 x.imm) x e st := by
  slot_caseR hop

theorem runSlotR_sub (hop : x.op = Glue.Cdna5.Vopd.opSubNcU32) :
    runSlot cfgR x e st = intSlotR "rj_arith_v_dual_sub_nc_u32_w32"
      RjArith.Api.rj_arith_v_dual_sub_nc_u32_w32 0 x e st := by slot_caseR hop

theorem runSlotR_lshrrev (hop : x.op = Glue.Cdna5.Vopd.opLshrrevB32) :
    runSlot cfgR x e st = intSlotR "rj_arith_v_dual_lshrrev_b32_w32"
      RjArith.Api.rj_arith_v_dual_lshrrev_b32_w32 0 x e st := by slot_caseR hop

theorem runSlotR_ashrrev (hop : x.op = Glue.Cdna5.Vopd.opAshrrevI32) :
    runSlot cfgR x e st = intSlotR "rj_arith_v_dual_ashrrev_i32_w32"
      RjArith.Api.rj_arith_v_dual_ashrrev_i32_w32 0 x e st := by slot_caseR hop

theorem runSlotR_max (hop : x.op = Glue.Cdna5.Vopd.opMaxI32) :
    runSlot cfgR x e st = intSlotR "rj_arith_v_dual_max_i32_w32"
      RjArith.Api.rj_arith_v_dual_max_i32_w32 0 x e st := by slot_caseR hop

theorem runSlotR_min (hop : x.op = Glue.Cdna5.Vopd.opMinI32) :
    runSlot cfgR x e st = intSlotR "rj_arith_v_dual_min_i32_w32"
      RjArith.Api.rj_arith_v_dual_min_i32_w32 0 x e st := by slot_caseR hop

end

/-- Slot `x` has the 32-bit VGPR destination `r`, and on a wave with VGPR-MSB mode 0 and a
nonempty EXEC it reads its sources without writes and yields an output with status 0 whose `d`
is `F` of the sources `a`, `b` on the EXEC lanes (`Auto.SlotOk` at the counts of the instance). -/
structure SlotOkR (x : Slot) (r : Nat) (F : BitVec 32 → BitVec 32 → BitVec 32) (a b : SrcK) :
    Prop where
  wide : x.wide = false
  dst : vgprOf? x.dst = some r
  run : ∀ s : WaveState cfgR, s.vgprMsbMode = 0 → execOf s ≠ 0 → ∃ out : RjArith.MirrorOut,
    (ExceptT.run (runSlot cfgR x (execOf s) 0)).run (readLoc s) = .ok ([], some out) ∧
    statusOut out 0 = 0 ∧
    ∀ l < 32, (execOf s).getLsbD l = true → dWord out 0 l = F (srcV s a l) (srcV s b l)

omit [Gfx1250Regs] in
theorem maskL_ofR {m : BitVec 64} {v : Nat → BitVec 32} {l : Nat} (hl : l < 32)
    (he : m.getLsbD l = true) : maskL m v l = v l := by
  simp [maskL, hl, he]

/-- The frame of a slot entry at the counts of the instance is the frame of `Auto.dualFrame`. -/
theorem frame_eq (mods e : BitVec 64) (ops : List (String × RjArith.Operand)) :
    RjArith.Frame.complete (cfgR).arithmeticFlags (some mods) (some e.toNat)
      (ops ++ [("excp_flag_user", .ofWord (0 : BitVec 32))]) = dualFrame mods e ops := rfl

/-- An integer slot (`intSlotR`) of a `MirrorDB` entry. -/
theorem slotOkR_int {x : Slot} {r : Nat} {F : BitVec 32 → BitVec 32 → BitVec 32} {a b : SrcK}
    {name : String} {m : RjArith.Mirror} {mods : BitVec 64}
    (hrun : ∀ e st, runSlot cfgR x e st = intSlotR name m mods x e st) (hm : MirrorDB m mods F)
    (hw : x.wide = false) (hd : vgprOf? x.dst = some r) (ha : SrcIs x.src0 a)
    (hb : SrcIs x.src1 b) : SlotOkR x r F a b := by
  refine ⟨hw, hd, fun s hbank h0 => ?_⟩
  obtain ⟨out, hout, hst, hl⟩ := hm (execOf s) (maskL (execOf s) (srcV s a))
    (maskL (execOf s) (srcV s b)) (execOf_lt s) (setWidth_ne (execOf_lt s) h0)
  refine ⟨out, ?_, hst, fun l hl' he => ?_⟩
  · rw [hrun]
    unfold intSlotR RjIsa.Exec.Cdna5.Vopd.call
    simp only [run_bindX, run_liftRd, vin_maskR (laneSrc_srcIs hbank ha),
      vin_maskR (laneSrc_srcIs hbank hb), List.append_nil]
    rw [frame_eq] at *
    erw [callMirror_ok hout]
    rfl
  · rw [hl l hl' he, maskL_ofR hl' he, maskL_ofR hl' he]

/-- `v_dual_mov_b32` of source `a` into VGPR `r` (the slot reads no `src1`). -/
theorem slotOkR_mov {x : Slot} {r : Nat} {a : SrcK} (hop : x.op = Glue.Cdna5.Vopd.opMovB32)
    (hw : x.wide = false) (hd : vgprOf? x.dst = some r) (ha : SrcIs x.src0 a) :
    SlotOkR x r movL a (.const 0) := by
  refine ⟨hw, hd, fun s hbank h0 => ?_⟩
  obtain ⟨out, hout, hst, hl⟩ := mirrorD_mov (execOf s) (maskL (execOf s) (srcV s a))
    (execOf_lt s) (setWidth_ne (execOf_lt s) h0)
  refine ⟨out, ?_, hst, fun l hl' he => ?_⟩
  · rw [runSlotR_mov _ _ hop]
    unfold movSlotR RjIsa.Exec.Cdna5.Vopd.call
    simp only [run_bindX, run_liftRd, vin_maskR (laneSrc_srcIs hbank ha)]
    rw [frame_eq] at *
    erw [callMirror_ok hout]
    rfl
  · rw [hl l hl' he, maskL_ofR hl' he]
    rfl

/-! ## The pair -/

section
variable {s : WaveState cfgR}

theorem commit_vgprR (hb : s.vgprMsbMode = 0) (hwm : execOf s &&& s.vgprWriteMaskView = execOf s)
    {x : Slot} {r : Nat} (hw : x.wide = false) (hd : vgprOf? x.dst = some r)
    (out : RjArith.MirrorOut) :
    (commit cfgR x (execOf s &&& s.vgprWriteMaskView) out).run (readLoc s) =
      vWrites r (execOf s) (dWord out 0) (List.range 32) := by
  simp only [commit, hw, Bool.false_eq_true, ↓reduceIte, writeLanes32P_vgpr hb hd, hwm]

theorem vWrites_congrR (r : Nat) (m : BitVec 64) {f g : Nat → BitVec 32} :
    ∀ ls : List Nat, (∀ l ∈ ls, m.getLsbD l = true → f l = g l) →
      vWrites r m f ls = vWrites r m g ls
  | [], _ => rfl
  | l :: ls, h => by
    rw [vWrites_cons, vWrites_cons,
      vWrites_congrR r m ls (fun k hk => h k (List.mem_cons_of_mem _ hk))]
    by_cases hm : m.getLsbD l = true
    · rw [h l List.mem_cons_self hm]
    · simp only [hm, Bool.false_eq_true, ↓reduceIte]

/-- `pair` on a wave with VGPR-MSB mode 0 whose EXEC lanes are writable: the writes of `wDual`,
no causes and no events. -/
theorem exec_pairR (hb : s.vgprMsbMode = 0) (hwm : execOf s &&& s.vgprWriteMaskView = execOf s)
    {w : Array (BitVec 32)} (hinv : invalidOperands w = false) {rx ry : Nat}
    {Fx Fy : BitVec 32 → BitVec 32 → BitVec 32} {ax bx ay by' : SrcK}
    (hx : SlotOkR (slots w).1 rx Fx ax bx) (hy : SlotOkR (slots w).2 ry Fy ay by') :
    ∃ res : Result, (ExceptT.run (pair cfgR w)).run (readLoc s) = .ok res ∧
      res.writes = wDual rx Fx ax bx ry Fy ay by' s ∧ res.causes = 0 ∧ res.events = [] := by
  have hex : (execMaskP cfgR).run (readLoc s) = execOf s := rfl
  have hw32 : ((cfgR).waveSize != .w32) = false := rfl
  unfold pair dualPair
  generalize slots w = xy at hx hy
  obtain ⟨x, y⟩ := xy
  by_cases h0 : execOf s = 0
  · refine ⟨{ writes := [] }, ?_, ?_, rfl, rfl⟩
    · simp only [run_bindX, run_liftRd, hex, hw32, h0, Bool.false_eq_true, ↓reduceIte,
        beq_self_eq_true, run_pureX, bne_self_eq_false, Bool.false_and]
      rfl
    · have hz : ∀ l, (execOf s).getLsbD l = false := fun l => by rw [h0]; simp
      simp only [wDual, wBinary, vWrites_zero _ _ _ _ hz, List.append_nil]
  · have h0' : (execOf s == 0) = false := by simpa using h0
    obtain ⟨ox, hrx, hsx, hlx⟩ := hx.run s hb h0
    obtain ⟨oy, hry, hsy, hly⟩ := hy.run s hb h0
    simp only [run_bindX, run_liftRd, hex, hw32, h0', hinv, Bool.false_eq_true,
      ↓reduceIte, Bool.and_false, RjIsa.Operand.vgprWriteMaskP_run_state, hrx, hsx, hry,
      failed_nil, List.append_nil, commit_vgprR hb hwm hx.wide hx.dst,
      commit_vgprR hb hwm hy.wide hy.dst, Examples.Cdna5.failed_vWrites, hsy, beq_self_eq_true,
      run_pureX, List.nil_append]
    refine ⟨_, rfl, ?_, rfl, rfl⟩
    show vWrites _ _ _ _ ++ vWrites _ _ _ _ = wBinary _ _ _ _ s ++ wBinary _ _ _ _ s
    congr 1
    · apply vWrites_congrR
      intro l hl' he
      exact hlx l (List.mem_range.1 hl') he
    · apply vWrites_congrR
      intro l hl' he
      exact hly l (List.mem_range.1 hl') he

end

/-- An instruction whose body yields `W s` without ALU causes or events on every `Ready` state
(`Auto.instOk_of_run` at the counts of the instance). -/
theorem instOk_of_runR {b : BitVec 64} {code : Array (BitVec 32)} {k n : Nat}
    {d : Decode.Cdna5.DecodedInst} {W : WaveState cfgR → List Write}
    (hp : PlainAlu d.cls = true) (hk : k < code.size) (hs : code.size < 2 ^ 32)
    (hd : Decode.Cdna5.decodeWindow Decode.Cdna5.gfx1250Features (code.extract k code.size) =
      .ok (d, n))
    (hsz : d.words.size = n)
    (hb : ∀ s : WaveState cfgR, Ready s → ∃ res : Result, bodyRun d s = .ok res ∧
      res.writes = W s ∧ res.causes = 0 ∧ res.events = [])
    (hw : ∀ s : WaveState cfgR, PlainW (W s)) : InstOk b code k n W := by
  refine ⟨hk, fun s hr hpc => ⟨hw s, ?_⟩⟩
  obtain ⟨res, hrun, hwr, hc, he⟩ := hb s hr
  have hok : BodyOk d s := BodyOk.of_run hrun hc he (hwr ▸ hw s)
  rw [step_alu hp hr (by rw [hpc]; exact Examples.V5.fetch_at b code k hk hs) hd hsz hok,
    writesOf_of_run hrun, hwr]

/-- **A VOPD instruction** whose slots are integer slots with 32-bit VGPR destinations
(`SlotOkR`) and whose operands pass the decode-time check: the writes `wDual`. -/
theorem instOk_dual {b : BitVec 64} {code : Array (BitVec 32)} {k n : Nat}
    {d : Decode.Cdna5.DecodedInst} {f : Cdna5.Form} {bd : WaveConfig → Cdna5.Inst → Body}
    {rx ry : Nat} {Fx Fy : BitVec 32 → BitVec 32 → BitVec 32} {ax bx ay by' : SrcK}
    (hp : PlainAlu d.cls = true) (hk : k < code.size) (hs : code.size < 2 ^ 32)
    (hd : Decode.Cdna5.decodeWindow Decode.Cdna5.gfx1250Features (code.extract k code.size) =
      .ok (d, n))
    (hsz : d.words.size = n) (hf : Table.forms5 d.cls = some f) (hkern : f.kernel = .body bd)
    (hsalu : f.isSalu = false) (hbody : bd cfgR (Step.Cdna5.instOfDecoded d) = pair cfgR d.words)
    (hinv : invalidOperands d.words = false)
    (hx : SlotOkR (slots d.words).1 rx Fx ax bx) (hy : SlotOkR (slots d.words).2 ry Fy ay by') :
    InstOk b code k n (wDual rx Fx ax bx ry Fy ay by') :=
  instOk_of_runR hp hk hs hd hsz
    (fun s hr => by
      obtain ⟨res, hrun, hw, hc, he⟩ := exec_pairR hr.bank hr.wmEq hinv hx hy
      exact ⟨res, bodyRun_of hf hkern hsalu (by rw [hbody]; exact hrun), hw, hc, he⟩)
    (plain_wDual (vgprOf?_lt hx.dst) (vgprOf?_lt hy.dst) Fx Fy ax bx ay by')

end RjLLVM.Gen.Target.Dual
