-- SPDX-License-Identifier: MIT
import RjIsa.Logic.Cdna5.Lift.LaneLoad

set_option maxRecDepth 100000

namespace RjLLVM.Gen.Target.Buf

open RjIsa RjIsa.Machine RjIsa.Exec RjIsa.Operand RjIsa.Mem RjIsa.Glue.Mem RjIsa.Logic
open RjIsa.Logic.Cdna5
open RjIsa.Logic.Cdna5.MemLift
open RjIsa.Logic.Cdna5.Lift
open RjIsa.Verify.MachineMem (Scripted DataOk mem_lanesOf foldl_add_req)
open RjIsa.Verify.AccessLog (LogExt transferKeys)

set_option linter.unusedSectionVars false
variable [Gfx1250Regs]
set_option hygiene false in
local notation "cfg" => WaveConfig.gfx1250R

variable {inp : Inputs}

/-- The V# in s[R], s[R+1], s[R+2], s[R+3]. -/
def bres (s : WaveState cfg) (R : Nat) : Mem.Cdna5.Resource :=
  Mem.Cdna5.decodeResource (s.readCell (.sgpr R)) (s.readCell (.sgpr (R+1)))
    (s.readCell (.sgpr (R+2))) (s.readCell (.sgpr (R+3)))

/-- Lane `l` of a dword access with VGPR offset `v[V]`, immediate offset `c`, SOFFSET 0 is in
range. -/
def bvalid (s : WaveState cfg) (R V c l : Nat) : Bool :=
  decide (c + 4 + (s.readCell (.vgpr V l)).toNat ≤ (bres s R).numRecords)

/-- Lane `l`'s byte address. -/
def baddr (s : WaveState cfg) (R V c l : Nat) : Nat :=
  ((bres s R).base + BitVec.ofNat 64 c + (s.readCell (.vgpr V l)).setWidth 64).toNat

/-- The lanes in range (the request's lane mask), as the ISA computes it. -/
def bmask (s : WaveState cfg) (R V c : Nat) : BitVec 64 :=
  Mem.Cdna5.Vbuffer.maskOf 32 (bvalid s R V c)

/-- The VGPR writes of the load: every lane of the full wave32 EXEC gets the dword at its address
when in range, 0 otherwise. -/
def bloadW (M : Nat → BitVec 8) (s : WaveState cfg) (D V R c : Nat) : List Write :=
  Examples.Cdna5.vWrites D 0xFFFFFFFF#64
    (fun l => if bvalid s R V c l then wordOf M (baddr s R V c l) else 0) (List.range 32)

/-! ## Lane masks -/

theorem foldl_maskOf_getLsbD (p : Nat → Bool) (i : Nat) :
    ∀ (ls : List Nat) (m : BitVec 64),
      (ls.foldl (fun m l => if p l then m ||| BitVec.twoPow 64 l else m) m).getLsbD i =
        (m.getLsbD i || (decide (i ∈ ls) && p i && decide (i < 64)))
  | [], m => by simp
  | l :: ls, m => by
    rw [List.foldl_cons, foldl_maskOf_getLsbD p i ls]
    by_cases hp : p l = true
    · simp only [hp, ↓reduceIte, BitVec.getLsbD_or, BitVec.getLsbD_twoPow, List.mem_cons]
      by_cases hi : i = l
      · subst hi; simp only [hp]; cases hm : m.getLsbD i <;> by_cases h64 : i < 64 <;> simp [h64]
      · have : decide (l = i) = false := by simp; omega
        simp [this, hi]
    · simp only [hp, Bool.false_eq_true, ↓reduceIte, List.mem_cons]
      by_cases hi : i = l
      · subst hi; simp [hp]
      · simp [hi]

theorem maskOf_getLsbD (n : Nat) (hn : n ≤ 64) (p : Nat → Bool) (i : Nat) :
    (Mem.Cdna5.Vbuffer.maskOf n p).getLsbD i = (decide (i < n) && p i) := by
  unfold Mem.Cdna5.Vbuffer.maskOf
  rw [foldl_maskOf_getLsbD]
  simp only [List.mem_range]
  by_cases h : i < n
  · simp [h, show i < 64 by omega]
  · simp [h]

theorem bmask_getLsbD (s : WaveState cfg) (R V c i : Nat) :
    (bmask s R V c).getLsbD i = (decide (i < 32) && bvalid s R V c i) :=
  maskOf_getLsbD 32 (by decide) _ i

theorem mem_lanesOf_bmask {s : WaveState cfg} {R V c l : Nat} :
    l ∈ Lanes.lanesOf (bmask s R V c).toNat 32 ↔ l < 32 ∧ bvalid s R V c l = true := by
  rw [mem_lanesOf, BitVec.testBit_toNat, bmask_getLsbD]
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · exact fun h => ⟨h.1, h.2.2⟩
  · exact fun h => ⟨h.1, h.1, h.2⟩

/-- The SGPR quadruple `s[R:R+3]` of a V# resolves to SGPRs the wave owns. -/
structure RsrcOk (R : Nat) : Prop where
  ne : R ≠ 104
  res : Glue.Mem.resolveScalarStorageRange cfg R 4 = some ⟨.sgpr, R, 4⟩
  r0 : Glue.Mem.resolveScalarStorageRange cfg R 1 = some ⟨.sgpr, R, 1⟩
  r1 : Glue.Mem.resolveScalarStorageRange cfg (R + 1) 1 = some ⟨.sgpr, R + 1, 1⟩
  r2 : Glue.Mem.resolveScalarStorageRange cfg (R + 2) 1 = some ⟨.sgpr, R + 2, 1⟩
  r3 : Glue.Mem.resolveScalarStorageRange cfg (R + 3) 1 = some ⟨.sgpr, R + 3, 1⟩
  o0 : ownsSgpr cfg R 1 = true
  o1 : ownsSgpr cfg (R + 1) 1 = true
  o2 : ownsSgpr cfg (R + 2) 1 = true
  o3 : ownsSgpr cfg (R + 3) 1 = true

theorem readBufferResourceP_run (s : WaveState cfg) {R : Nat} (h : RsrcOk R) :
    (Mem.Cdna5.readBufferResourceP cfg R).run (readLoc s) =
      some #v[s.readCell (.sgpr R), s.readCell (.sgpr (R+1)), s.readCell (.sgpr (R+2)),
        s.readCell (.sgpr (R+3))] := by
  simp [Mem.Cdna5.readBufferResourceP, bufferResourceRangeIsBackedP, h.ne,
    resolveScalarRegisterRangeP, h.res, readScalarSelectorP, h.r0, h.r1, h.r2, h.r3,
    readScalarRegisterP, readSgprP, h.o0, h.o1, h.o2, h.o3]

theorem vgprBaseP_run (s : WaveState cfg) (hm : s.vgprMsbMode = 0) (f : Nat) (role : VgprMsbRole) :
    (Mem.Cdna5.vgprBaseP f role).run (readLoc s) = f := by
  have hvo : Cdna5.OprType.vgpr.isVgprOnly = true := rfl
  have hst : Cdna5.staticVgprOffset .vgpr f = some f := by
    simp [Cdna5.staticVgprOffset, Cdna5.vgprIndex, hvo]
  have hb : s.vgprMsbForRole role = 0 := by
    simp only [WaveState.vgprMsbForRole, hm]
    cases role <;> rfl
  simp [Mem.Cdna5.vgprBaseP, Cdna5.resolvedVgprOffsetP_run s hst, hb]

/-- The fields of a `buffer_*_b32 .., s[R:R+3], null offen offset:c` (no `idxen`). -/
structure FieldsOk (F : Mem.Cdna5.Vbuffer.Fields) : Prop where
  null : Mem.Cdna5.hasSmemOffset F.soffset = false
  offen : F.offen = true
  idxen : F.idxen = false
  rsrc : RsrcOk F.rsrc
  ownV : ownsVgpr cfg F.vaddr 1 = true

/-- The request of a VBUFFER body before the address phase. -/
def bReq0 (s : WaveState cfg) (d : Mem.Cdna5.VectorReq) : Mem.Cdna5.VectorReq :=
  { d with
    laneMask := s.execMask, execMask := s.execMask, wfSize := 32,
    wgId := (readLoc s Loc.wgId).toNat, wfId := (readLoc s Loc.waveSlot).toNat }

/-- The request of a VBUFFER body after the address phase. -/
def bQ (F : Mem.Cdna5.Vbuffer.Fields) (s : WaveState cfg) (d : Mem.Cdna5.VectorReq) :
    Mem.Cdna5.VectorReq :=
  Mem.Cdna5.Vbuffer.addresses cfg F (bres s F.rsrc) 0 (Mem.Cdna5.signedIoffset F.ioffset)
    s.execMask (fun _ => 0) ((regionLanesP cfg F.vaddr 1 s.execMask 0).run (readLoc s)) d

set_option maxHeartbeats 1000000 in
theorem calculateP_run (s : WaveState cfg) {F : Mem.Cdna5.Vbuffer.Fields} (hF : FieldsOk F)
    (hm : s.vgprMsbMode = 0) (hty : (bres s F.rsrc).type = 0) (d : Mem.Cdna5.VectorReq) :
    (Mem.Cdna5.Vbuffer.calculateP cfg F d).run (readLoc s) = (bQ F s (bReq0 s d), false) := by
  simp only [bres] at hty
  simp [Mem.Cdna5.Vbuffer.calculateP, Vint.execMaskP_readLoc, readBufferResourceP_run s hF.rsrc,
    hF.null, hF.offen, hF.idxen, vgprBaseP_run s hm, hty]
  rfl

/-- The request of `buffer_load_b32` (`Vbuffer.load 4 1 id`). -/
def bloadQ (F : Mem.Cdna5.Vbuffer.Fields) (s : WaveState cfg) : Mem.Cdna5.VectorReq :=
  bQ F s (bReq0 s { Mem.Cdna5.Vbuffer.req F 4 1 true .loadcnt with dstRegBase := some F.vdata })

set_option maxHeartbeats 1000000 in
theorem bload_body (s : WaveState cfg) (i : Cdna5.Inst) (hF : FieldsOk (Mem.Cdna5.Vbuffer.Fields.ofInst i))
    (hm : s.vgprMsbMode = 0) (hty : (bres s (Mem.Cdna5.Vbuffer.Fields.ofInst i).rsrc).type = 0) :
    (ExceptT.run (Mem.Cdna5.Vbuffer.load 4 1 id cfg i)).run (readLoc s) =
      .ok { result := { writes := [] },
            req := some (.global (bloadQ (Mem.Cdna5.Vbuffer.Fields.ofInst i) s)) } := by
  have hc := calculateP_run s hF hm hty
  simp only [Mem.Cdna5.Vbuffer.load, liftRd, ExceptT.run_bind, ExceptT.run_lift, Rd.run_bind,
    Rd.run_map, vgprBaseP_run s hm, ExceptT.run_pure]
  simp [hc, Mem.Cdna5.Vbuffer.finish, Mem.Cdna5.unimplementedIf, bloadQ]
  done

/-! ## The address phase -/

theorem maskOf_congr {n : Nat} (hn : n ≤ 64) {p q : Nat → Bool} (h : ∀ l < n, p l = q l) :
    Mem.Cdna5.Vbuffer.maskOf n p = Mem.Cdna5.Vbuffer.maskOf n q := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [maskOf_getLsbD n hn, maskOf_getLsbD n hn]
  by_cases hin : i < n
  · simp [hin, h i hin]
  · simp [hin]

theorem signedIoffset_of_lt {c : Nat} (hc : c < 2 ^ 23) : Mem.Cdna5.signedIoffset c = (c : Int) := by
  unfold Mem.Cdna5.signedIoffset
  rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  rw [ite_eq_left_iff.2 (fun h => absurd (by omega) h)]

/-- **The fast path of the address phase**: a single-dword `offen` access (no `idxen`, no
swizzle, no `OOB_SELECT`) under the full wave32 EXEC with SOFFSET 0 and a non-negative immediate
offset `c`: lane `l` is in range when `c + 4 + voff l ≤ NUM_RECORDS`, at
`base + c + voff l`; the other lanes have address 0. -/
theorem addresses_fast (F : Mem.Cdna5.Vbuffer.Fields) (r : Mem.Cdna5.Resource) (c : Nat)
    (index voff : Nat → BitVec 32) (d : Mem.Cdna5.VectorReq)
    (hne : d.numElems = 1) (hes : d.elemSize = 4) (hsw : r.swizzle = false)
    (hoob : r.oobSelect = false) (hidx : F.idxen = false) (hoff : F.offen = true) :
    Mem.Cdna5.Vbuffer.addresses cfg F r 0 (c : Int) 0xFFFFFFFF#64 index voff d =
      { d with
        laneMask := Mem.Cdna5.Vbuffer.maskOf 32 fun l =>
          decide (c + 4 + (voff l).toNat ≤ r.numRecords)
        elementLaneMasks := #[Mem.Cdna5.Vbuffer.maskOf 32 fun l =>
          decide (c + 4 + (voff l).toNat ≤ r.numRecords)]
        perLaneAddr := Vector.ofFn fun l =>
          if l.val < 32 then
            (if decide (c + 4 + (voff l).toNat ≤ r.numRecords) then
              r.base + BitVec.ofNat 64 c + (voff l).setWidth 64 else 0)
          else d.perLaneAddr[l] } := by
  have hv : ∀ l, (voff l).toNat < 2 ^ 32 := fun l => (voff l).isLt
  unfold Mem.Cdna5.Vbuffer.addresses
  simp only [hne, hes, hsw, hoob, hidx, hoff]
  simp only [show ¬ ((c : Int) < 0) by omega, ↓reduceIte]
  simp (config := { decide := true }) only [↓reduceIte, Bool.false_eq_true, Int.toNat_natCast,
    Nat.zero_add]
  by_cases hb : c ≤ r.numRecords ∧ 4 ≤ r.numRecords - c
  · have hb' : (decide (c ≤ r.numRecords) && decide (4 ≤ r.numRecords - c)) = true := by
      simp [hb.1, hb.2]
    simp only [hb', ↓reduceIte]
    have e : ∀ l, decide ((voff l).toNat ≤ min (r.numRecords - c - 4) 0xFFFFFFFF) =
        decide (c + 4 + (voff l).toNat ≤ r.numRecords) := by
      intro l
      have := hv l
      apply decide_eq_decide.2
      omega
    simp only [e, hne, hes]
  · have hb' : (decide (c ≤ r.numRecords) && decide (4 ≤ r.numRecords - c)) = false := by
      simp only [Bool.and_eq_false_imp, decide_eq_true_eq, decide_eq_false_iff_not]
      omega
    simp only [hb', Bool.false_eq_true, ↓reduceIte]
    have e : Mem.Cdna5.Vbuffer.maskOf 32 (fun l => decide (c + 4 + (voff l).toNat ≤ r.numRecords))
        = 0 := by
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      rw [maskOf_getLsbD 32 (by decide)]
      simp
      omega
    have e2 : ∀ l, decide (c + 4 + (voff l).toNat ≤ r.numRecords) = false := fun l => by
      simp only [decide_eq_false_iff_not]
      omega
    simp only [e, e2, Bool.false_eq_true, ↓reduceIte, hne, hes]
    rfl

/-! ## The request -/

/-- The request of a one-dword buffer load into `v[D]` under EXEC `X` whose lanes in range are
`E`, lane `l` at `a l`: the global load request of `GLoadReqL` with the EXEC mask kept and one
element mask, `E`. -/
structure BLoadReqL (q : Mem.Cdna5.VectorReq) (X E : BitVec 64) (a : Nat → Nat) (D : Nat) :
    Prop where
  lanes : q.laneMask = E
  exec : q.execMask = X
  wf : q.wfSize = 32
  ne : q.numElems = 1
  es : q.elemSize = 4
  addr : ∀ l ∈ Lanes.lanesOf E.toNat 32, Lanes.addr q.addrs l = a l
  dst : q.dstRegBase = some D
  isLoad : q.isLoad = true
  atomic : q.atomicOp = .none
  scratch : q.requiresScratchBacking = false
  swizzle : q.scratchSwizzle = false
  elems : q.elementLaneMasks = #[E]
  transpose : q.transpose = 0
  ldsDst : q.ldsDst = false
  ds2 : q.ds2Active = false
  ldsSrc : q.ldsSrc = false
  cluster : q.clusterMulticast = false
  block : q.isBlockTransfer = false
  buf : q.bufferComponents = 0
  sext : q.signExtend = false
  d16hi : q.d16Hi = false
  d16lo : q.d16Lo = false

/-- The conditions on the wave of the fast path: the full wave32 EXEC, a V# of TYPE 0 without
swizzle or `OOB_SELECT`. -/
structure WaveOk (s : WaveState cfg) (R : Nat) : Prop where
  exec : s.execMask = 0xFFFFFFFF#64
  ty : (bres s R).type = 0
  sw : (bres s R).swizzle = false
  oob : (bres s R).oobSelect = false

theorem getLsbD_exec32 {l : Nat} (hl : l < 32) : (0xFFFFFFFF#64).getLsbD l = true := by
  rw [BitVec.getLsbD_ofNat, show (0xFFFFFFFF : Nat) = 2 ^ 32 - 1 from rfl,
    Nat.testBit_two_pow_sub_one]
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  omega

theorem voff_run (s : WaveState cfg) {V : Nat} (hoV : ownsVgpr cfg V 1 = true)
    (hex : s.execMask = 0xFFFFFFFF#64) {l : Nat} (hl : l < 32) :
    (regionLanesP cfg V 1 s.execMask 0).run (readLoc s) l = s.readCell (.vgpr V l) := by
  have hE : s.execMask.getLsbD l = true := by rw [hex]; exact getLsbD_exec32 hl
  rw [regionLanesP_run5 s V 1 s.execMask 0 hoV hl hE]
  rfl

/-- `addresses_fast` with the range test and the addresses of the lanes below 32 given by `p`
and `A`. -/
theorem addresses_fast' (F : Mem.Cdna5.Vbuffer.Fields) (r : Mem.Cdna5.Resource) (c : Nat)
    (index voff : Nat → BitVec 32) (d : Mem.Cdna5.VectorReq)
    (hne : d.numElems = 1) (hes : d.elemSize = 4) (hsw : r.swizzle = false)
    (hoob : r.oobSelect = false) (hidx : F.idxen = false) (hoff : F.offen = true)
    (p : Nat → Bool) (A : Nat → BitVec 64)
    (hp : ∀ l < 32, decide (c + 4 + (voff l).toNat ≤ r.numRecords) = p l)
    (hA : ∀ l < 32, p l = true → r.base + BitVec.ofNat 64 c + (voff l).setWidth 64 = A l) :
    Mem.Cdna5.Vbuffer.addresses cfg F r 0 (c : Int) 0xFFFFFFFF#64 index voff d =
      { d with
        laneMask := Mem.Cdna5.Vbuffer.maskOf 32 p
        elementLaneMasks := #[Mem.Cdna5.Vbuffer.maskOf 32 p]
        perLaneAddr := Vector.ofFn fun l =>
          if l.val < 32 then (if p l then A l else 0) else d.perLaneAddr[l] } := by
  rw [addresses_fast F r c index voff d hne hes hsw hoob hidx hoff, maskOf_congr (by decide) hp]
  have e : (Vector.ofFn fun l : Fin 64 =>
      if l.val < 32 then
        (if decide (c + 4 + (voff l).toNat ≤ r.numRecords) then
          r.base + BitVec.ofNat 64 c + (voff l).setWidth 64 else 0)
      else d.perLaneAddr[l]) =
      Vector.ofFn fun l : Fin 64 =>
        if l.val < 32 then (if p l then A l else 0) else d.perLaneAddr[l] := by
    apply Vector.ext
    intro l hl
    simp only [Vector.getElem_ofFn]
    by_cases h32 : l < 32
    · simp only [h32, ↓reduceIte, hp l h32]
      by_cases hb : p l = true
      · simp only [hb, ↓reduceIte, hA l h32 hb]
      · simp only [hb, Bool.false_eq_true, ↓reduceIte]
    · simp only [h32, ↓reduceIte]
  rw [e]

/-- The address phase of the fast path on the wave: the lanes in range `bmask`, lane `l` of
them at `baddr`. -/
theorem bQ_fast (s : WaveState cfg) {F : Mem.Cdna5.Vbuffer.Fields} (hF : FieldsOk F)
    (hW : WaveOk s F.rsrc) (hc : F.ioffset < 2 ^ 23) (d : Mem.Cdna5.VectorReq)
    (hne : d.numElems = 1) (hes : d.elemSize = 4) :
    bQ F s d =
      { d with
        laneMask := bmask s F.rsrc F.vaddr F.ioffset
        elementLaneMasks := #[bmask s F.rsrc F.vaddr F.ioffset]
        perLaneAddr := Vector.ofFn fun l =>
          if l.val < 32 then
            (if bvalid s F.rsrc F.vaddr F.ioffset l then
              BitVec.ofNat 64 (baddr s F.rsrc F.vaddr F.ioffset l) else 0)
          else d.perLaneAddr[l] } := by
  have hv := fun l (hl : l < 32) => voff_run s hF.ownV hW.exec hl
  unfold bQ
  rw [signedIoffset_of_lt hc, hW.exec]
  rw [hW.exec] at hv
  exact addresses_fast' F _ F.ioffset _ _ d hne hes hW.sw hW.oob hF.idxen hF.offen
    (bvalid s F.rsrc F.vaddr F.ioffset)
    (fun l => BitVec.ofNat 64 (baddr s F.rsrc F.vaddr F.ioffset l))
    (fun l hl => by rw [hv l hl]; rfl)
    (fun l hl _ => by rw [hv l hl, baddr, BitVec.ofNat_toNat]; exact (BitVec.setWidth_eq _).symm)

theorem baddr_lt (s : WaveState cfg) (R V c l : Nat) : baddr s R V c l < 2 ^ 64 :=
  BitVec.isLt _

theorem addr_bfast {d : Mem.Cdna5.VectorReq} {s : WaveState cfg} {R V c : Nat}
    {e : Vector (BitVec 64) 64}
    (h : d.perLaneAddr = Vector.ofFn fun l =>
      if l.val < 32 then
        (if bvalid s R V c l then BitVec.ofNat 64 (baddr s R V c l) else 0)
      else e[l]) :
    ∀ l ∈ Lanes.lanesOf (bmask s R V c).toNat 32, Lanes.addr d.addrs l = baddr s R V c l := by
  intro l hl
  obtain ⟨hl1, hl2⟩ := mem_lanesOf_bmask.1 hl
  rw [Verify.MachineMem.addrs_getD _ (by omega)]
  simp only [h, Vector.getElem_ofFn, hl1, ↓reduceIte, hl2, BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (baddr_lt s R V c l)

/-- **The request of `buffer_load_b32`** on the fast path, under VGPR-MSB mode 0: the lanes of
`bmask` load from `baddr` into `v[vdata]`, the EXEC is the full wave32. -/
theorem bloadReqL_of (s : WaveState cfg) {F : Mem.Cdna5.Vbuffer.Fields} (hF : FieldsOk F)
    (hW : WaveOk s F.rsrc) (hc : F.ioffset < 2 ^ 23) :
    BLoadReqL (bloadQ F s) 0xFFFFFFFF#64 (bmask s F.rsrc F.vaddr F.ioffset)
      (baddr s F.rsrc F.vaddr F.ioffset) F.vdata := by
  unfold bloadQ
  rw [bQ_fast s hF hW hc _ rfl rfl]
  exact ⟨rfl, hW.exec, rfl, rfl, rfl, addr_bfast rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## Lane writes of one VGPR -/

/-- The lanes `ls` of a VGPR vector set to `F`. -/
def setLanes {n : Nat} (F : Nat → BitVec 32) (ls : List Nat) (v : Vector (BitVec 32) n) :
    Vector (BitVec 32) n :=
  ls.foldl (fun v l => v.setIfInBounds l (F l)) v

theorem getElem_setLanes {n : Nat} (F : Nat → BitVec 32) :
    ∀ (ls : List Nat) (v : Vector (BitVec 32) n) (i : Nat) (hi : i < n),
      (setLanes F ls v)[i] = if i ∈ ls then F i else v[i]
  | [], v, i, hi => by simp [setLanes]
  | l :: ls, v, i, hi => by
    have e : setLanes F (l :: ls) v = setLanes F ls (v.setIfInBounds l (F l)) := rfl
    rw [e, getElem_setLanes F ls _ i hi, Vector.getElem_setIfInBounds hi]
    by_cases h1 : i ∈ ls
    · simp [h1]
    · by_cases h2 : l = i
      · subst h2; simp
      · have h3 : i ≠ l := fun h => h2 h.symm
        simp [h1, h2, h3]

theorem foldl_writeVgpr {D : Nat} (hD : D < 1024) (F : Nat → BitVec 32) :
    ∀ (ls : List Nat) (Y : WaveState cfg),
      ls.foldl (fun Y l => Y.writeCell (.vgpr D l) (F l)) Y =
        { Y with vgpr := Y.vgpr.setIfInBounds D (setLanes F ls (vget Y.vgpr D (WaveState.zeroVgpr _))) }
  | [], Y => by
    have hb : D < (cfg).vgprBlock := hD
    have e : Y.vgpr.setIfInBounds D (setLanes F [] (vget Y.vgpr D (WaveState.zeroVgpr _))) = Y.vgpr := by
      apply Vector.ext
      intro i hi
      rw [Vector.getElem_setIfInBounds hi]
      simp only [setLanes, List.foldl_nil, vget, hb, ↓reduceDIte]
      by_cases h : D = i
      · subst h; simp
      · simp [h]
    simp only [List.foldl_nil]
    rw [e]
  | l :: ls, Y => by
    have hb : D < (cfg).vgprBlock := hD
    have hw : Y.writeCell (.vgpr D l) (F l) = { Y with vgpr := (Y.vgpr.setIfInBounds D
        ((vget Y.vgpr D (WaveState.zeroVgpr _)).setIfInBounds l (F l))) } := rfl
    rw [List.foldl_cons, hw, foldl_writeVgpr hD F ls]
    have e : vget (Y.vgpr.setIfInBounds D ((vget Y.vgpr D (WaveState.zeroVgpr _)).setIfInBounds l (F l))) D
        (WaveState.zeroVgpr _) = (vget Y.vgpr D (WaveState.zeroVgpr _)).setIfInBounds l (F l) := by
      simp only [vget, hb, ↓reduceDIte, Vector.getElem_setIfInBounds_self]
    rw [e, Vector.setIfInBounds_setIfInBounds]
    rfl

/-- Zeroing the lanes `O`, then writing `W` on the lanes `Es`, is writing `G` on the lanes `Xs`
when `O` is `Xs` without `Es`, `Es` is in `Xs`, and `G` is `W` on `Es` and 0 elsewhere. -/
theorem foldl_two_phase {D : Nat} (hD : D < 1024) (O Es Xs : List Nat) (W G : Nat → BitVec 32)
    (Y : WaveState cfg) (hO : ∀ i, i ∈ O ↔ (i ∈ Xs ∧ i ∉ Es)) (hE : ∀ i ∈ Es, i ∈ Xs)
    (hG : ∀ i ∈ Xs, G i = if i ∈ Es then W i else 0) :
    Es.foldl (fun Y l => Y.writeCell (.vgpr D l) (W l))
        (O.foldl (fun Y l => Y.writeCell (.vgpr D l) ((fun _ => 0) l)) Y) =
      Xs.foldl (fun Y l => Y.writeCell (.vgpr D l) (G l)) Y := by
  have hb : D < (cfg).vgprBlock := hD
  rw [foldl_writeVgpr hD, foldl_writeVgpr hD, foldl_writeVgpr hD]
  have e1 : vget (Y.vgpr.setIfInBounds D (setLanes (fun _ => 0) O (vget Y.vgpr D
      (WaveState.zeroVgpr _)))) D (WaveState.zeroVgpr _) =
      setLanes (fun _ => 0) O (vget Y.vgpr D (WaveState.zeroVgpr _)) := by
    simp only [vget, hb, ↓reduceDIte, Vector.getElem_setIfInBounds_self]
  simp only
  rw [e1, Vector.setIfInBounds_setIfInBounds]
  have e2 : setLanes W Es (setLanes (fun _ => 0) O (vget Y.vgpr D (WaveState.zeroVgpr _))) =
      setLanes G Xs (vget Y.vgpr D (WaveState.zeroVgpr _)) := by
    apply Vector.ext
    intro i hi
    rw [getElem_setLanes, getElem_setLanes, getElem_setLanes]
    by_cases h1 : i ∈ Es
    · rw [ite_eq_left_iff.2 (fun h => absurd h1 h), ite_eq_left_iff.2 (fun h => absurd (hE i h1) h),
        hG i (hE i h1), ite_eq_left_iff.2 (fun h => absurd h1 h)]
    · rw [ite_eq_right_iff.2 (fun h => absurd h h1)]
      by_cases h2 : i ∈ Xs
      · rw [ite_eq_left_iff.2 (fun h => absurd ((hO i).2 ⟨h2, h1⟩) h),
          ite_eq_left_iff.2 (fun h => absurd h2 h), hG i h2,
          ite_eq_right_iff.2 (fun h => absurd h h1)]
      · rw [ite_eq_right_iff.2 (fun h => absurd ((hO i).1 h).1 h2),
          ite_eq_right_iff.2 (fun h => absurd h h2)]
  rw [e2]

/-! ## The completion -/

/-- **The completion of a one-dword buffer load**: every EXEC lane of `v[D]` gets `F l`, the
loaded dword on the lanes in range and 0 on the others (`writeVgprResult` zeroes the EXEC lanes
outside the result first). -/
theorem writeVgprResult_bload (Y : WaveState cfg) {q : Mem.Cdna5.VectorReq} {X E : BitVec 64}
    {a : Nat → Nat} {D : Nat} (h : BLoadReqL q X E a D) (g : Nat → BitVec 8)
    {resp : Array (BitVec 8)} (hr : ∀ j, resp.getD j 0 = lloadResp g E a j)
    (hD : ownsVgpr cfg D 1 = true) (hD' : D < 1024)
    (hEX : ∀ l < 32, E.getLsbD l = true → X.getLsbD l = true) (F : Nat → BitVec 32)
    (hF : ∀ l < 32, X.getLsbD l = true → F l = if E.getLsbD l then wordOf g (a l) else 0) :
    writeVgprResult Y q.toVectorReq resp E =
      (Lanes.lanesOf X.toNat 32).foldl (fun Y l => Y.writeCell (.vgpr D l) (F l)) Y := by
  have hat : q.toVectorReq.atomicOp = .none := h.atomic
  have hcnt : destinationVgprCount q.toVectorReq = 1 := by
    have hb : q.toVectorReq.bufferComponents = 0 := h.buf
    have hn : q.toVectorReq.numElems = 1 := h.ne
    have he : q.toVectorReq.elemSize = 4 := h.es
    simp [destinationVgprCount, hb, hn, he, hat]
  have hdst : q.toVectorReq.dstRegBase = some D := h.dst
  have hex : q.toVectorReq.execMask = X := h.exec
  have hwf : q.toVectorReq.wfSize = 32 := h.wf
  have hn : q.toVectorReq.numElems = 1 := h.ne
  have he : q.toVectorReq.elemSize = 4 := h.es
  have hse : q.toVectorReq.signExtend = false := h.sext
  have hhi : q.toVectorReq.d16Hi = false := h.d16hi
  have hlo : q.toVectorReq.d16Lo = false := h.d16lo
  unfold writeVgprResult
  simp only [hat, hcnt, hdst, hex, hwf, hn, he, hse, hhi, hlo, Option.getD_some, hD,
    bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, Bool.not_true]
  have hlo : ∀ B : BitVec 64, Mem.lanesOf B 32 = Lanes.lanesOf B.toNat 32 := fun _ => rfl
  simp only [hlo]
  rw [foldl_congr_mem (f₂ := fun Y l => Y.writeCell (.vgpr D l) (wordOf g (a l)))
    (Lanes.lanesOf E.toNat 32) _
    (fun l hl Z => by
      simp only [List.range_one, List.foldl_cons, List.foldl_nil, Nat.add_zero, Nat.zero_mul,
        Bool.false_and, Bool.false_eq_true, ↓reduceIte, Nat.one_mul, Nat.min_self, Bool.or_self,
        Bool.and_false]
      rw [slice_lload hr hl])]
  rw [foldl_congr_mem (f₂ := fun Y l => Y.writeCell (.vgpr D l) ((fun _ => (0 : BitVec 32)) l))
    (Lanes.lanesOf (X &&& ~~~E).toNat 32) _ (fun l _ Z => by simp only [List.range_one, List.foldl_cons, List.foldl_nil, Nat.add_zero])]
  have hmem : ∀ (B : BitVec 64) i, i ∈ Lanes.lanesOf B.toNat 32 ↔ i < 32 ∧ B.getLsbD i = true :=
    fun B i => by rw [mem_lanesOf, BitVec.testBit_toNat]
  refine foldl_two_phase hD' _ _ _ _ _ Y (fun i => ?_) (fun i hi => ?_) (fun i hi => ?_)
  · rw [hmem, hmem, hmem, BitVec.getLsbD_and, BitVec.getLsbD_not]
    by_cases h32 : i < 32
    · simp [h32, show i < 64 by omega]
    · simp [h32]
  · rw [hmem] at hi ⊢
    exact ⟨hi.1, hEX i hi.1 hi.2⟩
  · rw [hmem] at hi
    rw [hF i hi.1 hi.2]
    by_cases hb : E.getLsbD i = true
    · rw [ite_eq_left hb, ite_eq_left ((hmem E i).2 ⟨hi.1, hb⟩)]
    · rw [ite_eq_right hb, ite_eq_right (fun h => hb ((hmem E i).1 h).2)]

/-! ## The transfers -/

/-- The request list of a buffer load whose lanes in range ascend: one request per lane-ordered
run (the one element mask is the lane mask, so `appendRequests` takes the coalesced path of a
global load). -/
theorem reqsOf_bload {q : Mem.Cdna5.VectorReq} {X E : BitVec 64} {a : Nat → Nat} {D : Nat}
    (h : BLoadReqL q X E a D) (hasc : LaneAsc E a 4)
    (htop : ∀ l < 32, E.getLsbD l = true → a l + 4 ≤ 2 ^ 64) :
    Verify.MachineMem.reqsOf q.toVectorReq E =
      { requests := ((Lanes.laneOrderedRuns q.toVectorReq.addrs E.toNat 32 4).map
          (runReq 4)).toArray } := by
  have hlane : ∀ l < 32, E.toNat.testBit l = true →
      Lanes.addr q.toVectorReq.addrs l = a l := fun l h1 h2 => h.addr l (mem_lanesOf.2 ⟨h1, h2⟩)
  unfold Verify.MachineMem.reqsOf
  by_cases hE : (E != 0) = true
  · rw [ite_eq_left hE]
    unfold appendRequests
    have hel : q.toVectorReq.elementLaneMasks = #[E] := h.elems
    have hall : (#[E].all fun x => x == E) = true := by simp
    simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, hel, hall, Bool.not_true,
      Bool.and_false]
    have hst : q.toVectorReq.numElems * q.toVectorReq.elemSize = 4 := by
      show q.numElems * q.elemSize = 4
      rw [h.ne, h.es]
    have hwf : q.toVectorReq.wfSize = 32 := h.wf
    rw [hst, hwf, coalescedRuns_asc (by decide)
      (fun p l hpl hl hp hlb => by
        have hp32 : p < 32 := by omega
        rw [hlane p hp32 hp, hlane l hl hlb]
        exact hasc p l hpl hl (by rw [← BitVec.testBit_toNat]; exact hp)
          (by rw [← BitVec.testBit_toNat]; exact hlb))
      (fun l hl hlb => by
        rw [hlane l hl hlb]; exact htop l hl (by rw [← BitVec.testBit_toNat]; exact hlb))]
    rw [foldl_add_req (runReq 4) (fun p r hr => by simp only [hr, ↓reduceIte]; rfl)
      (fun r hr => ((laneOrderedRuns_runs _ _ _ (by decide : 0 < 4)).1 r hr).1)]
    show ({ requests := #[] ++ _ } : Progress) = _
    rw [Array.empty_append]
  · have hz : E = 0 := by simpa using hE
    rw [ite_eq_right hE, hz]
    have : Lanes.lanesOf (0 : BitVec 64).toNat 32 = [] := lanesOf_nil_of_mod (by simp)
    unfold Lanes.laneOrderedRuns
    rw [this]
    rfl

/-- **The transfers of a buffer load whose lanes in range ascend** complete and fill the
response with `lloadResp`; the backing, the layout, the script and the LDS stay. -/
theorem texelAccess_bload {c : WaveConfig} (s : WaveState c) {q : Mem.Cdna5.VectorReq}
    {X E : BitVec 64} {a : Nat → Nat} {D : Nat} (h : BLoadReqL q X E a D) (hasc : LaneAsc E a 4)
    (pc : BitVec 64) (m : MemSys)
    (htop : ∀ l < 32, E.getLsbD l = true → a l + 4 ≤ 2 ^ 64)
    (hdata : ∀ l < 32, E.getLsbD l = true → ∀ x, a l ≤ x → x < a l + 4 →
      DataOk m.vm.layout .read x)
    (hs : Scripted m.vm) (hp : 0 < m.vm.layout.pageBytes) :
    ∃ st' m', texelAccess s ({ req := q.toVectorReq, pipe := .global, issuePc := pc } : VState) m E =
      (.complete, none, st', m') ∧ st'.req = q.toVectorReq ∧
      (∀ j, st'.response.getD j 0 = lloadResp m.vm.mem.get E a j) ∧
      m'.vm.mem = m.vm.mem ∧ m'.vm.layout = m.vm.layout ∧ Scripted m'.vm ∧ m'.lds = m.lds ∧
      LogExt m.vm m'.vm ((Lanes.laneOrderedRuns q.toVectorReq.addrs E.toNat 32 4).flatMap
        fun r => transferKeys m.vm.layout.pageBytes .read r.address r.size) := by
  rw [texelAccess_load_eq' s _ m E h.scratch h.swizzle h.atomic h.isLoad rfl rfl,
    reqsOf_bload h hasc htop]
  obtain ⟨hR, hflat⟩ := laneOrderedRuns_runs q.toVectorReq.addrs E.toNat 32 (by decide : 0 < 4)
  generalize Lanes.laneOrderedRuns q.toVectorReq.addrs E.toNat 32 4 = R at hR hflat
  have hlane : ∀ r ∈ R, ∀ i < r.size / 4, r.firstLane + i ∈ Lanes.lanesOf E.toNat 32 := by
    intro r hr i hi
    rw [← hflat]
    exact List.mem_flatMap.2 ⟨r, hr, by simp [runLanes]; omega⟩
  have hE : ∀ l ∈ Lanes.lanesOf E.toNat 32, l < 32 ∧ E.getLsbD l = true := by
    intro l hl
    obtain ⟨h1, h2⟩ := mem_lanesOf.1 hl
    exact ⟨h1, by rw [← BitVec.testBit_toNat]; exact h2⟩
  have hsz : q.toVectorReq.wfSize * q.toVectorReq.numElems * q.toVectorReq.elemSize = 128 := by
    show q.wfSize * q.numElems * q.elemSize = 128
    rw [h.wf, h.ne, h.es]
  rw [hsz]
  have hz : (zeros 128).size = 128 := by simp [zeros]
  have hRd : ∀ r ∈ (R.map (runReq 4)).toArray.toList.drop 0, RReqOk m.vm.layout 128 r :=
    fun r hr => by
      simp only [List.drop_zero, List.mem_map] at hr
      obtain ⟨r0, hr0, rfl⟩ := hr
      obtain ⟨-, k, hk, hsize, ha⟩ := hR r0 hr0
      have hdiv : r0.size / 4 = k := by rw [hsize, Nat.mul_div_cancel _ (by decide)]
      have hin : ∀ i < k, r0.firstLane + i ∈ Lanes.lanesOf E.toNat 32 :=
        fun i hi => hlane r0 hr0 i (by omega)
      have haddr : ∀ i < k, a (r0.firstLane + i) = r0.address + i * 4 := fun i hi => by
        rw [← h.addr _ (hin i hi)]; exact ha i hi
      obtain ⟨hl32, hlE⟩ := hE _ (hin (k - 1) (by omega))
      have htk := htop _ hl32 hlE
      rw [haddr (k - 1) (by omega)] at htk
      have e1 : (k - 1) * 4 + 4 = k * 4 := by
        obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
        rw [Nat.add_sub_cancel]
        exact (Nat.succ_mul k' 4).symm
      refine ⟨rfl, ?_, ?_, fun x h1 h2 => ?_⟩
      · show r0.firstLane * 4 + r0.size ≤ 128
        rw [hsize]
        omega
      · show r0.address + r0.size ≤ 2 ^ 64
        rw [hsize]; omega
      · simp only [runReq] at h1 h2
        rw [hsize] at h2
        have hd := Nat.div_add_mod (x - r0.address) 4
        have hm := Nat.mod_lt (x - r0.address) (by decide : 0 < 4)
        generalize (x - r0.address) / 4 = i at hd
        have hik : i < k := by omega
        obtain ⟨hl1, hl2⟩ := hE _ (hin i hik)
        refine hdata _ hl1 hl2 x ?_ ?_ <;> rw [haddr i hik] <;> omega
  obtain ⟨t1, t0, -, t3, t4, t5, t6, t7⟩ := transferRequests_reads m.vm.layout hp 128
    ((R.map (runReq 4)).toArray.size + 1)
    { req := q.toVectorReq, pipe := .global, issuePc := pc, response := zeros 128,
      progress := { requests := (R.map (runReq 4)).toArray } }
    m hRd rfl h.isLoad hz (by simp) rfl hs
  obtain ⟨-, lg, -, -⟩ := Verify.AccessLog.transferRequests_log m.vm.layout hp .read
    ((R.map (runReq 4)).toArray.size + 1)
    { req := q.toVectorReq, pipe := .global, issuePc := pc, response := zeros 128,
      progress := { requests := (R.map (runReq 4)).toArray } }
    m (fun r hr => have w := hRd r hr; ⟨w.plain, w.top, (fun h => by cases h), w.data⟩)
    (by rw [show q.toVectorReq.isLoad = true from h.isLoad]; rfl) rfl (by simp) rfl hs
  refine ⟨_, _, Prod.ext t1 (Prod.ext rfl rfl), t0, fun j => ?_, t4, t5, t6, t7,
    lg.keys (by simp [List.flatMap_map, runReq])⟩
  have e := congrFun t3 j
  simp only [List.drop_zero] at e
  rw [e, foldl_readReq_runs (by decide) _ R _ hR, hflat,
    foldl_laneRead_congr (a₂ := a) _ _ _ (fun l hl => h.addr l hl), foldl_laneRead_apply]
  unfold lloadResp
  split
  · rfl
  · exact Verify.MachineMem.getD_zeros 128 j

/-- The gfx1250 initiation of a buffer load whose lanes in range ascend: its transfers. -/
theorem initiate5_bload (s : WaveState cfg) {q : Mem.Cdna5.VectorReq} {X E : BitVec 64}
    {a : Nat → Nat} {D : Nat} (h : BLoadReqL q X E a D) (hasc : LaneAsc E a 4) (pc : BitVec 64)
    (m : MemSys) (htop : ∀ l < 32, E.getLsbD l = true → a l + 4 ≤ 2 ^ 64)
    (hdata : ∀ l < 32, E.getLsbD l = true → ∀ x, a l ≤ x → x < a l + 4 →
      DataOk m.vm.layout .read x)
    (hs : Scripted m.vm) (hp : 0 < m.vm.layout.pageBytes) :
    ∃ st' m', Mem.Cdna5.Pipe.initiate s
        { p := .vector { req := q.toVectorReq, pipe := .global, issuePc := pc } } m =
      (.complete, none, { p := .vector st', privateMemviol := false }, m') ∧
      st'.req = q.toVectorReq ∧ (∀ j, st'.response.getD j 0 = lloadResp m.vm.mem.get E a j) ∧
      m'.vm.mem = m.vm.mem ∧ m'.vm.layout = m.vm.layout ∧ Scripted m'.vm ∧ m'.lds = m.lds ∧
      LogExt m.vm m'.vm ((Lanes.laneOrderedRuns q.toVectorReq.addrs E.toNat 32 4).flatMap
        fun r => transferKeys m.vm.layout.pageBytes .read r.address r.size) := by
  obtain ⟨st', m', e, r1, r2, r3, r4, r5, r6, r7⟩ :=
    texelAccess_bload s h hasc pc m htop hdata hs hp
  refine ⟨st', m', ?_, r1, r2, r3, r4, r5, r6, r7⟩
  have hl : q.toVectorReq.laneMask = E := h.lanes
  have hat : Mem.rejectsAtomic q.toVectorReq false = false := by
    simp [Mem.rejectsAtomic, h.atomic]
  have hpa : Mem.rejectsPrivateAtomic q.toVectorReq E = false := by
    simp [Mem.rejectsPrivateAtomic, h.scratch]
  have hpl : (Pipeline.global == Pipeline.local) = false := rfl
  unfold Mem.Cdna5.Pipe.initiate Mem.Cdna5.Pipe.initiateGlobal
  simp only [hl, hat, hpa, hpl, Bool.false_eq_true, ↓reduceIte, Verify.MachineMem.zero_and64,
    Verify.MachineMem.and_not_zero64, Verify.MachineMem.zero_bne64, e,
    Verify.MachineMem.zero_beq64, Bool.or_true]

/-! ## The issue -/

/-- The gfx1250 routing of a BUFFER request: no lane in the shared aperture, nothing moved, no
routed issue info, no `ds_memviol`. -/
theorem routeVector5_buffer (s : WaveState cfg) (vt : Option Variant) (d : Mem.VectorReq)
    (pc : BitVec 64) (hv : vt.map (·.addressing) = some .buffer) :
    Mem.Cdna5.Pipe.routeVector s vt .global d pc =
      ({ req := d, pipe := .global, issuePc := pc }, false, 0, 0, #[], false) := by
  unfold Mem.Cdna5.Pipe.routeVector
  simp only [hv]
  simp (config := { decide := true }) only [↓reduceIte]
  have hz : Mem.lanesOf (0#64) (cfg).waveSize.lanes = [] := by
    simp [Mem.lanesOf, Lanes.lanesOf]
  simp [hz]
  rfl

theorem memIssue_bload {w : Array (BitVec 32)} {d : Decode.Cdna5.DecodedInst} {k : Nat}
    {name : String} {bf : Mem.Cdna5.MemFn} {vt : Variant} {q : Mem.Cdna5.VectorReq}
    {E : BitVec 64} {a : Nat → Nat} {D : Nat} {s : WaveState cfg} {m : MemSys}
    (hd : Decode.Cdna5.decodeWindow Decode.Cdna5.gfx1250Features w = .ok (d, k))
    (hsz : d.words.size = k)
    (hform : Table.forms5 d.cls = some (Mem.Cdna5.memForm name bf))
    (hmeta : Mem.Cdna5.Issue.metaOf (Step.Cdna5.instOfDecoded d) = some vt)
    (hva : vt.addressing = .buffer) (htok : vt.info.tokens = [.loadcnt])
    (hbody : (ExceptT.run (bf cfg (Step.Cdna5.instOfDecoded d))).run (readLoc s) =
      .ok { result := { writes := [] }, req := some (.global q) })
    (hq : BLoadReqL q 0xFFFFFFFF#64 E a D) (hasc : LaneAsc E a 4)
    (hD : ownsVgpr cfg D 1 = true) (hD' : D < 1024)
    (htop : ∀ l < 32, E.getLsbD l = true → a l + 4 ≤ 2 ^ 64)
    (hdata : ∀ l < 32, E.getLsbD l = true → ∀ x, a l ≤ x → x < a l + 4 →
      DataOk m.vm.layout .read x)
    (hs : Scripted m.vm) (hp : 0 < m.vm.layout.pageBytes) (hvm : s.wait.vmcnt.toNat < 63)
    (F : Nat → BitVec 32)
    (hF : ∀ l < 32, F l = if E.getLsbD l then wordOf m.vm.mem.get (a l) else 0) :
    ∃ dn, Machine.Cdna5.memIssue cfg Table.forms5 w s m = .ok (.done dn) ∧
      dn.fx.cancelled = false ∧
      dn.post = issuePost s (Examples.Cdna5.vWrites D 0xFFFFFFFF#64 F (List.range 32)) k ∧
      dn.mem.vm.mem = m.vm.mem ∧ dn.mem.vm.layout = m.vm.layout ∧ Scripted dn.mem.vm ∧
      LogExt m.vm dn.mem.vm ((Lanes.laneOrderedRuns q.toVectorReq.addrs E.toNat 32 4).flatMap
        fun r => transferKeys m.vm.layout.pageBytes .read r.address r.size) := by
  have hwf : Step.Cdna5.wrongFamily cfg = none := rfl
  have hcls : (Step.Cdna5.instOfDecoded d).cls = d.cls := rfl
  have hb' : (ExceptT.run (bf cfg (Step.Cdna5.instOfDecoded d))).run
      (readLoc (issuePre s)) = .ok { result := { writes := [] }, req := some (.global q) } := by
    rw [readLoc_issuePre]; exact hbody
  unfold Machine.Cdna5.memIssue
  rw [hd]
  simp only [hwf, hcls, hform]
  rw [executeLocked_memForm (q := .global q) (by
    change Rd.run (readLoc (issuePre s)) _ = _
    exact hb')]
  rw [formRequest_memForm (q := .global q) (by
    change Rd.run (readLoc (issuePre s)) _ = _
    exact hb')]
  simp only [WaveSctrl.raiseAluCauses_zero, issuePre_eq]
  have he : (issuePre s).execError.isSome = false := rfl
  have hc : ((issuePre s).trap.pendingAluCauses &&& (issuePre s).aluExceptionTrapEnables != 0) =
      false := by
    show ((0 : BitVec 32) &&& _ != 0) = false
    simp
  have hm : ((Mem.Cdna5.memForm name bf).mem.isNone &&
      (Mem.Cdna5.memForm name bf).memAt.isNone &&
      (Mem.Cdna5.Gen.Meta.classMeta d.cls).isSome) = false := rfl
  simp only [he, hc, hm, Bool.false_eq_true, ↓reduceIte]
  have hlsd : Mem.Cdna5.Pipe.ldsSourceData (cfg).waveSize.lanes (issuePre s).exec m.lds q = q := by
    simp [Mem.Cdna5.Pipe.ldsSourceData, hq.ldsSrc]
  have hun : Mem.Cdna5.Pipe.unmodeled (issuePre s).ident.clusterSize.toNat q = none := by
    simp [Mem.Cdna5.Pipe.unmodeled, hq.cluster]
  have hrv : ∀ pc, _ := fun pc => routeVector5_buffer (issuePre s) (some vt) q.toVectorReq
    pc (by simp [hva])
  have htag : ((Mem.Cdna5.MemRequest.global q).tag == "local") = false := rfl
  simp only [Machine.Cdna5.issueRequest1, hmeta, hlsd, hun, htag, Bool.false_eq_true,
    ↓reduceIte, hrv, hq.block]
  unfold Machine.Cdna5.issueRouted1
  have htk : ∀ pc, Mem.Issue.tokensOf (some vt)
      (.vector { req := q.toVectorReq, pipe := .global, issuePc := pc }) =
      [.loadcnt] := by
    intro pc
    simp [Mem.Issue.tokensOf, htok]
  simp only [htk]
  obtain ⟨st', m', hI, i1, i2, i3, i4, i5, i6, i7⟩ := initiate5_bload
    (Mem.Issue.acquire (issuePre s) [.loadcnt]) hq hasc s.clearExecError.pc
    (Mem.Issue.stamp (Mem.Issue.acquire (issuePre s) [.loadcnt]) m) htop hdata hs hp
  simp only [hI]
  have hcu : (VmOutcome.complete == VmOutcome.unavailable) = false := rfl
  have hcc : (VmOutcome.complete == VmOutcome.complete) = true := rfl
  have hC := complete5_load (Mem.Issue.acquire (issuePre s) [.loadcnt]) st' m'
    (by rw [i1]; exact hq.isLoad) (by rw [i1]; exact hq.ds2) (by rw [i1]; exact hq.transpose)
    (by rw [i1]; exact hq.ldsDst) (by rw [i1]; exact hq.buf)
  simp only [hcu, hcc, Bool.false_eq_true, ↓reduceIte, hC]
  have hW : writeVgprResult (Mem.Issue.acquire (issuePre s) [.loadcnt]) st'.req st'.response
      st'.req.laneMask = (Lanes.lanesOf (0xFFFFFFFF#64).toNat 32).foldl
        (fun Y l => Y.writeCell (.vgpr D l) (F l))
        (Mem.Issue.acquire (issuePre s) [.loadcnt]) := by
    rw [i1, show q.toVectorReq.laneMask = E from hq.lanes]
    exact writeVgprResult_bload _ hq m.vm.mem.get i2 hD hD'
      (fun l hl _ => getLsbD_exec32 hl) F (fun l hl _ => hF l hl)
  simp only [hW]
  subst hsz
  refine ⟨_, rfl, rfl, ?_, ?_, ?_, ?_, ?_⟩ <;> dsimp only
  · exact lload_post s _ D _ _ _ rfl hvm
  · exact i3
  · exact i4
  · exact i5
  · exact LogExt.congr_right (LogExt.congr_left i7 rfl rfl rfl) rfl rfl rfl

/-! ## The machine step -/

/-- The buffer load at word `k`: a decoded `buffer_load_b32` (`Vbuffer.load 4 1 id`) whose
encoding fields are `F`: `offen`, no `idxen`, SOFFSET `null`, the V# SGPRs and the VGPR offset
owned, the destination owned, the immediate offset below `2 ^ 23`. -/
structure LoadOkB (b : BitVec 64) (code : Array (BitVec 32)) (k n : Nat)
    (F : Mem.Cdna5.Vbuffer.Fields) : Prop where
  lt : k < code.size
  spec : ∃ (d : Decode.Cdna5.DecodedInst) (name : String) (vt : Variant),
    Decode.Cdna5.decodeWindow Decode.Cdna5.gfx1250Features (code.extract k code.size) =
      .ok (d, n) ∧ d.words.size = n ∧ Machine.Cdna5.isMemClass d.cls = true ∧
    Table.forms5 d.cls = some (Mem.Cdna5.memForm name (Mem.Cdna5.Vbuffer.load 4 1 id)) ∧
    Mem.Cdna5.Issue.metaOf (Step.Cdna5.instOfDecoded d) = some vt ∧
    vt.addressing = .buffer ∧ vt.info.tokens = [.loadcnt] ∧
    Mem.Cdna5.Vbuffer.Fields.ofInst (Step.Cdna5.instOfDecoded d) = F
  fields : FieldsOk F
  ownD : ownsVgpr cfg F.vdata 1 = true
  dlt : F.vdata < 1024
  clt : F.ioffset < 2 ^ 23

/-- **The machine step of `buffer_load_b32 vdata, vaddr, s[R:R+3], null offen offset:c`**: under
VGPR-MSB mode 0, the full wave32 EXEC and a V# of TYPE 0 without swizzle or `OOB_SELECT`, when
the lanes in range ascend (`LaneAsc`) and their four bytes are on a readable data page, the wave
is the plain issue of the writes `bloadW`: each lane of `v[vdata]` gets the dword at its address
when in range, 0 otherwise (LOADcnt acquired and released at the completion). The bytes, the
layout and the script stay; the code stays loaded. -/
theorem machine_step_bload (b : BitVec 64) {code : Array (BitVec 32)}
    {st : Isa.cdna5.State cfg} {k n : Nat} {F : Mem.Cdna5.Vbuffer.Fields}
    (hiss : RjIsa.Step.issuable st.slot.wave = true)
    (hrel : inp.releases st.cu.steps = []) (hidle : Idle st) (hl : Loaded b code st)
    (hS : LoadOkB b code k n F) (hpc : st.slot.wave.pc.toNat = b.toNat + 4 * k)
    (hm : st.slot.wave.vgprMsbMode = 0) (hW : WaveOk st.slot.wave F.rsrc)
    (hasc : LaneAsc (bmask st.slot.wave F.rsrc F.vaddr F.ioffset)
      (baddr st.slot.wave F.rsrc F.vaddr F.ioffset) 4)
    (htop : ∀ l < 32, (bmask st.slot.wave F.rsrc F.vaddr F.ioffset).getLsbD l = true →
      baddr st.slot.wave F.rsrc F.vaddr F.ioffset l + 4 ≤ 2 ^ 64)
    (hdata : ∀ l < 32, (bmask st.slot.wave F.rsrc F.vaddr F.ioffset).getLsbD l = true → ∀ x,
      baddr st.slot.wave F.rsrc F.vaddr F.ioffset l ≤ x →
      x < baddr st.slot.wave F.rsrc F.vaddr F.ioffset l + 4 → DataOk st.cu.mem.vm.layout .read x)
    (hs : Scripted st.cu.mem.vm) (hvm : st.slot.wave.wait.vmcnt.toNat < 63) :
    ∃ u, (mmachine cfg Table.forms5 inp).step b () st = .next u ∧
      u.slot.wave = issuePost st.slot.wave
        (bloadW st.cu.mem.vm.mem.get st.slot.wave F.vdata F.vaddr F.rsrc F.ioffset) n ∧
      u.cu.cursor = st.cu.cursor ∧ Idle u ∧ Loaded b code u ∧
      u.cu.mem.vm.mem = st.cu.mem.vm.mem ∧
      u.cu.mem.vm.layout = st.cu.mem.vm.layout ∧ Scripted u.cu.mem.vm ∧
      LogExt st.cu.mem.vm u.cu.mem.vm
        (Verify.AccessLog.laneKeys st.cu.mem.vm.layout.pageBytes .read
          (bmask st.slot.wave F.rsrc F.vaddr F.ioffset)
          (baddr st.slot.wave F.rsrc F.vaddr F.ioffset) 4) := by
  obtain ⟨d, name, vt, hd, hsz, hmc, hform, hmeta, hva, htok, hF⟩ := hS.spec
  have hpg : 0 < st.cu.mem.vm.layout.pageBytes := hl.lines.1
  have hq := bloadReqL_of st.slot.wave hS.fields hW hS.clt
  have hbody : (ExceptT.run (Mem.Cdna5.Vbuffer.load 4 1 id cfg (Step.Cdna5.instOfDecoded d))).run
      (readLoc st.slot.wave) =
      .ok { result := { writes := [] }
            req := some (.global (bloadQ F st.slot.wave)) } := by
    rw [← hF]
    exact bload_body st.slot.wave _ (hF ▸ hS.fields) hm (hF ▸ hW.ty)
  have hFw : ∀ l < 32, (if bvalid st.slot.wave F.rsrc F.vaddr F.ioffset l then
      wordOf st.cu.mem.vm.mem.get (baddr st.slot.wave F.rsrc F.vaddr F.ioffset l) else 0) =
      if (bmask st.slot.wave F.rsrc F.vaddr F.ioffset).getLsbD l then
        wordOf st.cu.mem.vm.mem.get (baddr st.slot.wave F.rsrc F.vaddr F.ioffset l) else 0 := by
    intro l hl
    simp only [bmask_getLsbD, hl, decide_true, Bool.true_and]
  have key : ∀ w ic vm, fetch st.cu.icache st.cu.mem.vm st.slot.wave.pc.toNat = .ok (w, ic, vm) →
      Decode.Cdna5.decodeWindow Decode.Cdna5.gfx1250Features w = .ok (d, n) →
      vm.layout = st.cu.mem.vm.layout → vm.mem = st.cu.mem.vm.mem →
      vm.script = st.cu.mem.vm.script →
      ∃ dn, Machine.Cdna5.memIssueAll cfg Table.forms5 w st.slot.wave { st.cu.mem with vm } =
        .ok (.done dn) ∧ dn.fx.cancelled = false ∧
        dn.post = issuePost st.slot.wave
          (bloadW st.cu.mem.vm.mem.get st.slot.wave F.vdata F.vaddr F.rsrc F.ioffset) n ∧
        dn.mem.vm.mem = st.cu.mem.vm.mem ∧
        dn.mem.vm.layout = st.cu.mem.vm.layout ∧ Scripted dn.mem.vm ∧
        LogExt vm dn.mem.vm (Verify.AccessLog.laneKeys st.cu.mem.vm.layout.pageBytes .read
          (bmask st.slot.wave F.rsrc F.vaddr F.ioffset)
          (baddr st.slot.wave F.rsrc F.vaddr F.ioffset) 4) := by
    intro w ic vm hf hdw hvl hvm' hvs'
    have hs' : Scripted vm := fun j => by
      show vm.script j = _
      rw [hvs']; exact hs j
    have hbl : (ExceptT.run (Mem.Cdna5.Vbuffer.load 4 1 id cfg (Step.Cdna5.instOfDecoded d))).run
        (readLoc (Mem.Cdna5.lockedPre st.slot.wave)) =
        .ok { result := { writes := [] }
              req := some (.global (bloadQ F st.slot.wave)) } := by
      rw [readLoc_lockedPre]; exact hbody
    have ht : Machine.Cdna5.handsOverTensor cfg Table.forms5 w st.slot.wave = false :=
      handsOverTensor_memForm hdw hform hbl (fun _ h => by cases h)
    rw [Verify.MachineCdna5Mem.memIssueAll_of_not_tensor _ ht]
    obtain ⟨dn, h1, h2, h3, h4, h5, h6, h7⟩ := memIssue_bload (m := { st.cu.mem with vm })
      hdw hsz hform hmeta hva htok hbody hq hasc hS.ownD hS.dlt htop
      (fun l h1 h2 x h3 h4 => by
        show DataOk vm.layout .read x; rw [hvl]; exact hdata l h1 h2 x h3 h4) hs'
      (by show 0 < vm.layout.pageBytes; rw [hvl]; exact hpg) hvm
      (fun l => if bvalid st.slot.wave F.rsrc F.vaddr F.ioffset l then
        wordOf st.cu.mem.vm.mem.get (baddr st.slot.wave F.rsrc F.vaddr F.ioffset l) else 0)
      (fun l hl => by
        show _ = if _ then wordOf vm.mem.get _ else _
        rw [hvm', hFw l hl])
    refine ⟨dn, h1, h2, ?_, ?_, ?_, h6, ?_⟩
    · rw [h3]; rfl
    · rw [h4]; exact hvm'
    · rw [h5]; exact hvl
    · have e : vm.layout.pageBytes = st.cu.mem.vm.layout.pageBytes := by rw [hvl]
      rw [Verify.AccessLog.laneOrderedRuns_laneArr (by decide) hq.addr] at h7
      exact e ▸ h7
  obtain ⟨w, ic, vm, hf, hdw, hvl, hvm', hvs'⟩ := fetch_decode hl hS.lt hpc hd
  obtain ⟨dn, h1, h2, h3, h4, h5, h6, h7⟩ := key w ic vm hf hdw hvl hvm' hvs'
  have hfl : LogExt st.cu.mem.vm vm [] :=
    Verify.AccessLog.fetch_lines_log hl.fit hl.lines hS.lt (by rw [← hpc]; exact hf)
  have hpw : Auto.PlainW
      (bloadW st.cu.mem.vm.mem.get st.slot.wave F.vdata F.vaddr F.rsrc F.ioffset) :=
    Auto.plainW_vWrites_range hS.dlt _ _
  have hiss' : RjIsa.Step.issuable dn.post = true := by
    rw [h3, issuable_issuePost n (Auto.status_applyWrites hpw _ (.inl rfl))
      (Auto.status_applyWrites hpw _ (.inr (.inl rfl)))
      (Auto.status_applyWrites hpw _ (.inr (.inr rfl)))]
    exact hiss
  have hcode : ∀ j (h : j < code.size),
      MachineLift.wordAt dn.mem.vm.mem (b.toNat + 4 * j) = code[j] := by
    intro j hj
    rw [h4]; exact hl.words j hj
  obtain ⟨u, u1, u2, u3, u4, u5, u6⟩ := machine_step_mem (inp := inp) b hiss hrel hidle hl hS.lt
    hpc hd hmc (fun w' ic' vm' hf' hdw' hvl' hvm'' hvs'' => by
      rw [hf] at hf'
      cases hf'
      exact h1) h2 hiss'
    (by rw [h3, issuePost_sleep]; exact hidle.sleep)
    (by rw [h3, issuePost_trap]; exact hidle.pend)
    h5 hcode
  refine ⟨u, u1, by rw [u2, h3], u4, u5, u6, ?_, ?_, ?_, ?_⟩
  · rw [u3, h4]
  · rw [u3, h5]
  · rw [u3]; exact h6
  · rw [u3]; exact hfl.trans h7

/-- `buffer_load_b32 v[D], v[V], s[R:R+3], null offen offset:c` decoded at word `k` of `code`
(`n` words): `LoadOkB` with the destination `D`, the VGPR offset `V`, the V# SGPR `R` and the
immediate offset `c`. -/
def BLoadAt (b : BitVec 64) (code : Array (BitVec 32)) (k n D V R c : Nat) : Prop :=
  ∃ F, LoadOkB b code k n F ∧ F.vdata = D ∧ F.vaddr = V ∧ F.rsrc = R ∧ F.ioffset = c

/-- **A buffer load** `buffer_load_b32 v[D], v[V], s[R:R+3], null offen offset:c`, in the form a
proof closes by evaluation (`hF`: the fields of `FieldsOk`, each by `decide` or `rfl`). -/
theorem bloadAt_of {b : BitVec 64} {code : Array (BitVec 32)} {k n D V R c : Nat}
    {d : Decode.Cdna5.DecodedInst} {name : String}
    (hk : k < code.size)
    (hd : Decode.Cdna5.decodeWindow Decode.Cdna5.gfx1250Features (code.extract k code.size) =
      .ok (d, n))
    (hsz : d.words.size = n) (hm : Machine.Cdna5.isMemClass d.cls = true)
    (hform : Table.forms5 d.cls = some (Mem.Cdna5.memForm name (Mem.Cdna5.Vbuffer.load 4 1 id)))
    (hmeta : (Mem.Cdna5.Issue.metaOf (Step.Cdna5.instOfDecoded d)).map
      (fun v => (v.addressing, v.info.tokens)) = some (.buffer, [.loadcnt]))
    (hF : FieldsOk (Mem.Cdna5.Vbuffer.Fields.ofInst (Step.Cdna5.instOfDecoded d)))
    (hoD : ownsVgpr cfg (Mem.Cdna5.Vbuffer.Fields.ofInst (Step.Cdna5.instOfDecoded d)).vdata 1 =
      true)
    (hD : (Mem.Cdna5.Vbuffer.Fields.ofInst (Step.Cdna5.instOfDecoded d)).vdata = D)
    (hD' : D < 1024)
    (hV : (Mem.Cdna5.Vbuffer.Fields.ofInst (Step.Cdna5.instOfDecoded d)).vaddr = V)
    (hR : (Mem.Cdna5.Vbuffer.Fields.ofInst (Step.Cdna5.instOfDecoded d)).rsrc = R)
    (hc : (Mem.Cdna5.Vbuffer.Fields.ofInst (Step.Cdna5.instOfDecoded d)).ioffset = c)
    (hc' : c < 2 ^ 23) :
    BLoadAt b code k n D V R c := by
  obtain ⟨vt, hvt, hva, htk⟩ : ∃ vt, Mem.Cdna5.Issue.metaOf (Step.Cdna5.instOfDecoded d) = some vt ∧
      vt.addressing = .buffer ∧ vt.info.tokens = [.loadcnt] := by
    revert hmeta
    cases Mem.Cdna5.Issue.metaOf (Step.Cdna5.instOfDecoded d) with
    | none => intro h; cases h
    | some vt =>
      intro h
      have h' := Option.some.inj h
      exact ⟨vt, rfl, congrArg Prod.fst h', congrArg Prod.snd h'⟩
  exact ⟨_, ⟨hk, ⟨d, name, vt, hd, hsz, hm, hform, hvt, hva, htk, rfl⟩, hF, hoD,
    by rw [hD]; exact hD', by rw [hc]; exact hc'⟩, hD, hV, hR, hc⟩

/-! ## One step of the run invariant -/

section
open RjIsa.Logic.Examples.Cdna5 (execOf)

/-- **A buffer load keeps the run invariant**: the wave is the plain issue of the writes
`bloadW M s D V R c` (each lane of `v[D]` gets the dword of the bytes `M` at its address when in
range, 0 otherwise), the bytes stay. -/
theorem minv_bload_log (hrel : ∀ k, inp.releases k = []) {b : BitVec 64}
    {code : Array (BitVec 32)} {w0 : WaitCounters} {L : Layout} {st : Isa.cdna5.State cfg}
    {s : WaveState cfg} {M : Bytes} {k n D V R c : Nat}
    (hroom : w0.vmcnt.toNat < 63) (hS : BLoadAt b code k n D V R c)
    (hex : execOf s = 0xFFFFFFFF#64)
    (hty : (bres s R).type = 0) (hsw : (bres s R).swizzle = false)
    (hoob : (bres s R).oobSelect = false)
    (hc : LaneAsc (bmask s R V c) (baddr s R V c) 4)
    (ha : ∀ l < 32, bvalid s R V c l = true →
      AccessOk L ⟨.read, BitVec.ofNat 64 (baddr s R V c l), 4⟩)
    (hJ : MInv inp b code w0 L st s M) (hpc : s.pc = b + BitVec.ofNat 64 (4 * k)) :
    ∃ u, (mmachine cfg Table.forms5 inp).step b () st = .next u ∧
      MInv inp b code w0 L u (issuePost s (bloadW M s D V R c) n) M ∧
      LogExt st.cu.mem.vm u.cu.mem.vm
        (Verify.AccessLog.laneKeys L.pageBytes .read (bmask s R V c) (baddr s R V c) 4) := by
  obtain ⟨F, hS, hFD, hFV, hFR, hFc⟩ := hS
  have hfit : b.toNat + 4 * code.size + 16 ≤ 2 ^ 64 := hJ.loaded.fit
  have hpc' : st.slot.wave.pc.toNat = b.toNat + 4 * k := by
    rw [← MachineLift.withClocks_pc (inp := inp) st.cu.cursor, hJ.wave, hpc,
      pc_toNat hfit (Nat.le_of_lt hS.lt)]
  have hw : st.slot.wave.wait = w0 := by rw [← hJ.wait, ← hJ.wave]; rfl
  have hrc : ∀ x, st.slot.wave.readCell x = s.readCell x := fun x => by
    rw [← hJ.wave, readCell_withClocks]
  have hex' : st.slot.wave.execMask = execOf s := by
    rw [show execOf s = s.execMask from Vint.execMaskP_readLoc s, ← hJ.wave]; rfl
  have hres : bres st.slot.wave F.rsrc = bres s R := by simp only [bres, hrc, hFR]
  have hv : bvalid st.slot.wave F.rsrc F.vaddr F.ioffset = bvalid s R V c := by
    funext l; simp only [bvalid, hres, hrc, hFV, hFc]
  have hadr : baddr st.slot.wave F.rsrc F.vaddr F.ioffset = baddr s R V c := by
    funext l; simp only [baddr, hres, hrc, hFV, hFc]
  have hmk : bmask st.slot.wave F.rsrc F.vaddr F.ioffset = bmask s R V c := by
    unfold bmask; rw [hv]
  have hm : st.slot.wave.vgprMsbMode = 0 := by
    have := hJ.ready.bank
    rw [← hJ.wave] at this
    exact this
  have hW : WaveOk st.slot.wave F.rsrc :=
    ⟨by rw [hex', hex], by rw [hres]; exact hty, by rw [hres]; exact hsw, by rw [hres]; exact hoob⟩
  have hin : ∀ l < 32, (bmask s R V c).getLsbD l = true → bvalid s R V c l = true := by
    intro l hl h
    rw [bmask_getLsbD] at h
    simp only [Bool.and_eq_true] at h
    exact h.2
  obtain ⟨u, h1, h2, h3, h4, h5, h6, h7, h8, hlg⟩ := machine_step_bload (inp := inp) b
    (by rw [← MachineLift.issuable_withClocks (inp := inp) st.cu.cursor, hJ.wave];
        exact hJ.ready.iss)
    (hrel _) hJ.idle hJ.loaded hS hpc' hm hW (by rw [hmk, hadr]; exact hc)
    (fun l hl he => by
      rw [hmk] at he
      rw [hadr]
      have := (ha l hl (hin l hl he)).1
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (baddr_lt s R V c l)] at this
      exact this)
    (fun l hl he x h1 h2 => by
      rw [hJ.layout]
      rw [hmk] at he
      rw [hadr] at h1 h2
      have := (ha l hl (hin l hl he)).2 (x - baddr s R V c l) (show _ < 4 by omega)
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (baddr_lt s R V c l)] at this
      rwa [show baddr s R V c l + (x - baddr s R V c l) = x by omega] at this)
    hJ.script (by rw [hw]; exact hroom)
  have hbw : bloadW M st.slot.wave F.vdata F.vaddr F.rsrc F.ioffset = bloadW M s D V R c := by
    unfold bloadW; rw [hv, hadr, hFD]
  have hpw : Auto.PlainW (bloadW M s D V R c) :=
    Auto.plainW_vWrites_range (by rw [← hFD]; exact hS.dlt) _ _
  have hpost : withClocks inp u.cu.cursor u.slot.wave = issuePost s (bloadW M s D V R c) n := by
    rw [h2, h3, issuePost_withClocks, hJ.wave, hJ.mem, hbw]
  exact ⟨u, h1, ⟨hpost, by rw [h6]; exact hJ.mem,
    RjIsa.Logic.Cdna5.Auto.ready_post' n hJ.ready hpw,
    by rw [RjIsa.Logic.Cdna5.Auto.wait_issuePost]; exact hJ.wait, h4, h5, h8,
    by rw [h7]; exact hJ.layout⟩, by rw [hJ.layout, hmk, hadr] at hlg; exact hlg⟩

/-- `minv_bload_log` without the log. -/
theorem minv_bload (hrel : ∀ k, inp.releases k = []) {b : BitVec 64}
    {code : Array (BitVec 32)} {w0 : WaitCounters} {L : Layout} {st : Isa.cdna5.State cfg}
    {s : WaveState cfg} {M : Bytes} {k n D V R c : Nat}
    (hroom : w0.vmcnt.toNat < 63) (hS : BLoadAt b code k n D V R c)
    (hex : execOf s = 0xFFFFFFFF#64)
    (hty : (bres s R).type = 0) (hsw : (bres s R).swizzle = false)
    (hoob : (bres s R).oobSelect = false)
    (hc : LaneAsc (bmask s R V c) (baddr s R V c) 4)
    (ha : ∀ l < 32, bvalid s R V c l = true →
      AccessOk L ⟨.read, BitVec.ofNat 64 (baddr s R V c l), 4⟩)
    (hJ : MInv inp b code w0 L st s M) (hpc : s.pc = b + BitVec.ofNat 64 (4 * k)) :
    ∃ u, (mmachine cfg Table.forms5 inp).step b () st = .next u ∧
      MInv inp b code w0 L u (issuePost s (bloadW M s D V R c) n) M := by
  obtain ⟨u, h1, h2, -⟩ := minv_bload_log hrel hroom hS hex hty hsw hoob hc ha hJ hpc
  exact ⟨u, h1, h2⟩

end

/-! ## The loaded values -/

/-- The value of `v[D]` lane `l` after the writes of a buffer load. -/
theorem cellAfter_bloadW (M : Nat → BitVec 8) (s : WaveState cfg) {D V R c l : Nat}
    (hD : D < 1024) (hl : l < 32) (v : BitVec 32) :
    Auto.cellAfter (.vgpr D l) (bloadW M s D V R c) v =
      if bvalid s R V c l then wordOf M (baddr s R V c l) else 0 := by
  unfold bloadW
  rw [Auto.cellAfter_vWrites_range _ _ _ _ _ hD, ite_eq_left ⟨rfl, hl, getLsbD_exec32 hl⟩]

/-- **The value of `v[D]` lane `l` after a buffer load's issue**: the dword at the lane's address
when in range, 0 otherwise. -/
theorem readCell_issuePost_bloadW (M : Nat → BitVec 8) (s : WaveState cfg) (n : Nat)
    {D V R c l : Nat} (hD : D < 1024) (hl : l < 32) :
    (issuePost s (bloadW M s D V R c) n).readCell (.vgpr D l) =
      if bvalid s R V c l then wordOf M (baddr s R V c l) else 0 := by
  rw [Auto.readCell_issuePost_eq s _ n (by simp) (by simp), cellAfter_bloadW M s hD hl]

/-! ## The store: the body -/

theorem bQ_execMask (F : Mem.Cdna5.Vbuffer.Fields) (s : WaveState cfg) (d : Mem.Cdna5.VectorReq) :
    (bQ F s d).execMask = d.execMask := by
  unfold bQ
  simp only [Mem.Cdna5.Vbuffer.addresses]
  repeat' split
  all_goals rfl

/-- The request of `buffer_store_b32` (`Vbuffer.store 4 1`): the address phase, then the payload
of `v[vdata]` on the EXEC lanes. -/
def bstoreQ (F : Mem.Cdna5.Vbuffer.Fields) (s : WaveState cfg) : Mem.Cdna5.VectorReq :=
  { bQ F s (bReq0 s (Mem.Cdna5.Vbuffer.req F 4 1 false .storecnt)) with
    storeData := (dsPayloadP cfg (Mem.Cdna5.Vds.regs F.vdata 1) s.execMask).run (readLoc s) }

set_option maxHeartbeats 1000000 in
theorem bstore_body (s : WaveState cfg) (i : Cdna5.Inst)
    (hF : FieldsOk (Mem.Cdna5.Vbuffer.Fields.ofInst i)) (hm : s.vgprMsbMode = 0)
    (hty : (bres s (Mem.Cdna5.Vbuffer.Fields.ofInst i).rsrc).type = 0) :
    (ExceptT.run (Mem.Cdna5.Vbuffer.store 4 1 cfg i)).run (readLoc s) =
      .ok { result := { writes := [] },
            req := some (.global (bstoreQ (Mem.Cdna5.Vbuffer.Fields.ofInst i) s)) } := by
  have hc := calculateP_run s hF hm hty
  simp only [Mem.Cdna5.Vbuffer.store, liftRd, ExceptT.run_bind, ExceptT.run_lift, Rd.run_bind,
    Rd.run_map, vgprBaseP_run s hm, ExceptT.run_pure, hc]
  simp [Mem.Cdna5.Vbuffer.finish, Mem.Cdna5.unimplementedIf, bstoreQ, bQ_execMask, bReq0]

theorem run_mapM_one {α : Type} (g : Loc → BitVec 64) (f : Nat → Rd α) (a : Nat) :
    (List.mapM f [a]).run g = [(f a).run g] := by
  simp [List.mapM, List.mapM.loop, Rd.run_bind]

theorem dsPayloadP_run (s : WaveState cfg) (R : Nat) (E : BitVec 64) :
    (dsPayloadP cfg (Mem.Cdna5.Vds.regs R 1) E).run (readLoc s) =
      laneMajorBytes 32 1 E fun r l =>
        ([(dsCuLanesP cfg R).run (readLoc s)].getD r fun _ => 0) l := by
  simp only [dsPayloadP, Mem.Cdna5.Vds.regs, List.range_one, List.map_cons, List.map_nil,
    Rd.run_bind, Rd.run_pure', Nat.add_zero, run_mapM_one, List.length_cons, List.length_nil]
  rfl

theorem dsPayloadP_getD (s : WaveState cfg) {R : Nat} (E : BitVec 64)
    (ho : ownsVgpr cfg R 1 = true) {l j : Nat} (hl : l < 32) (hE : E.getLsbD l = true)
    (hj : j < 4) :
    ((dsPayloadP cfg (Mem.Cdna5.Vds.regs R 1) E).run (readLoc s)).getD (l * 4 + j) 0 =
      laneByte s R l j := by
  rw [dsPayloadP_run, show l * 4 + j = l * (4 * 1) + j by omega,
    laneMajorBytes_getD32 _ _ _ hl (by omega), ite_eq_left hE]
  have e2 : j / 4 = 0 := by omega
  rw [e2]
  simp only [List.getD_cons_zero]
  have e3 : (dsCuLanesP cfg R).run (readLoc s) =
      (readVgprLanesP R (List.range (cfg).lanes)).run (readLoc s) := by
    simp only [dsCuLanesP, ho, ↓reduceIte]
  rw [e3, Verify.MachineMem.readVgprLanesP_run,
    ite_eq_left (show l ∈ List.range (cfg).lanes from List.mem_range.2 hl), laneByte, e2,
    Nat.add_zero]

theorem size_dsPayloadP (s : WaveState cfg) (R : Nat) (E : BitVec 64) :
    ((dsPayloadP cfg (Mem.Cdna5.Vds.regs R 1) E).run (readLoc s)).size = 128 := by
  rw [dsPayloadP_run, size_laneMajorBytes32]

/-! ## The store: the request and the transfers -/

/-- The request of a buffer store of `n` dwords on the lanes in range `E`, lane `l` at `a l`,
lane `l`'s byte `j` being `byte l j`: the global store request of `GStoreReqL` with one element
mask, `E`. -/
structure BStoreReqL (q : Mem.Cdna5.VectorReq) (E : BitVec 64) (a : Nat → Nat) (n : Nat)
    (byte : Nat → Nat → BitVec 8) : Prop where
  lanes : q.laneMask = E
  wf : q.wfSize = 32
  stride : q.numElems * q.elemSize = 4 * n
  pos : 0 < n
  addr : ∀ l ∈ Lanes.lanesOf E.toNat 32, Lanes.addr q.addrs l = a l
  data : ∀ l ∈ Lanes.lanesOf E.toNat 32, ∀ j < 4 * n,
    q.storeData.getD (l * (4 * n) + j) 0 = byte l j
  size : q.storeData.size = 32 * (4 * n)
  isLoad : q.isLoad = false
  atomic : q.atomicOp = .none
  scratch : q.requiresScratchBacking = false
  swizzle : q.scratchSwizzle = false
  elems : q.elementLaneMasks = #[E]
  transpose : q.transpose = 0
  ldsDst : q.ldsDst = false
  ds2 : q.ds2Active = false
  ldsSrc : q.ldsSrc = false
  cluster : q.clusterMulticast = false
  block : q.isBlockTransfer = false

/-- **The request of `buffer_store_b32`** on the fast path, under VGPR-MSB mode 0: the lanes of
`bmask` store the bytes of `v[vdata]` at `baddr`. -/
theorem bstoreReqL_of (s : WaveState cfg) {F : Mem.Cdna5.Vbuffer.Fields} (hF : FieldsOk F)
    (hW : WaveOk s F.rsrc) (hc : F.ioffset < 2 ^ 23) (hoS : ownsVgpr cfg F.vdata 1 = true) :
    BStoreReqL (bstoreQ F s) (bmask s F.rsrc F.vaddr F.ioffset)
      (baddr s F.rsrc F.vaddr F.ioffset) 1 (laneByte s F.vdata) := by
  unfold bstoreQ
  rw [bQ_fast s hF hW hc _ rfl rfl]
  refine ⟨rfl, rfl, rfl, by decide, addr_bfast rfl, ?_, size_dsPayloadP s _ _, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  intro l hl j hj
  obtain ⟨hl1, -⟩ := mem_lanesOf_bmask.1 hl
  exact dsPayloadP_getD s _ hoS hl1 (by rw [hW.exec]; exact getLsbD_exec32 hl1) hj

/-- The request list of a buffer store whose lanes in range ascend: one request per lane-ordered
run. -/
theorem reqsOf_bstore {q : Mem.Cdna5.VectorReq} {E : BitVec 64} {a : Nat → Nat} {n : Nat}
    {byte : Nat → Nat → BitVec 8} (h : BStoreReqL q E a n byte) (hasc : LaneAsc E a (4 * n))
    (htop : ∀ l < 32, E.getLsbD l = true → a l + 4 * n ≤ 2 ^ 64) :
    Verify.MachineMem.reqsOf q.toVectorReq E =
      { requests := ((Lanes.laneOrderedRuns q.toVectorReq.addrs E.toNat 32 (4 * n)).map
          (runReq (4 * n))).toArray } := by
  have hS : 0 < 4 * n := by have := h.pos; omega
  have hlane : ∀ l < 32, E.toNat.testBit l = true →
      Lanes.addr q.toVectorReq.addrs l = a l := fun l h1 h2 => h.addr l (mem_lanesOf.2 ⟨h1, h2⟩)
  unfold Verify.MachineMem.reqsOf
  by_cases hE : (E != 0) = true
  · rw [ite_eq_left hE]
    unfold appendRequests
    have hel : q.toVectorReq.elementLaneMasks = #[E] := h.elems
    have hall : (#[E].all fun x => x == E) = true := by simp
    simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, hel, hall, Bool.not_true,
      Bool.and_false]
    have hst : q.toVectorReq.numElems * q.toVectorReq.elemSize = 4 * n := h.stride
    have hwf : q.toVectorReq.wfSize = 32 := h.wf
    rw [hst, hwf, coalescedRuns_asc hS
      (fun p l hpl hl hp hlb => by
        have hp32 : p < 32 := by omega
        rw [hlane p hp32 hp, hlane l hl hlb]
        exact hasc p l hpl hl (by rw [← BitVec.testBit_toNat]; exact hp)
          (by rw [← BitVec.testBit_toNat]; exact hlb))
      (fun l hl hlb => by
        rw [hlane l hl hlb]; exact htop l hl (by rw [← BitVec.testBit_toNat]; exact hlb))]
    rw [foldl_add_req (runReq (4 * n)) (fun p r hr => by simp only [hr, ↓reduceIte]; rfl)
      (fun r hr => ((laneOrderedRuns_runs _ _ _ hS).1 r hr).1)]
    show ({ requests := #[] ++ _ } : Progress) = _
    rw [Array.empty_append]
  · have hz : E = 0 := by simpa using hE
    rw [ite_eq_right hE, hz]
    have : Lanes.lanesOf (0 : BitVec 64).toNat 32 = [] := lanesOf_nil_of_mod (by simp)
    unfold Lanes.laneOrderedRuns
    rw [this]
    rfl

/-- The transfers of a buffer store whose lanes in range ascend complete and write
`lstoreMem`. -/
theorem texelAccess_bstore {c : WaveConfig} (s : WaveState c) {q : Mem.Cdna5.VectorReq}
    {E : BitVec 64} {a : Nat → Nat} {n : Nat} {byte : Nat → Nat → BitVec 8}
    (h : BStoreReqL q E a n byte) (hasc : LaneAsc E a (4 * n)) (pc : BitVec 64) (m : MemSys)
    (htop : ∀ l < 32, E.getLsbD l = true → a l + 4 * n ≤ 2 ^ 64)
    (hdata : ∀ l < 32, E.getLsbD l = true → ∀ x, a l ≤ x → x < a l + 4 * n →
      DataOk m.vm.layout .write x)
    (hs : Scripted m.vm) (hp : 0 < m.vm.layout.pageBytes) :
    ∃ st' m', texelAccess s ({ req := q.toVectorReq, pipe := .global, issuePc := pc } : VState) m E =
      (.complete, none, st', m') ∧ st'.req = q.toVectorReq ∧
      m'.vm.mem.get = lstoreMem m.vm.mem.get E a (4 * n) byte ∧
      m'.vm.layout = m.vm.layout ∧ Scripted m'.vm ∧ m'.lds = m.lds ∧
      LogExt m.vm m'.vm ((Lanes.laneOrderedRuns q.toVectorReq.addrs E.toNat 32 (4 * n)).flatMap
        fun r => transferKeys m.vm.layout.pageBytes .write r.address r.size) := by
  have hS : 0 < 4 * n := by have := h.pos; omega
  rw [Verify.MachineMem.texelAccess_store_eq s _ m E h.scratch h.swizzle h.atomic h.isLoad rfl,
    reqsOf_bstore h hasc htop]
  obtain ⟨hR, hflat⟩ := laneOrderedRuns_runs q.toVectorReq.addrs E.toNat 32 hS
  generalize Lanes.laneOrderedRuns q.toVectorReq.addrs E.toNat 32 (4 * n) = R at hR hflat
  have hlane : ∀ r ∈ R, ∀ i < r.size / (4 * n), r.firstLane + i ∈ Lanes.lanesOf E.toNat 32 := by
    intro r hr i hi
    rw [← hflat]
    exact List.mem_flatMap.2 ⟨r, hr, by simp [runLanes]; omega⟩
  have hE : ∀ l ∈ Lanes.lanesOf E.toNat 32, l < 32 ∧ E.getLsbD l = true := by
    intro l hl
    obtain ⟨h1, h2⟩ := mem_lanesOf.1 hl
    exact ⟨h1, by rw [← BitVec.testBit_toNat]; exact h2⟩
  have hsz : q.toVectorReq.storeData.size = 32 * (4 * n) := h.size
  have hW : ∀ r ∈ (R.map (runReq (4 * n))).toArray.toList.drop 0,
      WReqOk m.vm.layout q.toVectorReq.storeData.size r := fun r hr => by
      simp only [List.drop_zero, List.mem_map] at hr
      obtain ⟨r0, hr0, rfl⟩ := hr
      obtain ⟨-, k, hk, hsize, ha⟩ := hR r0 hr0
      have hdiv : r0.size / (4 * n) = k := by rw [hsize, Nat.mul_div_cancel _ hS]
      have hin : ∀ i < k, r0.firstLane + i ∈ Lanes.lanesOf E.toNat 32 :=
        fun i hi => hlane r0 hr0 i (by omega)
      have haddr : ∀ i < k, a (r0.firstLane + i) = r0.address + i * (4 * n) := fun i hi => by
        rw [← h.addr _ (hin i hi)]; exact ha i hi
      obtain ⟨hl32, hlE⟩ := hE _ (hin (k - 1) (by omega))
      have htk := htop _ hl32 hlE
      rw [haddr (k - 1) (by omega)] at htk
      have e1 : (k - 1) * (4 * n) + 4 * n = k * (4 * n) := by
        obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
        rw [Nat.add_sub_cancel]
        exact (Nat.succ_mul k' (4 * n)).symm
      refine ⟨rfl, ?_, ?_, fun x h1 h2 => ?_⟩
      · show r0.firstLane * (4 * n) + r0.size ≤ q.toVectorReq.storeData.size
        rw [hsz, hsize, ← Nat.add_mul]
        exact Nat.mul_le_mul_right _ (by omega)
      · show r0.address + r0.size ≤ 2 ^ 64
        rw [hsize]; omega
      · simp only [runReq] at h1 h2
        rw [hsize] at h2
        have hd := Nat.div_add_mod (x - r0.address) (4 * n)
        have hm := Nat.mod_lt (x - r0.address) hS
        generalize (x - r0.address) / (4 * n) = i at hd
        have hik : i < k := by
          refine Nat.lt_of_not_le fun hki => ?_
          have := Nat.mul_le_mul_right (4 * n) hki
          rw [Nat.mul_comm (4 * n) i] at hd
          omega
        obtain ⟨hl1, hl2⟩ := hE _ (hin i hik)
        refine hdata _ hl1 hl2 x ?_ ?_ <;> rw [haddr i hik] <;> rw [Nat.mul_comm (4 * n) i] at hd <;>
          omega
  obtain ⟨t1, t0, t2, t3, t4, t5⟩ := transferRequests_writes m.vm.layout hp
    ((R.map (runReq (4 * n))).toArray.size + 1)
    { req := q.toVectorReq, pipe := .global, issuePc := pc,
      progress := { requests := (R.map (runReq (4 * n))).toArray } }
    m hW rfl h.isLoad (by simp) rfl hs
  obtain ⟨-, lg, -, -⟩ := Verify.AccessLog.transferRequests_log m.vm.layout hp .write
    ((R.map (runReq (4 * n))).toArray.size + 1)
    { req := q.toVectorReq, pipe := .global, issuePc := pc,
      progress := { requests := (R.map (runReq (4 * n))).toArray } }
    m (fun r hr => have w := hW r hr; ⟨w.plain, w.top, fun _ => w.fits, w.data⟩)
    (by rw [show q.toVectorReq.isLoad = false from h.isLoad]; rfl) rfl (by simp) rfl hs
  refine ⟨_, _, Prod.ext t1 (Prod.ext rfl rfl), t0, ?_, t3, t4, t5,
    lg.keys (by simp [List.flatMap_map, runReq])⟩
  rw [t2]
  simp only [List.drop_zero]
  rw [foldl_writeReq_runs hS _ R _ hR, hflat]
  unfold lstoreMem
  refine foldl_laneWrite_congr _ _ fun l hl => ⟨h.addr l hl, fun j hj => ?_⟩
  exact h.data l hl j hj

/-- The gfx1250 initiation of a buffer store whose lanes in range ascend: its transfers. -/
theorem initiate5_bstore (s : WaveState cfg) {q : Mem.Cdna5.VectorReq} {E : BitVec 64}
    {a : Nat → Nat} {n : Nat} {byte : Nat → Nat → BitVec 8} (h : BStoreReqL q E a n byte)
    (hasc : LaneAsc E a (4 * n)) (pc : BitVec 64) (m : MemSys)
    (htop : ∀ l < 32, E.getLsbD l = true → a l + 4 * n ≤ 2 ^ 64)
    (hdata : ∀ l < 32, E.getLsbD l = true → ∀ x, a l ≤ x → x < a l + 4 * n →
      DataOk m.vm.layout .write x)
    (hs : Scripted m.vm) (hp : 0 < m.vm.layout.pageBytes) :
    ∃ st' m', Mem.Cdna5.Pipe.initiate s
        { p := .vector { req := q.toVectorReq, pipe := .global, issuePc := pc } } m =
      (.complete, none, { p := .vector st', privateMemviol := false }, m') ∧
      st'.req = q.toVectorReq ∧
      m'.vm.mem.get = lstoreMem m.vm.mem.get E a (4 * n) byte ∧
      m'.vm.layout = m.vm.layout ∧ Scripted m'.vm ∧ m'.lds = m.lds ∧
      LogExt m.vm m'.vm ((Lanes.laneOrderedRuns q.toVectorReq.addrs E.toNat 32 (4 * n)).flatMap
        fun r => transferKeys m.vm.layout.pageBytes .write r.address r.size) := by
  obtain ⟨st', m', e, r1, r2, r3, r4, r5, r6⟩ := texelAccess_bstore s h hasc pc m htop hdata hs hp
  refine ⟨st', m', ?_, r1, r2, r3, r4, r5, r6⟩
  have hl : q.toVectorReq.laneMask = E := h.lanes
  have hat : Mem.rejectsAtomic q.toVectorReq false = false := by
    simp [Mem.rejectsAtomic, h.atomic]
  have hpa : Mem.rejectsPrivateAtomic q.toVectorReq E = false := by
    simp [Mem.rejectsPrivateAtomic, h.scratch]
  have hpl : (Pipeline.global == Pipeline.local) = false := rfl
  unfold Mem.Cdna5.Pipe.initiate Mem.Cdna5.Pipe.initiateGlobal
  simp only [hl, hat, hpa, hpl, Bool.false_eq_true, ↓reduceIte, Verify.MachineMem.zero_and64,
    Verify.MachineMem.and_not_zero64, Verify.MachineMem.zero_bne64, e,
    Verify.MachineMem.zero_beq64, Bool.or_true]

theorem memIssue_bstore {w : Array (BitVec 32)} {d : Decode.Cdna5.DecodedInst} {k : Nat}
    {name : String} {bf : Mem.Cdna5.MemFn} {vt : Variant} {q : Mem.Cdna5.VectorReq}
    {E : BitVec 64} {a : Nat → Nat} {n : Nat} {byte : Nat → Nat → BitVec 8} {s : WaveState cfg}
    {m : MemSys}
    (hd : Decode.Cdna5.decodeWindow Decode.Cdna5.gfx1250Features w = .ok (d, k))
    (hsz : d.words.size = k)
    (hform : Table.forms5 d.cls = some (Mem.Cdna5.memForm name bf))
    (hmeta : Mem.Cdna5.Issue.metaOf (Step.Cdna5.instOfDecoded d) = some vt)
    (hva : vt.addressing = .buffer) (htok : vt.info.tokens = [.storecnt])
    (hbody : (ExceptT.run (bf cfg (Step.Cdna5.instOfDecoded d))).run (readLoc s) =
      .ok { result := { writes := [] }, req := some (.global q) })
    (hq : BStoreReqL q E a n byte) (hasc : LaneAsc E a (4 * n))
    (htop : ∀ l < 32, E.getLsbD l = true → a l + 4 * n ≤ 2 ^ 64)
    (hdata : ∀ l < 32, E.getLsbD l = true → ∀ x, a l ≤ x → x < a l + 4 * n →
      DataOk m.vm.layout .write x)
    (hs : Scripted m.vm) (hp : 0 < m.vm.layout.pageBytes) (hvs : s.wait.vscnt.toNat < 63) :
    ∃ dn, Machine.Cdna5.memIssue cfg Table.forms5 w s m = .ok (.done dn) ∧
      dn.fx.cancelled = false ∧ dn.post = issuePost s [] k ∧
      dn.mem.vm.mem.get = lstoreMem m.vm.mem.get E a (4 * n) byte ∧
      dn.mem.vm.layout = m.vm.layout ∧ Scripted dn.mem.vm ∧
      LogExt m.vm dn.mem.vm ((Lanes.laneOrderedRuns q.toVectorReq.addrs E.toNat 32 (4 * n)).flatMap
        fun r => transferKeys m.vm.layout.pageBytes .write r.address r.size) := by
  have hwf : Step.Cdna5.wrongFamily cfg = none := rfl
  have hcls : (Step.Cdna5.instOfDecoded d).cls = d.cls := rfl
  have hb' : (ExceptT.run (bf cfg (Step.Cdna5.instOfDecoded d))).run
      (readLoc (issuePre s)) = .ok { result := { writes := [] }, req := some (.global q) } := by
    rw [readLoc_issuePre]; exact hbody
  unfold Machine.Cdna5.memIssue
  rw [hd]
  simp only [hwf, hcls, hform]
  rw [executeLocked_memForm (q := .global q) (by
    change Rd.run (readLoc (issuePre s)) _ = _
    exact hb')]
  rw [formRequest_memForm (q := .global q) (by
    change Rd.run (readLoc (issuePre s)) _ = _
    exact hb')]
  simp only [WaveSctrl.raiseAluCauses_zero, issuePre_eq]
  have he : (issuePre s).execError.isSome = false := rfl
  have hc : ((issuePre s).trap.pendingAluCauses &&& (issuePre s).aluExceptionTrapEnables != 0) =
      false := by
    show ((0 : BitVec 32) &&& _ != 0) = false
    simp
  have hm : ((Mem.Cdna5.memForm name bf).mem.isNone &&
      (Mem.Cdna5.memForm name bf).memAt.isNone &&
      (Mem.Cdna5.Gen.Meta.classMeta d.cls).isSome) = false := rfl
  simp only [he, hc, hm, Bool.false_eq_true, ↓reduceIte]
  have hlsd : Mem.Cdna5.Pipe.ldsSourceData (cfg).waveSize.lanes (issuePre s).exec m.lds q = q := by
    simp [Mem.Cdna5.Pipe.ldsSourceData, hq.ldsSrc]
  have hun : Mem.Cdna5.Pipe.unmodeled (issuePre s).ident.clusterSize.toNat q = none := by
    simp [Mem.Cdna5.Pipe.unmodeled, hq.cluster]
  have hrv : ∀ pc, _ := fun pc => routeVector5_buffer (issuePre s) (some vt) q.toVectorReq
    pc (by simp [hva])
  have htag : ((Mem.Cdna5.MemRequest.global q).tag == "local") = false := rfl
  simp only [Machine.Cdna5.issueRequest1, hmeta, hlsd, hun, htag, Bool.false_eq_true,
    ↓reduceIte, hrv, hq.block]
  unfold Machine.Cdna5.issueRouted1
  have htk : ∀ pc, Mem.Issue.tokensOf (some vt)
      (.vector { req := q.toVectorReq, pipe := .global, issuePc := pc }) =
      [.storecnt] := by
    intro pc
    simp [Mem.Issue.tokensOf, htok]
  simp only [htk]
  obtain ⟨st', m', hI, i1, i2, i3, i4, -, i6⟩ := initiate5_bstore
    (Mem.Issue.acquire (issuePre s) [.storecnt]) hq hasc s.clearExecError.pc
    (Mem.Issue.stamp (Mem.Issue.acquire (issuePre s) [.storecnt]) m) htop hdata hs hp
  simp only [hI]
  have hcu : (VmOutcome.complete == VmOutcome.unavailable) = false := rfl
  have hcc : (VmOutcome.complete == VmOutcome.complete) = true := rfl
  have hC := complete5_store (Mem.Issue.acquire (issuePre s) [.storecnt]) st' m'
    (by rw [i1]; exact hq.isLoad) (by rw [i1]; exact hq.ds2) (by rw [i1]; exact hq.transpose)
    (by rw [i1]; exact hq.ldsDst)
  simp only [hcu, hcc, Bool.false_eq_true, ↓reduceIte, hC]
  subst hsz
  refine ⟨_, rfl, rfl, ?_, ?_, ?_, ?_, ?_⟩ <;> dsimp only
  · exact gstore_post s _ _ rfl hvs
  · exact i2
  · exact i3
  · exact i4
  · exact LogExt.congr_right (LogExt.congr_left i6 rfl rfl rfl) rfl rfl rfl

/-! ## The store: the machine step -/

/-- The buffer store at word `k`: a decoded `buffer_store_b32` (`Vbuffer.store 4 1`) whose
encoding fields are `F`: `offen`, no `idxen`, SOFFSET `null`, the V# SGPRs, the VGPR offset and
the data VGPR owned, the immediate offset below `2 ^ 23`. -/
structure StoreOkB (b : BitVec 64) (code : Array (BitVec 32)) (k n : Nat)
    (F : Mem.Cdna5.Vbuffer.Fields) : Prop where
  lt : k < code.size
  spec : ∃ (d : Decode.Cdna5.DecodedInst) (name : String) (vt : Variant),
    Decode.Cdna5.decodeWindow Decode.Cdna5.gfx1250Features (code.extract k code.size) =
      .ok (d, n) ∧ d.words.size = n ∧ Machine.Cdna5.isMemClass d.cls = true ∧
    Table.forms5 d.cls = some (Mem.Cdna5.memForm name (Mem.Cdna5.Vbuffer.store 4 1)) ∧
    Mem.Cdna5.Issue.metaOf (Step.Cdna5.instOfDecoded d) = some vt ∧
    vt.addressing = .buffer ∧ vt.info.tokens = [.storecnt] ∧
    Mem.Cdna5.Vbuffer.Fields.ofInst (Step.Cdna5.instOfDecoded d) = F
  fields : FieldsOk F
  ownS : ownsVgpr cfg F.vdata 1 = true
  clt : F.ioffset < 2 ^ 23

/-- **The machine step of `buffer_store_b32 vdata, vaddr, s[R:R+3], null offen offset:c`**:
under VGPR-MSB mode 0, the full wave32 EXEC and a V# of TYPE 0 without swizzle or
`OOB_SELECT`, when the lanes in range ascend (`LaneAsc`) and their four bytes are on a writable
data page, each lane in range writes the bytes of `v[vdata]` at its address in ascending lane
order (`lstoreMem`); the lanes out of range write nothing. The wave is the plain issue without
writes (STOREcnt acquired and released at the completion), the code stays loaded. -/
theorem machine_step_bstore (b : BitVec 64) {code : Array (BitVec 32)}
    {st : Isa.cdna5.State cfg} {k n : Nat} {F : Mem.Cdna5.Vbuffer.Fields}
    (hiss : RjIsa.Step.issuable st.slot.wave = true)
    (hrel : inp.releases st.cu.steps = []) (hidle : Idle st) (hl : Loaded b code st)
    (hS : StoreOkB b code k n F) (hpc : st.slot.wave.pc.toNat = b.toNat + 4 * k)
    (hm : st.slot.wave.vgprMsbMode = 0) (hW : WaveOk st.slot.wave F.rsrc)
    (hasc : LaneAsc (bmask st.slot.wave F.rsrc F.vaddr F.ioffset)
      (baddr st.slot.wave F.rsrc F.vaddr F.ioffset) 4)
    (htop : ∀ l < 32, (bmask st.slot.wave F.rsrc F.vaddr F.ioffset).getLsbD l = true →
      baddr st.slot.wave F.rsrc F.vaddr F.ioffset l + 4 ≤ 2 ^ 64)
    (hdata : ∀ l < 32, (bmask st.slot.wave F.rsrc F.vaddr F.ioffset).getLsbD l = true → ∀ x,
      baddr st.slot.wave F.rsrc F.vaddr F.ioffset l ≤ x →
      x < baddr st.slot.wave F.rsrc F.vaddr F.ioffset l + 4 →
        DataOk st.cu.mem.vm.layout .write x)
    (hs : Scripted st.cu.mem.vm) (hvs : st.slot.wave.wait.vscnt.toNat < 63) :
    ∃ u, (mmachine cfg Table.forms5 inp).step b () st = .next u ∧
      u.slot.wave = issuePost st.slot.wave [] n ∧
      u.cu.cursor = st.cu.cursor ∧ Idle u ∧ Loaded b code u ∧
      u.cu.mem.vm.mem.get = lstoreMem st.cu.mem.vm.mem.get
        (bmask st.slot.wave F.rsrc F.vaddr F.ioffset)
        (baddr st.slot.wave F.rsrc F.vaddr F.ioffset) 4 (laneByte st.slot.wave F.vdata) ∧
      u.cu.mem.vm.layout = st.cu.mem.vm.layout ∧ Scripted u.cu.mem.vm ∧
      LogExt st.cu.mem.vm u.cu.mem.vm
        (Verify.AccessLog.laneKeys st.cu.mem.vm.layout.pageBytes .write
          (bmask st.slot.wave F.rsrc F.vaddr F.ioffset)
          (baddr st.slot.wave F.rsrc F.vaddr F.ioffset) 4) := by
  obtain ⟨d, name, vt, hd, hsz, hmc, hform, hmeta, hva, htok, hF⟩ := hS.spec
  have hpg : 0 < st.cu.mem.vm.layout.pageBytes := hl.lines.1
  have hq := bstoreReqL_of st.slot.wave hS.fields hW hS.clt hS.ownS
  have hbody : (ExceptT.run (Mem.Cdna5.Vbuffer.store 4 1 cfg (Step.Cdna5.instOfDecoded d))).run
      (readLoc st.slot.wave) =
      .ok { result := { writes := [] }
            req := some (.global (bstoreQ F st.slot.wave)) } := by
    rw [← hF]
    exact bstore_body st.slot.wave _ (hF ▸ hS.fields) hm (hF ▸ hW.ty)
  have key : ∀ w ic vm, fetch st.cu.icache st.cu.mem.vm st.slot.wave.pc.toNat = .ok (w, ic, vm) →
      Decode.Cdna5.decodeWindow Decode.Cdna5.gfx1250Features w = .ok (d, n) →
      vm.layout = st.cu.mem.vm.layout → vm.mem = st.cu.mem.vm.mem →
      vm.script = st.cu.mem.vm.script →
      ∃ dn, Machine.Cdna5.memIssueAll cfg Table.forms5 w st.slot.wave { st.cu.mem with vm } =
        .ok (.done dn) ∧ dn.fx.cancelled = false ∧ dn.post = issuePost st.slot.wave [] n ∧
        dn.mem.vm.mem.get = lstoreMem st.cu.mem.vm.mem.get
          (bmask st.slot.wave F.rsrc F.vaddr F.ioffset)
          (baddr st.slot.wave F.rsrc F.vaddr F.ioffset) 4 (laneByte st.slot.wave F.vdata) ∧
        dn.mem.vm.layout = st.cu.mem.vm.layout ∧ Scripted dn.mem.vm ∧
        LogExt vm dn.mem.vm (Verify.AccessLog.laneKeys st.cu.mem.vm.layout.pageBytes .write
          (bmask st.slot.wave F.rsrc F.vaddr F.ioffset)
          (baddr st.slot.wave F.rsrc F.vaddr F.ioffset) 4) := by
    intro w ic vm hf hdw hvl hvm hvs'
    have hs' : Scripted vm := fun j => by
      show vm.script j = _
      rw [hvs']; exact hs j
    have hbl : (ExceptT.run (Mem.Cdna5.Vbuffer.store 4 1 cfg (Step.Cdna5.instOfDecoded d))).run
        (readLoc (Mem.Cdna5.lockedPre st.slot.wave)) =
        .ok { result := { writes := [] }
              req := some (.global (bstoreQ F st.slot.wave)) } := by
      rw [readLoc_lockedPre]; exact hbody
    have ht : Machine.Cdna5.handsOverTensor cfg Table.forms5 w st.slot.wave = false :=
      handsOverTensor_memForm hdw hform hbl (fun _ h => by cases h)
    rw [Verify.MachineCdna5Mem.memIssueAll_of_not_tensor _ ht]
    obtain ⟨dn, h1, h2, h3, h4, h5, h6, h7⟩ := memIssue_bstore (m := { st.cu.mem with vm })
      hdw hsz hform hmeta hva htok hbody hq hasc htop
      (fun l h1 h2 x h3 h4 => by
        show DataOk vm.layout .write x; rw [hvl]; exact hdata l h1 h2 x h3 h4) hs'
      (by show 0 < vm.layout.pageBytes; rw [hvl]; exact hpg) hvs
    refine ⟨dn, h1, h2, h3, ?_, ?_, h6, ?_⟩
    · rw [h4]; show lstoreMem vm.mem.get _ _ _ _ = _; rw [hvm]
    · rw [h5]; exact hvl
    · have e : vm.layout.pageBytes = st.cu.mem.vm.layout.pageBytes := by rw [hvl]
      rw [Verify.AccessLog.laneOrderedRuns_laneArr (by decide) hq.addr] at h7
      exact e ▸ h7
  obtain ⟨w, ic, vm, hf, hdw, hvl, hvm, hvs'⟩ := fetch_decode hl hS.lt hpc hd
  obtain ⟨dn, h1, h2, h3, h4, h5, h6, h7⟩ := key w ic vm hf hdw hvl hvm hvs'
  have hfl : LogExt st.cu.mem.vm vm [] :=
    Verify.AccessLog.fetch_lines_log hl.fit hl.lines hS.lt (by rw [← hpc]; exact hf)
  have hpw : Auto.PlainW ([] : List Write) := fun _ h => by cases h
  have hiss' : RjIsa.Step.issuable dn.post = true := by
    rw [h3, issuable_issuePost n (Auto.status_applyWrites hpw _ (.inl rfl))
      (Auto.status_applyWrites hpw _ (.inr (.inl rfl)))
      (Auto.status_applyWrites hpw _ (.inr (.inr rfl)))]
    exact hiss
  have hcode : ∀ j (h : j < code.size),
      MachineLift.wordAt dn.mem.vm.mem (b.toNat + 4 * j) = code[j] := by
    intro j hj
    rw [wordAt_of_data hl.lines hj (m := st.cu.mem.vm.mem)]
    · exact hl.words j hj
    · intro x hx
      rw [h4] at hx
      by_cases hin : ∃ l, l < 32 ∧ (bmask st.slot.wave F.rsrc F.vaddr F.ioffset).getLsbD l = true ∧
          baddr st.slot.wave F.rsrc F.vaddr F.ioffset l ≤ x ∧
          x < baddr st.slot.wave F.rsrc F.vaddr F.ioffset l + 4
      · obtain ⟨l, h1, h2, h3, h4⟩ := hin
        exact (hdata l h1 h2 x h3 h4).2
      · exact absurd (lstoreMem_out (fun l h1 h2 hc => hin ⟨l, h1, h2, hc⟩)) hx
  obtain ⟨u, u1, u2, u3, u4, u5, u6⟩ := machine_step_mem (inp := inp) b hiss hrel hidle hl hS.lt
    hpc hd hmc (fun w' ic' vm' hf' hdw' hvl' hvm' hvs'' => by
      rw [hf] at hf'
      cases hf'
      exact h1) h2 hiss'
    (by rw [h3, issuePost_sleep]; exact hidle.sleep)
    (by rw [h3, issuePost_trap]; exact hidle.pend)
    h5 hcode
  refine ⟨u, u1, by rw [u2, h3], u4, u5, u6, ?_, ?_, ?_, ?_⟩
  · rw [u3, h4]
  · rw [u3, h5]
  · rw [u3]; exact h6
  · rw [u3]; exact hfl.trans h7

/-- `buffer_store_b32 v[S], v[V], s[R:R+3], null offen offset:c` decoded at word `k` of `code`
(`n` words): `StoreOkB` with the VGPR offset `V`, the V# SGPR `R`, the data `S` and the immediate
offset `c`. -/
def BStoreAt (b : BitVec 64) (code : Array (BitVec 32)) (k n V R S c : Nat) : Prop :=
  ∃ F, StoreOkB b code k n F ∧ F.vaddr = V ∧ F.rsrc = R ∧ F.vdata = S ∧ F.ioffset = c

/-- **A buffer store** `buffer_store_b32 v[S], v[V], s[R:R+3], null offen offset:c`, in the
form a proof closes by evaluation. -/
theorem bstoreAt_of {b : BitVec 64} {code : Array (BitVec 32)} {k n V R S c : Nat}
    {d : Decode.Cdna5.DecodedInst} {name : String}
    (hk : k < code.size)
    (hd : Decode.Cdna5.decodeWindow Decode.Cdna5.gfx1250Features (code.extract k code.size) =
      .ok (d, n))
    (hsz : d.words.size = n) (hm : Machine.Cdna5.isMemClass d.cls = true)
    (hform : Table.forms5 d.cls = some (Mem.Cdna5.memForm name (Mem.Cdna5.Vbuffer.store 4 1)))
    (hmeta : (Mem.Cdna5.Issue.metaOf (Step.Cdna5.instOfDecoded d)).map
      (fun v => (v.addressing, v.info.tokens)) = some (.buffer, [.storecnt]))
    (hF : FieldsOk (Mem.Cdna5.Vbuffer.Fields.ofInst (Step.Cdna5.instOfDecoded d)))
    (hoS : ownsVgpr cfg (Mem.Cdna5.Vbuffer.Fields.ofInst (Step.Cdna5.instOfDecoded d)).vdata 1 =
      true)
    (hV : (Mem.Cdna5.Vbuffer.Fields.ofInst (Step.Cdna5.instOfDecoded d)).vaddr = V)
    (hR : (Mem.Cdna5.Vbuffer.Fields.ofInst (Step.Cdna5.instOfDecoded d)).rsrc = R)
    (hS : (Mem.Cdna5.Vbuffer.Fields.ofInst (Step.Cdna5.instOfDecoded d)).vdata = S)
    (hc : (Mem.Cdna5.Vbuffer.Fields.ofInst (Step.Cdna5.instOfDecoded d)).ioffset = c)
    (hc' : c < 2 ^ 23) :
    BStoreAt b code k n V R S c := by
  obtain ⟨vt, hvt, hva, htk⟩ : ∃ vt, Mem.Cdna5.Issue.metaOf (Step.Cdna5.instOfDecoded d) = some vt ∧
      vt.addressing = .buffer ∧ vt.info.tokens = [.storecnt] := by
    revert hmeta
    cases Mem.Cdna5.Issue.metaOf (Step.Cdna5.instOfDecoded d) with
    | none => intro h; cases h
    | some vt =>
      intro h
      have h' := Option.some.inj h
      exact ⟨vt, rfl, congrArg Prod.fst h', congrArg Prod.snd h'⟩
  exact ⟨_, ⟨hk, ⟨d, name, vt, hd, hsz, hm, hform, hvt, hva, htk, rfl⟩, hF, hoS,
    by rw [hc]; exact hc'⟩, hV, hR, hS, hc⟩

section
open RjIsa.Logic.Examples.Cdna5 (execOf)

/-- **A buffer store keeps the run invariant**: the wave is the plain issue without writes, the
bytes are `lstoreMem` of the lanes in range. -/
theorem minv_bstore_log (hrel : ∀ k, inp.releases k = []) {b : BitVec 64}
    {code : Array (BitVec 32)} {w0 : WaitCounters} {L : Layout} {st : Isa.cdna5.State cfg}
    {s : WaveState cfg} {M : Bytes} {k n V R S c : Nat}
    (hroom : w0.vscnt.toNat < 63) (hS : BStoreAt b code k n V R S c)
    (hex : execOf s = 0xFFFFFFFF#64)
    (hty : (bres s R).type = 0) (hsw : (bres s R).swizzle = false)
    (hoob : (bres s R).oobSelect = false)
    (hc : LaneAsc (bmask s R V c) (baddr s R V c) 4)
    (ha : ∀ l < 32, bvalid s R V c l = true →
      AccessOk L ⟨.write, BitVec.ofNat 64 (baddr s R V c l), 4⟩)
    (hJ : MInv inp b code w0 L st s M) (hpc : s.pc = b + BitVec.ofNat 64 (4 * k)) :
    ∃ u, (mmachine cfg Table.forms5 inp).step b () st = .next u ∧
      MInv inp b code w0 L u (issuePost s [] n)
        (lstoreMem M (bmask s R V c) (baddr s R V c) 4 (laneByte s S)) ∧
      LogExt st.cu.mem.vm u.cu.mem.vm
        (Verify.AccessLog.laneKeys L.pageBytes .write (bmask s R V c) (baddr s R V c) 4) := by
  obtain ⟨F, hS, hFV, hFR, hFS, hFc⟩ := hS
  have hfit : b.toNat + 4 * code.size + 16 ≤ 2 ^ 64 := hJ.loaded.fit
  have hpc' : st.slot.wave.pc.toNat = b.toNat + 4 * k := by
    rw [← MachineLift.withClocks_pc (inp := inp) st.cu.cursor, hJ.wave, hpc,
      pc_toNat hfit (Nat.le_of_lt hS.lt)]
  have hw : st.slot.wave.wait = w0 := by rw [← hJ.wait, ← hJ.wave]; rfl
  have hrc : ∀ x, st.slot.wave.readCell x = s.readCell x := fun x => by
    rw [← hJ.wave, readCell_withClocks]
  have hex' : st.slot.wave.execMask = execOf s := by
    rw [show execOf s = s.execMask from Vint.execMaskP_readLoc s, ← hJ.wave]; rfl
  have hres : bres st.slot.wave F.rsrc = bres s R := by simp only [bres, hrc, hFR]
  have hv : bvalid st.slot.wave F.rsrc F.vaddr F.ioffset = bvalid s R V c := by
    funext l; simp only [bvalid, hres, hrc, hFV, hFc]
  have hadr : baddr st.slot.wave F.rsrc F.vaddr F.ioffset = baddr s R V c := by
    funext l; simp only [baddr, hres, hrc, hFV, hFc]
  have hmk : bmask st.slot.wave F.rsrc F.vaddr F.ioffset = bmask s R V c := by
    unfold bmask; rw [hv]
  have hlb : laneByte st.slot.wave F.vdata = laneByte s S := by
    funext l j
    simp only [laneByte, hrc, hFS]
  have hm : st.slot.wave.vgprMsbMode = 0 := by
    have := hJ.ready.bank
    rw [← hJ.wave] at this
    exact this
  have hW : WaveOk st.slot.wave F.rsrc :=
    ⟨by rw [hex', hex], by rw [hres]; exact hty, by rw [hres]; exact hsw, by rw [hres]; exact hoob⟩
  have hin : ∀ l < 32, (bmask s R V c).getLsbD l = true → bvalid s R V c l = true := by
    intro l hl h
    rw [bmask_getLsbD] at h
    simp only [Bool.and_eq_true] at h
    exact h.2
  obtain ⟨u, h1, h2, h3, h4, h5, h6, h7, h8, hlg⟩ := machine_step_bstore (inp := inp) b
    (by rw [← MachineLift.issuable_withClocks (inp := inp) st.cu.cursor, hJ.wave];
        exact hJ.ready.iss)
    (hrel _) hJ.idle hJ.loaded hS hpc' hm hW (by rw [hmk, hadr]; exact hc)
    (fun l hl he => by
      rw [hmk] at he
      rw [hadr]
      have := (ha l hl (hin l hl he)).1
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (baddr_lt s R V c l)] at this
      exact this)
    (fun l hl he x h1 h2 => by
      rw [hJ.layout]
      rw [hmk] at he
      rw [hadr] at h1 h2
      have := (ha l hl (hin l hl he)).2 (x - baddr s R V c l) (show _ < 4 by omega)
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (baddr_lt s R V c l)] at this
      rwa [show baddr s R V c l + (x - baddr s R V c l) = x by omega] at this)
    hJ.script (by rw [hw]; exact hroom)
  have hpost : withClocks inp u.cu.cursor u.slot.wave = issuePost s [] n := by
    rw [h2, h3, issuePost_withClocks, hJ.wave]
  exact ⟨u, h1, ⟨hpost, by rw [h6, hJ.mem, hmk, hadr, hlb],
    RjIsa.Logic.Cdna5.Auto.ready_post' n hJ.ready (fun _ h => by cases h),
    by rw [RjIsa.Logic.Cdna5.Auto.wait_issuePost]; exact hJ.wait, h4, h5, h8,
    by rw [h7]; exact hJ.layout⟩, by rw [hJ.layout, hmk, hadr] at hlg; exact hlg⟩

/-- `minv_bstore_log` without the log. -/
theorem minv_bstore (hrel : ∀ k, inp.releases k = []) {b : BitVec 64}
    {code : Array (BitVec 32)} {w0 : WaitCounters} {L : Layout} {st : Isa.cdna5.State cfg}
    {s : WaveState cfg} {M : Bytes} {k n V R S c : Nat}
    (hroom : w0.vscnt.toNat < 63) (hS : BStoreAt b code k n V R S c)
    (hex : execOf s = 0xFFFFFFFF#64)
    (hty : (bres s R).type = 0) (hsw : (bres s R).swizzle = false)
    (hoob : (bres s R).oobSelect = false)
    (hc : LaneAsc (bmask s R V c) (baddr s R V c) 4)
    (ha : ∀ l < 32, bvalid s R V c l = true →
      AccessOk L ⟨.write, BitVec.ofNat 64 (baddr s R V c l), 4⟩)
    (hJ : MInv inp b code w0 L st s M) (hpc : s.pc = b + BitVec.ofNat 64 (4 * k)) :
    ∃ u, (mmachine cfg Table.forms5 inp).step b () st = .next u ∧
      MInv inp b code w0 L u (issuePost s [] n)
        (lstoreMem M (bmask s R V c) (baddr s R V c) 4 (laneByte s S)) := by
  obtain ⟨u, h1, h2, -⟩ := minv_bstore_log hrel hroom hS hex hty hsw hoob hc ha hJ hpc
  exact ⟨u, h1, h2⟩

end

end RjLLVM.Gen.Target.Buf
