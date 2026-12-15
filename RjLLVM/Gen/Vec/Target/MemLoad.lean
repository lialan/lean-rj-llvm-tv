-- SPDX-License-Identifier: MIT
import RjLLVM.Gen.Vec.Target.Defs
import RjLLVM.Gen.Target.Check

/-!
# The vector class, target side: the machine step of a per-lane global load of 1, 2 or 4 bytes

`global_load_u8` (class 1535), `global_load_u16` (1537) and `global_load_b32` (1539) with SADDR
`s[S:S+1]`, the VGPR offset `v[V]`, no `scale_offset` and the offset field `ioff`: every EXEC
lane `l` reads the `sz` bytes at `laneAddr s S V 1 ioff l` and writes them, zero-extended, into
`v[D]` lane `l` (`ldVal`, the writes `vloadW`).

This is `RjIsa.Logic.Cdna5.Lift.LaneLoad` (one dword) with the element size `sz` (`0 < sz ≤ 4`)
in place of 4:

* `vloadReq_of`: the body forms the request of `gaddrReqS` with the element size `sz`
  (`VLoadReq`);
* `texelAccess_vload`: when the EXEC lanes ascend (`LaneAsc`) the transfers read slot `l` of
  `sz` bytes of the response from lane `l`'s address (`vloadResp`);
* `writeVgprResult_vload`: the completion writes the little-endian value of the slot
  (`leValue_slice`, `Target.leBytes`) into `v[D]` lane `l`;
* `machine_step_vload`, `minv_vload_log`: the machine step and the step of the run invariant;
* `vloadB`, `vloadB_sound`: the Boolean check of the instruction at word `k`.
-/

set_option maxRecDepth 100000

namespace RjLLVM.Gen.Vec.Target

open RjIsa RjIsa.Machine RjIsa.Exec RjIsa.Operand RjIsa.Mem RjIsa.Glue.Mem RjIsa.Logic
open RjIsa.Logic.Cdna5
open RjIsa.Logic.Cdna5.MemLift hiding cfg
open RjIsa.Logic.Cdna5.Lift
open RjIsa.Verify.MachineMem (Scripted DataOk mem_lanesOf foldl_add_req)
open RjIsa.Verify.AccessLog (LogExt transferKeys)

set_option warn.classDefReducibility false
attribute [local instance high] RjLLVM.ISA.fillRegs
set_option hygiene false in
local notation "cfg" => @WaveConfig.gfx1250R RjLLVM.ISA.fillRegs

variable {inp : Inputs}

/-! ## The body -/

/-- A GLOBAL load descriptor of one element of `sz` bytes, zero-extended (`global_load_u8`,
`global_load_u16`, `global_load_b32`). -/
def vloadSpec (name : String) (sz : Nat) : Mem.Cdna5.Flat.Spec :=
  { name, seg := .global, shape := .load, elemSize := sz, numElems := 1 }

/-- The request a GLOBAL load of `sz` bytes with SADDR hands over. -/
def vloadQS (name : String) (sz : Nat) (F : Mem.Cdna5.Flat.Fields) (s : WaveState cfg) :
    Mem.Cdna5.VectorReq :=
  gaddrReqS F s { (vloadSpec name sz).baseReq F with dstRegBase := some F.vdst } F.vaddr

set_option maxHeartbeats 1000000 in
theorem vload_runS (name : String) (sz : Nat) (F : Mem.Cdna5.Flat.Fields) (s : WaveState cfg)
    (hm : s.vgprMsbMode = 0) (hF : SaddrOkL F) :
    ((vloadSpec name sz).run {} cfg F).run (readLoc s) =
      { result := { writes := [], events := [] },
        req := some (.global (vloadQS name sz F s)) } := by
  have hg : ∀ env, _ := fun env =>
    gaddr_runS env F s { (vloadSpec name sz).baseReq F with dstRegBase := some F.vdst } F.vaddr
      rfl hF (vgprP_run s hm _ _)
  simp only [vloadSpec] at hg
  simp [Mem.Cdna5.Flat.Spec.run, vloadSpec, Mem.Cdna5.Flat.Spec.setsDst,
    Mem.Cdna5.Flat.Spec.transposeEventsP, hg, vgprP_run s hm, vloadQS]

theorem spec_body (sp : Mem.Cdna5.Flat.Spec) (i : Cdna5.Inst) (g : Loc → BitVec 64) :
    (ExceptT.run (sp.body {} cfg i)).run g =
      .ok ((sp.run {} cfg (Mem.Cdna5.Flat.Fields.ofWords i.words)).run g) := by
  simp [Mem.Cdna5.Flat.Spec.body, liftRd, ExceptT.lift, ExceptT.run, ExceptT.mk, Rd.run_map]

/-- The request of a plain global load of one element of `sz` bytes into `v[D]` on the lanes of
`E`, lane `l` at `a l`. -/
structure VLoadReq (q : Mem.Cdna5.VectorReq) (E : BitVec 64) (a : Nat → Nat) (D sz : Nat) :
    Prop where
  lanes : q.laneMask = E
  exec : q.execMask = E
  wf : q.wfSize = 32
  ne : q.numElems = 1
  es : q.elemSize = sz
  addr : ∀ l ∈ Lanes.lanesOf E.toNat 32, Lanes.addr q.addrs l = a l
  dst : q.dstRegBase = some D
  isLoad : q.isLoad = true
  atomic : q.atomicOp = .none
  scratch : q.requiresScratchBacking = false
  swizzle : q.scratchSwizzle = false
  elems : q.elementLaneMasks = #[]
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

/-- **The request of a GLOBAL load** of `sz` bytes with SADDR and no `scale_offset`, under
VGPR-MSB mode 0: every EXEC lane loads from its lane address (scale 1) into `v[vdst]`. -/
theorem vloadReq_of (name : String) (sz : Nat) (F : Mem.Cdna5.Flat.Fields) (s : WaveState cfg)
    (hm : s.vgprMsbMode = 0) (hF : SaddrOkL F) (hsc : F.scaleOffset = false)
    (hoV : ownsVgpr cfg F.vaddr 1 = true) :
    ((vloadSpec name sz).run {} cfg F).run (readLoc s) =
      { result := { writes := [], events := [] },
        req := some (.global (vloadQS name sz F s)) } ∧
    VLoadReq (vloadQS name sz F s) s.execMask
      (laneAddrs s F.saddr F.vaddr 1 (Mem.Cdna5.Flat.signedIoffset F)) F.vdst sz := by
  refine ⟨vload_runS name sz F s hm hF, ?_⟩
  refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl⟩
  intro l hl
  obtain ⟨hl1, hl2⟩ := mem_lanesOf.1 hl
  have hE : s.execMask.getLsbD l = true := by rw [← BitVec.testBit_toNat]; exact hl2
  rw [Verify.MachineMem.addrs_getD _ (by omega)]
  have ha : Mem.Cdna5.Flat.active cfg s.execMask l = true := by
    simp [Mem.Cdna5.Flat.active, hE]
    exact hl1
  show ((Vector.ofFn fun l : Fin 64 =>
    if Mem.Cdna5.Flat.active cfg s.execMask l.val then
      pack (s.readCell (.sgpr (F.saddr + 1))) (s.readCell (.sgpr F.saddr)) +
        ((regionLanesP cfg F.vaddr 1 s.execMask 0).run (readLoc s) l.val).signExtend 64 *
          BitVec.ofNat 64 (if F.scaleOffset then sz * 1 else 1) +
          Mem.Cdna5.Flat.signedIoffset F
    else _)[l]'(by omega)).toNat = _
  rw [Vector.getElem_ofFn]
  simp only [ha, ↓reduceIte, hsc, Bool.false_eq_true]
  rw [regionLanesP_run5 s F.vaddr 1 s.execMask 0 hoV hl1 hE]
  rfl

/-! ## The transfers -/

/-- The request list of a load whose EXEC lanes ascend: one request per lane-ordered run. -/
theorem reqsOf_vload {q : Mem.Cdna5.VectorReq} {E : BitVec 64} {a : Nat → Nat} {D sz : Nat}
    (h : VLoadReq q E a D sz) (hS : 0 < sz) (hasc : LaneAsc E a sz)
    (htop : ∀ l < 32, E.getLsbD l = true → a l + sz ≤ 2 ^ 64) :
    Verify.MachineMem.reqsOf q.toVectorReq E =
      { requests := ((Lanes.laneOrderedRuns q.toVectorReq.addrs E.toNat 32 sz).map
          (runReq sz)).toArray } := by
  have hlane : ∀ l < 32, E.toNat.testBit l = true →
      Lanes.addr q.toVectorReq.addrs l = a l := fun l h1 h2 => h.addr l (mem_lanesOf.2 ⟨h1, h2⟩)
  unfold Verify.MachineMem.reqsOf
  by_cases hE : (E != 0) = true
  · rw [ite_eq_left hE]
    unfold appendRequests
    have hel : q.toVectorReq.elementLaneMasks = #[] := h.elems
    simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, hel, Array.isEmpty_empty,
      Bool.not_true]
    have hst : q.toVectorReq.numElems * q.toVectorReq.elemSize = sz := by
      show q.numElems * q.elemSize = sz
      rw [h.ne, h.es, Nat.one_mul]
    have hwf : q.toVectorReq.wfSize = 32 := h.wf
    rw [hst, hwf, coalescedRuns_asc hS
      (fun p l hpl hl hp hlb => by
        have hp32 : p < 32 := by omega
        rw [hlane p hp32 hp, hlane l hl hlb]
        exact hasc p l hpl hl (by rw [← BitVec.testBit_toNat]; exact hp)
          (by rw [← BitVec.testBit_toNat]; exact hlb))
      (fun l hl hlb => by
        rw [hlane l hl hlb]; exact htop l hl (by rw [← BitVec.testBit_toNat]; exact hlb))]
    rw [foldl_add_req (runReq sz) (fun p r hr => by simp only [hr, ↓reduceIte]; rfl)
      (fun r hr => ((laneOrderedRuns_runs _ _ _ hS).1 r hr).1)]
    show ({ requests := #[] ++ _ } : Progress) = _
    rw [Array.empty_append]
  · have hz : E = 0 := by simpa using hE
    rw [ite_eq_right hE, hz]
    have : Lanes.lanesOf (0 : BitVec 64).toNat 32 = [] := lanesOf_nil_of_mod (by simp)
    unfold Lanes.laneOrderedRuns
    rw [this]
    rfl

theorem div_mod_of_slot {S j l : Nat} (h : l * S ≤ j ∧ j < l * S + S) :
    j / S = l ∧ j - l * S = j % S := by
  have e : j / S = l := Nat.div_eq_of_lt_le h.1 (by rw [Nat.succ_mul]; exact h.2)
  refine ⟨e, ?_⟩
  have := Nat.div_add_mod' j S
  rw [e] at this
  omega

theorem slot_of_div {S j : Nat} (hS : 0 < S) : j / S * S ≤ j ∧ j < j / S * S + S :=
  ⟨Nat.div_mul_le_self j S, Nat.lt_div_mul_add hS⟩

/-- The lane reads of `S` bytes in any order: byte `j` is byte `j % S` of lane `j / S`'s read
when that lane is in the list. -/
theorem foldl_laneRead_applyS (a : Nat → Nat) (g : Nat → BitVec 8) {S : Nat} (hS : 0 < S) :
    ∀ (ls : List Nat) (buf : Nat → BitVec 8) (j : Nat),
      ls.foldl (laneRead a S g) buf j = if j / S ∈ ls then g (a (j / S) + j % S) else buf j
  | [], _, j => by simp
  | l :: ls, buf, j => by
    rw [List.foldl_cons, foldl_laneRead_applyS a g hS ls _ j]
    simp only [laneRead, List.mem_cons]
    by_cases h1 : j / S ∈ ls
    · simp [h1]
    · rw [ite_eq_right h1]
      by_cases h2 : l * S ≤ j ∧ j < l * S + S
      · obtain ⟨e, e2⟩ := div_mod_of_slot h2
        rw [ite_eq_left h2, ite_eq_left (.inl e), e2, e]
      · have e : ¬ (j / S = l ∨ j / S ∈ ls) := by
          rintro (h | h)
          · subst h
            exact h2 (slot_of_div hS)
          · exact h1 h
        rw [ite_eq_right h2, ite_eq_right e]

/-- The response of a per-lane load of `S` bytes: byte `j % S` at lane `j / S`'s address for an
EXEC lane below 32, else `0`. -/
def vloadResp (g : Nat → BitVec 8) (E : BitVec 64) (a : Nat → Nat) (S j : Nat) : BitVec 8 :=
  if j / S ∈ Lanes.lanesOf E.toNat 32 then g (a (j / S) + j % S) else 0

/-- **The transfers of a per-lane load of `sz` bytes whose EXEC lanes ascend** complete and fill
the response with `vloadResp`; the backing, the layout, the script and the LDS stay. -/
theorem texelAccess_vload {c : WaveConfig} (s : WaveState c) {q : Mem.Cdna5.VectorReq}
    {E : BitVec 64} {a : Nat → Nat} {D sz : Nat} (h : VLoadReq q E a D sz) (hS : 0 < sz)
    (hasc : LaneAsc E a sz) (pc : BitVec 64) (m : MemSys)
    (htop : ∀ l < 32, E.getLsbD l = true → a l + sz ≤ 2 ^ 64)
    (hdata : ∀ l < 32, E.getLsbD l = true → ∀ x, a l ≤ x → x < a l + sz →
      DataOk m.vm.layout .read x)
    (hs : Scripted m.vm) (hp : 0 < m.vm.layout.pageBytes) :
    ∃ st' m', texelAccess s ({ req := q.toVectorReq, pipe := .global, issuePc := pc } : VState) m E =
      (.complete, none, st', m') ∧ st'.req = q.toVectorReq ∧
      (∀ j, st'.response.getD j 0 = vloadResp m.vm.mem.get E a sz j) ∧
      m'.vm.mem = m.vm.mem ∧ m'.vm.layout = m.vm.layout ∧ Scripted m'.vm ∧ m'.lds = m.lds ∧
      LogExt m.vm m'.vm ((Lanes.laneOrderedRuns q.toVectorReq.addrs E.toNat 32 sz).flatMap
        fun r => transferKeys m.vm.layout.pageBytes .read r.address r.size) := by
  rw [texelAccess_load_eq' s _ m E h.scratch h.swizzle h.atomic h.isLoad rfl rfl,
    reqsOf_vload h hS hasc htop]
  obtain ⟨hR, hflat⟩ := laneOrderedRuns_runs q.toVectorReq.addrs E.toNat 32 hS
  generalize Lanes.laneOrderedRuns q.toVectorReq.addrs E.toNat 32 sz = R at hR hflat
  have hlane : ∀ r ∈ R, ∀ i < r.size / sz, r.firstLane + i ∈ Lanes.lanesOf E.toNat 32 := by
    intro r hr i hi
    rw [← hflat]
    exact List.mem_flatMap.2 ⟨r, hr, by simp [runLanes]; omega⟩
  have hE : ∀ l ∈ Lanes.lanesOf E.toNat 32, l < 32 ∧ E.getLsbD l = true := by
    intro l hl
    obtain ⟨h1, h2⟩ := mem_lanesOf.1 hl
    exact ⟨h1, by rw [← BitVec.testBit_toNat]; exact h2⟩
  have hsz : q.toVectorReq.wfSize * q.toVectorReq.numElems * q.toVectorReq.elemSize = 32 * sz := by
    show q.wfSize * q.numElems * q.elemSize = 32 * sz
    rw [h.wf, h.ne, h.es, Nat.mul_one]
  rw [hsz]
  have hz : (zeros (32 * sz)).size = 32 * sz := by simp [zeros]
  have hRd : ∀ r ∈ (R.map (runReq sz)).toArray.toList.drop 0, RReqOk m.vm.layout (32 * sz) r :=
    fun r hr => by
      simp only [List.drop_zero, List.mem_map] at hr
      obtain ⟨r0, hr0, rfl⟩ := hr
      obtain ⟨-, k, hk, hsize, ha⟩ := hR r0 hr0
      have hdiv : r0.size / sz = k := by rw [hsize, Nat.mul_div_cancel _ hS]
      have hin : ∀ i < k, r0.firstLane + i ∈ Lanes.lanesOf E.toNat 32 :=
        fun i hi => hlane r0 hr0 i (by omega)
      have haddr : ∀ i < k, a (r0.firstLane + i) = r0.address + i * sz := fun i hi => by
        rw [← h.addr _ (hin i hi)]; exact ha i hi
      obtain ⟨hl32, hlE⟩ := hE _ (hin (k - 1) (by omega))
      have htk := htop _ hl32 hlE
      rw [haddr (k - 1) (by omega)] at htk
      have e1 : (k - 1) * sz + sz = k * sz := by
        obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
        rw [Nat.add_sub_cancel]
        exact (Nat.succ_mul k' sz).symm
      refine ⟨rfl, ?_, ?_, fun x h1 h2 => ?_⟩
      · show r0.firstLane * sz + r0.size ≤ 32 * sz
        rw [hsize, ← Nat.add_mul]
        exact Nat.mul_le_mul_right sz (by omega : r0.firstLane + k ≤ 32)
      · show r0.address + r0.size ≤ 2 ^ 64
        rw [hsize]; omega
      · simp only [runReq] at h1 h2
        rw [hsize] at h2
        have hd := Nat.div_add_mod (x - r0.address) sz
        have hm := Nat.mod_lt (x - r0.address) hS
        generalize (x - r0.address) / sz = i at hd
        have hik : i < k := by
          refine Nat.lt_of_not_le fun hki => ?_
          have := Nat.mul_le_mul_right sz hki
          rw [Nat.mul_comm sz i] at hd
          omega
        obtain ⟨hl1, hl2⟩ := hE _ (hin i hik)
        refine hdata _ hl1 hl2 x ?_ ?_ <;> rw [haddr i hik] <;> rw [Nat.mul_comm sz i] at hd <;>
          omega
  obtain ⟨t1, t0, -, t3, t4, t5, t6, t7⟩ := transferRequests_reads m.vm.layout hp (32 * sz)
    ((R.map (runReq sz)).toArray.size + 1)
    { req := q.toVectorReq, pipe := .global, issuePc := pc, response := zeros (32 * sz),
      progress := { requests := (R.map (runReq sz)).toArray } }
    m hRd rfl h.isLoad hz (by simp) rfl hs
  obtain ⟨-, lg, -, -⟩ := Verify.AccessLog.transferRequests_log m.vm.layout hp .read
    ((R.map (runReq sz)).toArray.size + 1)
    { req := q.toVectorReq, pipe := .global, issuePc := pc, response := zeros (32 * sz),
      progress := { requests := (R.map (runReq sz)).toArray } }
    m (fun r hr => have w := hRd r hr; ⟨w.plain, w.top, (fun h => by cases h), w.data⟩)
    (by rw [show q.toVectorReq.isLoad = true from h.isLoad]; rfl) rfl (by simp) rfl hs
  refine ⟨_, _, Prod.ext t1 (Prod.ext rfl rfl), t0, fun j => ?_, t4, t5, t6, t7,
    lg.keys (by simp [List.flatMap_map, runReq])⟩
  have e := congrFun t3 j
  simp only [List.drop_zero] at e
  rw [e, foldl_readReq_runs hS _ R _ hR, hflat,
    foldl_laneRead_congr (a₂ := a) _ _ _ (fun l hl => h.addr l hl), foldl_laneRead_applyS a _ hS]
  unfold vloadResp
  split
  · rfl
  · exact Verify.MachineMem.getD_zeros (32 * sz) j

/-! ## The completion -/

theorem foldr_leValue_range (g : Nat → BitVec 8) (x : Nat) :
    ∀ (n c : Nat), ((List.range n).map fun i => g (x + i)).foldr
        (fun b acc => acc * 256 + b.toNat) c = Target.leBytes g x n + c * 2 ^ (8 * n)
  | 0, c => by simp [Target.leBytes]
  | n + 1, c => by
    rw [List.range_succ, List.map_append, List.foldr_append]
    simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil]
    rw [foldr_leValue_range g x n]
    simp only [Target.leBytes]
    have e : 2 ^ (8 * (n + 1)) = 2 ^ (8 * n) * 256 := by
      rw [Nat.mul_succ, Nat.pow_add]
    rw [e]
    generalize 2 ^ (8 * n) = P
    rw [Nat.add_mul, Nat.mul_assoc c 256 P, Nat.mul_comm 256 P]
    omega

/-- The little-endian value of `n` bytes of `g` from `x`. -/
theorem leValue_range (g : Nat → BitVec 8) (x n : Nat) :
    leValue ((Array.range n).map fun i => g (x + i)) = Target.leBytes g x n := by
  unfold leValue
  rw [← Array.foldr_toList, Array.toList_map, Array.toList_range, foldr_leValue_range g x n 0,
    Nat.zero_mul, Nat.add_zero]

/-- The `sz` bytes of a response slot. -/
theorem slice_vload {resp : Array (BitVec 8)} {g : Nat → BitVec 8} {E : BitVec 64}
    {a : Nat → Nat} {sz : Nat} (hr : ∀ j, resp.getD j 0 = vloadResp g E a sz j)
    {l : Nat} (hl : l ∈ Lanes.lanesOf E.toNat 32) :
    BitVec.ofNat 32 (leValue (slice resp (l * sz) sz)) = ldVal g (a l) sz := by
  have e : slice resp (l * sz) sz = (Array.range sz).map fun i => g (a l + i) := by
    apply Array.ext
    · simp [slice]
    · intro j h1 _
      simp only [slice, Array.size_map, Array.size_range] at h1
      simp only [slice, Array.getElem_map, Array.getElem_range]
      rw [hr]
      unfold vloadResp
      obtain ⟨e1, e2⟩ := div_mod_of_slot (S := sz) (j := l * sz + j) (l := l) (by omega)
      have e3 : (l * sz + j) % sz = j := by omega
      rw [e1, e3, ite_eq_left hl]
  rw [e, leValue_range]
  rfl

theorem foldl_congr_mem' {α β : Type} {f₁ f₂ : α → β → α} :
    ∀ (ls : List β) (x : α), (∀ y ∈ ls, ∀ z, f₁ z y = f₂ z y) → ls.foldl f₁ x = ls.foldl f₂ x
  | [], _, _ => rfl
  | y :: ls, x, h => by
    rw [List.foldl_cons, List.foldl_cons, h y (List.mem_cons_self ..)]
    exact foldl_congr_mem' ls _ fun y' hy' => h y' (List.mem_cons_of_mem _ hy')

/-- **The completion of a per-lane load of `sz ≤ 4` bytes** writes `ldVal g (a l) sz` into
`v[D]` lane `l` for every EXEC lane, in ascending lane order. -/
theorem writeVgprResult_vload (Y : WaveState cfg) {q : Mem.Cdna5.VectorReq} {E : BitVec 64}
    {a : Nat → Nat} {D sz : Nat} (h : VLoadReq q E a D sz) (hS : 0 < sz) (hS4 : sz ≤ 4)
    (g : Nat → BitVec 8)
    {resp : Array (BitVec 8)} (hr : ∀ j, resp.getD j 0 = vloadResp g E a sz j)
    (hD : ownsVgpr cfg D 1 = true) :
    writeVgprResult Y q.toVectorReq resp E =
      (Lanes.lanesOf E.toNat 32).foldl
        (fun Y l => Y.writeCell (.vgpr D l) (ldVal g (a l) sz)) Y := by
  have hat : q.toVectorReq.atomicOp = .none := h.atomic
  have hcnt : destinationVgprCount q.toVectorReq = 1 := by
    have hb : q.toVectorReq.bufferComponents = 0 := h.buf
    have hn : q.toVectorReq.numElems = 1 := h.ne
    have he : q.toVectorReq.elemSize = sz := h.es
    simp [destinationVgprCount, hb, hn, he, hat]
    omega
  have hdst : q.toVectorReq.dstRegBase = some D := h.dst
  have hex : q.toVectorReq.execMask = E := h.exec
  have hwf : q.toVectorReq.wfSize = 32 := h.wf
  have hn : q.toVectorReq.numElems = 1 := h.ne
  have he : q.toVectorReq.elemSize = sz := h.es
  have hse : q.toVectorReq.signExtend = false := h.sext
  have hhi : q.toVectorReq.d16Hi = false := h.d16hi
  have hlo : q.toVectorReq.d16Lo = false := h.d16lo
  have hoob : Mem.lanesOf (E &&& ~~~E) 32 = [] := by
    have : E &&& ~~~E = 0 := by simp
    rw [this]
    exact Verify.MachineMem.lanesOf_bv_zero 32
  have hmin : min sz 4 = sz := Nat.min_eq_left hS4
  unfold writeVgprResult
  simp only [hat, hcnt, hdst, hex, hwf, hn, he, hse, hhi, hlo, Option.getD_some, hD,
    bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, Bool.not_true, hoob, List.foldl_nil]
  apply foldl_congr_mem'
  intro l hl Z
  simp only [List.range_one, List.foldl_cons, List.foldl_nil, Nat.add_zero, Nat.zero_mul,
    Bool.false_and, Bool.false_eq_true, ↓reduceIte, Nat.one_mul, hmin, Bool.or_self,
    Bool.and_false]
  rw [show Mem.lanesOf E 32 = Lanes.lanesOf E.toNat 32 from rfl] at *
  rw [slice_vload hr hl]

/-! ## The issue -/

/-- The gfx1250 initiation of a per-lane global load whose EXEC lanes ascend: its transfers. -/
theorem initiate5_vload (s : WaveState cfg) {q : Mem.Cdna5.VectorReq} {E : BitVec 64}
    {a : Nat → Nat} {D sz : Nat} (h : VLoadReq q E a D sz) (hS : 0 < sz) (hasc : LaneAsc E a sz)
    (pc : BitVec 64) (m : MemSys) (htop : ∀ l < 32, E.getLsbD l = true → a l + sz ≤ 2 ^ 64)
    (hdata : ∀ l < 32, E.getLsbD l = true → ∀ x, a l ≤ x → x < a l + sz →
      DataOk m.vm.layout .read x)
    (hs : Scripted m.vm) (hp : 0 < m.vm.layout.pageBytes) :
    ∃ st' m', Mem.Cdna5.Pipe.initiate s
        { p := .vector { req := q.toVectorReq, pipe := .global, issuePc := pc } } m =
      (.complete, none, { p := .vector st', privateMemviol := false }, m') ∧
      st'.req = q.toVectorReq ∧ (∀ j, st'.response.getD j 0 = vloadResp m.vm.mem.get E a sz j) ∧
      m'.vm.mem = m.vm.mem ∧ m'.vm.layout = m.vm.layout ∧ Scripted m'.vm ∧ m'.lds = m.lds ∧
      LogExt m.vm m'.vm ((Lanes.laneOrderedRuns q.toVectorReq.addrs E.toNat 32 sz).flatMap
        fun r => transferKeys m.vm.layout.pageBytes .read r.address r.size) := by
  obtain ⟨st', m', e, r1, r2, r3, r4, r5, r6, r7⟩ :=
    texelAccess_vload s h hS hasc pc m htop hdata hs hp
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

theorem memIssue_vload {w : Array (BitVec 32)} {d : Decode.Cdna5.DecodedInst} {k : Nat}
    {name : String} {bf : Mem.Cdna5.MemFn} {vt : Variant} {q : Mem.Cdna5.VectorReq}
    {E : BitVec 64} {a : Nat → Nat} {D sz : Nat} {s : WaveState cfg} {m : MemSys}
    (hd : Decode.Cdna5.decodeWindow Decode.Cdna5.gfx1250Features w = .ok (d, k))
    (hsz : d.words.size = k)
    (hform : Table.forms5 d.cls = some (Mem.Cdna5.memForm name bf))
    (hmeta : Mem.Cdna5.Issue.metaOf (Step.Cdna5.instOfDecoded d) = some vt)
    (hva : vt.addressing = .global) (htok : vt.info.tokens = [.loadcnt])
    (hbody : (ExceptT.run (bf cfg (Step.Cdna5.instOfDecoded d))).run (readLoc s) =
      .ok { result := { writes := [] }, req := some (.global q) })
    (hq : VLoadReq q E a D sz) (hS : 0 < sz) (hS4 : sz ≤ 4) (hasc : LaneAsc E a sz)
    (hD : ownsVgpr cfg D 1 = true)
    (htop : ∀ l < 32, E.getLsbD l = true → a l + sz ≤ 2 ^ 64)
    (hdata : ∀ l < 32, E.getLsbD l = true → ∀ x, a l ≤ x → x < a l + sz →
      DataOk m.vm.layout .read x)
    (hs : Scripted m.vm) (hp : 0 < m.vm.layout.pageBytes) (hvm : s.wait.vmcnt.toNat < 63) :
    ∃ dn, Machine.Cdna5.memIssue cfg Table.forms5 w s m = .ok (.done dn) ∧
      dn.fx.cancelled = false ∧ dn.post = issuePost s (vloadW m.vm.mem.get E a D sz) k ∧
      dn.mem.vm.mem = m.vm.mem ∧ dn.mem.vm.layout = m.vm.layout ∧ Scripted dn.mem.vm ∧
      LogExt m.vm dn.mem.vm ((Lanes.laneOrderedRuns q.toVectorReq.addrs E.toNat 32 sz).flatMap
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
  have hrv : ∀ pc, _ := fun pc => routeVector5_global (issuePre s) (some vt) q.toVectorReq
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
  obtain ⟨st', m', hI, i1, i2, i3, i4, i5, i6, i7⟩ := initiate5_vload
    (Mem.Issue.acquire (issuePre s) [.loadcnt]) hq hS hasc s.clearExecError.pc
    (Mem.Issue.stamp (Mem.Issue.acquire (issuePre s) [.loadcnt]) m) htop hdata hs hp
  simp only [hI]
  have hcu : (VmOutcome.complete == VmOutcome.unavailable) = false := rfl
  have hcc : (VmOutcome.complete == VmOutcome.complete) = true := rfl
  have hC := complete5_load (Mem.Issue.acquire (issuePre s) [.loadcnt]) st' m'
    (by rw [i1]; exact hq.isLoad) (by rw [i1]; exact hq.ds2) (by rw [i1]; exact hq.transpose)
    (by rw [i1]; exact hq.ldsDst) (by rw [i1]; exact hq.buf)
  simp only [hcu, hcc, Bool.false_eq_true, ↓reduceIte, hC]
  have hW : writeVgprResult (Mem.Issue.acquire (issuePre s) [.loadcnt]) st'.req st'.response
      st'.req.laneMask = (Lanes.lanesOf E.toNat 32).foldl
        (fun Y l => Y.writeCell (.vgpr D l) (ldVal m.vm.mem.get (a l) sz))
        (Mem.Issue.acquire (issuePre s) [.loadcnt]) := by
    rw [i1, show q.toVectorReq.laneMask = E from hq.lanes]
    exact writeVgprResult_vload _ hq hS hS4 m.vm.mem.get i2 hD
  simp only [hW]
  subst hsz
  refine ⟨_, rfl, rfl, ?_, ?_, ?_, ?_, ?_⟩ <;> dsimp only
  · exact lload_post s _ D E _ _ rfl hvm
  · exact i3
  · exact i4
  · exact i5
  · exact LogExt.congr_right (LogExt.congr_left i7 rfl rfl rfl) rfl rfl rfl

/-! ## The machine step -/

/-- The global load at word `k`: a decoded GLOBAL load of one element of `sz` bytes (`0 < sz ≤ 4`,
zero-extended) with SADDR and no `scale_offset` whose encoding fields are `F`, the SADDR pair,
the VGPR offset and the destination owned. -/
structure VLoadOk (b : BitVec 64) (code : Array (BitVec 32)) (k n sz : Nat)
    (F : Mem.Cdna5.Flat.Fields) : Prop where
  lt : k < code.size
  spec : ∃ (d : Decode.Cdna5.DecodedInst) (name : String) (vt : Variant),
    Decode.Cdna5.decodeWindow Decode.Cdna5.gfx1250Features (code.extract k code.size) =
      .ok (d, n) ∧ d.words.size = n ∧ Machine.Cdna5.isMemClass d.cls = true ∧
    Table.forms5 d.cls = some (Mem.Cdna5.memForm name ((vloadSpec name sz).body {})) ∧
    Mem.Cdna5.Issue.metaOf (Step.Cdna5.instOfDecoded d) = some vt ∧
    vt.addressing = .global ∧ vt.info.tokens = [.loadcnt] ∧
    Mem.Cdna5.Flat.Fields.ofWords d.words = F
  pos : 0 < sz
  le4 : sz ≤ 4
  saddr : SaddrOkL F
  noScale : F.scaleOffset = false
  ownV : ownsVgpr cfg F.vaddr 1 = true
  ownD : ownsVgpr cfg F.vdst 1 = true
  dlt : F.vdst < 1024

/-- **The machine step of a per-lane global load of `sz` bytes** (`global_load_u8/u16/b32 vdst,
vaddr, s[S:S+1]`, no `scale_offset`): under VGPR-MSB mode 0, when the EXEC lanes' addresses ascend
(`LaneAsc`) and every lane's `sz` bytes are in bounds on a readable data page, the wave is the
plain issue of the writes `vloadW`. The bytes, the layout and the script stay; the code stays
loaded. -/
theorem machine_step_vload (b : BitVec 64) {code : Array (BitVec 32)}
    {st : Isa.cdna5.State cfg} {k n sz : Nat} {F : Mem.Cdna5.Flat.Fields}
    (hiss : RjIsa.Step.issuable st.slot.wave = true)
    (hrel : inp.releases st.cu.steps = []) (hidle : Idle st) (hl : Loaded b code st)
    (hS : VLoadOk b code k n sz F) (hpc : st.slot.wave.pc.toNat = b.toNat + 4 * k)
    (hm : st.slot.wave.vgprMsbMode = 0)
    (hasc : LaneAsc st.slot.wave.execMask
      (laneAddrs st.slot.wave F.saddr F.vaddr 1 (Mem.Cdna5.Flat.signedIoffset F)) sz)
    (htop : ∀ l < 32, st.slot.wave.execMask.getLsbD l = true →
      laneAddrs st.slot.wave F.saddr F.vaddr 1 (Mem.Cdna5.Flat.signedIoffset F) l + sz ≤ 2 ^ 64)
    (hdata : ∀ l < 32, st.slot.wave.execMask.getLsbD l = true → ∀ x,
      laneAddrs st.slot.wave F.saddr F.vaddr 1 (Mem.Cdna5.Flat.signedIoffset F) l ≤ x →
      x < laneAddrs st.slot.wave F.saddr F.vaddr 1 (Mem.Cdna5.Flat.signedIoffset F) l + sz →
        DataOk st.cu.mem.vm.layout .read x)
    (hs : Scripted st.cu.mem.vm) (hvm : st.slot.wave.wait.vmcnt.toNat < 63) :
    ∃ u, (mmachine cfg Table.forms5 inp).step b () st = .next u ∧
      u.slot.wave = issuePost st.slot.wave (vloadW st.cu.mem.vm.mem.get st.slot.wave.execMask
        (laneAddrs st.slot.wave F.saddr F.vaddr 1 (Mem.Cdna5.Flat.signedIoffset F)) F.vdst sz) n ∧
      u.cu.cursor = st.cu.cursor ∧ Idle u ∧ Loaded b code u ∧
      u.cu.mem.vm.mem = st.cu.mem.vm.mem ∧
      u.cu.mem.vm.layout = st.cu.mem.vm.layout ∧ Scripted u.cu.mem.vm ∧
      LogExt st.cu.mem.vm u.cu.mem.vm
        (Verify.AccessLog.laneKeys st.cu.mem.vm.layout.pageBytes .read st.slot.wave.execMask
          (laneAddrs st.slot.wave F.saddr F.vaddr 1 (Mem.Cdna5.Flat.signedIoffset F)) sz) := by
  obtain ⟨d, name, vt, hd, hsz, hmc, hform, hmeta, hva, htok, hF⟩ := hS.spec
  have hpg : 0 < st.cu.mem.vm.layout.pageBytes := hl.lines.1
  obtain ⟨hrun, hq⟩ := vloadReq_of name sz F st.slot.wave hm hS.saddr hS.noScale hS.ownV
  have hbody : (ExceptT.run ((vloadSpec name sz).body {} cfg (Step.Cdna5.instOfDecoded d))).run
      (readLoc st.slot.wave) =
      .ok { result := { writes := [] }
            req := some (.global (vloadQS name sz F st.slot.wave)) } := by
    rw [spec_body]
    have hw : (Step.Cdna5.instOfDecoded d).words = d.words := rfl
    rw [hw, hF, hrun]
  have key : ∀ w ic vm, fetch st.cu.icache st.cu.mem.vm st.slot.wave.pc.toNat = .ok (w, ic, vm) →
      Decode.Cdna5.decodeWindow Decode.Cdna5.gfx1250Features w = .ok (d, n) →
      vm.layout = st.cu.mem.vm.layout → vm.mem = st.cu.mem.vm.mem →
      vm.script = st.cu.mem.vm.script →
      ∃ dn, Machine.Cdna5.memIssueAll cfg Table.forms5 w st.slot.wave { st.cu.mem with vm } =
        .ok (.done dn) ∧ dn.fx.cancelled = false ∧
        dn.post = issuePost st.slot.wave (vloadW st.cu.mem.vm.mem.get st.slot.wave.execMask
          (laneAddrs st.slot.wave F.saddr F.vaddr 1 (Mem.Cdna5.Flat.signedIoffset F)) F.vdst sz)
          n ∧
        dn.mem.vm.mem = st.cu.mem.vm.mem ∧
        dn.mem.vm.layout = st.cu.mem.vm.layout ∧ Scripted dn.mem.vm ∧
        LogExt vm dn.mem.vm (Verify.AccessLog.laneKeys st.cu.mem.vm.layout.pageBytes .read
          st.slot.wave.execMask
          (laneAddrs st.slot.wave F.saddr F.vaddr 1 (Mem.Cdna5.Flat.signedIoffset F)) sz) := by
    intro w ic vm hf hdw hvl hvm' hvs'
    have hs' : Scripted vm := fun j => by
      show vm.script j = _
      rw [hvs']; exact hs j
    have hbl : (ExceptT.run ((vloadSpec name sz).body {} cfg (Step.Cdna5.instOfDecoded d))).run
        (readLoc (Mem.Cdna5.lockedPre st.slot.wave)) =
        .ok { result := { writes := [] }
              req := some (.global (vloadQS name sz F st.slot.wave)) } := by
      rw [readLoc_lockedPre]; exact hbody
    have ht : Machine.Cdna5.handsOverTensor cfg Table.forms5 w st.slot.wave = false :=
      handsOverTensor_memForm hdw hform hbl (fun _ h => by cases h)
    rw [Verify.MachineCdna5Mem.memIssueAll_of_not_tensor _ ht]
    obtain ⟨dn, h1, h2, h3, h4, h5, h6, h7⟩ := memIssue_vload (m := { st.cu.mem with vm })
      hdw hsz hform hmeta hva htok hbody hq hS.pos hS.le4 hasc hS.ownD htop
      (fun l h1 h2 x h3 h4 => by
        show DataOk vm.layout .read x; rw [hvl]; exact hdata l h1 h2 x h3 h4) hs'
      (by show 0 < vm.layout.pageBytes; rw [hvl]; exact hpg) hvm
    refine ⟨dn, h1, h2, ?_, ?_, ?_, h6, ?_⟩
    · rw [h3]; show issuePost _ (vloadW vm.mem.get _ _ _ _) n = _; rw [hvm']
    · rw [h4]; exact hvm'
    · rw [h5]; exact hvl
    · have e : vm.layout.pageBytes = st.cu.mem.vm.layout.pageBytes := by rw [hvl]
      rw [Verify.AccessLog.laneOrderedRuns_laneArr hS.pos hq.addr] at h7
      exact e ▸ h7
  obtain ⟨w, ic, vm, hf, hdw, hvl, hvm', hvs'⟩ := fetch_decode hl hS.lt hpc hd
  obtain ⟨dn, h1, h2, h3, h4, h5, h6, h7⟩ := key w ic vm hf hdw hvl hvm' hvs'
  have hfl : LogExt st.cu.mem.vm vm [] :=
    Verify.AccessLog.fetch_lines_log hl.fit hl.lines hS.lt (by rw [← hpc]; exact hf)
  have hpw : Auto.PlainW (vloadW st.cu.mem.vm.mem.get st.slot.wave.execMask
      (laneAddrs st.slot.wave F.saddr F.vaddr 1 (Mem.Cdna5.Flat.signedIoffset F)) F.vdst sz) :=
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

/-- The per-lane global load of `sz` bytes at word `k`: `VLoadOk` with the destination `D`, the
SADDR `S`, the VGPR offset `V` and the offset field `ioff`. -/
def VLoadAt (b : BitVec 64) (code : Array (BitVec 32)) (k n D S V sz : Nat) (ioff : BitVec 64) :
    Prop :=
  ∃ F, VLoadOk b code k n sz F ∧ F.vdst = D ∧ F.saddr = S ∧ F.vaddr = V ∧
    Mem.Cdna5.Flat.signedIoffset F = ioff

/-! ## One step of the run invariant -/

section
open RjIsa.Logic.Examples.Cdna5 (execOf)

/-- **A per-lane global load of `sz` bytes keeps the run invariant**: the wave is the plain issue
of the writes `vloadW M (execOf s) (laneAddrs ..) D sz` (each EXEC lane of `v[D]` gets the `sz`
bytes of `M` at its lane address, zero-extended), the bytes stay. -/
theorem minv_vload_log (hrel : ∀ k, inp.releases k = []) {b : BitVec 64}
    {code : Array (BitVec 32)} {w0 : WaitCounters} {L : Layout} {st : Isa.cdna5.State cfg}
    {s : WaveState cfg} {M : Bytes} {k n D S V sz : Nat} {ioff : BitVec 64}
    (hroom : w0.vmcnt.toNat < 63) (hS : VLoadAt b code k n D S V sz ioff)
    (hc : LaneAsc (execOf s) (laneAddrs s S V 1 ioff) sz)
    (ha : ∀ l < 32, (execOf s).getLsbD l = true →
      AccessOk L ⟨.read, laneAddr s S V 1 ioff l, sz⟩)
    (hJ : MInv inp b code w0 L st s M) (hpc : s.pc = b + BitVec.ofNat 64 (4 * k)) :
    ∃ u, (mmachine cfg Table.forms5 inp).step b () st = .next u ∧
      MInv inp b code w0 L u (issuePost s (vloadW M (execOf s) (laneAddrs s S V 1 ioff) D sz) n)
        M ∧
      LogExt st.cu.mem.vm u.cu.mem.vm
        (Verify.AccessLog.laneKeys L.pageBytes .read (execOf s) (laneAddrs s S V 1 ioff) sz) := by
  obtain ⟨F, hS, hFD, hFS, hFV, hFI⟩ := hS
  have hfit : b.toNat + 4 * code.size + 16 ≤ 2 ^ 64 := hJ.loaded.fit
  have hpc' : st.slot.wave.pc.toNat = b.toNat + 4 * k := by
    rw [← MachineLift.withClocks_pc (inp := inp) st.cu.cursor, hJ.wave, hpc,
      pc_toNat hfit (Nat.le_of_lt hS.lt)]
  have hw : st.slot.wave.wait = w0 := by rw [← hJ.wait, ← hJ.wave]; rfl
  have hrc : ∀ x, st.slot.wave.readCell x = s.readCell x := fun x => by
    rw [← hJ.wave, readCell_withClocks]
  have hex : st.slot.wave.execMask = execOf s := by
    rw [show execOf s = s.execMask from Vint.execMaskP_readLoc s, ← hJ.wave]; rfl
  have haddr : laneAddrs st.slot.wave F.saddr F.vaddr 1
      (Mem.Cdna5.Flat.signedIoffset F) = laneAddrs s S V 1 ioff := by
    funext l
    simp only [laneAddrs, laneAddr, hrc, hFS, hFV, hFI]
  have hm : st.slot.wave.vgprMsbMode = 0 := by
    have := hJ.ready.bank
    rw [← hJ.wave] at this
    exact this
  obtain ⟨u, h1, h2, h3, h4, h5, h6, h7, h8, hlg⟩ := machine_step_vload (inp := inp) b
    (by rw [← MachineLift.issuable_withClocks (inp := inp) st.cu.cursor, hJ.wave];
        exact hJ.ready.iss)
    (hrel _) hJ.idle hJ.loaded hS hpc' hm (by rw [hex, haddr]; exact hc)
    (fun l hl he => by rw [haddr]; exact (ha l hl (by rw [← hex]; exact he)).1)
    (fun l hl he x h1 h2 => by
      rw [hJ.layout]
      rw [haddr] at h1 h2
      have := (ha l hl (by rw [← hex]; exact he)).2 (x - laneAddrs s S V 1 ioff l)
        (show _ < sz by omega)
      simp only at this
      rwa [show (laneAddr s S V 1 ioff l).toNat + (x - laneAddrs s S V 1 ioff l) = x by
        simp only [laneAddrs] at h1 ⊢; omega] at this)
    hJ.script (by rw [hw]; exact hroom)
  have hpw : Auto.PlainW (vloadW M (execOf s) (laneAddrs s S V 1 ioff) D sz) :=
    Auto.plainW_vWrites_range (by rw [← hFD]; exact hS.dlt) _ _
  have hpost : withClocks inp u.cu.cursor u.slot.wave =
      issuePost s (vloadW M (execOf s) (laneAddrs s S V 1 ioff) D sz) n := by
    rw [h2, h3, issuePost_withClocks, hJ.wave, hJ.mem, hex, haddr, hFD]
  exact ⟨u, h1, ⟨hpost, by rw [h6]; exact hJ.mem,
    RjIsa.Logic.Cdna5.Auto.ready_post' n hJ.ready hpw,
    by rw [RjIsa.Logic.Cdna5.Auto.wait_issuePost]; exact hJ.wait, h4, h5, h8,
    by rw [h7]; exact hJ.layout⟩, by rw [hJ.layout, hex, haddr] at hlg; exact hlg⟩

end

/-! ## The check -/

open RjLLVM.Gen.Target (dOf)
open RjLLVM.Gen.Target.Check (baseB baseB_sound saddrB saddrB_sound)

/-- The class of the zero-extending global load of `sz` bytes: `global_load_u8` (1535),
`global_load_u16` (1537), `global_load_b32` (1539). -/
def vloadCls : Nat → Option Nat
  | 1 => some 1535
  | 2 => some 1537
  | 4 => some 1539
  | _ => none

theorem vloadCls_sz {sz cls : Nat} (h : vloadCls sz = some cls) : 0 < sz ∧ sz ≤ 4 := by
  unfold vloadCls at h
  split at h <;> first | (cases h; done) | omega

/-- The memory forms of the loads. -/
theorem vload_form {sz cls : Nat} (h : vloadCls sz = some cls) :
    ∃ name, Table.forms5 cls = some (Mem.Cdna5.memForm name ((vloadSpec name sz).body {})) := by
  unfold vloadCls at h
  split at h
  · cases h; exact ⟨"global_load_u8", by kernel_rfl⟩
  · cases h; exact ⟨"global_load_u16", by kernel_rfl⟩
  · cases h; exact ⟨"global_load_b32", by kernel_rfl⟩
  · cases h

/-- `global_load_u8/u16/b32 vD, vV, s[S:S+1] offset:ioff` without `scale_offset` (the class of
`vloadCls sz`), `n` words at word `k`. -/
def vloadB (code : Array (BitVec 32)) (k n D S V sz : Nat) (ioff : BitVec 64) : Bool :=
  match vloadCls sz with
  | none => false
  | some cls =>
    let d := dOf cls code k n
    let F := Mem.Cdna5.Flat.Fields.ofWords d.words
    baseB code k d n && Machine.Cdna5.isMemClass cls &&
      decide ((Mem.Cdna5.Issue.metaOf (Step.Cdna5.instOfDecoded d)).map
        (fun v => (v.addressing, v.info.tokens)) = some (.global, [.loadcnt])) &&
      saddrB F && !F.scaleOffset && ownsVgpr cfg F.vaddr 1 && ownsVgpr cfg F.vdst 1 &&
      F.vdst == D && decide (D < 1024) && F.saddr == S && F.vaddr == V &&
      Mem.Cdna5.Flat.signedIoffset F == ioff

theorem vloadB_sound {code : Array (BitVec 32)} {k n D S V sz : Nat} {ioff : BitVec 64}
    (h : vloadB code k n D S V sz ioff = true) (b : BitVec 64) : VLoadAt b code k n D S V sz ioff := by
  unfold vloadB at h
  split at h
  · cases h
  · rename_i cls hcls
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, Bool.not_eq_true'] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hb, hm⟩, hmeta⟩, hF⟩, hsc⟩, hoV⟩, hoD⟩, hD⟩, hD'⟩, hS⟩, hV⟩, hI⟩ := h
    have B := baseB_sound hb
    obtain ⟨name, hform⟩ := vload_form hcls
    obtain ⟨hpos, hle⟩ := vloadCls_sz hcls
    obtain ⟨vt, hvt, hva, htk⟩ : ∃ vt, Mem.Cdna5.Issue.metaOf
        (Step.Cdna5.instOfDecoded (dOf cls code k n)) = some vt ∧
        vt.addressing = .global ∧ vt.info.tokens = [.loadcnt] := by
      revert hmeta
      cases Mem.Cdna5.Issue.metaOf (Step.Cdna5.instOfDecoded (dOf cls code k n)) with
      | none => intro h; cases h
      | some vt =>
        intro h
        have h' := Option.some.inj h
        exact ⟨vt, rfl, congrArg Prod.fst h', congrArg Prod.snd h'⟩
    exact ⟨_, ⟨B.hk, ⟨_, name, vt, B.dec, B.hsz, hm, hform, hvt, hva, htk, rfl⟩, hpos, hle,
      saddrB_sound hF, hsc, hoV, hoD, by rw [hD]; exact hD'⟩, hD, hS, hV, hI⟩

/-! ## Examples

The words of `t_max_i16_v_test_imax_sge_v3i16` and `t_cvt_f32_ubyte_load_v7i8_to_v7f32`
(PR 252830, `O3-sdag`), assembled with the pinned `llvm-mc` (`scripts/asm_words.py`). -/

/-- `t_max_i16_v_test_imax_sge_v3i16`. -/
def exMaxI16 : Array (BitVec 32) := #[
  0xB9800641#32, 0x00000001#32, 0xBEC00180#32, 0x7E000000#32, 0xEE174040#32, 0x00040000#32,
  0x00000000#32, 0xBF850001#32, 0xF4104100#32, 0xF8000000#32, 0xF4102080#32, 0xF8000010#32,
  0x30000083#32, 0xBFC70000#32, 0xBF850003#32, 0xEE048006#32, 0x00000001#32, 0x00000400#32,
  0xEE048002#32, 0x00000002#32, 0x00000400#32, 0xEE050002#32, 0x00000003#32, 0x00000000#32,
  0xEE050006#32, 0x00000004#32, 0x00000000#32, 0xBFC00002#32, 0xCC074001#32, 0x1A020501#32,
  0xBFC00000#32, 0xCC074002#32, 0x1A020704#32, 0xBF850001#32, 0xEE064004#32, 0x00800000#32,
  0x00000400#32, 0xEE068004#32, 0x01000000#32, 0x00000000#32, 0xBFB00000#32]

/-- `t_cvt_f32_ubyte_load_v7i8_to_v7f32`. -/
def exCvtUbyte : Array (BitVec 32) := #[
  0xB9800641#32, 0x00000001#32, 0xBEC00180#32, 0x7E000000#32, 0xEE174040#32, 0x00040000#32,
  0x00000000#32, 0xF4104000#32, 0xF8000000#32, 0xCF448083#32, 0x00000080#32, 0x09000007#32,
  0xBFC70000#32, 0xBF850002#32, 0xEE040002#32, 0x00000000#32, 0x00000607#32, 0xEE050002#32,
  0x00000008#32, 0x00000007#32, 0xEE048002#32, 0x00000004#32, 0x00000407#32, 0xBFC00002#32,
  0x7E0C2300#32, 0xBFC00001#32, 0x7E062908#32, 0xBFC00000#32, 0x7E0A2504#32, 0x7E082304#32,
  0x7E042708#32, 0x7E022508#32, 0x7E002308#32, 0xBF850001#32, 0xEE070000#32, 0x02000000#32,
  0x00001009#32, 0xEE074000#32, 0x00000000#32, 0x00000009#32, 0xBFB00000#32]

-- global_load_u16 v1, v0, s[6:7] offset:4
example : vloadB exMaxI16 15 3 1 6 0 2 4#64 = true := by decide +kernel
-- global_load_u16 v2, v0, s[2:3] offset:4
example : vloadB exMaxI16 18 3 2 2 0 2 4#64 = true := by decide +kernel
-- global_load_b32 v3, v0, s[2:3]
example : vloadB exMaxI16 21 3 3 2 0 4 0#64 = true := by decide +kernel
-- global_load_b32 v4, v0, s[6:7]
example : vloadB exMaxI16 24 3 4 6 0 4 0#64 = true := by decide +kernel
-- global_load_u8 v0, v7, s[2:3] offset:6
example : vloadB exCvtUbyte 14 3 0 2 7 1 6#64 = true := by decide +kernel
-- global_load_b32 v8, v7, s[2:3]
example : vloadB exCvtUbyte 17 3 8 2 7 4 0#64 = true := by decide +kernel
-- global_load_u16 v4, v7, s[2:3] offset:4
example : vloadB exCvtUbyte 20 3 4 2 7 2 4#64 = true := by decide +kernel
-- the wrong size, the wrong offset, a store
example : vloadB exMaxI16 15 3 1 6 0 4 4#64 = false := by decide +kernel
example : vloadB exMaxI16 15 3 1 6 0 2 0#64 = false := by decide +kernel
example : vloadB exMaxI16 34 3 0 4 0 2 4#64 = false := by decide +kernel

end RjLLVM.Gen.Vec.Target
