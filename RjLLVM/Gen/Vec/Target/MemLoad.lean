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
    {a : Nat → Nat} {sz : Nat} (hS : 0 < sz) (hr : ∀ j, resp.getD j 0 = vloadResp g E a sz j)
    {l : Nat} (hl : l ∈ Lanes.lanesOf E.toNat 32) :
    BitVec.ofNat 32 (leValue (slice resp (l * sz) sz)) = ldVal g (a l) sz := by
  have _ := hS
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
  rw [slice_vload hS hr hl]

end RjLLVM.Gen.Vec.Target
