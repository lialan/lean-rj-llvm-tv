-- SPDX-License-Identifier: MIT
import RjLLVM.Gen.Vec.Target.MemLoad

/-!
# The vector class, target side: the machine step of a per-lane global store of 2, 4, 12 or 16 bytes

`global_store_b16` (class 1544, shape `.storeSub 2 0`), `global_store_b32` (1545, `.store 1`),
`global_store_b96` (1547, `.store 3`) and `global_store_b128` (1548, `.store 4`) with SADDR
`s[S:S+1]`, the VGPR offset `v[V]`, no `scale_offset` and the offset field `ioff`: every EXEC lane
`l` writes the `sz` bytes `laneByte s R l j` (`j < sz`; byte `j % 4` of `v[R + j / 4]`) at
`laneAddr s S V 1 ioff l`.

This is `RjIsa.Logic.Cdna5.Lift.LaneStore` (one or two dwords) with the access size `sz` in place
of `4 * cnt`:

* `VStoreSpec`: the descriptors of the four classes; `vstoreReq_of`: their bodies form the request
  of `gaddrReqS` with a payload whose slot `l` holds the bytes `laneByte s R l j` (`VStoreReq`):
  `storeDataP` of 1 to 4 dwords (`storeDataP_getD4`) or `subDwordStoreDataP` of 2 bytes
  (`subDwordStoreDataP_getD`);
* `texelAccess_vstore`, `memIssue_vstore`: when the EXEC lanes ascend (`LaneAsc`) the transfers
  write the lanes' bytes in ascending lane order (`lstoreMem`);
* `machine_step_vstore`, `minv_vstore_log`: the machine step and the step of the run invariant;
* `vstoreB`, `vstoreB_sound`: the Boolean check of the instruction at word `k`.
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

/-! ## The bodies -/

/-- A GLOBAL store descriptor of the low two bytes of one data VGPR (`global_store_b16`). -/
def vstoreSubSpec (name : String) : Mem.Cdna5.Flat.Spec :=
  { name, seg := .global, shape := .storeSub 2 0, elemSize := 2, numElems := 1 }

/-- The descriptors of the stores of `sz` bytes: `global_store_b16` (`sz = 2`) and
`global_store_b32` .. `_b128` (`sz = 4 * n`, `n` dwords). -/
def VStoreSpec (name : String) (sz : Nat) (sp : Mem.Cdna5.Flat.Spec) : Prop :=
  (sz = 2 ∧ sp = vstoreSubSpec name) ∨
    ∃ n, (n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4) ∧ sz = 4 * n ∧ sp = gstoreSpec name n

set_option maxHeartbeats 1000000 in
/-- **The body of `global_store_b16` with SADDR**: the request of `gaddrReqS` with the payload of
`subDwordStoreDataP`. -/
theorem vstoreSub_runS (name : String) (F : Mem.Cdna5.Flat.Fields) (s : WaveState cfg)
    (V R : Nat) (hF : SaddrOkL F)
    (hV : (Mem.Cdna5.Flat.vgprP F.vaddr .src0).run (readLoc s) = V)
    (hR : (Mem.Cdna5.Flat.vgprP F.vsrc .src1).run (readLoc s) = R) :
    ((vstoreSubSpec name).run {} cfg F).run (readLoc s) =
      { result := { writes := [], events := [] },
        req := some (.global { gaddrReqS F s ((vstoreSubSpec name).baseReq F) V with
          storeData := (subDwordStoreDataP cfg R 2 0 s.execMask).run (readLoc s) }) } := by
  have hg : ∀ env, _ := fun env =>
    gaddr_runS env F s ((vstoreSubSpec name).baseReq F) V rfl hF hV
  simp only [vstoreSubSpec] at hg
  simp [Mem.Cdna5.Flat.Spec.run, vstoreSubSpec, Mem.Cdna5.Flat.Spec.setsDst,
    Mem.Cdna5.Flat.Spec.transposeEventsP, hg, hR, Vint.execMaskP_readLoc]

/-! ## The payloads -/

theorem storeDataP_three (s : WaveState cfg) (R : Nat) (E : BitVec 64) :
    (storeDataP cfg R 3 E).run (readLoc s) =
      laneMajorBytes 32 3 E fun r l =>
        ([(regionLanesP cfg R 3 E 0).run (readLoc s),
          (regionLanesP cfg R 3 E 1).run (readLoc s),
          (regionLanesP cfg R 3 E 2).run (readLoc s)].getD r fun _ => 0) l := by
  simp [storeDataP, List.range_succ, List.forIn_cons]
  rfl

theorem storeDataP_four (s : WaveState cfg) (R : Nat) (E : BitVec 64) :
    (storeDataP cfg R 4 E).run (readLoc s) =
      laneMajorBytes 32 4 E fun r l =>
        ([(regionLanesP cfg R 4 E 0).run (readLoc s),
          (regionLanesP cfg R 4 E 1).run (readLoc s),
          (regionLanesP cfg R 4 E 2).run (readLoc s),
          (regionLanesP cfg R 4 E 3).run (readLoc s)].getD r fun _ => 0) l := by
  simp [storeDataP, List.range_succ, List.forIn_cons]
  rfl

/-- The payload of a store of `n` (1 to 4) owned data VGPRs from `R`: lane `l`'s bytes are
`laneByte`. -/
theorem storeDataP_getD4 (s : WaveState cfg) (R n : Nat) (E : BitVec 64)
    (hn : n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4)
    (ho : ownsVgpr cfg R n = true) {l j : Nat} (hl : l < 32) (hE : E.getLsbD l = true)
    (hj : j < 4 * n) :
    ((storeDataP cfg R n E).run (readLoc s)).getD (l * (4 * n) + j) 0 = laneByte s R l j := by
  rcases hn with rfl | rfl | rfl | rfl
  · exact storeDataP_getD s R 1 E (.inl rfl) ho hl hE hj
  · exact storeDataP_getD s R 2 E (.inr rfl) ho hl hE hj
  · rw [storeDataP_three, laneMajorBytes_getD32 _ _ _ hl hj, ite_eq_left hE]
    have e : j / 4 = 0 ∨ j / 4 = 1 ∨ j / 4 = 2 := by omega
    rcases e with e | e | e <;> rw [e] <;>
      simp only [List.getD_cons_succ, List.getD_cons_zero] <;>
      rw [regionLanesP_run5 s R 3 E _ ho hl hE, laneByte, e]
  · rw [storeDataP_four, laneMajorBytes_getD32 _ _ _ hl hj, ite_eq_left hE]
    have e : j / 4 = 0 ∨ j / 4 = 1 ∨ j / 4 = 2 ∨ j / 4 = 3 := by omega
    rcases e with e | e | e | e <;> rw [e] <;>
      simp only [List.getD_cons_succ, List.getD_cons_zero] <;>
      rw [regionLanesP_run5 s R 4 E _ ho hl hE, laneByte, e]

theorem size_storeDataP4 (s : WaveState cfg) (R n : Nat) (E : BitVec 64)
    (hn : n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4) :
    ((storeDataP cfg R n E).run (readLoc s)).size = 32 * (4 * n) := by
  rcases hn with rfl | rfl | rfl | rfl
  · exact size_storeDataP s R 1 E (.inl rfl)
  · exact size_storeDataP s R 2 E (.inr rfl)
  · rw [storeDataP_three, size_laneMajorBytes32]
  · rw [storeDataP_four, size_laneMajorBytes32]

theorem subDwordStoreDataP_run (s : WaveState cfg) (R : Nat) (E : BitVec 64) :
    (subDwordStoreDataP cfg R 2 0 E).run (readLoc s) =
      ((List.range 32).flatMap fun l => if E.getLsbD l then
        (le32 ((regionLanesP cfg R 1 E 0).run (readLoc s) l >>> 0)).take 2
        else List.replicate 2 (0 : BitVec 8)).toArray := by
  simp [subDwordStoreDataP]
  rfl

/-- The payload of `global_store_b16` from the owned data VGPR `R`: lane `l`'s two bytes are
`laneByte`. -/
theorem subDwordStoreDataP_getD (s : WaveState cfg) (R : Nat) (E : BitVec 64)
    (ho : ownsVgpr cfg R 1 = true) {l j : Nat} (hl : l < 32) (hE : E.getLsbD l = true)
    (hj : j < 2) :
    ((subDwordStoreDataP cfg R 2 0 E).run (readLoc s)).getD (l * 2 + j) 0 = laneByte s R l j := by
  have hin : ∀ l, (if E.getLsbD l then
      (le32 ((regionLanesP cfg R 1 E 0).run (readLoc s) l >>> 0)).take 2
      else List.replicate 2 (0 : BitVec 8)).length = 2 := by
    intro l; split <;> simp [le32]
  obtain ⟨-, h2⟩ := flatMap_block _ 2 hin 32
  have e1 : j / 4 = 0 := by omega
  have e2 : j % 4 = j := by omega
  rw [subDwordStoreDataP_run, Array.getD_eq_getD_getElem?, List.getElem?_toArray, h2 l hl j hj,
    ite_eq_left hE, regionLanesP_run5 s R 1 E 0 ho hl hE, BitVec.ushiftRight_zero,
    List.getElem?_take, ite_eq_left hj, Verify.MachineMem.le32_byte _ _ (by omega), laneByte, e1,
    e2]

theorem size_subDwordStoreDataP (s : WaveState cfg) (R : Nat) (E : BitVec 64) :
    ((subDwordStoreDataP cfg R 2 0 E).run (readLoc s)).size = 32 * 2 := by
  have hin : ∀ l, (if E.getLsbD l then
      (le32 ((regionLanesP cfg R 1 E 0).run (readLoc s) l >>> 0)).take 2
      else List.replicate 2 (0 : BitVec 8)).length = 2 := by
    intro l; split <;> simp [le32]
  rw [subDwordStoreDataP_run, List.size_toArray, (flatMap_block _ 2 hin 32).1]

/-! ## The request -/

/-- The request of a plain global store of `S` bytes per lane on the lanes of `E`, lane `l` at
`a l`, lane `l`'s byte `j` being `byte l j`. -/
structure VStoreReq (q : Mem.Cdna5.VectorReq) (E : BitVec 64) (a : Nat → Nat) (S : Nat)
    (byte : Nat → Nat → BitVec 8) : Prop where
  lanes : q.laneMask = E
  wf : q.wfSize = 32
  stride : q.numElems * q.elemSize = S
  pos : 0 < S
  addr : ∀ l ∈ Lanes.lanesOf E.toNat 32, Lanes.addr q.addrs l = a l
  data : ∀ l ∈ Lanes.lanesOf E.toNat 32, ∀ j < S, q.storeData.getD (l * S + j) 0 = byte l j
  size : q.storeData.size = 32 * S
  isLoad : q.isLoad = false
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

/-- Lane `l`'s address in the request of `gaddrReqS` without `scale_offset`. -/
theorem gaddrReqS_lane (F : Mem.Cdna5.Flat.Fields) (s : WaveState cfg) (d : Mem.Cdna5.VectorReq)
    {q : Mem.Cdna5.VectorReq} (hq : q.perLaneAddr = (gaddrReqS F s d F.vaddr).perLaneAddr)
    (hsc : F.scaleOffset = false) (hoV : ownsVgpr cfg F.vaddr 1 = true) {l : Nat}
    (hl : l ∈ Lanes.lanesOf s.execMask.toNat 32) :
    Lanes.addr q.addrs l = laneAddrs s F.saddr F.vaddr 1 (Mem.Cdna5.Flat.signedIoffset F) l := by
  obtain ⟨hl1, hl2⟩ := mem_lanesOf.1 hl
  have hE : s.execMask.getLsbD l = true := by rw [← BitVec.testBit_toNat]; exact hl2
  rw [Verify.MachineMem.addrs_getD _ (by omega)]
  have ha : Mem.Cdna5.Flat.active cfg s.execMask l = true := by
    simp [Mem.Cdna5.Flat.active, hE]
    exact hl1
  show (q.perLaneAddr[l]'(by omega)).toNat = _
  simp only [hq]
  show ((Vector.ofFn fun l : Fin 64 =>
    if Mem.Cdna5.Flat.active cfg s.execMask l.val then
      pack (s.readCell (.sgpr (F.saddr + 1))) (s.readCell (.sgpr F.saddr)) +
        ((regionLanesP cfg F.vaddr 1 s.execMask 0).run (readLoc s) l.val).signExtend 64 *
          BitVec.ofNat 64 (if F.scaleOffset then d.elemSize * d.numElems else 1) +
          Mem.Cdna5.Flat.signedIoffset F
    else _)[l]'(by omega)).toNat = _
  rw [Vector.getElem_ofFn]
  simp only [ha, ↓reduceIte, hsc, Bool.false_eq_true]
  rw [regionLanesP_run5 s F.vaddr 1 s.execMask 0 hoV hl1 hE]
  rfl

/-- **The request of a GLOBAL store of `sz` bytes** (`VStoreSpec`) with SADDR and no
`scale_offset`, under VGPR-MSB mode 0: every EXEC lane stores the bytes `laneByte s F.vsrc l j`
(`j < sz`) at its lane address (scale 1). -/
theorem vstoreReq_of {name : String} {sz : Nat} {sp : Mem.Cdna5.Flat.Spec}
    (hsp : VStoreSpec name sz sp) (F : Mem.Cdna5.Flat.Fields) (s : WaveState cfg)
    (hm : s.vgprMsbMode = 0) (hF : SaddrOkL F) (hsc : F.scaleOffset = false)
    (hoV : ownsVgpr cfg F.vaddr 1 = true) (hoR : ownsVgpr cfg F.vsrc ((sz + 3) / 4) = true) :
    ∃ q, (sp.run {} cfg F).run (readLoc s) =
      { result := { writes := [], events := [] }, req := some (.global q) } ∧
    VStoreReq q s.execMask (laneAddrs s F.saddr F.vaddr 1 (Mem.Cdna5.Flat.signedIoffset F)) sz
      (laneByte s F.vsrc) := by
  rcases hsp with ⟨rfl, rfl⟩ | ⟨n, hn, rfl, rfl⟩
  · refine ⟨_, vstoreSub_runS name F s F.vaddr F.vsrc hF (vgprP_run s hm _ _)
      (vgprP_run s hm _ _), ?_⟩
    refine ⟨rfl, rfl, rfl, by decide,
      fun l hl => gaddrReqS_lane F s ((vstoreSubSpec name).baseReq F) rfl hsc hoV hl, ?_, ?_, rfl,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · intro l hl j hj
      obtain ⟨hl1, hl2⟩ := mem_lanesOf.1 hl
      have hE : s.execMask.getLsbD l = true := by rw [← BitVec.testBit_toNat]; exact hl2
      exact subDwordStoreDataP_getD s F.vsrc s.execMask hoR hl1 hE hj
    · exact size_subDwordStoreDataP s F.vsrc s.execMask
  · have hoR' : ownsVgpr cfg F.vsrc n = true := by
      have e : (4 * n + 3) / 4 = n := by omega
      rw [e] at hoR; exact hoR
    refine ⟨_, gstore_runS name n F s F.vaddr F.vsrc hF (vgprP_run s hm _ _)
      (vgprP_run s hm _ _), ?_⟩
    refine ⟨rfl, rfl, by show n * 4 = 4 * n; omega, by omega,
      fun l hl => gaddrReqS_lane F s ((gstoreSpec name n).baseReq F) rfl hsc hoV hl, ?_, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      rfl, rfl, rfl, rfl⟩
    · intro l hl j hj
      obtain ⟨hl1, hl2⟩ := mem_lanesOf.1 hl
      have hE : s.execMask.getLsbD l = true := by rw [← BitVec.testBit_toNat]; exact hl2
      exact storeDataP_getD4 s F.vsrc n s.execMask hn hoR' hl1 hE hj
    · exact size_storeDataP4 s F.vsrc n s.execMask hn

/-! ## The transfers -/

/-- The request list of a store whose EXEC lanes ascend: one request per lane-ordered run. -/
theorem reqsOf_vstore {q : Mem.Cdna5.VectorReq} {E : BitVec 64} {a : Nat → Nat} {S : Nat}
    {byte : Nat → Nat → BitVec 8} (h : VStoreReq q E a S byte) (hasc : LaneAsc E a S)
    (htop : ∀ l < 32, E.getLsbD l = true → a l + S ≤ 2 ^ 64) :
    Verify.MachineMem.reqsOf q.toVectorReq E =
      { requests := ((Lanes.laneOrderedRuns q.toVectorReq.addrs E.toNat 32 S).map
          (runReq S)).toArray } := by
  have hS : 0 < S := h.pos
  have hlane : ∀ l < 32, E.toNat.testBit l = true →
      Lanes.addr q.toVectorReq.addrs l = a l := fun l h1 h2 => h.addr l (mem_lanesOf.2 ⟨h1, h2⟩)
  unfold Verify.MachineMem.reqsOf
  by_cases hE : (E != 0) = true
  · rw [ite_eq_left hE]
    unfold appendRequests
    have hel : q.toVectorReq.elementLaneMasks = #[] := h.elems
    simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, hel, Array.isEmpty_empty,
      Bool.not_true]
    have hst : q.toVectorReq.numElems * q.toVectorReq.elemSize = S := h.stride
    have hwf : q.toVectorReq.wfSize = 32 := h.wf
    rw [hst, hwf, coalescedRuns_asc hS
      (fun p l hpl hl hp hlb => by
        have hp32 : p < 32 := by omega
        rw [hlane p hp32 hp, hlane l hl hlb]
        exact hasc p l hpl hl (by rw [← BitVec.testBit_toNat]; exact hp)
          (by rw [← BitVec.testBit_toNat]; exact hlb))
      (fun l hl hlb => by
        rw [hlane l hl hlb]; exact htop l hl (by rw [← BitVec.testBit_toNat]; exact hlb))]
    rw [foldl_add_req (runReq S) (fun p r hr => by simp only [hr, ↓reduceIte]; rfl)
      (fun r hr => ((laneOrderedRuns_runs _ _ _ hS).1 r hr).1)]
    show ({ requests := #[] ++ _ } : Progress) = _
    rw [Array.empty_append]
  · have hz : E = 0 := by simpa using hE
    rw [ite_eq_right hE, hz]
    have : Lanes.lanesOf (0 : BitVec 64).toNat 32 = [] := lanesOf_nil_of_mod (by simp)
    unfold Lanes.laneOrderedRuns
    rw [this]
    rfl

/-- The transfers of a store of `S` bytes per lane whose EXEC lanes ascend complete and write
`lstoreMem`. -/
theorem texelAccess_vstore {c : WaveConfig} (s : WaveState c) {q : Mem.Cdna5.VectorReq}
    {E : BitVec 64} {a : Nat → Nat} {S : Nat} {byte : Nat → Nat → BitVec 8}
    (h : VStoreReq q E a S byte) (hasc : LaneAsc E a S) (pc : BitVec 64) (m : MemSys)
    (htop : ∀ l < 32, E.getLsbD l = true → a l + S ≤ 2 ^ 64)
    (hdata : ∀ l < 32, E.getLsbD l = true → ∀ x, a l ≤ x → x < a l + S →
      DataOk m.vm.layout .write x)
    (hs : Scripted m.vm) (hp : 0 < m.vm.layout.pageBytes) :
    ∃ st' m', texelAccess s ({ req := q.toVectorReq, pipe := .global, issuePc := pc } : VState) m E =
      (.complete, none, st', m') ∧ st'.req = q.toVectorReq ∧
      m'.vm.mem.get = lstoreMem m.vm.mem.get E a S byte ∧
      m'.vm.layout = m.vm.layout ∧ Scripted m'.vm ∧ m'.lds = m.lds ∧
      LogExt m.vm m'.vm ((Lanes.laneOrderedRuns q.toVectorReq.addrs E.toNat 32 S).flatMap
        fun r => transferKeys m.vm.layout.pageBytes .write r.address r.size) := by
  have hS : 0 < S := h.pos
  rw [Verify.MachineMem.texelAccess_store_eq s _ m E h.scratch h.swizzle h.atomic h.isLoad rfl,
    reqsOf_vstore h hasc htop]
  obtain ⟨hR, hflat⟩ := laneOrderedRuns_runs q.toVectorReq.addrs E.toNat 32 hS
  generalize Lanes.laneOrderedRuns q.toVectorReq.addrs E.toNat 32 S = R at hR hflat
  have hlane : ∀ r ∈ R, ∀ i < r.size / S, r.firstLane + i ∈ Lanes.lanesOf E.toNat 32 := by
    intro r hr i hi
    rw [← hflat]
    exact List.mem_flatMap.2 ⟨r, hr, by simp [runLanes]; omega⟩
  have hE : ∀ l ∈ Lanes.lanesOf E.toNat 32, l < 32 ∧ E.getLsbD l = true := by
    intro l hl
    obtain ⟨h1, h2⟩ := mem_lanesOf.1 hl
    exact ⟨h1, by rw [← BitVec.testBit_toNat]; exact h2⟩
  have hsz : q.toVectorReq.storeData.size = 32 * S := h.size
  have hW : ∀ r ∈ (R.map (runReq S)).toArray.toList.drop 0,
      WReqOk m.vm.layout q.toVectorReq.storeData.size r := fun r hr => by
      simp only [List.drop_zero, List.mem_map] at hr
      obtain ⟨r0, hr0, rfl⟩ := hr
      obtain ⟨-, k, hk, hsize, ha⟩ := hR r0 hr0
      have hdiv : r0.size / S = k := by rw [hsize, Nat.mul_div_cancel _ hS]
      have hin : ∀ i < k, r0.firstLane + i ∈ Lanes.lanesOf E.toNat 32 :=
        fun i hi => hlane r0 hr0 i (by omega)
      have haddr : ∀ i < k, a (r0.firstLane + i) = r0.address + i * S := fun i hi => by
        rw [← h.addr _ (hin i hi)]; exact ha i hi
      obtain ⟨hl32, hlE⟩ := hE _ (hin (k - 1) (by omega))
      have htk := htop _ hl32 hlE
      rw [haddr (k - 1) (by omega)] at htk
      have e1 : (k - 1) * S + S = k * S := by
        obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
        rw [Nat.add_sub_cancel]
        exact (Nat.succ_mul k' S).symm
      refine ⟨rfl, ?_, ?_, fun x h1 h2 => ?_⟩
      · show r0.firstLane * S + r0.size ≤ q.toVectorReq.storeData.size
        rw [hsz, hsize, ← Nat.add_mul, Nat.mul_comm 32 S, Nat.mul_comm _ S]
        exact Nat.mul_le_mul_left S (by omega : r0.firstLane + k ≤ 32)
      · show r0.address + r0.size ≤ 2 ^ 64
        rw [hsize]; omega
      · simp only [runReq] at h1 h2
        rw [hsize] at h2
        have hd := Nat.div_add_mod (x - r0.address) S
        have hm := Nat.mod_lt (x - r0.address) hS
        generalize (x - r0.address) / S = i at hd
        have hik : i < k := by
          refine Nat.lt_of_not_le fun hki => ?_
          have := Nat.mul_le_mul_right S hki
          rw [Nat.mul_comm S i] at hd
          omega
        obtain ⟨hl1, hl2⟩ := hE _ (hin i hik)
        refine hdata _ hl1 hl2 x ?_ ?_ <;> rw [haddr i hik] <;> rw [Nat.mul_comm S i] at hd <;>
          omega
  obtain ⟨t1, t0, t2, t3, t4, t5⟩ := transferRequests_writes m.vm.layout hp
    ((R.map (runReq S)).toArray.size + 1)
    { req := q.toVectorReq, pipe := .global, issuePc := pc,
      progress := { requests := (R.map (runReq S)).toArray } }
    m hW rfl h.isLoad (by simp) rfl hs
  obtain ⟨-, lg, -, -⟩ := Verify.AccessLog.transferRequests_log m.vm.layout hp .write
    ((R.map (runReq S)).toArray.size + 1)
    { req := q.toVectorReq, pipe := .global, issuePc := pc,
      progress := { requests := (R.map (runReq S)).toArray } }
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

/-- The gfx1250 initiation of a per-lane global store whose EXEC lanes ascend: its transfers. -/
theorem initiate5_vstore (s : WaveState cfg) {q : Mem.Cdna5.VectorReq} {E : BitVec 64}
    {a : Nat → Nat} {S : Nat} {byte : Nat → Nat → BitVec 8} (h : VStoreReq q E a S byte)
    (hasc : LaneAsc E a S) (pc : BitVec 64) (m : MemSys)
    (htop : ∀ l < 32, E.getLsbD l = true → a l + S ≤ 2 ^ 64)
    (hdata : ∀ l < 32, E.getLsbD l = true → ∀ x, a l ≤ x → x < a l + S →
      DataOk m.vm.layout .write x)
    (hs : Scripted m.vm) (hp : 0 < m.vm.layout.pageBytes) :
    ∃ st' m', Mem.Cdna5.Pipe.initiate s
        { p := .vector { req := q.toVectorReq, pipe := .global, issuePc := pc } } m =
      (.complete, none, { p := .vector st', privateMemviol := false }, m') ∧
      st'.req = q.toVectorReq ∧
      m'.vm.mem.get = lstoreMem m.vm.mem.get E a S byte ∧
      m'.vm.layout = m.vm.layout ∧ Scripted m'.vm ∧ m'.lds = m.lds ∧
      LogExt m.vm m'.vm ((Lanes.laneOrderedRuns q.toVectorReq.addrs E.toNat 32 S).flatMap
        fun r => transferKeys m.vm.layout.pageBytes .write r.address r.size) := by
  obtain ⟨st', m', e, r1, r2, r3, r4, r5, r6⟩ := texelAccess_vstore s h hasc pc m htop hdata hs hp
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

theorem memIssue_vstore {w : Array (BitVec 32)} {d : Decode.Cdna5.DecodedInst} {k : Nat}
    {name : String} {bf : Mem.Cdna5.MemFn} {vt : Variant} {q : Mem.Cdna5.VectorReq}
    {E : BitVec 64} {a : Nat → Nat} {S : Nat} {byte : Nat → Nat → BitVec 8} {s : WaveState cfg}
    {m : MemSys}
    (hd : Decode.Cdna5.decodeWindow Decode.Cdna5.gfx1250Features w = .ok (d, k))
    (hsz : d.words.size = k)
    (hform : Table.forms5 d.cls = some (Mem.Cdna5.memForm name bf))
    (hmeta : Mem.Cdna5.Issue.metaOf (Step.Cdna5.instOfDecoded d) = some vt)
    (hva : vt.addressing = .global) (htok : vt.info.tokens = [.storecnt])
    (hbody : (ExceptT.run (bf cfg (Step.Cdna5.instOfDecoded d))).run (readLoc s) =
      .ok { result := { writes := [] }, req := some (.global q) })
    (hq : VStoreReq q E a S byte) (hasc : LaneAsc E a S)
    (htop : ∀ l < 32, E.getLsbD l = true → a l + S ≤ 2 ^ 64)
    (hdata : ∀ l < 32, E.getLsbD l = true → ∀ x, a l ≤ x → x < a l + S →
      DataOk m.vm.layout .write x)
    (hs : Scripted m.vm) (hp : 0 < m.vm.layout.pageBytes) (hvs : s.wait.vscnt.toNat < 63) :
    ∃ dn, Machine.Cdna5.memIssue cfg Table.forms5 w s m = .ok (.done dn) ∧
      dn.fx.cancelled = false ∧ dn.post = issuePost s [] k ∧
      dn.mem.vm.mem.get = lstoreMem m.vm.mem.get E a S byte ∧
      dn.mem.vm.layout = m.vm.layout ∧ Scripted dn.mem.vm ∧
      LogExt m.vm dn.mem.vm ((Lanes.laneOrderedRuns q.toVectorReq.addrs E.toNat 32 S).flatMap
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
  have hrv : ∀ pc, _ := fun pc => routeVector5_global (issuePre s) (some vt) q.toVectorReq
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
  obtain ⟨st', m', hI, i1, i2, i3, i4, -, i6⟩ := initiate5_vstore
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

/-! ## The machine step -/

/-- The global store at word `k`: a decoded GLOBAL store of `sz` bytes per lane (`VStoreSpec`)
with SADDR and no `scale_offset` whose encoding fields are `F`, the SADDR pair and the VGPRs
owned. -/
structure VStoreOk (b : BitVec 64) (code : Array (BitVec 32)) (k n sz : Nat)
    (F : Mem.Cdna5.Flat.Fields) : Prop where
  lt : k < code.size
  spec : ∃ (d : Decode.Cdna5.DecodedInst) (name : String) (vt : Variant)
      (sp : Mem.Cdna5.Flat.Spec),
    Decode.Cdna5.decodeWindow Decode.Cdna5.gfx1250Features (code.extract k code.size) =
      .ok (d, n) ∧ d.words.size = n ∧ Machine.Cdna5.isMemClass d.cls = true ∧
    VStoreSpec name sz sp ∧ Table.forms5 d.cls = some (Mem.Cdna5.memForm name (sp.body {})) ∧
    Mem.Cdna5.Issue.metaOf (Step.Cdna5.instOfDecoded d) = some vt ∧
    vt.addressing = .global ∧ vt.info.tokens = [.storecnt] ∧
    Mem.Cdna5.Flat.Fields.ofWords d.words = F
  saddr : SaddrOkL F
  noScale : F.scaleOffset = false
  ownV : ownsVgpr cfg F.vaddr 1 = true
  ownR : ownsVgpr cfg F.vsrc ((sz + 3) / 4) = true

/-- **The machine step of a per-lane global store of `sz` bytes** (`global_store_b16/b32/b96/b128
vaddr, vdata, s[S:S+1]`, no `scale_offset`): under VGPR-MSB mode 0, when the EXEC lanes' addresses
ascend (`LaneAsc`) and every lane's bytes are in bounds on a data page, each EXEC lane in
ascending lane order writes its `sz` data bytes at its lane address (`lstoreMem`); the wave is the
plain issue without writes, the code stays loaded. -/
theorem machine_step_vstore (b : BitVec 64) {code : Array (BitVec 32)}
    {st : Isa.cdna5.State cfg} {k n sz : Nat} {F : Mem.Cdna5.Flat.Fields}
    (hiss : RjIsa.Step.issuable st.slot.wave = true)
    (hrel : inp.releases st.cu.steps = []) (hidle : Idle st) (hl : Loaded b code st)
    (hS : VStoreOk b code k n sz F) (hpc : st.slot.wave.pc.toNat = b.toNat + 4 * k)
    (hm : st.slot.wave.vgprMsbMode = 0)
    (hasc : LaneAsc st.slot.wave.execMask
      (laneAddrs st.slot.wave F.saddr F.vaddr 1 (Mem.Cdna5.Flat.signedIoffset F)) sz)
    (htop : ∀ l < 32, st.slot.wave.execMask.getLsbD l = true →
      laneAddrs st.slot.wave F.saddr F.vaddr 1 (Mem.Cdna5.Flat.signedIoffset F) l + sz ≤ 2 ^ 64)
    (hdata : ∀ l < 32, st.slot.wave.execMask.getLsbD l = true → ∀ x,
      laneAddrs st.slot.wave F.saddr F.vaddr 1 (Mem.Cdna5.Flat.signedIoffset F) l ≤ x →
      x < laneAddrs st.slot.wave F.saddr F.vaddr 1 (Mem.Cdna5.Flat.signedIoffset F) l + sz →
        DataOk st.cu.mem.vm.layout .write x)
    (hs : Scripted st.cu.mem.vm) (hvs : st.slot.wave.wait.vscnt.toNat < 63) :
    ∃ u, (mmachine cfg Table.forms5 inp).step b () st = .next u ∧
      u.slot.wave = issuePost st.slot.wave [] n ∧
      u.cu.cursor = st.cu.cursor ∧ Idle u ∧ Loaded b code u ∧
      u.cu.mem.vm.mem.get = lstoreMem st.cu.mem.vm.mem.get st.slot.wave.execMask
        (laneAddrs st.slot.wave F.saddr F.vaddr 1 (Mem.Cdna5.Flat.signedIoffset F)) sz
        (laneByte st.slot.wave F.vsrc) ∧
      u.cu.mem.vm.layout = st.cu.mem.vm.layout ∧ Scripted u.cu.mem.vm ∧
      LogExt st.cu.mem.vm u.cu.mem.vm
        (Verify.AccessLog.laneKeys st.cu.mem.vm.layout.pageBytes .write st.slot.wave.execMask
          (laneAddrs st.slot.wave F.saddr F.vaddr 1 (Mem.Cdna5.Flat.signedIoffset F)) sz) := by
  obtain ⟨d, name, vt, sp, hd, hsz, hmc, hsp, hform, hmeta, hva, htok, hF⟩ := hS.spec
  have hpg : 0 < st.cu.mem.vm.layout.pageBytes := hl.lines.1
  obtain ⟨q, hrun, hq⟩ := vstoreReq_of hsp F st.slot.wave hm hS.saddr hS.noScale hS.ownV hS.ownR
  have hbody : (ExceptT.run (sp.body {} cfg (Step.Cdna5.instOfDecoded d))).run
      (readLoc st.slot.wave) =
      .ok { result := { writes := [] }, req := some (.global q) } := by
    rw [spec_body]
    have hw : (Step.Cdna5.instOfDecoded d).words = d.words := rfl
    rw [hw, hF, hrun]
  have key : ∀ w ic vm, fetch st.cu.icache st.cu.mem.vm st.slot.wave.pc.toNat = .ok (w, ic, vm) →
      Decode.Cdna5.decodeWindow Decode.Cdna5.gfx1250Features w = .ok (d, n) →
      vm.layout = st.cu.mem.vm.layout → vm.mem = st.cu.mem.vm.mem →
      vm.script = st.cu.mem.vm.script →
      ∃ dn, Machine.Cdna5.memIssueAll cfg Table.forms5 w st.slot.wave { st.cu.mem with vm } =
        .ok (.done dn) ∧ dn.fx.cancelled = false ∧ dn.post = issuePost st.slot.wave [] n ∧
        dn.mem.vm.mem.get = lstoreMem st.cu.mem.vm.mem.get st.slot.wave.execMask
          (laneAddrs st.slot.wave F.saddr F.vaddr 1 (Mem.Cdna5.Flat.signedIoffset F)) sz
          (laneByte st.slot.wave F.vsrc) ∧
        dn.mem.vm.layout = st.cu.mem.vm.layout ∧ Scripted dn.mem.vm ∧
        LogExt vm dn.mem.vm (Verify.AccessLog.laneKeys st.cu.mem.vm.layout.pageBytes .write
          st.slot.wave.execMask
          (laneAddrs st.slot.wave F.saddr F.vaddr 1 (Mem.Cdna5.Flat.signedIoffset F)) sz) := by
    intro w ic vm hf hdw hvl hvm hvs'
    have hs' : Scripted vm := fun j => by
      show vm.script j = _
      rw [hvs']; exact hs j
    have hbl : (ExceptT.run (sp.body {} cfg (Step.Cdna5.instOfDecoded d))).run
        (readLoc (Mem.Cdna5.lockedPre st.slot.wave)) =
        .ok { result := { writes := [] }, req := some (.global q) } := by
      rw [readLoc_lockedPre]; exact hbody
    have ht : Machine.Cdna5.handsOverTensor cfg Table.forms5 w st.slot.wave = false :=
      handsOverTensor_memForm hdw hform hbl (fun _ h => by cases h)
    rw [Verify.MachineCdna5Mem.memIssueAll_of_not_tensor _ ht]
    obtain ⟨dn, h1, h2, h3, h4, h5, h6, h7⟩ := memIssue_vstore (m := { st.cu.mem with vm })
      hdw hsz hform hmeta hva htok hbody hq hasc htop
      (fun l h1 h2 x h3 h4 => by
        show DataOk vm.layout .write x; rw [hvl]; exact hdata l h1 h2 x h3 h4) hs'
      (by show 0 < vm.layout.pageBytes; rw [hvl]; exact hpg) hvs
    refine ⟨dn, h1, h2, h3, ?_, ?_, h6, ?_⟩
    · rw [h4]; show lstoreMem vm.mem.get _ _ _ _ = _; rw [hvm]
    · rw [h5]; exact hvl
    · have e : vm.layout.pageBytes = st.cu.mem.vm.layout.pageBytes := by rw [hvl]
      rw [Verify.AccessLog.laneOrderedRuns_laneArr hq.pos hq.addr] at h7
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
      by_cases hin : ∃ l, l < 32 ∧ st.slot.wave.execMask.getLsbD l = true ∧
          laneAddrs st.slot.wave F.saddr F.vaddr 1 (Mem.Cdna5.Flat.signedIoffset F) l ≤ x ∧
          x < laneAddrs st.slot.wave F.saddr F.vaddr 1 (Mem.Cdna5.Flat.signedIoffset F) l + sz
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

/-- The per-lane global store of `sz` bytes at word `k`: `VStoreOk` with the SADDR `S`, the VGPR
offset `V`, the data `R` and the offset field `ioff`. -/
def VStoreAt (b : BitVec 64) (code : Array (BitVec 32)) (k n S V R sz : Nat) (ioff : BitVec 64) :
    Prop :=
  ∃ F, VStoreOk b code k n sz F ∧ F.saddr = S ∧ F.vaddr = V ∧ F.vsrc = R ∧
    Mem.Cdna5.Flat.signedIoffset F = ioff

/-! ## One step of the run invariant -/

section
open RjIsa.Logic.Examples.Cdna5 (execOf)

/-- **A per-lane global store of `sz` bytes keeps the run invariant**: the wave is the plain issue
without writes, the bytes are `lstoreMem`. -/
theorem minv_vstore_log (hrel : ∀ k, inp.releases k = []) {b : BitVec 64}
    {code : Array (BitVec 32)} {w0 : WaitCounters} {L : Layout} {st : Isa.cdna5.State cfg}
    {s : WaveState cfg} {M : Bytes} {k n S V R sz : Nat} {ioff : BitVec 64}
    (hroom : w0.vscnt.toNat < 63) (hS : VStoreAt b code k n S V R sz ioff)
    (hc : LaneAsc (execOf s) (laneAddrs s S V 1 ioff) sz)
    (ha : ∀ l < 32, (execOf s).getLsbD l = true →
      AccessOk L ⟨.write, laneAddr s S V 1 ioff l, sz⟩)
    (hJ : MInv inp b code w0 L st s M) (hpc : s.pc = b + BitVec.ofNat 64 (4 * k)) :
    ∃ u, (mmachine cfg Table.forms5 inp).step b () st = .next u ∧
      MInv inp b code w0 L u (issuePost s [] n)
        (lstoreMem M (execOf s) (laneAddrs s S V 1 ioff) sz (laneByte s R)) ∧
      LogExt st.cu.mem.vm u.cu.mem.vm
        (Verify.AccessLog.laneKeys L.pageBytes .write (execOf s) (laneAddrs s S V 1 ioff) sz) := by
  obtain ⟨F, hS, hFS, hFV, hFR, hFI⟩ := hS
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
  have hlb : laneByte st.slot.wave F.vsrc = laneByte s R := by
    funext l j
    simp only [laneByte, hrc, hFR]
  have hm : st.slot.wave.vgprMsbMode = 0 := by
    have := hJ.ready.bank
    rw [← hJ.wave] at this
    exact this
  obtain ⟨u, h1, h2, h3, h4, h5, h6, h7, h8, hlg⟩ := machine_step_vstore (inp := inp) b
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
  have hpost : withClocks inp u.cu.cursor u.slot.wave = issuePost s [] n := by
    rw [h2, h3, issuePost_withClocks, hJ.wave]
  exact ⟨u, h1, ⟨hpost, by rw [h6, hJ.mem, hex, haddr, hlb],
    RjIsa.Logic.Cdna5.Auto.ready_post' n hJ.ready (fun _ h => by cases h),
    by rw [RjIsa.Logic.Cdna5.Auto.wait_issuePost]; exact hJ.wait, h4, h5, h8,
    by rw [h7]; exact hJ.layout⟩, by rw [hJ.layout, hex, haddr] at hlg; exact hlg⟩

end

/-! ## The check -/

open RjLLVM.Gen.Target (dOf)
open RjLLVM.Gen.Target.Check (baseB baseB_sound saddrB saddrB_sound)

/-- The class of the global store of `sz` bytes: `global_store_b16` (1544), `global_store_b32`
(1545), `global_store_b96` (1547), `global_store_b128` (1548). -/
def vstoreCls : Nat → Option Nat
  | 2 => some 1544
  | 4 => some 1545
  | 12 => some 1547
  | 16 => some 1548
  | _ => none

/-- The memory forms of the stores. -/
theorem vstore_form {sz cls : Nat} (h : vstoreCls sz = some cls) :
    ∃ name sp, VStoreSpec name sz sp ∧
      Table.forms5 cls = some (Mem.Cdna5.memForm name (sp.body {})) := by
  unfold vstoreCls at h
  split at h
  · cases h; exact ⟨"global_store_b16", _, .inl ⟨rfl, rfl⟩, by kernel_rfl⟩
  · cases h; exact ⟨"global_store_b32", _, .inr ⟨1, .inl rfl, rfl, rfl⟩, by kernel_rfl⟩
  · cases h
    exact ⟨"global_store_b96", _, .inr ⟨3, .inr (.inr (.inl rfl)), rfl, rfl⟩, by kernel_rfl⟩
  · cases h
    exact ⟨"global_store_b128", _, .inr ⟨4, .inr (.inr (.inr rfl)), rfl, rfl⟩, by kernel_rfl⟩
  · cases h

/-- `global_store_b16/b32/b96/b128 vV, vR, s[S:S+1] offset:ioff` without `scale_offset` (the class
of `vstoreCls sz`), `n` words at word `k`. -/
def vstoreB (code : Array (BitVec 32)) (k n S V R sz : Nat) (ioff : BitVec 64) : Bool :=
  match vstoreCls sz with
  | none => false
  | some cls =>
    let d := dOf cls code k n
    let F := Mem.Cdna5.Flat.Fields.ofWords d.words
    baseB code k d n && Machine.Cdna5.isMemClass cls &&
      decide ((Mem.Cdna5.Issue.metaOf (Step.Cdna5.instOfDecoded d)).map
        (fun v => (v.addressing, v.info.tokens)) = some (.global, [.storecnt])) &&
      saddrB F && !F.scaleOffset && ownsVgpr cfg F.vaddr 1 &&
      ownsVgpr cfg F.vsrc ((sz + 3) / 4) && F.saddr == S && F.vaddr == V && F.vsrc == R &&
      Mem.Cdna5.Flat.signedIoffset F == ioff

theorem vstoreB_sound {code : Array (BitVec 32)} {k n S V R sz : Nat} {ioff : BitVec 64}
    (h : vstoreB code k n S V R sz ioff = true) (b : BitVec 64) :
    VStoreAt b code k n S V R sz ioff := by
  unfold vstoreB at h
  split at h
  · cases h
  · rename_i cls hcls
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, Bool.not_eq_true'] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hb, hm⟩, hmeta⟩, hF⟩, hsc⟩, hoV⟩, hoR⟩, hS⟩, hV⟩, hR⟩, hI⟩ := h
    have B := baseB_sound hb
    obtain ⟨name, sp, hsp, hform⟩ := vstore_form hcls
    obtain ⟨vt, hvt, hva, htk⟩ : ∃ vt, Mem.Cdna5.Issue.metaOf
        (Step.Cdna5.instOfDecoded (dOf cls code k n)) = some vt ∧
        vt.addressing = .global ∧ vt.info.tokens = [.storecnt] := by
      revert hmeta
      cases Mem.Cdna5.Issue.metaOf (Step.Cdna5.instOfDecoded (dOf cls code k n)) with
      | none => intro h; cases h
      | some vt =>
        intro h
        have h' := Option.some.inj h
        exact ⟨vt, rfl, congrArg Prod.fst h', congrArg Prod.snd h'⟩
    exact ⟨_, ⟨B.hk, ⟨_, name, vt, sp, B.dec, B.hsz, hm, hsp, hform, hvt, hva, htk, rfl⟩,
      saddrB_sound hF, hsc, hoV, hoR⟩, hS, hV, hR, hI⟩

/-! ## Examples (the words of `exMaxI16`, `exCvtUbyte`, `RjLLVM.Gen.Vec.Target.MemLoad`) -/

-- global_store_b16 v0, v1, s[4:5] offset:4
example : vstoreB exMaxI16 34 3 4 0 1 2 4#64 = true := by decide +kernel
-- global_store_b32 v0, v2, s[4:5]
example : vstoreB exMaxI16 37 3 4 0 2 4 0#64 = true := by decide +kernel
-- global_store_b96 v9, v[4:6], s[0:1] offset:16
example : vstoreB exCvtUbyte 34 3 0 9 4 12 16#64 = true := by decide +kernel
-- global_store_b128 v9, v[0:3], s[0:1]
example : vstoreB exCvtUbyte 37 3 0 9 0 16 0#64 = true := by decide +kernel
-- the wrong size, the wrong data register, a load
example : vstoreB exMaxI16 34 3 4 0 1 4 4#64 = false := by decide +kernel
example : vstoreB exCvtUbyte 34 3 0 9 5 12 16#64 = false := by decide +kernel
example : vstoreB exMaxI16 15 3 6 0 1 2 4#64 = false := by decide +kernel

end RjLLVM.Gen.Vec.Target
