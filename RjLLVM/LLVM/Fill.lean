-- SPDX-License-Identifier: MIT
import RjLLVM.LLVM.Text
import RjLLVM.LLVM.Run

/-!
# `fill_i32`: the source

`fillSrc` is `fixtures/fill_i32/input.ll` byte for byte (the IR `llc` compiled). One work-item
runs the kernel as a call of `@fill_i32` with the launch environment `laneCfg i` (work-item ID
`(i, 0, 0)`, `llvm.amdgcn.workitem.id.x` returns `i`).

The memory of a work-item: one global object, allocation 1 in address space 1, the 128 bytes of
the output buffer at base address `B` (`outMem B bs`). `out` is a pointer with provenance
allocation 1 and address `B`. The program reaches no other memory: it has no other pointer.

## One work-item

`lane_detHalts`: for every `i < 32`, every base `B` (non-null, 4-byte aligned, `B + 128 ≤ 2^64`),
every `value` and every initial content `bs`, the call of work-item `i` has exactly one behaviour
(`DetHalts`): it halts silently, returns `void`, and leaves `outMem B (wrBytes bs (4*i) (valBytes
value))`: the four little-endian bytes of `value` at offset `4*i`, nothing else changed.

The interpreter checks every step by evaluation (`det_to`, `det_ok`) except the store, whose
bounds and alignment tests depend on the symbolic `B`: `detHalts_store` with `verify_slot`.

## The kernel: 32 work-items on one memory

`SeqRun B v order m m'`: the work-items of `order` run one after another, each from the memory
the previous one left, each run the only behaviour of its call; `m'` is the memory after the
last. This is the source semantics of the launch: the work-items of `fill_i32` share no data
(no loads, no atomics, no barriers, distinct stores), so a race-free SIMT execution is any
interleaving of whole work-item runs, and every order gives the same memory
(`kernel_source`). `SeqRun.unique`: the final memory of an order is unique.
-/

namespace RjLLVM.LLVM.Fill

open LeanNanoLlvm LeanNanoLlvm.Semantics

def fillSrc : String := "; ModuleID = 'source.ll'
source_filename = \"source.ll\"
target datalayout = \"e-p:64:64-p1:64:64-p2:32:32-p3:32:32-p4:64:64-p5:32:32-p6:32:32-p7:160:256:256:32-p8:128:128:128:48-p9:192:256:256:32-i64:64-v16:16-v24:32-v32:32-v48:64-v96:128-v192:256-v256:256-v512:512-v1024:1024-v2048:2048-n32:64-S32-A5-G1-ni:7:8:9\"
target triple = \"amdgcn-amd-amdhsa\"

; Function Attrs: mustprogress nocallback nofree nosync nounwind speculatable willreturn memory(none)
declare noundef range(i32 0, 1024) i32 @llvm.amdgcn.workitem.id.x() #0

; Function Attrs: mustprogress nofree norecurse nosync nounwind willreturn memory(argmem: write)
define amdgpu_kernel void @fill_i32(ptr addrspace(1) nofree writeonly captures(none) %out, i32 %value) local_unnamed_addr #1 {
entry:
  %i = tail call i32 @llvm.amdgcn.workitem.id.x()
  %0 = zext nneg i32 %i to i64
  %p = getelementptr [4 x i8], ptr addrspace(1) %out, i64 %0
  store i32 %value, ptr addrspace(1) %p, align 4
  ret void
}

attributes #0 = { mustprogress nocallback nofree nosync nounwind speculatable willreturn memory(none) \"target-cpu\"=\"gfx1250\" \"target-features\"=\"+wavefrontsize32\" }
attributes #1 = { mustprogress nofree norecurse nosync nounwind willreturn memory(argmem: write) \"amdgpu-no-cluster-id-x\" \"amdgpu-no-cluster-id-y\" \"amdgpu-no-cluster-id-z\" \"amdgpu-no-completion-action\" \"amdgpu-no-default-queue\" \"amdgpu-no-dispatch-id\" \"amdgpu-no-dispatch-ptr\" \"amdgpu-no-flat-scratch-init\" \"amdgpu-no-heap-ptr\" \"amdgpu-no-hostcall-ptr\" \"amdgpu-no-implicitarg-ptr\" \"amdgpu-no-lds-dma\" \"amdgpu-no-lds-kernel-id\" \"amdgpu-no-multigrid-sync-arg\" \"amdgpu-no-queue-ptr\" \"amdgpu-no-workgroup-id-x\" \"amdgpu-no-workgroup-id-y\" \"amdgpu-no-workgroup-id-z\" \"amdgpu-no-workitem-id-x\" \"amdgpu-no-workitem-id-y\" \"amdgpu-no-workitem-id-z\" \"amdgpu-no-wwm\" \"target-cpu\"=\"gfx1250\" \"target-features\"=\"+wavefrontsize32\" }
"

def fillDef : AST.Definition := ll_def_of% fillSrc "fill_i32"

def fillDl : AST.DataLayout := ll_dl_of% fillSrc

/-- The output buffer: allocation 1, base `B`, 128 bytes `bs`, global, address space 1. -/
def outObj (B : BitVec 64) (bs : Array MemByte) : MemoryObject :=
  { allocId := 1, baseAddr := B.toNat, size := 128, align := 4, addrSpace := 1, name := "out",
    state := .alive, allocKind := .global, bytes := bs }

/-- The memory of a work-item: only the output buffer. -/
def outMem (B : BitVec 64) (bs : Array MemByte) : MemoryState :=
  { nextAllocId := 2, nextAddr := B.toNat + 129, usedMem := 128,
    objects := (∅ : AssocMap AllocId MemoryObject).insert 1 (outObj B bs) }

/-- The `out` argument. -/
def outPtr (B : BitVec 64) : RegisterValue :=
  .ptr 1 (.value { prov := .concrete 1, addrWidth := 64, addr := B })

/-- The launch environment of work-item `i`. -/
def laneCfg (i : Nat) : SemanticsConfig :=
  { SemanticsConfig.modern with workItemId? := some (i, 0, 0) }

/-- Work-item `i`'s call of `@fill_i32`. -/
def laneCall (i : Nat) (B : BitVec 64) (v : BitVec 32) (bs : Array MemByte) : Config :=
  initCallConfig (laneCfg i) fillDl (outMem B bs) ∅ ∅ fillDef [outPtr B, .bv 32 (.value v)]

/-! ## The store's address and access -/

/-- The address `getelementptr [4 x i8], ptr %out, i64 i` computes (`computePtrAddStep`): `B`
for `i = 0`, else the index-width sum with the high bits kept. -/
def slotAddr (B : BitVec 64) (i : Nat) : BitVec 64 :=
  if i = 0 then B
  else BitVec.ofNat 64 (((B.toNat >>> 64) <<< 64) ||| (B.truncate 64 + BitVec.ofNat 64 (4 * i)).toNat)

theorem slotAddr_eq (B : BitVec 64) (i : Nat) : slotAddr B i = B + BitVec.ofNat 64 (4 * i) := by
  unfold slotAddr
  split
  · subst_vars; simp
  · have h : B.toNat >>> 64 = 0 := Nat.shiftRight_eq_zero _ _ B.isLt
    rw [h, Nat.zero_shiftLeft, Nat.zero_or, BitVec.ofNat_toNat, BitVec.truncate_eq_setWidth,
      BitVec.setWidth_eq]
    simp

/-- The pointer to slot `i` of the output buffer. -/
def slotPtr (B : BitVec 64) (i : Nat) : Pointer :=
  { prov := .concrete 1, addrWidth := 64, addr := slotAddr B i }

/-- **The store's access is valid**: aligned, inside the object, alive, writable. -/
theorem verify_slot (B : BitVec 64) (bs : Array MemByte) (i : Nat) (hB4 : B.toNat % 4 = 0)
    (hB : B.toNat + 128 ≤ 2 ^ 64) (hi : i < 32) :
    (outMem B bs).verifyMemAccess (slotPtr B i) 4 4 true = .ok (outObj B bs, 4 * i) := by
  have ha : (slotAddr B i).toNat = B.toNat + 4 * i := by
    rw [slotAddr_eq]
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 4 * i < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega)]
  have hget : (outMem B bs).resolveObject? (slotPtr B i) = some (outObj B bs) := by
    kernel_rfl
  have hacc : (outMem B bs).isInaccessible 1 = false := by kernel_rfl
  simp only [MemoryState.verifyMemAccess, hget]
  simp only [outObj, slotPtr, ha] at *
  simp at *
  rw [if_neg hacc, if_pos hB4, if_neg (by omega), if_neg (by omega)]

theorem outMem_wf (B : BitVec 64) (bs : Array MemByte) (hB0 : B ≠ 0) :
    (outMem B bs).WellFormed where
  nextAllocId_pos := by show 1 ≤ 2; decide
  nextAddr_ge := by show 8 ≤ B.toNat + 129; omega
  objects_wf := by
    intro id mo h
    have hB : 1 ≤ B.toNat := by
      rcases Nat.eq_zero_or_pos B.toNat with h0 | h0
      · exact absurd (BitVec.eq_of_toNat_eq (by simpa using h0)) hB0
      · exact h0
    by_cases hid : id = 1
    · subst hid
      have : mo = outObj B bs := by
        have h' : (outMem B bs).objects.get? 1 = some (outObj B bs) := by kernel_rfl
        rw [h'] at h; exact (Option.some.inj h).symm
      subst this
      refine ⟨rfl, by show 1 < 2; decide, hB, ?_⟩
      show B.toNat + max 1 128 < B.toNat + 129
      omega
    · have h' : (outMem B bs).objects.get? id = none := by
        simp [outMem, AssocMap.get?_insert, Ne.symm hid]
      rw [h'] at h; cases h

/-! ## The bytes -/

/-- An LLVM byte of eight concrete bits (no provenance): the byte a machine byte `b` stands for. -/
def ofBits (b : BitVec 8) : MemByte :=
  ⟨.concrete (b.getLsbD 0) none, .concrete (b.getLsbD 1) none, .concrete (b.getLsbD 2) none,
   .concrete (b.getLsbD 3) none, .concrete (b.getLsbD 4) none, .concrete (b.getLsbD 5) none,
   .concrete (b.getLsbD 6) none, .concrete (b.getLsbD 7) none⟩

/-- Byte `k` (little-endian) of a 32-bit value, as the store writes it. -/
def valByte (v : BitVec 32) (k : Nat) : MemByte :=
  ⟨.concrete (v.getLsbD (8 * k)) none, .concrete (v.getLsbD (8 * k + 1)) none,
   .concrete (v.getLsbD (8 * k + 2)) none, .concrete (v.getLsbD (8 * k + 3)) none,
   .concrete (v.getLsbD (8 * k + 4)) none, .concrete (v.getLsbD (8 * k + 5)) none,
   .concrete (v.getLsbD (8 * k + 6)) none, .concrete (v.getLsbD (8 * k + 7)) none⟩

theorem valByte_eq_ofBits (v : BitVec 32) (k : Nat) (hk : k < 4) :
    valByte v k = ofBits (v.extractLsb' (8 * k) 8) := by
  simp only [valByte, ofBits, BitVec.getLsbD_extractLsb']
  simp

/-- The bytes `store i32 v` writes. -/
def valBytes (v : BitVec 32) : Array MemByte := #[valByte v 0, valByte v 1, valByte v 2, valByte v 3]

theorem valueToBytes_i32 (i : Nat) (v : BitVec 32) :
    valueToBytes fillDl (laneCfg i) (.bv 32 (.value v)) (.int 32) = valBytes v := by
  kernel_rfl

/-- The bytes of an object after `writeObjectBytes` at `off` (its inner loop). -/
def wrBytes (bs : Array MemByte) (off : Nat) (nb : Array MemByte) : Array MemByte :=
  MemoryState.writeObjectBytes.go off nb 0 nb.size bs

theorem go_size (off : Nat) (nb : Array MemByte) :
    ∀ (rem i : Nat) (arr : Array MemByte),
      (MemoryState.writeObjectBytes.go off nb i rem arr).size = arr.size
  | 0, _, _ => rfl
  | rem + 1, i, ⟨data⟩ => by
    rw [MemoryState.writeObjectBytes.go, go_size off nb rem (i + 1)]
    simp

theorem go_get? (off : Nat) (nb : Array MemByte) :
    ∀ (rem i : Nat) (arr : Array MemByte) (n : Nat),
      (MemoryState.writeObjectBytes.go off nb i rem arr)[n]? =
        if off + i ≤ n ∧ n < off + i + rem ∧ n < arr.size then
          some (nb.getD (n - off) MemByte.poison)
        else arr[n]?
  | 0, i, arr, n => by
    rw [MemoryState.writeObjectBytes.go, if_neg (by omega)]
  | rem + 1, i, ⟨data⟩, n => by
    rw [MemoryState.writeObjectBytes.go, go_get? off nb rem (i + 1)]
    simp only [List.size_toArray, List.length_set, List.getElem?_toArray,
      List.getElem?_set]
    by_cases h1 : off + (i + 1) ≤ n ∧ n < off + (i + 1) + rem ∧ n < data.length
    · rw [if_pos h1, if_pos (by omega)]
    · rw [if_neg h1]
      by_cases h2 : off + i = n
      · subst h2
        by_cases h3 : off + i < data.length
        · simp [h3, show off + i - off = i by omega]
        · simp [h3]
      · rw [if_neg h2]
        by_cases h4 : off + i ≤ n ∧ n < off + i + (rem + 1) ∧ n < data.length
        · omega
        · rw [if_neg h4]

theorem wrBytes_size (bs : Array MemByte) (off : Nat) (nb : Array MemByte) :
    (wrBytes bs off nb).size = bs.size :=
  go_size off nb _ _ _

theorem wrBytes_get? (bs : Array MemByte) (off : Nat) (nb : Array MemByte) (n : Nat) :
    (wrBytes bs off nb)[n]? =
      if off ≤ n ∧ n < off + nb.size ∧ n < bs.size then some (nb.getD (n - off) MemByte.poison)
      else bs[n]? := by
  rw [wrBytes, go_get?]
  simp only [Nat.add_zero]

/-! ## One work-item -/

/-- The memory work-item `i` leaves from `outMem B bs`. -/
def laneMem (i : Nat) (B : BitVec 64) (v : BitVec 32) (bs : Array MemByte) : MemoryState :=
  outMem B (wrBytes bs (4 * i) (valBytes v))

def stOf : Config → MachineState
  | .running st => st
  | _ => default

def frOf (st : MachineState) : CallFrame :=
  st.frames.headD (CallFrame.mk fillDef (.anonymous 0) [] (.void 0, .retVoid) ∅ [] none)

/-- The configuration before the store: three steps (`workitem.id.x`, `zext`, `getelementptr`). -/
def c3 (i : Nat) (B : BitVec 64) (v : BitVec 32) (bs : Array MemByte) : Config :=
  (execStep default (execStep default (execStep default (laneCall i B v bs)).2.1).2.1).2.1

set_option hygiene false in
/-- The proof of `lane_detHalts` for the literal lane `i`. -/
macro "fill_lane " i:num : tactic => `(tactic| (
  refine DetTo.detHalts (n := 3) (d := c3 $i B v bs) hwf (by det_to) fun hwf3 => ?_
  have hc3 : c3 $i B v bs = .running (stOf (c3 $i B v bs)) := by kernel_rfl
  rw [hc3] at hwf3 ⊢
  have hmem : (stOf (c3 $i B v bs)).memory = outMem B bs := by kernel_rfl
  have hsz : (stOf (c3 $i B v bs)).dataLayout.typeStoreSize (.int 32) = 4 := by kernel_rfl
  refine detHalts_store (frame := frOf (stOf (c3 $i B v bs))) (callers := [])
    (iid := .void 0) (rest := []) (p := slotPtr B $i) (as := 1) (val := .bv 32 (.value v))
    (valTy := .int 32) (valExp := .identifier (.local_id (.name "value"))) (ptrTy := .ptr 1)
    (ptrExp := .identifier (.local_id (.name "p"))) (align? := some 4)
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (by rw [hmem, hsz]; exact verify_slot B bs $i hB4 hB (by decide)) hwf3 fun hwf4 => ?_
  exact DetOk.detHalts hwf4 (n := 1) (by det_ok)))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
/-- **One work-item.** -/
theorem lane_detHalts (i : Nat) (hi : i < 32) (B : BitVec 64) (v : BitVec 32)
    (bs : Array MemByte) (hB0 : B ≠ 0) (hB4 : B.toNat % 4 = 0) (hB : B.toNat + 128 ≤ 2 ^ 64) :
    DetHalts .void (laneMem i B v bs) (laneCall i B v bs) := by
  have hwf : Config.WellFormed (laneCall i B v bs) := by
    show MemoryState.WellFormed (outMem B bs); exact outMem_wf B bs hB0
  match i, hi with
  | 0, _ => fill_lane 0
  | 1, _ => fill_lane 1
  | 2, _ => fill_lane 2
  | 3, _ => fill_lane 3
  | 4, _ => fill_lane 4
  | 5, _ => fill_lane 5
  | 6, _ => fill_lane 6
  | 7, _ => fill_lane 7
  | 8, _ => fill_lane 8
  | 9, _ => fill_lane 9
  | 10, _ => fill_lane 10
  | 11, _ => fill_lane 11
  | 12, _ => fill_lane 12
  | 13, _ => fill_lane 13
  | 14, _ => fill_lane 14
  | 15, _ => fill_lane 15
  | 16, _ => fill_lane 16
  | 17, _ => fill_lane 17
  | 18, _ => fill_lane 18
  | 19, _ => fill_lane 19
  | 20, _ => fill_lane 20
  | 21, _ => fill_lane 21
  | 22, _ => fill_lane 22
  | 23, _ => fill_lane 23
  | 24, _ => fill_lane 24
  | 25, _ => fill_lane 25
  | 26, _ => fill_lane 26
  | 27, _ => fill_lane 27
  | 28, _ => fill_lane 28
  | 29, _ => fill_lane 29
  | 30, _ => fill_lane 30
  | 31, _ => fill_lane 31
  | _ + 32, h => exact absurd h (by omega)

/-! ## The kernel -/

/-- Work-item `i`'s call from the memory `m`. -/
def laneCallM (i : Nat) (B : BitVec 64) (v : BitVec 32) (m : MemoryState) : Config :=
  initCallConfig (laneCfg i) fillDl m ∅ ∅ fillDef [outPtr B, .bv 32 (.value v)]

/-- The work-items of the list run one after another (see the module documentation). -/
inductive SeqRun (B : BitVec 64) (v : BitVec 32) : List Nat → MemoryState → MemoryState → Prop
  | nil (m : MemoryState) : SeqRun B v [] m m
  | cons {i : Nat} {is : List Nat} {m m₁ m₂ : MemoryState} :
      DetHalts .void m₁ (laneCallM i B v m) → SeqRun B v is m₁ m₂ → SeqRun B v (i :: is) m m₂

/-- The final memory of an order is unique. -/
theorem SeqRun.unique {B : BitVec 64} {v : BitVec 32} :
    ∀ {is : List Nat} {m m₂ m₂' : MemoryState},
      SeqRun B v is m m₂ → SeqRun B v is m m₂' → m₂ = m₂'
  | [], _, _, _, .nil _, .nil _ => rfl
  | _ :: _, _, _, _, .cons h₁ r₁, .cons h₁' r₁' => by
    obtain ⟨-, -, hm⟩ := h₁.terminates_unique h₁'.terminates
    subst hm
    exact SeqRun.unique r₁ r₁'

/-- The output buffer with every slot holding `v`. -/
def filled (v : BitVec 32) : Array MemByte := Array.ofFn (n := 128) fun n => valByte v (n.val % 4)

/-- The bytes after the work-items `done`: their slots hold `v`, the others `bs`. -/
def DoneBytes (bs : Array MemByte) (v : BitVec 32) (done : List Nat) (b : Array MemByte) : Prop :=
  b.size = bs.size ∧ ∀ n, b[n]? = if n / 4 ∈ done ∧ n < bs.size then some (valByte v (n % 4))
    else bs[n]?

theorem valBytes_getD (v : BitVec 32) (k : Nat) (hk : k < 4) :
    (valBytes v).getD k MemByte.poison = valByte v k := by
  rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl | rfl <;> rfl

theorem DoneBytes.step {bs b : Array MemByte} {v : BitVec 32} {done : List Nat} {i : Nat}
    (h : DoneBytes bs v done b) :
    DoneBytes bs v (i :: done) (wrBytes b (4 * i) (valBytes v)) := by
  obtain ⟨hs, hg⟩ := h
  refine ⟨by rw [wrBytes_size, hs], fun n => ?_⟩
  rw [wrBytes_get?, hs, hg n]
  have hsz : (valBytes v).size = 4 := rfl
  rw [hsz]
  by_cases hin : 4 * i ≤ n ∧ n < 4 * i + 4 ∧ n < bs.size
  · rw [if_pos hin, if_pos ⟨by simp; omega, hin.2.2⟩, valBytes_getD v _ (by omega)]
    congr 2
    omega
  · rw [if_neg hin]
    by_cases hd : n / 4 ∈ done ∧ n < bs.size
    · rw [if_pos hd, if_pos ⟨List.mem_cons_of_mem _ hd.1, hd.2⟩]
    · rw [if_neg hd, if_neg]
      rintro ⟨hm, hn⟩
      rcases List.mem_cons.1 hm with he | he
      · exact hin ⟨by omega, by omega, hn⟩
      · exact hd ⟨he, hn⟩

/-- The run of the work-items `is` from `outMem B b`, when `b` is `DoneBytes … done`. -/
theorem seqRun_of (B : BitVec 64) (v : BitVec 32) (bs : Array MemByte) (hB0 : B ≠ 0)
    (hB4 : B.toNat % 4 = 0) (hB : B.toNat + 128 ≤ 2 ^ 64) :
    ∀ (is done : List Nat) (b : Array MemByte), (∀ i ∈ is, i < 32) → DoneBytes bs v done b →
      ∃ b', DoneBytes bs v (is ++ done) b' ∧ SeqRun B v is (outMem B b) (outMem B b')
  | [], done, b, _, h => ⟨b, h, .nil _⟩
  | i :: is, done, b, hi, h => by
    obtain ⟨b', hb', hr⟩ := seqRun_of B v bs hB0 hB4 hB is (i :: done)
      (wrBytes b (4 * i) (valBytes v)) (fun j hj => hi j (List.mem_cons_of_mem _ hj)) h.step
    refine ⟨b', ?_, .cons (lane_detHalts i (hi i List.mem_cons_self) B v b hB0 hB4 hB) hr⟩
    -- `DoneBytes` depends on `done` only through membership
    obtain ⟨hs, hg⟩ := hb'
    refine ⟨hs, fun n => by rw [hg n]; simp [List.mem_append, List.mem_cons, or_left_comm]⟩

/-- **The kernel's source semantics.** For every order of the 32 work-items, the sequential run
from the initial buffer `bs` (128 bytes) ends with every slot holding `v`. -/
theorem kernel_source (B : BitVec 64) (v : BitVec 32) (bs : Array MemByte) (hbs : bs.size = 128)
    (hB0 : B ≠ 0) (hB4 : B.toNat % 4 = 0) (hB : B.toNat + 128 ≤ 2 ^ 64) (order : List Nat)
    (hperm : order.Perm (List.range 32)) :
    SeqRun B v order (outMem B bs) (outMem B (filled v)) := by
  obtain ⟨b', ⟨hs, hg⟩, hr⟩ := seqRun_of B v bs hB0 hB4 hB order [] bs
    (fun i hi => List.mem_range.1 (hperm.subset hi)) ⟨rfl, fun n => by simp⟩
  have : b' = filled v := by
    apply Array.ext_getElem?
    intro n
    rw [hg n, List.append_nil, hbs]
    by_cases hn : n < 128
    · rw [if_pos ⟨hperm.mem_iff.2 (List.mem_range.2 (by omega)), hn⟩]
      simp [filled, hn]
    · rw [if_neg (fun h => hn h.2)]
      have : bs[n]? = none := by simp; omega
      rw [this]; simp [filled]; omega
  rw [← this]; exact hr

end RjLLVM.LLVM.Fill
