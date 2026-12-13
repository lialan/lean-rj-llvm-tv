-- SPDX-License-Identifier: MIT
import RjLLVM.LLVM.Text
import RjLLVM.LLVM.Load
import RjLLVM.LLVM.Fill

namespace RjLLVM.LLVM.Add3K

open LeanNanoLlvm LeanNanoLlvm.Semantics
open RjLLVM.LLVM.Fill (valByte valBytes laneCfg wrBytes)

def add3Src : String := "; ModuleID = 'source.ll'
source_filename = \"source.ll\"
target datalayout = \"e-p:64:64-p1:64:64-p2:32:32-p3:32:32-p4:64:64-p5:32:32-p6:32:32-p7:160:256:256:32-p8:128:128:128:48-p9:192:256:256:32-i64:64-v16:16-v24:32-v32:32-v48:64-v96:128-v192:256-v256:256-v512:512-v1024:1024-v2048:2048-n32:64-S32-A5-G1-ni:7:8:9\"
target triple = \"amdgcn-amd-amdhsa\"

; Function Attrs: mustprogress nocallback nofree nosync nounwind speculatable willreturn memory(none)
declare noundef range(i32 0, 1024) i32 @llvm.amdgcn.workitem.id.x() #0

; Function Attrs: mustprogress nofree norecurse nosync nounwind willreturn memory(argmem: readwrite)
define amdgpu_kernel void @add3_i32(ptr addrspace(1) noalias nofree writeonly captures(none) %d, ptr addrspace(1) noalias readonly captures(none) %a, ptr addrspace(1) noalias readonly captures(none) %b, ptr addrspace(1) noalias readonly captures(none) %c) local_unnamed_addr #1 {
entry:
  %i = tail call i32 @llvm.amdgcn.workitem.id.x()
  %0 = zext nneg i32 %i to i64
  %pa = getelementptr [4 x i8], ptr addrspace(1) %a, i64 %0
  %pb = getelementptr [4 x i8], ptr addrspace(1) %b, i64 %0
  %pc = getelementptr [4 x i8], ptr addrspace(1) %c, i64 %0
  %va = load i32, ptr addrspace(1) %pa, align 4
  %vb = load i32, ptr addrspace(1) %pb, align 4
  %vc = load i32, ptr addrspace(1) %pc, align 4
  %x = add i32 %vb, %va
  %y = add i32 %x, %vc
  %pd = getelementptr [4 x i8], ptr addrspace(1) %d, i64 %0
  store i32 %y, ptr addrspace(1) %pd, align 4
  ret void
}

attributes #0 = { mustprogress nocallback nofree nosync nounwind speculatable willreturn memory(none) \"target-cpu\"=\"gfx1250\" \"target-features\"=\"+wavefrontsize32\" }
attributes #1 = { mustprogress nofree norecurse nosync nounwind willreturn memory(argmem: readwrite) \"amdgpu-no-cluster-id-x\" \"amdgpu-no-cluster-id-y\" \"amdgpu-no-cluster-id-z\" \"amdgpu-no-completion-action\" \"amdgpu-no-default-queue\" \"amdgpu-no-dispatch-id\" \"amdgpu-no-dispatch-ptr\" \"amdgpu-no-flat-scratch-init\" \"amdgpu-no-heap-ptr\" \"amdgpu-no-hostcall-ptr\" \"amdgpu-no-implicitarg-ptr\" \"amdgpu-no-lds-dma\" \"amdgpu-no-lds-kernel-id\" \"amdgpu-no-multigrid-sync-arg\" \"amdgpu-no-queue-ptr\" \"amdgpu-no-workgroup-id-x\" \"amdgpu-no-workgroup-id-y\" \"amdgpu-no-workgroup-id-z\" \"amdgpu-no-workitem-id-x\" \"amdgpu-no-workitem-id-y\" \"amdgpu-no-workitem-id-z\" \"amdgpu-no-wwm\" \"target-cpu\"=\"gfx1250\" \"target-features\"=\"+wavefrontsize32\" }
"

def add3Def : AST.Definition := ll_def_of% add3Src "add3_i32"

def add3Dl : AST.DataLayout := ll_dl_of% add3Src

/-- The bytes of a buffer of 32 words, little-endian. -/
def bufOf (xs : Fin 32 → BitVec 32) : Array MemByte :=
  Array.ofFn (n := 128) fun n => valByte (xs ⟨n.val / 4, by omega⟩) (n.val % 4)

/-- Buffer `k` (1 = `d`, 2 = `a`, 3 = `b`, 4 = `c`): base `B`, 128 bytes `bs`. -/
def bufObj (k : Nat) (B : BitVec 64) (bs : Array MemByte) : MemoryObject :=
  { allocId := k, baseAddr := B.toNat, size := 128, align := 4, addrSpace := 1, name := "",
    state := .alive, allocKind := .global, bytes := bs }

/-- The memory of a work-item: the four buffers. `d` is inserted last: `AssocMap.insert` puts the
updated entry first, so a store to `d` leaves the entry order as it is. -/
def kMem (Bd Ba Bb Bc : BitVec 64) (bd ba bb bc : Array MemByte) : MemoryState :=
  { nextAllocId := 5, nextAddr := 2 ^ 64 + 1, usedMem := 512,
    objects := ((((∅ : AssocMap AllocId MemoryObject).insert 2 (bufObj 2 Ba ba)).insert 3
      (bufObj 3 Bb bb)).insert 4 (bufObj 4 Bc bc)).insert 1 (bufObj 1 Bd bd) }

def bufPtr (k : Nat) (B : BitVec 64) : RegisterValue :=
  .ptr 1 (.value { prov := .concrete k, addrWidth := 64, addr := B })

/-- Work-item `i`'s call of `@add3_i32`. -/
def laneCall (i : Nat) (Bd Ba Bb Bc : BitVec 64) (bd ba bb bc : Array MemByte) : Config :=
  initCallConfig (laneCfg i) add3Dl (kMem Bd Ba Bb Bc bd ba bb bc) ∅ ∅ add3Def
    [bufPtr 1 Bd, bufPtr 2 Ba, bufPtr 3 Bb, bufPtr 4 Bc]

/-- The pointer to slot `i` of buffer `k`. -/
def slotPtrK (k : Nat) (B : BitVec 64) (i : Nat) : Pointer :=
  { prov := .concrete k, addrWidth := 64, addr := Fill.slotAddr B i }

/-- **An access to slot `i` of a buffer is valid**, for a load or a store: aligned, inside the
object, alive, writable. -/
theorem verify_slotK (mem : MemoryState) (k : Nat) (B : BitVec 64) (bs : Array MemByte) (i : Nat)
    (isStore : Bool) (hget : mem.resolveObject? (slotPtrK k B i) = some (bufObj k B bs))
    (hacc : mem.isInaccessible k = false) (hB4 : B.toNat % 4 = 0) (hB : B.toNat + 128 ≤ 2 ^ 64)
    (hi : i < 32) :
    mem.verifyMemAccess (slotPtrK k B i) 4 4 isStore = .ok (bufObj k B bs, 4 * i) := by
  have ha : (Fill.slotAddr B i).toNat = B.toNat + 4 * i := by
    rw [Fill.slotAddr_eq, BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : 4 * i < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
  simp only [MemoryState.verifyMemAccess, hget]
  simp only [bufObj, slotPtrK, ha] at *
  cases isStore <;> simp at * <;> rw [if_neg hacc, if_pos hB4, if_neg (by omega), if_neg (by omega)]

/-! ## One work-item -/

/-- The value work-item `i` stores: `(b + a) + c`, the order of the IR's adds. -/
def outV (xa xb xc : Fin 32 → BitVec 32) (i : Fin 32) : BitVec 32 := xb i + xa i + xc i

/-- The memory after work-item `i`: slot `i` of `d` holds `outV … i`. -/
def laneMemK (i : Nat) (hi : i < 32) (Bd Ba Bb Bc : BitVec 64) (bd : Array MemByte)
    (xa xb xc : Fin 32 → BitVec 32) : MemoryState :=
  kMem Bd Ba Bb Bc (wrBytes bd (4 * i) (valBytes (outV xa xb xc ⟨i, hi⟩)))
    (bufOf xa) (bufOf xb) (bufOf xc)

/-- The frame `topFrame` falls back to (never used: the states have one frame). -/
def dfr : CallFrame := CallFrame.mk add3Def (.anonymous 0) [] (.void 0, .retVoid) ∅ [] none

theorem getLogicalBit_valBytes (x : BitVec 32) :
    ∀ k, k < 32 → getLogicalBit add3Dl (valBytes x) k = .concrete (x.getLsbD k) none := by
  intro k hk
  iterate 32 (rcases k with _ | k; · kernel_rfl)
  exact absurd hk (by omega)

/-- `DetTo` to the configuration `n` steps on. -/
theorem detHalts_stepN {v : RegisterValue} {m : MemoryState} {c : Config} (n : Nat)
    (hwf : Config.WellFormed c) (h : DetTo n c (stepN n c))
    (k : Config.WellFormed (stepN n c) → DetHalts v m (stepN n c)) : DetHalts v m c :=
  DetTo.detHalts hwf h k

/-- `verify_slotK` for an access of an `i32` at alignment 4 in a state with the module's layout. -/
theorem verify_slotSt (st : MachineState) (k : Nat) (B : BitVec 64) (bs : Array MemByte) (i : Nat)
    (isStore : Bool) (hdl : st.dataLayout = add3Dl)
    (hget : st.memory.resolveObject? (slotPtrK k B i) = some (bufObj k B bs))
    (hacc : st.memory.isInaccessible k = false) (hB4 : B.toNat % 4 = 0)
    (hB : B.toNat + 128 ≤ 2 ^ 64) (hi : i < 32) :
    st.memory.verifyMemAccess (slotPtrK k B i) (st.dataLayout.typeStoreSize (.int 32))
      ((some 4).getD (st.dataLayout.typeABIAlign (.int 32))) isStore = .ok (bufObj k B bs, 4 * i) := by
  have hs : add3Dl.typeStoreSize (.int 32) = 4 := by kernel_rfl
  rw [hdl, hs, Option.getD_some]
  exact verify_slotK _ k B bs i isStore hget hacc hB4 hB hi

/-- The `i32` a load reads from slot `i` of a buffer of words `xs`: `xs i`, fully defined. -/
theorem load_slotSt (st : MachineState) (B : BitVec 64) (xs : Fin 32 → BitVec 32) (i k : Nat)
    (hi : i < 32) (hdl : st.dataLayout = add3Dl)
    (hr : MemoryState.readObjectBytes (bufObj k B (bufOf xs)) (4 * i) 4 = valBytes (xs ⟨i, hi⟩)) :
    ∀ o, ∃ o', bytesToValue st.dataLayout st.config
      (MemoryState.readObjectBytes (bufObj k B (bufOf xs)) (4 * i)
        (st.dataLayout.typeStoreSize (.int 32))) (.int 32) o =
      (.bv 32 (.value (xs ⟨i, hi⟩)), false, o') := by
  intro o
  have hs : add3Dl.typeStoreSize (.int 32) = 4 := by kernel_rfl
  rw [hdl, hs, hr]
  exact bytesToValue_int_concrete _ _ _ 32 (xs ⟨i, hi⟩) o (by kernel_rfl) (by decide)
    (getLogicalBit_valBytes (xs ⟨i, hi⟩))

set_option hygiene false in
/-- A load of slot `i` of buffer `k` (base `B`, words `xs`) into `%dst` from `%src`. -/
macro "add3_load " i:num "," k:num "," B:term:max "," xs:term:max "," hB4:term:max ","
    hB:term:max "," dst:str "," src:str : tactic => `(tactic| (
  refine detHalts_running (by kernel_rfl) hwf fun hwf => ?_
  refine detHalts_load_top (d := dfr) (p := slotPtrK $k $B $i) (as := 1)
    (iid := .id (.name $dst)) (ty := .int 32) (ptrTy := .ptr 1)
    (ptrExp := .identifier (.local_id (.name $src))) (align? := some 4) (noundef := false) (md := [])
    (mo := bufObj $k $B (bufOf $xs)) (off := 4 * $i) (rv := .bv 32 (.value ($xs ⟨$i, by decide⟩)))
    (val := .bv 32 (.value ($xs ⟨$i, by decide⟩)))
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (verify_slotSt _ $k $B (bufOf $xs) $i false (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
      $hB4 $hB (by decide))
    (load_slotSt _ $B $xs $i $k (by decide) (by kernel_rfl) (by kernel_rfl))
    (by kernel_rfl) hwf fun hwf => ?_))

set_option hygiene false in
/-- The proof of `lane_detHalts` for the literal lane `i`. -/
macro "add3_lane " i:num : tactic => `(tactic| (
  refine detHalts_stepN 5 hwf (by det_to) fun hwf => ?_
  add3_load $i, 2, Ba, xa, hBa4, hBa, "va", "pa"
  add3_load $i, 3, Bb, xb, hBb4, hBb, "vb", "pb"
  add3_load $i, 4, Bc, xc, hBc4, hBc, "vc", "pc"
  refine detHalts_stepN 3 hwf (by det_to) fun hwf => ?_
  refine detHalts_running (by kernel_rfl) hwf fun hwf => ?_
  refine detHalts_store_top (d := dfr) (iid := .void 0) (p := slotPtrK 1 Bd $i) (as := 1)
    (val := .bv 32 (.value (outV xa xb xc ⟨$i, by decide⟩))) (valTy := .int 32)
    (valExp := .identifier (.local_id (.name "y"))) (ptrTy := .ptr 1)
    (ptrExp := .identifier (.local_id (.name "pd"))) (align? := some 4)
    (mo := bufObj 1 Bd bd) (off := 4 * $i)
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (verify_slotSt _ 1 Bd bd $i true (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
      hBd4 hBd (by decide)) hwf fun hwf => ?_
  exact DetOk.detHalts hwf (n := 1) (by det_ok)))

/-- The hypotheses of a work-item on the buffers' bases: 4-byte aligned, no wrap-around. -/
structure Bases (Bd Ba Bb Bc : BitVec 64) : Prop where
  d4 : Bd.toNat % 4 = 0
  a4 : Ba.toNat % 4 = 0
  b4 : Bb.toNat % 4 = 0
  c4 : Bc.toNat % 4 = 0
  d : Bd.toNat + 128 ≤ 2 ^ 64
  a : Ba.toNat + 128 ≤ 2 ^ 64
  b : Bb.toNat + 128 ≤ 2 ^ 64
  c : Bc.toNat + 128 ≤ 2 ^ 64
  d0 : Bd ≠ 0
  a0 : Ba ≠ 0
  b0 : Bb ≠ 0
  c0 : Bc ≠ 0

set_option hygiene false in
/-- `theorem n`: work-item `i` (a literal) halts with `laneMemK i`. -/
macro "add3_lane_thm " n:ident i:num : command => `(
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
theorem $n (Bd Ba Bb Bc : BitVec 64) (bd : Array MemByte) (xa xb xc : Fin 32 → BitVec 32)
    (hB : Bases Bd Ba Bb Bc)
    (hwf : Config.WellFormed (laneCall $i Bd Ba Bb Bc bd (bufOf xa) (bufOf xb) (bufOf xc))) :
    DetHalts .void (laneMemK $i (by decide) Bd Ba Bb Bc bd xa xb xc)
      (laneCall $i Bd Ba Bb Bc bd (bufOf xa) (bufOf xb) (bufOf xc)) := by
  have hBa4 := hB.a4; have hBa := hB.a; have hBb4 := hB.b4; have hBb := hB.b
  have hBc4 := hB.c4; have hBc := hB.c; have hBd4 := hB.d4; have hBd := hB.d
  add3_lane $i)


end RjLLVM.LLVM.Add3K
