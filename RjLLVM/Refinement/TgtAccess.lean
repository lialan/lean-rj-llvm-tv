-- SPDX-License-Identifier: MIT
import RjLLVM.Refinement.TV3

/-!
# Target access permissions of the elementwise kernels (plan §1 item 5, §2 A2; PR 04)

The contract gives each buffer an access permission (`contracts/*.json`, `"access"`): the
output buffer is writable, other pointer parameters may be readable or unused; the kernarg segment is
read-only. A comparison of the final memories cannot show that the target respects these
permissions: a store to an input buffer that writes back the old value leaves the final memory
unchanged. This module checks every access the target makes, one by one.

## What is an access of the target

The kernel's text is the common prologue, the body and `s_endpgm` (`ewText`). The prologue and
`s_endpgm` make no data access (`RjLLVM.Fill.prologue_reach`: memory, layout and script unchanged;
`global_prefetch_b8` makes no access). The body is the instruction list `r.prog` of the target
analysis (`tgtAnalyze`), and `BodyFacts b body 0 r.prog` states that the decoded instruction at
each body word is the corresponding `TI`. `trun_reach` (the machine run of the body) executes
the instructions in this order, each one from the run invariant `MInv` with the wave and bytes
of `trun` on the prefix before it. The data accesses of an instruction on a wave are
`tiAccesses`: one read of `4·cnt` kernarg bytes for `s_load`, one 4-byte read (`global_load_b32`)
or write (`global_store_b32`) at the lane's address for every lane in EXEC.
`progAccesses P (s, M)` lists the accesses of the run of `P` from the wave `s` and bytes `M`,
instruction by instruction, lane by lane.

## The check

`permLayout` is the contract as an ISA page layout with one-byte pages: the output window
writable only, the kernarg segment and the windows of readable pointer parameters readable only.
`run_sound` (the soundness of the target analysis) holds for every layout that allows the
abstract state's accesses (`Bnd`). On `permLayout` it gives `TPre`: each instruction's accesses
complete on `permLayout`. `byteOk_of_dataOk` reads this back as the contract permission
(`Permitted`): every byte a read uses is a kernarg byte or a byte of a read buffer; every byte a
write uses is a byte of the output buffer.

`ew_tgt_access`: for every input of the contract and every machine environment, every access of
the body run is `Permitted`. Its premises are the analysis result `r` and two checks of the
contract permissions: `r.out = sp.out`, and every loaded parameter is a pointer other than the
output (`hloads`).

## The machine's log

This module checks the accesses of the decoded instructions. `RjLLVM.Refinement.TgtLog` checks
the machine's own access log (`Vm.log`, `RjIsa.Mem.Vm`): the run from the launch to the halt
appends exactly the entries `progKeys` of the body, and each of them is permitted
(`ew_log_permitted`).
-/

set_option maxRecDepth 100000

namespace RjLLVM.Refinement.TV3

open RjIsa RjIsa.Machine RjIsa.Exec RjIsa.Mem RjIsa.Logic RjIsa.Logic.Cdna5
  RjIsa.Logic.Examples.Cdna5
open RjIsa.Logic.Cdna5.MemLift (AccessOk DataAccess Bytes sA)
open RjIsa.Verify.MachineMem (DataOk)
open RjIsa.Logic.Cdna5.Lift (laneAddr laneAddrs)
open RjLLVM.Gen RjLLVM.Gen.Target

set_option warn.classDefReducibility false
attribute [local instance high] RjLLVM.ISA.fillRegs

set_option hygiene false in
local notation "cfg" => @WaveConfig.gfx1250R RjLLVM.ISA.fillRegs

/-! ## The contract permissions -/

section Perm

variable (ps : List Param) (bases : Nat → Nat) (out : Nat)

/-- Byte `x` may be written: it is a byte of the output buffer. -/
def WriteOk (x : Nat) : Prop := bases out ≤ x ∧ x < bases out + 128

/-- Byte `x` may be read: a kernarg byte, or a byte of a pointer parameter other than the output
(a `read` buffer). -/
def ReadOk (x : Nat) (readable : Nat → Bool) : Prop :=
  (ewKargAddr ≤ x ∧ x < ewKargAddr + 4096) ∨
    ∃ k, isPtrAt ps k = true ∧ k ≠ out ∧ readable k = true ∧ bases k ≤ x ∧ x < bases k + 128

/-- Byte `x` may be used by an access of kind `k`: reads and writes only. -/
def ByteOk (readable : Nat → Bool) : AccessKind → Nat → Prop
  | .read, x => ReadOk ps bases out x readable
  | .write, x => WriteOk bases out x
  | _, _ => False

/-- **An access the contract permits**: it ends below `2^64`, and each of its bytes may be used
by its kind. -/
def Permitted (a : DataAccess) (readable : Nat → Bool := fun _ => true) : Prop :=
  a.addr.toNat + a.size ≤ 2 ^ 64 ∧ ∀ j < a.size, ByteOk ps bases out readable a.kind (a.addr.toNat + j)

/-- Read-only page permissions. -/
def roPerm : Perm := { readable := true, writable := false, executable := false }

/-- Write-only page permissions. -/
def woPerm : Perm := { readable := false, writable := true, executable := false }

/-- The windows of the read buffers. -/
def readRuns (readable : Nat → Bool) : List PageRun :=
  (List.range ps.length).filterMap fun k =>
    if isPtrAt ps k = true ∧ k ≠ out ∧ readable k = true then some ⟨bases k, 128, roPerm⟩ else none

/-- **The contract as a page layout** (one-byte pages): the output window write-only, the
kernarg segment and the read buffers read-only, no code page. -/
def permLayout (readable : Nat → Bool) : Layout where
  runs := ⟨bases out, 128, woPerm⟩ :: ⟨ewKargAddr, 4096, roPerm⟩ :: readRuns ps bases out readable
  pageBytes := 1
  codePages := []

end Perm

section PermLemmas

variable {ps : List Param} {bases : Nat → Nat} {out : Nat} {readable : Nat → Bool}

theorem mem_readRuns {r : PageRun} (h : r ∈ readRuns ps bases out readable) :
    ∃ k, isPtrAt ps k = true ∧ k ≠ out ∧ readable k = true ∧ r = ⟨bases k, 128, roPerm⟩ := by
  obtain ⟨k, -, he⟩ := List.mem_filterMap.1 h
  split at he
  · rename_i hk
    exact ⟨k, hk.1, hk.2.1, hk.2.2, (Option.some.inj he).symm⟩
  · cases he

theorem permLayout_isCode (x : Nat) : (permLayout ps bases out readable).isCode x = false := rfl

/-- **What `permLayout` allows is permitted.** -/
theorem byteOk_of_dataOk {k : AccessKind} {x : Nat} (h : DataOk (permLayout ps bases out readable) k x) :
    ByteOk ps bases out readable k x := by
  obtain ⟨⟨r, hr, hal⟩, -⟩ := h
  have hm := List.mem_of_find?_eq_some hr
  have hp := List.find?_some hr
  simp only [permLayout, Nat.mul_one, Bool.and_eq_true, decide_eq_true_eq] at hp
  simp only [permLayout, List.mem_cons] at hm
  rcases hm with rfl | rfl | hm
  · cases k <;> simp [Perm.allows, woPerm] at hal
    exact hp
  · cases k <;> simp [Perm.allows, roPerm] at hal
    exact Or.inl hp
  · obtain ⟨j, hj, hjo, hread, rfl⟩ := mem_readRuns hm
    cases k <;> simp [Perm.allows, roPerm] at hal
    exact Or.inr ⟨j, hj, hjo, hread, hp⟩

/-- An output byte is writable on `permLayout`. -/
theorem dataOk_write {x : Nat} (h : WriteOk bases out x) :
    DataOk (permLayout ps bases out readable) .write x := by
  refine ⟨⟨⟨bases out, 128, woPerm⟩, ?_, rfl⟩, rfl⟩
  simp only [Layout.runOf?, permLayout]
  rw [List.find?_cons_of_pos]
  simp only [Nat.mul_one, Bool.and_eq_true, decide_eq_true_eq]
  exact h

/-- A byte of a read-only window that is not an output byte is readable on `permLayout`. -/
theorem dataOk_read {x : Nat} (hno : ¬ WriteOk bases out x) {r : PageRun}
    (hr : r ∈ ⟨ewKargAddr, 4096, roPerm⟩ :: readRuns ps bases out readable)
    (hx : r.base ≤ x ∧ x < r.base + r.pages) :
    DataOk (permLayout ps bases out readable) .read x := by
  have hs : ((permLayout ps bases out readable).runOf? x).isSome := by
    unfold Layout.runOf?
    rw [List.find?_isSome]
    refine ⟨r, List.mem_cons_of_mem _ hr, ?_⟩
    simp only [permLayout, Nat.mul_one, Bool.and_eq_true, decide_eq_true_eq]
    exact hx
  obtain ⟨r', hr'⟩ := Option.isSome_iff_exists.1 hs
  refine ⟨⟨r', hr', ?_⟩, rfl⟩
  have hm := List.mem_of_find?_eq_some hr'
  have hp := List.find?_some hr'
  simp only [permLayout, Nat.mul_one, Bool.and_eq_true, decide_eq_true_eq] at hp
  simp only [permLayout, List.mem_cons] at hm
  rcases hm with rfl | rfl | hm
  · exact absurd hp hno
  · rfl
  · obtain ⟨j, -, -, -, rfl⟩ := mem_readRuns hm
    rfl

end PermLemmas

/-! ## The accesses of the body -/

/-- The lanes in EXEC. -/
def execLanes (s : WaveState cfg) : List Nat :=
  (List.range 32).filter fun l => (execOf s).getLsbD l

/-- **The data accesses of an instruction** on the wave `s`, lane by lane. -/
def tiAccesses : TI → WaveState cfg → List DataAccess
  | .sload _ _ _ cnt S off, s => [⟨.read, sA S (off : Int) (Operand.readLoc s), 4 * cnt⟩]
  | .lload _ _ S V, s => (execLanes s).map fun l => ⟨.read, laneAddr s S V 4 0 l, 4⟩
  | .lstore _ S V _, s => (execLanes s).map fun l => ⟨.write, laneAddr s S V 4 0 l, 4 * 1⟩
  | .bload _ _ V R c, s => ((List.range 32).filter (Buf.bvalid s R V c)).map fun l =>
      ⟨.read, BitVec.ofNat 64 (Buf.baddr s R V c l), 4⟩
  | .bstore _ V R _ c, s => ((List.range 32).filter (Buf.bvalid s R V c)).map fun l =>
      ⟨.write, BitVec.ofNat 64 (Buf.baddr s R V c l), 4⟩
  | _, _ => []

/-- **The data accesses of the run of a list** from the wave and bytes `x`, in order. -/
def progAccesses : List TI → WaveState cfg × Bytes → List DataAccess
  | [], _ => []
  | i :: P, (s, M) => tiAccesses i s ++ progAccesses P (i.wave s M, i.mem s M)

theorem mem_execLanes {s : WaveState cfg} {l : Nat} (h : l ∈ execLanes s) :
    l < 32 ∧ (execOf s).getLsbD l = true := by
  simp only [execLanes, List.mem_filter, List.mem_range] at h
  exact h

/-- The run-time requirements of a list make each of its accesses complete on the layout. -/
theorem accessOk_of_tpre {w : WaitCounters} {L : Layout} :
    ∀ (P : List TI) (x : WaveState cfg × Bytes), TPre w L P x →
      ∀ a ∈ progAccesses P x, AccessOk L a
  | [], _, _, a, ha => by simp [progAccesses] at ha
  | i :: P, (s, M), ⟨hpre, hT⟩, a, ha => by
    simp only [progAccesses, List.mem_append] at ha
    rcases ha with ha | ha
    · cases i with
      | sload cls n D cnt S off =>
        simp only [tiAccesses, List.mem_singleton] at ha
        subst ha
        exact hpre
      | lload n D S V =>
        simp only [tiAccesses, List.mem_map] at ha
        obtain ⟨l, hl, rfl⟩ := ha
        obtain ⟨hl32, hle⟩ := mem_execLanes hl
        exact hpre.2 l hl32 hle
      | lstore n S V R =>
        simp only [tiAccesses, List.mem_map] at ha
        obtain ⟨l, hl, rfl⟩ := ha
        obtain ⟨hl32, hle⟩ := mem_execLanes hl
        exact hpre.2 l hl32 hle
      | bload n D V R c =>
        simp only [tiAccesses, List.mem_map, List.mem_filter, List.mem_range] at ha
        obtain ⟨l, ⟨hl32, hv⟩, rfl⟩ := ha
        exact hpre.2 l hl32 hv
      | bstore n V R S c =>
        simp only [tiAccesses, List.mem_map, List.mem_filter, List.mem_range] at ha
        obtain ⟨l, ⟨hl32, hv⟩, rfl⟩ := ha
        exact hpre.2 l hl32 hv
      | wait | nop | smov | vmov | vbin | vtern => simp [tiAccesses] at ha
    · exact accessOk_of_tpre P _ hT a ha

/-- An access that completes on `permLayout` is permitted. -/
theorem permitted_of_accessOk {ps : List Param} {bases : Nat → Nat} {out : Nat} {readable : Nat → Bool}
    {a : DataAccess} (h : AccessOk (permLayout ps bases out readable) a) : Permitted ps bases out a readable :=
  ⟨h.1, fun j hj => byteOk_of_dataOk (h.2 j hj)⟩

/-! ## The elementwise kernels -/

section Entry

variable {sp : EWSpec} {body : Array (BitVec 32)}

/-- The wave and bytes at the entry of the body: the prologue's exit wave from the entry wave of
`st`, and the bytes of `st`. -/
abbrev bodyEntryE (st : Isa.cdna5.State cfg) (inp : Inputs) : WaveState cfg × Bytes :=
  (RjLLVM.Fill.prologueWave (s0E st inp), st.cu.mem.vm.mem.get)

/-- **The target's accesses are permitted** (at the entry). For a body that the target analysis
accepts (`r`), with the output of the source (`hout`) and loads only from pointer parameters other
than the output (`hloads`): for every input of the contract, every machine state that meets the
entry assumption and every machine environment, every data access of the body run
(`progAccesses`, every instruction, every lane) is `Permitted`: reads only from the kernarg
segment and the read buffers, writes only to the output buffer. -/
theorem ew_tgt_access_entry {r : TgtResult}
    (htgt : tgtAnalyze sp.params body = some r) (hkr : r.kargRead ≤ 4096)
    (hloads : ∀ k ∈ r.loads, isPtrAt sp.params k = true ∧ k ≠ sp.out) (hout : r.out = sp.out)
    (hptr : isPtrAt sp.params sp.out = true) {bases : Nat → Nat}
    (hc : EWLaunchContract sp.params bases) {bufs : Nat → Fin 32 → BitVec 32}
    {args : Nat → BitVec 32} {b : Nat} {st : Isa.cdna5.State cfg}
    (hE : AbiEntry (ewText body) sp.params bases bufs args b st) (inp : Inputs)
    (readable : Nat → Bool := fun _ => true)
    (hallow : ∀ k ∈ r.loads, readable k = true := by intros; rfl) :
    ∀ a ∈ progAccesses r.prog (bodyEntryE st inp),
      Permitted sp.params bases sp.out a readable := by
  obtain ⟨-, A, hA, hAout, hkm, hld⟩ := tgtAnalyze_spec htgt
  let s := RjLLVM.Fill.prologueWave (s0E st inp)
  let M := st.cu.mem.vm.mem.get
  have hk : RjLLVM.Fill.kernAddr s = BitVec.ofNat 64 ewKargAddr := by
    show RjLLVM.Fill.kernAddr (RjLLVM.Fill.prologueWave _) = _
    rw [RjLLVM.Fill.kernAddr_prologueWave, s0E_kernAddr hE inp]
  have hP : ∀ k, isPtrAt sp.params k = true → argPtr sp.params M s k = BitVec.ofNat 64 (bases k) :=
    fun k hk => by
      show argPtr _ _ (RjLLVM.Fill.prologueWave _) _ = _
      rw [argPtr_prologueWave, s0E_argPtr hc hE inp hk]
  have hex : ∀ l < 32, (execOf s).getLsbD l = true := fun l hl => by
    show (execOf (RjLLVM.Fill.prologueWave _)).getLsbD l = true
    rw [RjLLVM.Fill.execOf_prologueWave, s0E_exec hE inp]
    revert l; decide
  have hv : ∀ l < 32, s.readCell (.vgpr 0 l) = BitVec.ofNat 32 l := fun l hl => by
    show (RjLLVM.Fill.prologueWave _).readCell _ = _
    rw [RjLLVM.Fill.prologueWave_vgpr0, s0E_readCell]
    exact hE.v0 l hl
  -- the windows are disjoint from the output window
  have hnoK : ∀ x, ewKargAddr ≤ x → x < ewKargAddr + 4096 → ¬ WriteOk bases sp.out x := by
    intro x h1 h2 ⟨h3, h4⟩
    rcases hc.kernarg sp.out hptr with h | h <;> omega
  have hnoB : ∀ k, isPtrAt sp.params k = true → k ≠ sp.out → ∀ x, bases k ≤ x →
      x < bases k + 128 → ¬ WriteOk bases sp.out x := by
    intro k hk hko x h1 h2 ⟨h3, h4⟩
    rcases hc.sep k sp.out hk hptr hko with h | h <;> omega
  have hread : ∀ k ∈ r.loads, isPtrAt sp.params k = true → k ≠ sp.out →
      AccessOk (permLayout sp.params bases sp.out readable) ⟨.read, BitVec.ofNat 64 (bases k), 128⟩ := by
    intro k hkl hk hko
    have hf := hc.fits k hk
    refine ⟨by simp only [toNat_ofNat_of_fits hf]; omega, fun j hj => ?_⟩
    simp only [toNat_ofNat_of_fits hf]
    refine dataOk_read (hnoB k hk hko _ (by omega) (by simp only at hj ⊢; omega))
      (r := ⟨bases k, 128, roPerm⟩) (List.mem_cons_of_mem _ ?_) ⟨by simp, by simp only at hj ⊢; omega⟩
    exact List.mem_filterMap.2 ⟨k, List.mem_range.2 (lt_of_isPtrAt hk), by simp [hk, hko, hallow k hkl]⟩
  have hB : Bnd sp.params (permLayout sp.params bases sp.out readable) M s A := by
    refine ⟨?_, fun p hp => ?_, fun p e he => ?_, ?_, ?_⟩
    · rw [hk, hkm]
      refine ⟨by show ewKargAddr + r.kargRead ≤ _; simp only [ewKargAddr]; omega,
        fun j hj => ?_⟩
      have hj' : j < r.kargRead := hj
      show DataOk _ _ ((BitVec.ofNat 64 ewKargAddr).toNat + j)
      rw [show (BitVec.ofNat 64 ewKargAddr).toNat = ewKargAddr from rfl]
      exact dataOk_read (hnoK _ (by omega) (by omega)) List.mem_cons_self
        ⟨by simp, by simp only; omega⟩
    · rw [hld] at hp
      obtain ⟨hpp, hpo⟩ := hloads p hp
      rw [hP p hpp]
      exact hread p hp hpp hpo
    · rw [hAout, Option.some.injEq, Prod.mk.injEq] at he
      obtain ⟨rfl, -⟩ := he
      rw [hout, hP _ hptr]
      have hf := hc.fits _ hptr
      refine ⟨by simp only [toNat_ofNat_of_fits hf]; omega, fun j hj => ?_⟩
      simp only [toNat_ofNat_of_fits hf]
      exact dataOk_write ⟨by omega, by simp only at hj; omega⟩
    · show execOf (RjLLVM.Fill.prologueWave _) = _
      rw [RjLLVM.Fill.execOf_prologueWave, s0E_exec hE inp]
    · have := s0E_vsharp hc hE inp
      simp only [VSharpOk] at this ⊢
      rw [show RjLLVM.Fill.kernAddr s = RjLLVM.Fill.kernAddr (s0E st inp) from
        RjLLVM.Fill.kernAddr_prologueWave _]
      exact this
  obtain ⟨hT, -⟩ := run_sound (L := permLayout sp.params bases sp.out readable) hex r.prog hA
    (rel_init sp.params M hv) hB
  intro a ha
  exact permitted_of_accessOk (accessOk_of_tpre r.prog (s, M) hT a ha)

end Entry

section EW

variable {B : ByteArray} {name : String} {sp : EWSpec} {body : Array (BitVec 32)}

/-- The wave and bytes at the entry of the body of the launched state. -/
abbrev bodyEntry (F : ObjFacts B name sp.params body) (bases : Nat → Nat)
    (bufs : Nat → Fin 32 → BitVec 32) (args : Nat → BitVec 32) (inp : Inputs) :
    WaveState cfg × Bytes :=
  bodyEntryE (stR F bases bufs args) inp

/-- **The target's accesses are permitted** at the launched state (`ew_tgt_access_entry`). -/
theorem ew_tgt_access (F : ObjFacts B name sp.params body) {r : TgtResult}
    (htgt : tgtAnalyze sp.params body = some r) (hkr : r.kargRead ≤ 4096)
    (hloads : ∀ k ∈ r.loads, isPtrAt sp.params k = true ∧ k ≠ sp.out) (hout : r.out = sp.out)
    (hptr : isPtrAt sp.params sp.out = true) {bases : Nat → Nat}
    (hc : EWLaunchContract sp.params bases) (bufs : Nat → Fin 32 → BitVec 32)
    (args : Nat → BitVec 32) (inp : Inputs) :
    ∀ a ∈ progAccesses r.prog (bodyEntry F bases bufs args inp),
      Permitted sp.params bases sp.out a :=
  ew_tgt_access_entry htgt hkr hloads hout hptr hc (ew_launch_abiEntry F bufs args hc) inp

end EW

end RjLLVM.Refinement.TV3
