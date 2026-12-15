-- SPDX-License-Identifier: MIT
import RjLLVM.Gen.Vec.Entry

/-!
# The entry assumption of the vector class is satisfiable

`vAbiEntry_sat`: for every code of at most `(ewCodeEnd - ewCodeBase - 128) / 4` words, every
parameter list with at most 4096 kernarg bytes, every buffer layout `bv`, every input of the
contract `VLaunchContract ps bv bases` and all buffer bytes `mem`, some machine state meets
`VAbiEntry` (`vsatState`: the code at `ewCodeBase`, the kernarg page, byte `n` of buffer `k` at
`bases k + n`, the dispatched wave `ewWave`). So a claim for every state that meets it is not
vacuous. It is `abiEntry_sat` of the elementwise class with the bytes `mem k n` of each buffer
in place of its 32 words.
-/

namespace RjLLVM.Gen.Vec

open RjIsa RjIsa.Launch RjIsa.Mem RjIsa.Machine RjLLVM.ISA
open RjIsa.Logic.Cdna5.Lift
open RjIsa.Verify.MachineMem (Scripted DataOk)
open RjLLVM.Fill (ReadyOn)

set_option maxRecDepth 100000
set_option warn.classDefReducibility false
attribute [local instance high] RjLLVM.ISA.fillRegs

set_option hygiene false in
local notation "cfg" => @WaveConfig.gfx1250R RjLLVM.ISA.fillRegs

/-- The pointer parameter whose buffer holds `x` (the first one). -/
def vsatBuf? (ps : List Param) (bv : Nat → VBuf) (bases : Nat → Nat) (x : Nat) : Option Nat :=
  (List.range ps.length).find? fun k =>
    isPtrAt ps k && (decide (bases k ≤ x) && decide (x < bases k + (bv k).size))

/-- Byte `x` of the entry memory of `vsatState`: the code at `b`, the kernarg page, the buffers,
zero elsewhere. -/
def vsatByte (code : Array (BitVec 32)) (ps : List Param) (bv : Nat → VBuf) (bases : Nat → Nat)
    (mem : Nat → Nat → BitVec 8) (args : Nat → BitVec 32) (b x : Nat) : BitVec 8 :=
  if b ≤ x ∧ x < b + 4 * code.size then RjIsa.Logic.MachineLift.codeByte code (x - b)
  else if ewKargAddr ≤ x ∧ x < ewKargAddr + 4096 then
    BitVec.ofNat 8 (byteAt (kargBytesOf ps bases args) (x - ewKargAddr))
  else match vsatBuf? ps bv bases x with
    | some k => mem k (x - bases k)
    | none => 0

/-- A machine state that meets `VAbiEntry` (`vAbiEntry_sat`): `satState` with the memory
`vsatByte`. -/
def vsatState (code : Array (BitVec 32)) (ps : List Param) (bv : Nat → VBuf) (bases : Nat → Nat)
    (mem : Nat → Nat → BitVec 8) (args : Nat → BitVec 32) (b : Nat) : Isa.cdna5.State cfg :=
  { slot := { wave := ewWave b 0 0#64 0 },
    cu := { mem := { vm := { layout := satImage.legacyLayout,
                             mem := { init := vsatByte code ps bv bases mem args b } },
                     lds := #[] } } }

theorem vsatBuf?_eq {ps : List Param} {bv : Nat → VBuf} {bases : Nat → Nat}
    (hc : VLaunchContract ps bv bases) {k : Nat} (hk : isPtrAt ps k = true) {x : Nat}
    (h1 : bases k ≤ x) (h2 : x < bases k + (bv k).size) : vsatBuf? ps bv bases x = some k := by
  have hlt : k < ps.length := by
    unfold isPtrAt at hk
    rcases h : ps[k]? with _ | p
    · simp [h] at hk
    · exact (List.getElem?_eq_some_iff.mp h).1
  have hs : (vsatBuf? ps bv bases x).isSome := by
    unfold vsatBuf?
    rw [List.find?_isSome]
    exact ⟨k, List.mem_range.mpr hlt, by simp [hk, h1, h2]⟩
  obtain ⟨j, hj⟩ := Option.isSome_iff_exists.mp hs
  have := List.find?_some hj
  simp only [Bool.and_eq_true, decide_eq_true_eq] at this
  obtain ⟨hjp, hj1, hj2⟩ := this
  rw [hj]
  by_cases hjk : j = k
  · rw [hjk]
  · rcases hc.sep j k hjp hk hjk with h | h <;> omega

theorem vsatState_get (code : Array (BitVec 32)) (ps : List Param) (bv : Nat → VBuf)
    (bases : Nat → Nat) (mem : Nat → Nat → BitVec 8) (args : Nat → BitVec 32) (b x : Nat) :
    (vsatState code ps bv bases mem args b).cu.mem.vm.mem.get x =
      vsatByte code ps bv bases mem args b x := by
  simp [vsatState, Backing.get]

section Sat

variable {code : Array (BitVec 32)} {ps : List Param} {bv : Nat → VBuf} {bases : Nat → Nat}
  {mem : Nat → Nat → BitVec 8} {args : Nat → BitVec 32}
  (hcs : 4 * code.size + 128 ≤ ewCodeEnd - ewCodeBase) (hks : kargSize ps ≤ 4096)
  (hc : VLaunchContract ps bv bases)

include hcs in
theorem vsatState_kernarg {i : Nat} (hi : i < 4096) :
    (vsatState code ps bv bases mem args ewCodeBase).cu.mem.vm.mem.get (ewKargAddr + i) =
      BitVec.ofNat 8 (byteAt (kargBytesOf ps bases args) i) := by
  rw [vsatState_get, vsatByte,
    if_neg (by simp only [ewCodeBase, ewKargAddr, ewCodeEnd] at hcs ⊢; omega),
    if_pos (by omega), Nat.add_sub_cancel_left]

include hcs hc in
theorem vsatState_buf {k : Nat} (hk : isPtrAt ps k = true) {i : Nat} (hi : i < (bv k).size) :
    (vsatState code ps bv bases mem args ewCodeBase).cu.mem.vm.mem.get (bases k + i) =
      mem k i := by
  have hck := hc.code k hk
  have hkk := hc.kernarg k hk
  rw [vsatState_get, vsatByte,
    if_neg (by simp only [ewCodeBase, ewCodeEnd] at hcs hck ⊢; omega),
    if_neg (by simp only [ewKargAddr] at hkk ⊢; omega),
    vsatBuf?_eq hc hk (by omega) (by omega)]
  simp only
  rw [show bases k + i - bases k = i by omega]

theorem vsatState_dataOk {k : AccessKind} (hk : k ≠ .execute) {x : Nat} (hx : x < 2 ^ 64)
    (hw : x < ewCodeBase ∨ ewCodeEnd ≤ x) :
    DataOk (vsatState code ps bv bases mem args ewCodeBase).cu.mem.vm.layout k x := by
  refine dataOk_legacy satImage hk hx ?_
  rw [satImage_isCode]
  simp only [decide_eq_false_iff_not, not_and, Nat.not_lt]
  omega

include hcs in
theorem vsatState_loaded :
    RjIsa.Logic.Cdna5.Loaded (BitVec.ofNat 64 ewCodeBase) code
      (vsatState code ps bv bases mem args ewCodeBase) := by
  have hb : (BitVec.ofNat 64 ewCodeBase).toNat = ewCodeBase := rfl
  refine ⟨?_, fun k hk => ?_, ?_⟩
  · rw [hb]; simp only [ewCodeBase, ewCodeEnd] at hcs ⊢; omega
  · refine RjIsa.Logic.MachineLift.wordAt_of_bytes fun i hi => ?_
    show (vsatState code ps bv bases mem args ewCodeBase).cu.mem.vm.mem.get _ = _
    rw [vsatState_get, vsatByte, hb, if_pos (by omega),
      show ewCodeBase + 4 * k + i - ewCodeBase = 4 * k + i by omega,
      RjIsa.Logic.MachineLift.codeByte_at code hk hi]
  · refine ⟨show 0 < 4096 by decide, fun x hx1 hx2 => ?_⟩
    rw [hb] at hx1 hx2
    simp only [RjIsa.Logic.MachineLift.lineOf] at hx1 hx2
    have hx : x < 2 ^ 64 := by simp only [ewCodeBase, ewCodeEnd] at hcs hx2; omega
    refine ⟨⟨_, legacyLayout_runOf? satImage hx, rfl⟩, ?_⟩
    show satImage.legacyLayout.isCode x = true
    rw [legacyLayout_isCode, satImage_isCode]
    simp only [decide_eq_true_eq]
    simp only [ewCodeBase, ewCodeEnd] at hcs hx1 hx2 ⊢
    omega

include hcs hks hc in
/-- `vsatState` meets the entry assumption. -/
theorem vsatState_vAbiEntry :
    VAbiEntry code ps bv bases mem args ewCodeBase
      (vsatState code ps bv bases mem args ewCodeBase) where
  codeIn := ⟨Nat.le_refl _, by simp only [ewCodeBase, ewCodeEnd] at hcs ⊢; omega⟩
  pc := (ewWave_pc _ _ _ _).trans (BitVec.add_zero _)
  loaded := vsatState_loaded hcs
  s0 := ewWave_s0 _ _ _ _
  s1 := ewWave_s1 _ _ _ _
  v0 := fun _ hl => ewWave_v0 _ _ _ _ hl
  exec := ewWave_exec _ _ _ _
  mode := ewWave_mode _ _ _ _
  wait := ewWave_wait _ _ _ _
  ready := ewWave_ready _ _ _ _
  idle := ⟨rfl, ewWave_sleep _ _ _ _, (ewWave_ready _ _ _ _).pend⟩
  scripted := fun _ => rfl
  kernarg := fun _ hi => vsatState_kernarg hcs hi
  kargPtr := fun _ _ hp ho _ hi =>
    kargPtr_of_page hks (fun _ hi => vsatState_kernarg hcs hi) hp ho hi
  kargI32 := fun _ _ hp ho _ hi =>
    kargI32_of_page hks (fun _ hi => vsatState_kernarg hcs hi) hp ho hi
  kargRsrc := fun _ _ hp ho _ hi =>
    kargRsrc_of_page hks (fun _ hi => vsatState_kernarg hcs hi) hp ho hi
  buf := fun _ hk _ hi => vsatState_buf hcs hc hk hi
  kargOk := fun _ hi => vsatState_dataOk (by decide)
    (by simp only [ewKargAddr]; omega) (Or.inr (by simp only [ewKargAddr, ewCodeEnd]; omega))
  bufOk := fun k hk _ hi => by
    have hf := hc.fits k hk
    have hck := hc.code k hk
    exact ⟨vsatState_dataOk (by decide) (by omega) (by omega),
      vsatState_dataOk (by decide) (by omega) (by omega)⟩

end Sat

/-- **The entry assumption of the vector class is satisfiable** (module docstring). -/
theorem vAbiEntry_sat {code : Array (BitVec 32)} {ps : List Param} {bv : Nat → VBuf}
    (hcs : 4 * code.size + 128 ≤ ewCodeEnd - ewCodeBase) (hks : kargSize ps ≤ 4096)
    {bases : Nat → Nat} (hc : VLaunchContract ps bv bases) (mem : Nat → Nat → BitVec 8)
    (args : Nat → BitVec 32) :
    ∃ b st, VAbiEntry code ps bv bases mem args b st :=
  ⟨_, _, vsatState_vAbiEntry (mem := mem) (args := args) hcs hks hc⟩

end RjLLVM.Gen.Vec
