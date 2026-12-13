-- SPDX-License-Identifier: MIT
import RjIsa.Logic.Cdna5.Lift.RegionSummary
import RjLLVM.LLVM.Definedness
import RjLLVM.Contract
import RjIsa.Logic.Cdna5.Auto.Tactic

/-!
# TV1: an LLVM function against an ISA region

`TV1Ternary f T b code ra rb rc rd written` relates a three-argument `i32` LLVM function (`f a b c
m` is its initial call configuration with memory `m`) to the gfx1250 region of `code` at `b`,
under the register map: on entry, lane `l` of VGPRs `ra`, `rb`, `rc` holds the arguments of
work-item `l`; on exit, lane `l` of VGPR `rd` holds its result. For every wave that is `Ready`
with wait counters that satisfy the targets `T` (`ReadyW T`; `T = []` for a region without
waits), and every well-formed LLVM memory:

* the region reaches its exit `t`, and that exit is its only finished outcome (no other exit,
  halt, stall or fault; `Reach.det`);
* for every lane `l < 32` that EXEC enables, the LLVM call with lane `l`'s arguments has exactly
  one behaviour: it halts silently, returns the value lane `l` of `rd` holds at the exit, and
  leaves the memory as it was (`DetHalts`, `DetHalts.behaves_iff`);
* every lane EXEC disables keeps its old value of `rd`;
* every cell outside `written` keeps its value.

TV1 says nothing about where the arguments come from (the ABI), about memory beyond the LLVM
side, or about the kernel around the region.

`tv1_of` builds a TV1 result from a program that covers the code (`ProgOkW`), the closed form of
its lanes and frame, and a source summary. The proof of each case is then three lemmas: one per
side, and the frame.

`tv1_transfer` moves a TV1 result from one region to another through an ISA equivalence that
observes the lanes of `rd` (`Equiv … (obs (lanesOf [rd]))`, as the corpus proofs give). The
equivalence observes only `rd`, so the frame of the other region is a separate obligation.
-/

namespace RjLLVM

open RjIsa RjIsa.Logic RjIsa.Logic.Cdna5 RjIsa.Logic.Examples.Cdna5 RjIsa.Logic.Cdna5.Auto
open LeanNanoLlvm.Semantics RjLLVM.LLVM RjIsa.Logic.Cdna5.Lift

/-- The logical input of a TV1 result: a wave and an LLVM memory. -/
def tv1Contract (T : List WaitTarget) : Contract (WaveState cfg × MemoryState) where
  holds := fun ⟨s, m⟩ => ReadyW T s ∧ m.WellFormed
  sat := by
    obtain ⟨s, hs⟩ := readyW_sat T
    exact ⟨⟨s, {}⟩, hs, MemoryState.empty_wf⟩

/-- See the module documentation. -/
def TV1Ternary (f : BitVec 32 → BitVec 32 → BitVec 32 → MemoryState → Config)
    (T : List WaitTarget) (b : BitVec 64) (code : Array (BitVec 32)) (ra rb rc rd : Nat)
    (written : Cell → Prop) : Prop :=
  ∀ s m, (tv1Contract T).holds (s, m) →
    ∃ t, (regionW T b code).Reach (aluMachine cfg) s (.exit t) ∧
      (∀ o, (regionW T b code).Reach (aluMachine cfg) s o → o.Done → o = .exit t) ∧
      (∀ l, l < 32 → (execOf s).getLsbD l = true →
        DetHalts (.bv 32 (.value (t.readCell (.vgpr rd l)))) m
          (f (s.readCell (.vgpr ra l)) (s.readCell (.vgpr rb l)) (s.readCell (.vgpr rc l)) m)) ∧
      (∀ l, l < 32 → (execOf s).getLsbD l = false →
        t.readCell (.vgpr rd l) = s.readCell (.vgpr rd l)) ∧
      (∀ x, ¬ written x → t.readCell x = s.readCell x)

/-- The cells a region that writes only VGPR `r` (and the PC) may change. -/
def writesVgpr (r : Nat) : Cell → Prop
  | .vgpr r' _ => r' = r
  | .pcLo | .pcHi => True
  | _ => False

/-- **TV1 from the two sides.** `P` covers `code` with the targets `G` (all in `T`), and its
issues read no wait target; lane `l` of `rd` after `P` is `F` of the argument lanes when EXEC
enables `l`, and keeps its value otherwise; `P` writes inside `written`; and the source call
halts silently with `F a b c` for all arguments. -/
theorem tv1_of {f : BitVec 32 → BitVec 32 → BitVec 32 → MemoryState → Config}
    {T : List WaitTarget} {b : BitVec 64} {code : Array (BitVec 32)} {ra rb rc rd : Nat}
    {written : Cell → Prop} {P : Prog} {G : List (Option WaitTarget)}
    {F : BitVec 32 → BitVec 32 → BitVec 32 → BitVec 32}
    (hs : code.size < 2 ^ 32) (hp : ProgOkW b code 0 P G) (htf : ProgTF P)
    (hT : ∀ t ∈ targets G, t ∈ T)
    (hlane : ∀ s l, l < 32 → (runW P (entry b code s)).readCell (.vgpr rd l) =
      if (execOf s).getLsbD l then
        F (s.readCell (.vgpr ra l)) (s.readCell (.vgpr rb l)) (s.readCell (.vgpr rc l))
      else s.readCell (.vgpr rd l))
    (hframe : ∀ s x, ¬ written x → (runW P (entry b code s)).readCell x = s.readCell x)
    (hsrc : ∀ a b c m, MemoryState.WellFormed m →
      DetHalts (.bv 32 (.value (F a b c))) m (f a b c m)) :
    TV1Ternary f T b code ra rb rc rd written := by
  intro s m ⟨hr, hm⟩
  have hreach := regionW_reach hs hp hT hr
  refine ⟨_, hreach, fun o ho hd => exit_unique hreach ho hd, fun l hl he => ?_,
    fun l hl he => ?_, fun x hx => ?_⟩
  · rw [readCell_runWW G _ htf, hlane s l hl, if_pos he]
    exact hsrc _ _ _ m hm
  · rw [readCell_runWW G _ htf, hlane s l hl, he, if_neg Bool.false_ne_true]
  · rw [readCell_runWW G _ htf, hframe s x hx]

/-- **TV1 for a region without waits.** -/
theorem tv1_of_alu {f : BitVec 32 → BitVec 32 → BitVec 32 → MemoryState → Config}
    {b : BitVec 64} {code : Array (BitVec 32)} {ra rb rc rd : Nat}
    {written : Cell → Prop} {P : Prog} {F : BitVec 32 → BitVec 32 → BitVec 32 → BitVec 32}
    (hs : code.size < 2 ^ 32) (hp : ProgOk b code 0 P)
    (hlane : ∀ s l, l < 32 → (runW P (entry b code s)).readCell (.vgpr rd l) =
      if (execOf s).getLsbD l then
        F (s.readCell (.vgpr ra l)) (s.readCell (.vgpr rb l)) (s.readCell (.vgpr rc l))
      else s.readCell (.vgpr rd l))
    (hframe : ∀ s x, ¬ written x → (runW P (entry b code s)).readCell x = s.readCell x)
    (hsrc : ∀ a b c m, MemoryState.WellFormed m →
      DetHalts (.bv 32 (.value (F a b c))) m (f a b c m)) :
    TV1Ternary f [] b code ra rb rc rd written := by
  intro s m ⟨hr, hm⟩
  have hreach : (regionW [] b code).Reach (aluMachine cfg) s
      (.exit (runW P (entry b code s))) := region_reach hs hp hr.ready
  refine ⟨_, hreach, fun o ho hd => exit_unique hreach ho hd, fun l hl he => ?_,
    fun l hl he => ?_, fun x hx => hframe s x hx⟩
  · rw [hlane s l hl, if_pos he]
    exact hsrc _ _ _ m hm
  · rw [hlane s l hl, he, if_neg Bool.false_ne_true]

theorem vgpr_mem_lanesOf {r l : Nat} (hl : l < 32) : Cell.vgpr r l ∈ lanesOf [r] := by
  simp only [lanesOf, List.flatMap_cons, List.flatMap_nil, List.append_nil, lanes, List.mem_map,
    List.mem_range]
  exact ⟨l, hl, rfl⟩

/-- **TV1 through an ISA equivalence.** -/
theorem tv1_transfer {f : BitVec 32 → BitVec 32 → BitVec 32 → MemoryState → Config}
    {b₁ b₂ : BitVec 64} {c₁ c₂ : Array (BitVec 32)} {ra rb rc rd : Nat} {written : Cell → Prop}
    (h₂ : TV1Ternary f [] b₂ c₂ ra rb rc rd written)
    (he : Equiv (aluMachine cfg) Ready (obs (lanesOf [rd])) (region b₁ c₁) (region b₂ c₂))
    (hframe : ∀ s t, Ready s → (region b₁ c₁).Reach (aluMachine cfg) s (.exit t) →
      ∀ x, ¬ written x → t.readCell x = s.readCell x) :
    TV1Ternary f [] b₁ c₁ ra rb rc rd written := by
  intro s m ⟨hr, hm⟩
  obtain ⟨t₂, hr₂, -, hact, hinact, -⟩ := h₂ s m ⟨hr, hm⟩
  obtain ⟨t₁, hr₁, hobs⟩ := equiv_transfer he hr.ready hr₂
  have hreach : (regionW [] b₁ c₁).Reach (aluMachine cfg) s (.exit t₁) := hr₁
  refine ⟨t₁, hreach, fun o ho hd => exit_unique hreach ho hd, fun l hl he => ?_,
    fun l hl he => ?_, hframe s t₁ hr.ready hr₁⟩
  · rw [hobs _ (vgpr_mem_lanesOf hl)]
    exact hact l hl he
  · rw [hobs _ (vgpr_mem_lanesOf hl)]
    exact hinact l hl he

end RjLLVM
