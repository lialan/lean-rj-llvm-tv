-- SPDX-License-Identifier: MIT
import RjLLVM.Gen.CFG.Source.Entry
import RjLLVM.Gen.Source

/-!
# The source side of kernels with control flow

For every LLVM definition `D` that `cfSrcAnalyze` accepts (`cfSrcAnalyze D dl = some sp`,
checked per kernel by `decide`), `cf_kernel_source` gives the source semantics of the kernel,
in the form of `ew_kernel_source` (`RjLLVM.Gen.Source`):

* the 32 work-items run one after another, in any order (`order.Perm (List.range 32)`);
* the call of each work-item (`laneCall`) has exactly one behaviour (`DetHalts`): it halts, with
  no trace event, returns `void`, and leaves the memory that the next work-item starts from;
* at the end, `out` holds `bufOf (cfOutWords sp bufs args)`: word `l` is `sp.val` evaluated in
  work-item `l`; every other pointer parameter `k` holds `bufOf (bufs k)` as at the launch.

The launch model is that of the straight-line class, through `CFSpec.toEW` (`SeqRun`,
`laneCall`, `memD`, `SrcBases` read only the parameters and `out`).

The proof is generic: `cf_lane_detHalts` follows the path of one work-item (`code_ok`,
`walk_ok`); a certificate proves nothing but `cfSrcAnalyze D dl = some sp`.

The modules:

* `RjLLVM.Gen.CFG.Source.Spec`: `CFSpec`, `cfOutWords`;
* `RjLLVM.Gen.CFG.Source.Analyze`: the analysis `cfSrcAnalyze`;
* `RjLLVM.Gen.CFG.Source.Steps`: the path state `CSt` and one step per instruction;
* `RjLLVM.Gen.CFG.Source.Walk`: the paths (`code_ok`, `walk_ok`);
* `RjLLVM.Gen.CFG.Source.Entry`: the entry frame;
* `RjLLVM.Gen.CFG.Source.Examples`: the fixtures `ifelse_i32` and `select_i32`.
-/

namespace RjLLVM.Gen.CFG

open LeanNanoLlvm LeanNanoLlvm.AST LeanNanoLlvm.Semantics RjLLVM.LLVM RjLLVM.Gen RjLLVM.Gen.Source
open RjLLVM.LLVM.Add3K (bufOf bufObj)

/-! ## One work-item -/

/-- **One work-item.** Work-item `l`, started from the memory whose `out` words are `w` (with
`w l` as at the launch), halts and leaves word `l` of `out` set to `cfOutWords sp bufs args l`. -/
theorem cf_lane_detHalts {D : Definition} {dl : DataLayout} {sp : CFSpec}
    (h : cfSrcAnalyze D dl = some sp) {bases : Nat → BitVec 64} (hB : SrcBases sp.toEW bases)
    (bufs : Nat → Fin 32 → BitVec 32) (args : Nat → BitVec 32) (w : Fin 32 → BitVec 32)
    (l : Fin 32) (hw : w l = bufs sp.out l) :
    DetHalts .void (memD sp.toEW bases bufs (bufOf (setW w l (cfOutWords sp bufs args l))))
      (laneCall D dl sp.toEW bases bufs args (bufOf w) l.val) := by
  obtain ⟨hA, argTys, blk, cs, hS⟩ := cf_analyzed h
  obtain ⟨rest, hbl⟩ := hS.blocks
  obtain ⟨st, fr, hc, hL, hctx⟩ :=
    cf_entry hA hS.type hbl hS.params hS.code hS.len (by have := hS.wf; simp only [CFSpec.wf, Bool.and_eq_true] at this; exact this.2.2) hB bufs args (bufOf w) l
  have hout : isPtrAt sp.params sp.out = true := by
    have := hS.wf
    simp only [CFSpec.wf, Bool.and_eq_true] at this
    exact this.1
  have hwf : Config.WellFormed (.running st) := by
    show MemoryState.WellFormed st.memory
    rw [hL.mem]
    exact memOf_wf hB hout _
  rw [hc]
  obtain ⟨lp, hrun⟩ := hS.run
  exact code_ok (args := args) hA.phi hA.nr (retType_void hS.type) (DlFacts.of hA.dl) hB hw
    (walk_ok hA.phi hA.nr (retType_void hS.type) (DlFacts.of hA.dl) hB hw lp _ args)
    (walk_k D lp _) cs _ [] none st fr sp.val hrun hL hctx (DOk.nil _ _) hwf

/-! ## The kernel -/

theorem cf_seqRun_of {D : Definition} {dl : DataLayout} {sp : CFSpec}
    (h : cfSrcAnalyze D dl = some sp) {bases : Nat → BitVec 64} (hB : SrcBases sp.toEW bases)
    (bufs : Nat → Fin 32 → BitVec 32) (args : Nat → BitVec 32) :
    ∀ (is : List Nat) (w : Fin 32 → BitVec 32), (∀ i ∈ is, i < 32) → is.Nodup →
      (∀ j : Fin 32, j.val ∈ is → w j = bufs sp.out j) →
      SeqRun D dl sp.toEW bases bufs args is (bufOf w)
        (bufOf (fun j => if j.val ∈ is then cfOutWords sp bufs args j else w j))
  | [], w, _, _, _ => by simpa using SeqRun.nil (bufOf w)
  | i :: is, w, hlt, hnd, hw => by
    have hi : i < 32 := hlt i List.mem_cons_self
    have hnd' := List.nodup_cons.1 hnd
    have hl := cf_lane_detHalts h hB bufs args w ⟨i, hi⟩ (hw _ List.mem_cons_self)
    have ih := cf_seqRun_of h hB bufs args is (setW w ⟨i, hi⟩ (cfOutWords sp bufs args ⟨i, hi⟩))
      (fun j hj => hlt j (List.mem_cons_of_mem _ hj)) hnd'.2 (fun j hj => by
        have hne : j ≠ ⟨i, hi⟩ := fun he => hnd'.1 (by subst he; exact hj)
        simp only [setW, hne, ite_false]
        exact hw j (List.mem_cons_of_mem _ hj))
    have heq : (fun j : Fin 32 => if j.val ∈ is then cfOutWords sp bufs args j
        else setW w ⟨i, hi⟩ (cfOutWords sp bufs args ⟨i, hi⟩) j) =
        (fun j : Fin 32 => if j.val ∈ i :: is then cfOutWords sp bufs args j else w j) := by
      funext j
      by_cases hj : j.val ∈ is
      · simp [hj]
      · by_cases hji : j = ⟨i, hi⟩
        · subst hji; simp [setW]
        · have : j.val ≠ i := fun he => hji (Fin.ext he)
          simp [hj, setW, hji, this]
    rw [heq] at ih
    exact .cons hl ih

/-- **The source semantics of a kernel with control flow.** For a definition that
`cfSrcAnalyze` maps to `sp`, bases with the contract `SrcBases`, any launch content `bufs` of the
pointer parameters (`out` included) and any `i32` arguments `args`: for every order of the 32
work-items, the sequential run, each work-item's call its only behaviour, ends with
`out = bufOf (cfOutWords sp bufs args)`; the other buffers keep `bufOf (bufs k)` (`SeqRun`). -/
theorem cf_kernel_source {D : Definition} {dl : DataLayout} {sp : CFSpec}
    (h : cfSrcAnalyze D dl = some sp) {bases : Nat → BitVec 64} (hB : SrcBases sp.toEW bases)
    (bufs : Nat → Fin 32 → BitVec 32) (args : Nat → BitVec 32) (order : List Nat)
    (hperm : order.Perm (List.range 32)) :
    SeqRun D dl sp.toEW bases bufs args order (bufOf (bufs sp.out))
      (bufOf (cfOutWords sp bufs args)) := by
  have hr := cf_seqRun_of h hB bufs args order (bufs sp.out)
    (fun i hi => List.mem_range.1 (hperm.subset hi)) (hperm.nodup_iff.2 List.nodup_range)
    (fun _ _ => rfl)
  have heq : (fun j : Fin 32 => if j.val ∈ order then cfOutWords sp bufs args j
      else bufs sp.out j) = cfOutWords sp bufs args := by
    funext j
    rw [ite_eq_left (hperm.mem_iff.2 (List.mem_range.2 j.isLt))]
  rw [heq] at hr
  exact hr

/-- The conclusion of `cf_kernel_source` for `D`, `dl`, `sp`: the form of a kernel's source
theorem in a certificate (`RjLLVM.Gen.CFG.Source.Examples`). -/
def CFKernelSource (D : Definition) (dl : DataLayout) (sp : CFSpec) : Prop :=
  ∀ (bases : Nat → BitVec 64), SrcBases sp.toEW bases →
    ∀ (bufs : Nat → Fin 32 → BitVec 32) (args : Nat → BitVec 32) (order : List Nat),
      order.Perm (List.range 32) →
        SeqRun D dl sp.toEW bases bufs args order (bufOf (bufs sp.out))
          (bufOf (cfOutWords sp bufs args))

/-- `cfSrcAnalyze D dl = some sp` gives the statement form. -/
theorem cfKernelSource_of {D : Definition} {dl : DataLayout} {sp : CFSpec}
    (h : cfSrcAnalyze D dl = some sp) : CFKernelSource D dl sp :=
  fun _ hB bufs args order hperm => cf_kernel_source h hB bufs args order hperm

end RjLLVM.Gen.CFG
