-- SPDX-License-Identifier: MIT
import RjLLVM.Gen.Source.Entry

/-!
# The source side of the generated certificates

For every LLVM definition `D` that `srcAnalyze` accepts (`srcAnalyze D dl = some sp`, checked per
kernel by `decide`), `ew_kernel_source` gives the source semantics of the kernel, the
generalization of `RjLLVM.LLVM.Add3K.kernel_source` to any `EWSpec`:

* the 32 work-items run one after another, in any order (`order.Perm (List.range 32)`);
* the call of each work-item (`laneCall`) has exactly one behaviour (`DetHalts`): it halts, with
  no trace event, returns `void`, and leaves the memory that the next work-item starts from;
* at the end, `out` holds `bufOf (outWords sp bufs args)`, and every other pointer parameter
  `k` holds `bufOf (bufs k)` as at the launch (`memD` fixes them).

The layout is that of `kMem` (`RjLLVM.LLVM.Add3Kernel`): pointer parameter `k` is the global
object `k + 1` of 128 bytes at base `bases k`, with the contract `SrcBases sp bases`.

The proof is generic (`run_detHalts`: an induction over the decoded instructions, with an
invariant that maps the SSA registers to `LExpr` values); a certificate proves nothing but
`srcAnalyze D dl = some sp`.
-/

namespace RjLLVM.Gen.Source

open LeanNanoLlvm LeanNanoLlvm.AST LeanNanoLlvm.Semantics RjLLVM.LLVM
open RjLLVM.LLVM.Add3K (bufOf bufObj)

/-! ## One work-item -/

theorem retType_void {D : Definition} {argTys : List LlvmType}
    (h : D.prototype.type = .function .void argTys false) : D.retType? = some .void := by
  simp [Definition.retType?, h]

/-- **The definedness obligations hold** (`srcAnalyzeX`): every obligation holds in the
environment of every work-item. -/
def OblsHold (obls : List Obl) (bufs : Nat → Fin 32 → BitVec 32) (args : Nat → BitVec 32) :
    Prop :=
  ∀ l : Fin 32, ∀ o ∈ obls, o.holds (laneEnv bufs args l) = true

/-- **One work-item.** Work-item `l`, started from the memory whose `out` words are `w` (with
`w l` as at the launch), halts and leaves word `l` of `out` set to `outWords sp bufs args l`,
if the obligations of the analysis hold. -/
theorem lane_detHaltsX {D : Definition} {dl : DataLayout} {sp : EWSpec} {obls : List Obl}
    (h : srcAnalyzeX D dl = some (sp, obls)) {bases : Nat → BitVec 64} (hB : SrcBases sp bases)
    (bufs : Nat → Fin 32 → BitVec 32) (args : Nat → BitVec 32) (hobl : OblsHold obls bufs args)
    (w : Fin 32 → BitVec 32) (l : Fin 32) (hw : w l = bufs sp.out l) :
    DetHalts .void (memD sp bases bufs (bufOf (setW w l (outWords sp bufs args l))))
      (laneCall D dl sp bases bufs args (bufOf w) l.val) := by
  obtain ⟨hA, argTys, bid, code, tid, ss, hS, hobls⟩ := analyzedX h
  obtain ⟨st, fr, hc, hL, hctx⟩ := entry hA hS hB bufs args (bufOf w) l
  have hout : isPtrAt sp.params sp.out = true := by
    have := hA.wf
    simp only [EWSpec.wf, Bool.and_eq_true] at this
    exact this.1
  have hwf : Config.WellFormed (.running st) := by
    show MemoryState.WellFormed st.memory
    rw [hL.mem]
    exact memOf_wf hB hout _
  rw [hc]
  exact run_detHalts (args := args) hA.phi hA.nr (retType_void hS.1) (DlFacts.of hA.dl) hB hw ss _
    none st fr hS.2.2.2.2.2.1 hS.2.2.2.2.2.2.1 (fun o ho => hobl l o (hobls ▸ ho)) hL hctx hwf

/-- **One work-item** (`lane_detHaltsX` without obligations). -/
theorem lane_detHalts {D : Definition} {dl : DataLayout} {sp : EWSpec}
    (h : srcAnalyze D dl = some sp) {bases : Nat → BitVec 64} (hB : SrcBases sp bases)
    (bufs : Nat → Fin 32 → BitVec 32) (args : Nat → BitVec 32) (w : Fin 32 → BitVec 32)
    (l : Fin 32) (hw : w l = bufs sp.out l) :
    DetHalts .void (memD sp bases bufs (bufOf (setW w l (outWords sp bufs args l))))
      (laneCall D dl sp bases bufs args (bufOf w) l.val) :=
  lane_detHaltsX (srcAnalyze_X h) hB bufs args (fun _ _ ho => by cases ho) w l hw

/-! ## The kernel -/

/-- **The work-items of the list run one after another**, each from the memory the previous one
left (`b` the bytes of `out`, the other buffers fixed), each run its call's only behaviour. -/
inductive SeqRun (D : Definition) (dl : DataLayout) (sp : EWSpec) (bases : Nat → BitVec 64)
    (bufs : Nat → Fin 32 → BitVec 32) (args : Nat → BitVec 32) :
    List Nat → Array MemByte → Array MemByte → Prop
  | nil (b : Array MemByte) : SeqRun D dl sp bases bufs args [] b b
  | cons {i : Nat} {is : List Nat} {b b₁ b₂ : Array MemByte} :
      DetHalts .void (memD sp bases bufs b₁) (laneCall D dl sp bases bufs args b i) →
      SeqRun D dl sp bases bufs args is b₁ b₂ → SeqRun D dl sp bases bufs args (i :: is) b b₂

theorem seqRun_of {D : Definition} {dl : DataLayout} {sp : EWSpec} {obls : List Obl}
    (h : srcAnalyzeX D dl = some (sp, obls)) {bases : Nat → BitVec 64} (hB : SrcBases sp bases)
    (bufs : Nat → Fin 32 → BitVec 32) (args : Nat → BitVec 32) (hobl : OblsHold obls bufs args) :
    ∀ (is : List Nat) (w : Fin 32 → BitVec 32), (∀ i ∈ is, i < 32) → is.Nodup →
      (∀ j : Fin 32, j.val ∈ is → w j = bufs sp.out j) →
      SeqRun D dl sp bases bufs args is (bufOf w)
        (bufOf (fun j => if j.val ∈ is then outWords sp bufs args j else w j))
  | [], w, _, _, _ => by simpa using SeqRun.nil (bufOf w)
  | i :: is, w, hlt, hnd, hw => by
    have hi : i < 32 := hlt i List.mem_cons_self
    have hnd' := List.nodup_cons.1 hnd
    have hl := lane_detHaltsX h hB bufs args hobl w ⟨i, hi⟩ (hw _ List.mem_cons_self)
    have ih := seqRun_of h hB bufs args hobl is (setW w ⟨i, hi⟩ (outWords sp bufs args ⟨i, hi⟩))
      (fun j hj => hlt j (List.mem_cons_of_mem _ hj)) hnd'.2 (fun j hj => by
        have hne : j ≠ ⟨i, hi⟩ := fun he => hnd'.1 (by subst he; exact hj)
        simp only [setW, hne, ite_false]
        exact hw j (List.mem_cons_of_mem _ hj))
    have heq : (fun j : Fin 32 => if j.val ∈ is then outWords sp bufs args j
        else setW w ⟨i, hi⟩ (outWords sp bufs args ⟨i, hi⟩) j) =
        (fun j : Fin 32 => if j.val ∈ i :: is then outWords sp bufs args j else w j) := by
      funext j
      by_cases hj : j.val ∈ is
      · simp [hj]
      · by_cases hji : j = ⟨i, hi⟩
        · subst hji; simp [setW]
        · have : j.val ≠ i := fun he => hji (Fin.ext he)
          simp [hj, setW, hji, this]
    rw [heq] at ih
    exact .cons hl ih

/-- **The kernel's source semantics with obligations** (`ew_kernel_sourceX`). For a definition
that `srcAnalyzeX` maps to `(sp, obls)`, bases with the contract `SrcBases`, any launch content
`bufs` of the pointer parameters (`out` included) and any `i32` arguments `args` on which every
obligation holds in every work-item (`OblsHold`; else the LLVM function computes poison and the
kernel is undefined): for every order of the 32
work-items, the sequential run, each work-item's call its only behaviour, ends with
`out = bufOf (outWords sp bufs args)`; the other buffers keep `bufOf (bufs k)` (`SeqRun`). -/
theorem ew_kernel_sourceX {D : Definition} {dl : DataLayout} {sp : EWSpec} {obls : List Obl}
    (h : srcAnalyzeX D dl = some (sp, obls)) {bases : Nat → BitVec 64} (hB : SrcBases sp bases)
    (bufs : Nat → Fin 32 → BitVec 32) (args : Nat → BitVec 32) (hobl : OblsHold obls bufs args)
    (order : List Nat) (hperm : order.Perm (List.range 32)) :
    SeqRun D dl sp bases bufs args order (bufOf (bufs sp.out)) (bufOf (outWords sp bufs args)) := by
  have hr := seqRun_of h hB bufs args hobl order (bufs sp.out)
    (fun i hi => List.mem_range.1 (hperm.subset hi)) (hperm.nodup_iff.2 List.nodup_range)
    (fun _ _ => rfl)
  have heq : (fun j : Fin 32 => if j.val ∈ order then outWords sp bufs args j
      else bufs sp.out j) = outWords sp bufs args := by
    funext j
    rw [ite_eq_left (hperm.mem_iff.2 (List.mem_range.2 j.isLt))]
  rw [heq] at hr
  exact hr

/-- **The kernel's source semantics** for a definition that `srcAnalyze` accepts (no
obligations): `ew_kernel_sourceX` for every input. -/
theorem ew_kernel_source {D : Definition} {dl : DataLayout} {sp : EWSpec}
    (h : srcAnalyze D dl = some sp) {bases : Nat → BitVec 64} (hB : SrcBases sp bases)
    (bufs : Nat → Fin 32 → BitVec 32) (args : Nat → BitVec 32) (order : List Nat)
    (hperm : order.Perm (List.range 32)) :
    SeqRun D dl sp bases bufs args order (bufOf (bufs sp.out)) (bufOf (outWords sp bufs args)) :=
  ew_kernel_sourceX (srcAnalyze_X h) hB bufs args (fun _ _ ho => by cases ho) order hperm

/-- The conclusion of `ew_kernel_source` for `D`, `dl`, `sp`: the form of a kernel's source
theorem in a certificate (`RjLLVM.Gen.Source.Examples`). -/
def KernelSource (D : Definition) (dl : DataLayout) (sp : EWSpec) : Prop :=
  ∀ (bases : Nat → BitVec 64), SrcBases sp bases →
    ∀ (bufs : Nat → Fin 32 → BitVec 32) (args : Nat → BitVec 32) (order : List Nat),
      order.Perm (List.range 32) →
        SeqRun D dl sp bases bufs args order (bufOf (bufs sp.out)) (bufOf (outWords sp bufs args))

/-- The final `out` bytes of a sequential run are unique (per order). -/
theorem SeqRun.unique {D : Definition} {dl : DataLayout} {sp : EWSpec} {bases : Nat → BitVec 64}
    {bufs : Nat → Fin 32 → BitVec 32} {args : Nat → BitVec 32}
    (hout : isPtrAt sp.params sp.out = true) :
    ∀ {is : List Nat} {b b₂ b₂' : Array MemByte},
      SeqRun D dl sp bases bufs args is b b₂ → SeqRun D dl sp bases bufs args is b b₂' → b₂ = b₂'
  | [], _, _, _, .nil _, .nil _ => rfl
  | _ :: _, _, _, _, .cons h₁ r₁, .cons h₁' r₁' => by
    obtain ⟨-, -, hm⟩ := h₁.terminates_unique h₁'.terminates
    have := congrArg (fun m : MemoryState => (m.objects.get? (sp.out + 1)).map MemoryObject.bytes)
      hm
    simp only [memOf_get bases _ hout, Option.map_some, bufObj, ite_true] at this
    cases this
    exact SeqRun.unique hout r₁ r₁'

end RjLLVM.Gen.Source
