-- SPDX-License-Identifier: MIT
import RjLLVM.Refinement.TV3
import RjLLVM.LLVM.Projection

/-!
# The full module at the kernel level

`ewSrc` (`RjLLVM.Refinement.TV3`) is the projected source: each work-item is `laneCall`, the
call with empty function and declaration tables and a memory with only the buffers. This module
defines the behaviour of the full LLVM module at the level of the kernel, and proves the
hypothesis bundle `SourceFidelity` for it. So a `Strict` theorem against the projected source is
a `Strict` theorem against the full module, with no open hypothesis.

## The full module (`ewFull`)

`fullSys fns decls D dl sp Lf env` has the structure of `srcSys` (the same states `SrcSt`, the
same initial states, the same final states):

* an initial state picks an order of the 32 work-items (any permutation of `List.range 32`);
* each work-item is the call `callE fns decls (Lf bases) …` of `RjLLVM.LLVM.Projection`: the
  module's function and declaration tables `fns`, `decls`, and the layout `Lf bases` of the
  module's memory, with buffer `k` at the allocation `ι k + 1`;
* the work-items run one after another on one shared memory: when the call halts with `void`
  and the memory `memL (Lf bases) bufs b`, the next work-item starts from the output bytes `b`;
* the observation reads buffer `k` through the layout (object `ι k + 1`, `srcObsL`), and every
  other byte from the launch image, as `srcObs` does.

`ewFull fns decls D dl sp F Lf` is its behaviour with the launch image of `F`, the same image as
`ewSrc D dl sp F`. `ewFullAt fns decls D dl sp init Lf` is its behaviour with the bytes of the
entry states `init` outside the buffers, the same image as `ewSrcAt D dl sp init` (the
assembly path, `RjLLVM.Strict.StrictAsm`).

## Results

* `srcObsL_memL`: the observation through the layout is the observation of `ewSrc` (`srcObs`
  of `memD`).
* `seqRunE_detPath`: a sequential run `SeqRunE` (PR 03) is a `DetPath` of the full module to the
  end of the order.
* `ewFull_beh_iff`, `ewSrc_beh_iff`: on every input of the contract, both behaviours are the
  singleton `{done (ewObs sp F i)}`. The first one uses `full_source_defined` (PR 03, the
  32 work-items of the full module in any order, from `lane_detHaltsE`); the second one uses
  `ew_kernel_source`.
* `ewFull_equiv`: the two behaviours are equal on the contract.
* `ewFull_fidelity`: `SourceFidelity (ewC sp) (ewSrc D dl sp F).beh (ewFull …)`, from
  `srcAnalyze D dl = some sp`, `envOk fns decls = true` and well-formed layouts.
  `ewFullAt_fidelity`: the same for `ewSrcAt D dl sp init` and `ewFullAt …`.
* `moduleLayout base …`: the layout of `rjdiff` (`rjdiffLayout`, buffers at `rjdiffIds`) over a
  module memory `base`; `moduleLayout_wf`: its memories are well-formed when `base` is
  well-formed and has no inaccessible object. `layout_exists`: such a family of layouts exists
  (the quantifier over layouts is not empty).
-/

set_option maxRecDepth 100000

namespace RjLLVM.Refinement.TV3

open LeanNanoLlvm LeanNanoLlvm.AST LeanNanoLlvm.Semantics
open RjLLVM.Gen RjLLVM.Gen.Source
open RjLLVM.LLVM.Projection
open RjLLVM.LLVM.Add3K (bufOf bufObj)
open RjLLVM.LLVM.Fill (ofBits)
open RjLLVM.CheckedModule (envOk)

/-! ## The observation through a layout -/

/-- The observation of the final memory `m` in the layout `L`: buffer `k` is the object
`L.ι k + 1` of `m`; every other byte is from the launch image `env`. -/
def srcObsL {sp : EWSpec} {bases' : Nat → BitVec 64} (L : Layout sp bases') (ps : List Param)
    (bases : Nat → Nat) (env : Nat → BitVec 8) (m : MemoryState) : Obs := fun x =>
  match bufAt ps bases x with
  | some k => objByte m (L.ι k) (x - bases k)
  | none => ofBits (env x)

/-- **The observations agree.** The observation through the layout `L` of the memory
`memL L bufs b` is the observation `srcObs` of the projected memory `memD … b`. -/
theorem srcObsL_memL {sp : EWSpec} {bases' : Nat → BitVec 64} (L : Layout sp bases')
    (bases : Nat → Nat) (env : Nat → BitVec 8) (bufs : Nat → Fin 32 → BitVec 32)
    (b : Array MemByte) :
    srcObsL L sp.params bases env (memL L bufs b) =
      srcObs sp.params bases env (memD sp bases' bufs b) := by
  funext x
  simp only [srcObsL, srcObs]
  cases hk : bufAt sp.params bases x with
  | none => rfl
  | some k =>
    have hp := (bufAt_some hk).1
    simp only
    rw [objByte_memD hp]
    simp only [objByte, memL, L.get _ _ hp, Option.bind_some, bufObj]

/-! ## The system -/

section System

variable (fns : AssocMap FunctionId Definition) (decls : AssocMap FunctionId Declaration)
  (D : Definition) (dl : DataLayout) (sp : EWSpec)
  (Lf : (bases : Nat → BitVec 64) → Layout sp bases)

/-- One step of the full module on input `i` (the steps of `srcStep`, with the call `callE` of
the module's tables and layout). -/
def fullStep (i : EWIn) : SrcSt → SrcSt → Prop
  | .between (l :: rest) b, t => t = .lane rest (callE fns decls (Lf i.ptrs) D dl i.bufs i.args b l)
  | .between [] _, _ => False
  | .lane rest c, .lane rest' c' => rest' = rest ∧ llvmRel c c'
  | .lane rest c, .between rest' b => rest' = rest ∧ c = .halted .void (memL (Lf i.ptrs) i.bufs b)

/-- The observation of a state of the full module (only final states are observed). -/
def fullObsOf (env : EWIn → Nat → BitVec 8) : EWIn × SrcSt → Obs
  | (i, .between _ b) => srcObsL (Lf i.ptrs) sp.params i.bases (env i) (memL (Lf i.ptrs) i.bufs b)
  | (_, .lane _ _) => fun _ => MemByte.poison

/-- **The full module** as a step system (module docstring). -/
def fullSys (env : EWIn → Nat → BitVec 8) : Sys EWIn (EWIn × SrcSt) Obs where
  init i s := ∃ order : List Nat, order.Perm (List.range 32) ∧
    s = (i, .between order (bufOf (i.bufs sp.out)))
  step := fib (fullStep fns decls D dl sp Lf)
  final p := srcFinal p.2
  obs := fullObsOf sp Lf env

end System

/-- **The kernel-level behaviour of the full module** for the tables `fns`, `decls` and the
layouts `Lf`, with the launch image of `F` outside the buffers (module docstring). -/
def ewFull {B : ByteArray} {name : String} {body : Array (BitVec 32)}
    (fns : AssocMap FunctionId Definition) (decls : AssocMap FunctionId Declaration)
    (D : Definition) (dl : DataLayout) (sp : EWSpec) (F : ObjFacts B name sp.params body)
    (Lf : (bases : Nat → BitVec 64) → Layout sp bases) : Beh EWIn (Result Obs) :=
  (fullSys fns decls D dl sp Lf (envOf F)).beh

/-! ## Paths -/

section Paths

variable {fns : AssocMap FunctionId Definition} {decls : AssocMap FunctionId Declaration}
  {D : Definition} {dl : DataLayout} {sp : EWSpec}
  {Lf : (bases : Nat → BitVec 64) → Layout sp bases}

theorem memL_inj (hout : isPtrAt sp.params sp.out = true) {bases : Nat → BitVec 64}
    (L : Layout sp bases) {bufs : Nat → Fin 32 → BitVec 32} {b b' : Array MemByte}
    (h : memL L bufs b = memL L bufs b') : b = b' := by
  have := congrArg (fun m : MemoryState => (m.objects.get? (L.ι sp.out + 1)).map (·.bytes)) h
  simp only [memL, L.get _ _ hout, Option.map_some, bufObj, ite_true, Option.some.injEq] at this
  exact this

/-- **One work-item of the full module, lifted** (`lane_detPath` for `fullStep`). -/
theorem fullLane_detPath (hout : isPtrAt sp.params sp.out = true) (i : EWIn) {rest : List Nat}
    {b₁ : Array MemByte} {Fs : SrcSt} {K : Nat}
    (hK : DetPath (fullStep fns decls D dl sp Lf i) srcFinal Fs K (.between rest b₁)) :
    ∀ {n : Nat} {c : Config},
      DetPath llvmRel (· = .halted .void (memL (Lf i.ptrs) i.bufs b₁))
        (.halted .void (memL (Lf i.ptrs) i.bufs b₁)) n c →
      ∃ K', DetPath (fullStep fns decls D dl sp Lf i) srcFinal Fs K' (.lane rest c)
  | 0, _, ⟨rfl, _, _⟩ => by
    refine ⟨K + 1, by simp [srcFinal], .between rest b₁, ⟨rfl, rfl⟩, ?_, hK⟩
    intro t ht
    cases t with
    | lane rest' c' =>
      obtain ⟨_, ev, hs⟩ := ht
      exact absurd hs RjLLVM.LLVM.DetHalts.not_step_halted
    | between rest' b' =>
      obtain ⟨rfl, he⟩ := ht
      injection he with _ hm
      rw [memL_inj hout _ hm]
  | _ + 1, c, ⟨_, t, hst, hu, hp⟩ => by
    obtain ⟨K', hK'⟩ := fullLane_detPath hout i hK hp
    refine ⟨K' + 1, by simp [srcFinal], .lane rest t, ⟨rfl, hst⟩, ?_, hK'⟩
    intro t' ht'
    cases t' with
    | lane rest' c' =>
      obtain ⟨rfl, hs⟩ := ht'
      rw [hu c' hs]
    | between rest' b' =>
      obtain ⟨-, rfl⟩ := ht'
      obtain ⟨_, hs⟩ := hst
      exact absurd hs RjLLVM.LLVM.DetHalts.not_step_halted

/-- **A sequential run of the full module is a `DetPath`** (`seqRun_detPath` for `SeqRunE`). -/
theorem seqRunE_detPath (hout : isPtrAt sp.params sp.out = true) (i : EWIn) :
    ∀ {order : List Nat} {b b₂ : Array MemByte},
      SeqRunE fns decls D dl (Lf i.ptrs) i.bufs i.args order b b₂ →
      ∃ K, DetPath (fullStep fns decls D dl sp Lf i) srcFinal (.between [] b₂) K
        (.between order b)
  | _, _, _, .nil b => ⟨0, rfl, trivial, fun t ht => by cases t <;> exact ht⟩
  | _, _, _, .cons (i := l) (is := is) (b := b) hd hr => by
    obtain ⟨K, hK⟩ := seqRunE_detPath hout i hr
    obtain ⟨n, hn⟩ := llvm_detPath_of_detHalts hd
    obtain ⟨K', hK'⟩ := fullLane_detPath hout i hK hn
    exact ⟨K' + 1, by simp [srcFinal],
      .lane is (callE fns decls (Lf i.ptrs) D dl i.bufs i.args b l), rfl, fun t ht => ht, hK'⟩

end Paths

/-! ## The behaviours -/

section Beh

variable {fns : AssocMap FunctionId Definition} {decls : AssocMap FunctionId Declaration}
  {D : Definition} {dl : DataLayout} {sp : EWSpec}
  {Lf : (bases : Nat → BitVec 64) → Layout sp bases}
  {B : ByteArray} {name : String} {body : Array (BitVec 32)} {F : ObjFacts B name sp.params body}

/-- The output of an analysed kernel is a pointer parameter. -/
theorem out_ptr_of_analyze (hsrc : srcAnalyze D dl = some sp) :
    isPtrAt sp.params sp.out = true := by
  have := (analyzed hsrc).1.wf
  simp only [EWSpec.wf, Bool.and_eq_true] at this
  exact this.1

/-- **The behaviour of the full module is a singleton.** For an analysed kernel, tables that
`envOk` accepts and layouts with well-formed memories: on every input of the contract, the full
module allows exactly `done (ewObs sp F i)`. Every order of the work-items is a `DetPath` to the
end with the output `bufOf (outWords …)` (`full_source_defined`, `seqRunE_detPath`). -/
theorem ewFull_beh_iff (hsrc : srcAnalyze D dl = some sp) (henv : envOk fns decls = true)
    (hL : ∀ bases, SrcBases sp bases → ∀ bytes, ((Lf bases).M bytes).WellFormed)
    {i : EWIn} (hi : ewC sp i) (r : Result Obs) :
    ewFull fns decls D dl sp F Lf i r ↔ r = .done (ewObs sp F i) := by
  have hout := out_ptr_of_analyze hsrc
  have hB := RjLLVM.Gen.srcBases_of hi
  have hseq := (full_source_defined hsrc henv Lf hL).2.2.2 i.ptrs hB i.bufs i.args
  have hobs : fullObsOf sp Lf (envOf F) (i, .between [] (bufOf (outWords sp i.bufs i.args))) =
      ewObs sp F i := srcObsL_memL _ _ _ _ _
  have hpath : ∀ order, order.Perm (List.range 32) →
      ∃ K, DetPath (fullSys fns decls D dl sp Lf (envOf F)).step
        (fullSys fns decls D dl sp Lf (envOf F)).final
        (i, .between [] (bufOf (outWords sp i.bufs i.args))) K
        (i, .between order (bufOf (i.bufs sp.out))) := fun order hp => by
    obtain ⟨K, hK⟩ := seqRunE_detPath hout i (hseq order hp)
    exact ⟨K, detPath_fib (final := fun _ s => srcFinal s) hK⟩
  constructor
  · rintro ⟨s, ⟨order, hp, rfl⟩, hr⟩
    obtain ⟨K, hK⟩ := hpath order hp
    rw [hK.runResult_iff] at hr
    rw [hr]
    exact congrArg _ hobs
  · rintro rfl
    obtain ⟨K, hK⟩ := hpath (List.range 32) (List.Perm.refl _)
    exact ⟨_, ⟨List.range 32, List.Perm.refl _, rfl⟩,
      (hK.runResult_iff _).2 (congrArg _ hobs.symm)⟩

/-- **The behaviour of the projected source is a singleton**, from the analysis alone
(`EWTV3.src_beh_iff` without an `EWTV3` instance; `ew_kernel_source`). -/
theorem ewSrc_beh_iff (hsrc : srcAnalyze D dl = some sp) {i : EWIn} (hi : ewC sp i)
    (r : Result Obs) : (ewSrc D dl sp F).beh i r ↔ r = .done (ewObs sp F i) := by
  have hout := out_ptr_of_analyze hsrc
  have hB := RjLLVM.Gen.srcBases_of hi
  have hpath : ∀ order, order.Perm (List.range 32) →
      ∃ K, DetPath (ewSrc D dl sp F).step (ewSrc D dl sp F).final
        (i, .between [] (bufOf (outWords sp i.bufs i.args))) K
        (i, .between order (bufOf (i.bufs sp.out))) := fun order hp => by
    obtain ⟨K, hK⟩ := seqRun_detPath hout i (ew_kernel_source hsrc hB i.bufs i.args order hp)
    exact ⟨K, detPath_fib (final := fun _ s => srcFinal s) hK⟩
  constructor
  · rintro ⟨s, ⟨order, hp, rfl⟩, hr⟩
    obtain ⟨K, hK⟩ := hpath order hp
    rw [hK.runResult_iff] at hr
    exact hr
  · rintro rfl
    obtain ⟨K, hK⟩ := hpath (List.range 32) (List.Perm.refl _)
    exact ⟨_, ⟨List.range 32, List.Perm.refl _, rfl⟩, (hK.runResult_iff _).2 rfl⟩

/-- **The full module and the projected source have the same behaviour** on the contract. -/
theorem ewFull_equiv (hsrc : srcAnalyze D dl = some sp) (henv : envOk fns decls = true)
    (hL : ∀ bases, SrcBases sp bases → ∀ bytes, ((Lf bases).M bytes).WellFormed) :
    Equiv (ewC sp) (ewFull fns decls D dl sp F Lf) (ewSrc D dl sp F).beh :=
  ⟨fun _ hi r hr => (ewFull_beh_iff hsrc henv hL hi r).2 ((ewSrc_beh_iff hsrc hi r).1 hr),
    fun _ hi r hr => (ewSrc_beh_iff hsrc hi r).2 ((ewFull_beh_iff hsrc henv hL hi r).1 hr)⟩

/-- **Source fidelity of the full module** (the hypothesis bundle of PR 03, discharged). For an
analysed kernel, module tables that `envOk` accepts and layouts with well-formed memories: every
behaviour of the projected source is a behaviour of the full module, and the full module is
defined on the contract. -/
theorem ewFull_fidelity (hsrc : srcAnalyze D dl = some sp) (henv : envOk fns decls = true)
    (hL : ∀ bases, SrcBases sp bases → ∀ bytes, ((Lf bases).M bytes).WellFormed) :
    SourceFidelity (ewC sp) (ewSrc D dl sp F).beh (ewFull fns decls D dl sp F Lf) where
  projection_refines_full := (ewFull_equiv hsrc henv hL).1
  full_source_defined _ hi :=
    ⟨⟨_, (ewFull_beh_iff hsrc henv hL hi _).2 rfl⟩,
      fun r hr => ⟨_, (ewFull_beh_iff hsrc henv hL hi r).1 hr⟩⟩

end Beh

/-! ## The entry form (`ewFullAt`) -/

section At

open RjIsa RjIsa.Machine

set_option warn.classDefReducibility false
attribute [local instance high] RjLLVM.ISA.fillRegs

set_option hygiene false in
local notation "cfg" => @WaveConfig.gfx1250R RjLLVM.ISA.fillRegs

/-- **The kernel-level behaviour of the full module at the entry states** `init`: `ewFull` with
the bytes of `init i` outside the buffers, the image of `ewSrcAt D dl sp init` (no code
object). -/
def ewFullAt (fns : AssocMap FunctionId Definition) (decls : AssocMap FunctionId Declaration)
    (D : Definition) (dl : DataLayout) (sp : EWSpec) (init : EWIn → Isa.cdna5.State cfg)
    (Lf : (bases : Nat → BitVec 64) → Layout sp bases) : Beh EWIn (Result Obs) :=
  (fullSys fns decls D dl sp Lf (fun i => (init i).cu.mem.vm.mem.get)).beh

variable {fns : AssocMap FunctionId Definition} {decls : AssocMap FunctionId Declaration}
  {D : Definition} {dl : DataLayout} {sp : EWSpec}
  {Lf : (bases : Nat → BitVec 64) → Layout sp bases} {init : EWIn → Isa.cdna5.State cfg}

/-- `ewFull_beh_iff` at the entry states. -/
theorem ewFullAt_beh_iff (hsrc : srcAnalyze D dl = some sp) (henv : envOk fns decls = true)
    (hL : ∀ bases, SrcBases sp bases → ∀ bytes, ((Lf bases).M bytes).WellFormed)
    {i : EWIn} (hi : ewC sp i) (r : Result Obs) :
    ewFullAt fns decls D dl sp init Lf i r ↔ r = .done (ewObsAt sp init i) := by
  have hout := out_ptr_of_analyze hsrc
  have hB := RjLLVM.Gen.srcBases_of hi
  have hseq := (full_source_defined hsrc henv Lf hL).2.2.2 i.ptrs hB i.bufs i.args
  have hobs : fullObsOf sp Lf (fun i => (init i).cu.mem.vm.mem.get)
      (i, .between [] (bufOf (outWords sp i.bufs i.args))) = ewObsAt sp init i :=
    srcObsL_memL _ _ _ _ _
  have hpath : ∀ order, order.Perm (List.range 32) →
      ∃ K, DetPath (fullSys fns decls D dl sp Lf (fun i => (init i).cu.mem.vm.mem.get)).step
        (fullSys fns decls D dl sp Lf (fun i => (init i).cu.mem.vm.mem.get)).final
        (i, .between [] (bufOf (outWords sp i.bufs i.args))) K
        (i, .between order (bufOf (i.bufs sp.out))) := fun order hp => by
    obtain ⟨K, hK⟩ := seqRunE_detPath hout i (hseq order hp)
    exact ⟨K, detPath_fib (final := fun _ s => srcFinal s) hK⟩
  constructor
  · rintro ⟨s, ⟨order, hp, rfl⟩, hr⟩
    obtain ⟨K, hK⟩ := hpath order hp
    rw [hK.runResult_iff] at hr
    rw [hr]
    exact congrArg _ hobs
  · rintro rfl
    obtain ⟨K, hK⟩ := hpath (List.range 32) (List.Perm.refl _)
    exact ⟨_, ⟨List.range 32, List.Perm.refl _, rfl⟩,
      (hK.runResult_iff _).2 (congrArg _ hobs.symm)⟩

/-- `ewSrc_beh_iff` at the entry states. -/
theorem ewSrcAt_beh_iff (hsrc : srcAnalyze D dl = some sp) {i : EWIn} (hi : ewC sp i)
    (r : Result Obs) : (ewSrcAt D dl sp init).beh i r ↔ r = .done (ewObsAt sp init i) := by
  have hout := out_ptr_of_analyze hsrc
  have hB := RjLLVM.Gen.srcBases_of hi
  have hpath : ∀ order, order.Perm (List.range 32) →
      ∃ K, DetPath (ewSrcAt D dl sp init).step (ewSrcAt D dl sp init).final
        (i, .between [] (bufOf (outWords sp i.bufs i.args))) K
        (i, .between order (bufOf (i.bufs sp.out))) := fun order hp => by
    obtain ⟨K, hK⟩ := seqRun_detPath hout i (ew_kernel_source hsrc hB i.bufs i.args order hp)
    exact ⟨K, detPath_fib (final := fun _ s => srcFinal s) hK⟩
  constructor
  · rintro ⟨s, ⟨order, hp, rfl⟩, hr⟩
    obtain ⟨K, hK⟩ := hpath order hp
    rw [hK.runResult_iff] at hr
    exact hr
  · rintro rfl
    obtain ⟨K, hK⟩ := hpath (List.range 32) (List.Perm.refl _)
    exact ⟨_, ⟨List.range 32, List.Perm.refl _, rfl⟩, (hK.runResult_iff _).2 rfl⟩

/-- `ewFull_equiv` at the entry states. -/
theorem ewFullAt_equiv (hsrc : srcAnalyze D dl = some sp) (henv : envOk fns decls = true)
    (hL : ∀ bases, SrcBases sp bases → ∀ bytes, ((Lf bases).M bytes).WellFormed) :
    Equiv (ewC sp) (ewFullAt fns decls D dl sp init Lf) (ewSrcAt D dl sp init).beh :=
  ⟨fun _ hi r hr => (ewFullAt_beh_iff hsrc henv hL hi r).2 ((ewSrcAt_beh_iff hsrc hi r).1 hr),
    fun _ hi r hr => (ewSrcAt_beh_iff hsrc hi r).2 ((ewFullAt_beh_iff hsrc henv hL hi r).1 hr)⟩

/-- **Source fidelity of the full module at the entry states** (`ewFull_fidelity` without a
code object). -/
theorem ewFullAt_fidelity (hsrc : srcAnalyze D dl = some sp) (henv : envOk fns decls = true)
    (hL : ∀ bases, SrcBases sp bases → ∀ bytes, ((Lf bases).M bytes).WellFormed) :
    SourceFidelity (ewC sp) (ewSrcAt D dl sp init).beh (ewFullAt fns decls D dl sp init Lf) where
  projection_refines_full := (ewFullAt_equiv hsrc henv hL).1
  full_source_defined _ hi :=
    ⟨⟨_, (ewFullAt_beh_iff hsrc henv hL hi _).2 rfl⟩,
      fun r hr => ⟨_, (ewFullAt_beh_iff hsrc henv hL hi r).1 hr⟩⟩

end At

/-! ## The layout of a module memory -/

section Layouts

variable {sp : EWSpec}

/-- The next address of the module layout: above the module memory and above every 128-byte
buffer at a 64-bit base. -/
def moduleTop (base : MemoryState) : Nat := max base.nextAddr (2 ^ 64 + 129)

/-- `rjdiff`'s IDs over a well-formed module memory without inaccessible objects meet
`FullOk`, for every family of bases. -/
theorem module_fullOk {base : MemoryState} (hwf : base.WellFormed) (hacc : base.inaccessible = [])
    (bases : Nat → BitVec 64) :
    FullOk sp bases base (rjdiffIds base.nextAllocId sp.params)
      (base.nextAllocId + sp.params.countP Param.isPtr) (moduleTop base) :=
  rjdiff_fullOk hwf hacc _ (fun k _ => by
      have := (bases k).isLt
      have : 2 ^ 64 + 129 ≤ moduleTop base := Nat.le_max_right _ _
      omega)
    (Nat.le_max_left _ _)

/-- **The layout of the module memory `base`** (the layout `rjdiff` gives): the module's
objects, the buffers at `rjdiffIds` (consecutive from `base.nextAllocId`), the next address
`moduleTop base`. -/
def moduleLayout (base : MemoryState) (hwf : base.WellFormed) (hacc : base.inaccessible = [])
    (hout : isPtrAt sp.params sp.out = true) (bases : Nat → BitVec 64) : Layout sp bases :=
  rjdiffLayout base (fun _ => moduleTop base) (module_fullOk hwf hacc) hout bases

/-- **The module layout has well-formed memories** (`fullLayout_wf`). -/
theorem moduleLayout_wf {base : MemoryState} (hwf : base.WellFormed)
    (hacc : base.inaccessible = []) (hout : isPtrAt sp.params sp.out = true) :
    ∀ bases, SrcBases sp bases → ∀ bytes,
      ((moduleLayout base hwf hacc hout bases).M bytes).WellFormed :=
  fun bases hB bytes => fullLayout_wf (module_fullOk hwf hacc bases) hB hout bytes

/-- The memory with no object. -/
theorem emptyMem_wf : ({} : MemoryState).WellFormed where
  nextAllocId_pos := Nat.le_refl _
  nextAddr_ge := Nat.le_refl _
  objects_wf _ _ h := by simp [AssocMap.get?_empty] at h

/-- **A family of layouts with well-formed memories exists**: the module layout of the memory
with no object. -/
theorem layout_exists (hout : isPtrAt sp.params sp.out = true) :
    ∃ Lf : (bases : Nat → BitVec 64) → Layout sp bases,
      ∀ bases, SrcBases sp bases → ∀ bytes, ((Lf bases).M bytes).WellFormed :=
  ⟨moduleLayout {} emptyMem_wf rfl hout, moduleLayout_wf emptyMem_wf rfl hout⟩

end Layouts

end RjLLVM.Refinement.TV3
