-- SPDX-License-Identifier: MIT
import RjLLVM.Gen.Vec.Norm
import RjLLVM.Gen.Vec.Entry
import RjLLVM.Gen.Vec.Source.ModelE
import RjLLVM.Refinement.StrictTV3

/-!
# The vector class: the composition of the source, the join and the target

The parts:

* the source (Track A, `RjLLVM.Gen.Vec.Source.v_kernel_source`): `VKernelSource D dl r bv`, for
  every input and every order of the 32 work-items the sequential run of the LLVM definition
  ends with byte `n` of the written buffer `r.out` equal to `outByte r.spec.stores mem args r.out n`;
* the join (`vjoinB_sound`): `VJoinOk` from the target's stores to the source's;
* the target (Track B): `VTgtOk code ps bv tgt`, moved to the source's stores by
  `VTgtOk.of_join`.

`vRefines_of` composes them into `VRefines D dl r code bv`, **the end-to-end statement of the
class**: for every input of the contract (`VLaunchContract`) and every machine state of the entry
assumption (`VAbiEntry`), with no external release:

* the machine reaches a halt, and every finished run ends in that halt (termination and
  determinism of the target);
* for every order of the 32 work-items, the sequential source run (`VSeqRun`: each work-item's
  call has exactly one behaviour, `DetHalts`, so no undefined behaviour) ends with the bytes of
  the written buffer that the machine holds at the halt;
* **the full module**: for every function and declaration tables that `envOk` accepts (the
  tables of the module, `ModuleEnv`) and every layout of the buffers in a well-formed module
  memory (`VLayout`, `VLayoutsWf`: buffer `k` is the object `ι k + 1` among the module's other
  objects), every order of the work-items of the full module's run (`VSeqRunE`, the call
  `vCallE` with those tables and that memory) ends with the same bytes
  (`Source.v_kernel_sourceE`);
* every other buffer and every byte outside the buffers keep their entry bytes at the halt
  (the source keeps the other buffers by construction, `vmemD`).

## The claim (`AsmClaimV`)

The certificate claim of the class, for the profile `checkedSync` (the claim of `legacySync`
and of `checkedAsync` is `False`: the vector class has no level-2 timing proof, so
`rjtv` reports UNKNOWN for it):

* `Bound`: `vSrcAnalyze` accepts the definition and the contract descriptor is the canonical one
  (`VSrc.contract`), with positive sizes (`VContractDesc.sizesOk`);
* `ModuleEnv src entry`: the module tables of the source module pass `envOk` (which covers the
  work-item intrinsic and every intrinsic of the class, the vector min/max intrinsics included)
  and hold the entry's definition;
* a family of layouts with `VLayoutsWf` exists (the quantifier over layouts is not empty);
* `VEntrySat`: the entry assumption is satisfiable for every input of the contract;
* `VRefines`: the end-to-end statement above, for the full module and for the projected call;
* `VContractLog`: every log entry of every run to the halt is complete and inside a buffer whose
  permission allows the operation, or a read of the kernarg page.

As in the claim of the straight-line class (`RjLLVM.Strict.AsmClaimEW`, `ewFullAt` with
`SourceFidelity`), the statement is about the full module: it holds for every table that `envOk`
accepts and every well-formed layout, so for the tables and the memory of the parsed module.
-/

namespace RjLLVM.Gen.Vec

open RjIsa RjIsa.Machine RjIsa.Exec RjIsa.Logic RjLLVM.ISA
open RjIsa.Logic.Cdna5.Lift (mstep noExit)
open RjIsa.Verify.AccessLog (key LogKey)
open LeanNanoLlvm LeanNanoLlvm.AST LeanNanoLlvm.Semantics RjLLVM.LLVM
open RjLLVM.LLVM.Fill (ofBits)
open RjLLVM.Gen.Vec.Source

set_option warn.classDefReducibility false
attribute [local instance high] RjLLVM.ISA.fillRegs

set_option hygiene false in
local notation "cfg" => @WaveConfig.gfx1250R RjLLVM.ISA.fillRegs

/-! ## Facts of the contract -/

/-- Every pointer parameter of the descriptor has a positive size and alignment. -/
def VContractDesc.sizesOk (c : VContractDesc) : Bool :=
  c.args.all fun a => !a.kind.isPtr || (decide (0 < a.size) && decide (0 < a.align))

theorem VContractDesc.sizesOk_spec {c : VContractDesc} (h : c.sizesOk = true) {k : Nat}
    (hk : isPtrAt c.params k = true) : 0 < (c.buf k).size ∧ 0 < (c.buf k).align := by
  unfold isPtrAt at hk
  unfold VContractDesc.buf
  cases hg : c.args[k]? with
  | none =>
    simp [VContractDesc.params, List.getElem?_map, hg] at hk
  | some a =>
    simp only [VContractDesc.params, List.getElem?_map, hg, Option.map_some] at hk
    have := List.all_eq_true.1 h a (List.mem_of_getElem? hg)
    simp only [Option.getD_some] at hk
    simp only [hk, Bool.not_true, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at this
    exact this

/-- **The launch contract gives the source-side contract** on the bases (as 64-bit values). -/
theorem VLaunchContract.srcBases {ps : List Param} {bv : Nat → VBuf} {bases : Nat → Nat}
    (h : VLaunchContract ps bv bases) (hpos : ∀ k, isPtrAt ps k = true → 0 < (bv k).size) :
    VSrcBases ps bv (fun k => BitVec.ofNat 64 (bases k)) := by
  have hlt : ∀ k, isPtrAt ps k = true → bases k < 2 ^ 64 := fun k hk => by
    have := h.fits k hk; have := hpos k hk; omega
  have hto : ∀ k, isPtrAt ps k = true → (BitVec.ofNat 64 (bases k)).toNat = bases k :=
    fun k hk => by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (hlt k hk)]
  refine ⟨fun k hk => ?_, fun k hk => ?_, fun k hk => ?_, fun j k hj hk hjk => ?_⟩
  · rw [hto k hk]; exact h.align k hk
  · intro h0
    have := congrArg BitVec.toNat h0
    rw [hto k hk] at this
    exact h.nonnull k hk (by simpa using this)
  · rw [hto k hk]; exact h.fits k hk
  · rw [hto j hj, hto k hk]; exact h.sep j k hj hk hjk

/-! ## Stores to one buffer -/

theorem hit_none_of_ne {s : VStore} {k n : Nat} (h : s.param ≠ k) : s.hit k n = none := by
  unfold VStore.hit; simp [h]

/-- A buffer that no store writes keeps its launch bytes. -/
theorem outByte_other {stores : List VStore} {k : Nat} (h : ∀ s ∈ stores, s.param ≠ k)
    (mem : Nat → Nat → BitVec 8) (args : Nat → BitVec 32) (n : Nat) :
    outByte stores mem args k n = mem k n := by
  unfold outByte
  have : stores.findSome? (fun s => (s.hit k n).map fun lj => (s, lj)) = none := by
    rw [List.findSome?_eq_none_iff]
    intro s hs
    rw [hit_none_of_ne (h s hs)]; rfl
  rw [this]

/-! ## The end-to-end statement -/

/-- The bytes of the machine memory at the buffers. -/
def machBytes (bv : Nat → VBuf) (bases : Nat → Nat) (st : Isa.cdna5.State cfg) (k : Nat) :
    Array MemByte :=
  Array.ofFn (n := (bv k).size) fun n => ofBits (st.cu.mem.vm.mem.get (bases k + n.val))

/-- **The end-to-end statement of the vector class** (module docstring). -/
def VRefines (D : Definition) (dl : DataLayout) (r : VSrc) (code : Array (BitVec 32))
    (bv : Nat → VBuf) : Prop :=
  ∀ (bases : Nat → Nat) (mem : Nat → Nat → BitVec 8) (args : Nat → BitVec 32) (b : Nat)
    (st : Isa.cdna5.State cfg),
    VLaunchContract r.spec.params bv bases → VAbiEntry code r.spec.params bv bases mem args b st →
    ∀ inp : Inputs, (∀ k, inp.releases k = []) →
      ∃ v, Reach (mstep cfg Table.forms5 inp) noExit st (.halt v) ∧
        (∀ o, Reach (mstep cfg Table.forms5 inp) noExit st o → o.Done → o = .halt v) ∧
        (∀ order : List Nat, order.Perm (List.range 32) →
          VSeqRun D dl r.spec.params r.out bv (fun k => BitVec.ofNat 64 (bases k)) mem args order
            (bytesOf bv mem r.out) (machBytes bv bases v r.out)) ∧
        (∀ (fns : AssocMap FunctionId Definition) (decls : AssocMap FunctionId Declaration),
          RjLLVM.CheckedModule.envOk fns decls = true →
          ∀ Lf : (bases : Nat → BitVec 64) → VLayout r.spec.params r.out bv bases,
            VLayoutsWf r.spec.params r.out bv Lf →
            ∀ order : List Nat, order.Perm (List.range 32) →
              VSeqRunE fns decls (Lf fun k => BitVec.ofNat 64 (bases k)) D dl mem args order
                (bytesOf bv mem r.out) (machBytes bv bases v r.out)) ∧
        (∀ k, isPtrAt r.spec.params k = true → k ≠ r.out → ∀ n, n < (bv k).size →
          v.cu.mem.vm.mem.get (bases k + n) = mem k n) ∧
        (∀ x, (∀ k, isPtrAt r.spec.params k = true → x < bases k ∨ bases k + (bv k).size ≤ x) →
          v.cu.mem.vm.mem.get x = st.cu.mem.vm.mem.get x)

/-- **The composition** of the source semantics and the target obligation (on the source's
stores) into the end-to-end statement. -/
theorem vRefines_of {D : Definition} {dl : DataLayout} {r : VSrc} {code : Array (BitVec 32)}
    {bv : Nat → VBuf} (hpos : ∀ k, isPtrAt r.spec.params k = true → 0 < (bv k).size)
    (hout : ∀ s ∈ r.spec.stores, s.param = r.out) (hop : isPtrAt r.spec.params r.out = true)
    (hs : VKernelSource D dl r bv) (hsE : VKernelSourceE D dl r bv)
    (ht : VTgtOk code r.spec.params bv r.spec.stores) :
    VRefines D dl r code bv := by
  intro bases mem args b st hc hE inp hinp
  obtain ⟨v, h1, h2, h3, h4⟩ := ht bases mem args b st hc hE inp hinp
  have heq : bytesOf bv (outByte r.spec.stores mem args) r.out = machBytes bv bases v r.out := by
    unfold bytesOf machBytes
    congr 1
    funext n
    rw [h3 r.out hop n.val n.isLt]
  refine ⟨v, h1, h2, fun order hperm => ?_, fun fns decls henv Lf hLf order hperm => ?_,
    fun k hk hne n hn => ?_, h4⟩
  · have hsrc := hs _ (hc.srcBases hpos) mem args order hperm
    rw [heq] at hsrc
    exact hsrc
  · have hsrc := hsE fns decls henv Lf hLf _ (hc.srcBases hpos) mem args order hperm
    rw [heq] at hsrc
    exact hsrc
  · rw [h3 k hk n hn]
    exact outByte_other (fun s hs' he => hne (he.symm.trans (hout s hs'))) mem args n

/-! ## The contract of the target accesses and the entry assumption -/

/-- The parameters of the canonical descriptor are the parameters of the analysis. -/
theorem ofSpec_params (name : String) (sp : VSpec) (al : Nat → Nat) :
    (VContractDesc.ofSpec name sp al).params = sp.params := by
  unfold VContractDesc.params VContractDesc.ofSpec
  simp only [List.map_map]
  conv => rhs; rw [← List.zipIdx_map_fst 0 sp.params]
  apply List.map_congr_left
  intro ⟨p, k⟩ _
  simp only [Function.comp_apply]
  split <;> rfl

/-- **A log entry the vector contract permits**: it is complete, and each of its bytes is a read
(of kind `read`) of the kernarg page, or is inside buffer `p` and the permission of `p` allows
the operation. -/
def VEntryPermitted (c : VContractDesc) (bases : Nat → Nat) (k : LogKey) : Prop :=
  k.outcome = .complete ∧ ∀ j < k.size,
    (k.op = .read ∧ k.kind = some .read ∧ ewKargAddr ≤ k.addr + j ∧
      k.addr + j < ewKargAddr + 4096) ∨
    ∃ p, isPtrAt c.params p = true ∧ bases p ≤ k.addr + j ∧ k.addr + j < bases p + (c.buf p).size ∧
      ((k.op = .write ∧ (c.perm p).allows .write = true) ∨
        (k.op = .read ∧ k.kind = some .read ∧ (c.perm p).allows .read = true))

/-- **The access log of the vector class**: every run to the halt from a state of the entry
assumption appends only permitted entries and no fault. -/
def VContractLog (code : Array (BitVec 32)) (c : VContractDesc) : Prop :=
  ∀ (bases : Nat → Nat) (mem : Nat → Nat → BitVec 8) (args : Nat → BitVec 32) (b : Nat)
    (st : Isa.cdna5.State cfg),
    VLaunchContract c.params c.buf bases → VAbiEntry code c.params c.buf bases mem args b st →
    ∀ inp : Inputs, (∀ k, inp.releases k = []) → ∀ v,
      Reach (mstep cfg Table.forms5 inp) noExit st (.halt v) →
      ∃ es : List RjIsa.Mem.Access,
        v.cu.mem.vm.log = st.cu.mem.vm.log ++ es.toArray ∧
        v.cu.mem.vm.faults = st.cu.mem.vm.faults ∧
        ∀ e ∈ es, VEntryPermitted c bases (key e)

/-- **The entry assumption is satisfiable** for every input of the contract. -/
def VEntrySat (code : Array (BitVec 32)) (c : VContractDesc) : Prop :=
  ∀ (bases : Nat → Nat) (mem : Nat → Nat → BitVec 8) (args : Nat → BitVec 32),
    VLaunchContract c.params c.buf bases → ∃ b st, VAbiEntry code c.params c.buf bases mem args b st

/-- **The target certificate** of the code `code` for the contract `c`, with the stores `tgt`
of the target analysis (Track B proves it from its analysis of the code): the target obligation,
the satisfiability of the entry assumption and the access log. -/
structure VTgtCert (code : Array (BitVec 32)) (c : VContractDesc) (tgt : List VStore) : Prop where
  ok : VTgtOk code c.params c.buf tgt
  sat : VEntrySat code c
  log : VContractLog code c

end RjLLVM.Gen.Vec

namespace RjLLVM.Strict

open RjLLVM.Gen RjLLVM.Gen.Vec RjLLVM.Gen.Vec.Source
open LeanNanoLlvm LeanNanoLlvm.AST

/-- **The claim of the vector class** (module docstring, "The claim"). -/
def AsmClaimV (src : Source) (code : Array (BitVec 32)) (entry : String) (c : VContractDesc) :
    Profile → Prop
  | .checkedSync =>
    ∃ r : VSrc, vSrcAnalyze src.defn src.dl = some r ∧ c = r.contract entry ∧ c.sizesOk = true ∧
      ModuleEnv src entry ∧ (∃ Lf, VLayoutsWf r.spec.params r.out c.buf Lf) ∧ VEntrySat code c ∧
      VRefines src.defn src.dl r code c.buf ∧ VContractLog code c
  | _ => False

/-- The vector class has no claim for the profiles other than `checkedSync`. -/
theorem AsmClaimV.not_async {src : Source} {code : Array (BitVec 32)} {entry : String}
    {c : VContractDesc} : ¬ AsmClaimV src code entry c .checkedAsync := fun h => h

/-- **The claim from its parts**: the source analysis, the source semantics, the target
obligation on the target's stores and the join, the entry and log facts, the module checks. -/
theorem AsmClaimV.of_parts {text : String} {D : Definition} {dl : DataLayout} {top : TopLevel}
    {name : String} {c : VContractDesc} {r : VSrc} {code : Array (BitVec 32)}
    {tgt : List VStore} (hsrc : vSrcAnalyze D dl = some r) (hc : r.contract name = c)
    (hsz : c.sizesOk = true) (hmod : moduleOkB top dl = true)
    (hdef : moduleDef top dl name = some D)
    (hout : r.spec.stores.all (·.param == r.out) = true) (hop : isPtrAt r.spec.params r.out = true)
    (hks : VKernelSource D dl r c.buf) (hksE : VKernelSourceE D dl r c.buf)
    (hlay : ∃ Lf, VLayoutsWf r.spec.params r.out c.buf Lf) (hsat : VEntrySat code c)
    (htgt : VTgtOk code r.spec.params c.buf tgt) (hjoin : vjoinB r.spec.stores tgt = true)
    (hlog : VContractLog code c) :
    AsmClaimV ⟨text, D, dl, top⟩ code name c .checkedSync := by
  have hps : c.params = r.spec.params := hc ▸ ofSpec_params _ _ _
  refine ⟨r, hsrc, hc.symm, hsz, ModuleEnv.of_checks hmod hdef, hlay, hsat, ?_, hlog⟩
  refine vRefines_of (fun k hk => (c.sizesOk_spec hsz (hps ▸ hk)).1)
    (fun s hs => by simpa using List.all_eq_true.1 hout s hs) hop hks hksE ?_
  exact htgt.of_join (vjoinB_sound hjoin _ _)

end RjLLVM.Strict
