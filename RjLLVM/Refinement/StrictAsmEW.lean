-- SPDX-License-Identifier: MIT
import RjLLVM.Refinement.StrictTV3
import RjLLVM.Refinement.TgtLog
import RjLLVM.Gen.Entry

/-!
# `StrictAsm`: the straight-line class

The entry assumption on the contract (`EntryOn`, `EntrySat`), the level-1 and level-2 content of
the straight-line class at the entry states (`AsmSync`, `AsmSyncEvidence`, `AsmAsyncEvidence`),
its claim `AsmClaimEW`, and the constructors of the evidence from the per-kernel checks
(`AsmSync.of_tv3At`, `AsmSyncEvidence.of_checks`). The certificate type `StrictAsm` and its claim
over the three kernel classes are in `RjLLVM.Refinement.StrictAsm` (module docstring).
-/

set_option maxRecDepth 100000

namespace RjLLVM.Strict

open LeanNanoLlvm LeanNanoLlvm.AST LeanNanoLlvm.Semantics
open RjIsa RjIsa.Machine RjIsa.Exec RjIsa.Logic RjIsa.Logic.Cdna5
open RjIsa.Logic.Cdna5.Lift (mstep noExit)
open RjIsa.Verify.AccessLog (key)
open RjLLVM.Gen RjLLVM.Gen.Target RjLLVM.Gen.Source
open RjLLVM.Refinement RjLLVM.Refinement.TV3
open RjLLVM.CheckedModule (envOk)

set_option warn.classDefReducibility false
attribute [local instance high] RjLLVM.ISA.fillRegs

set_option hygiene false in
local notation "cfg" => @WaveConfig.gfx1250R RjLLVM.ISA.fillRegs

/-! ## The entry assumption on the contract -/

/-- The family of entry states `init` (code addresses `eb`) meets the entry assumption for the
words `code` on every input of the contract of `sp`. -/
def EntryOn (code : Array (BitVec 32)) (sp : EWSpec) (eb : EWIn → Nat)
    (init : EWIn → Isa.cdna5.State cfg) : Prop :=
  ∀ i, ewC sp i → AbiEntry code sp.params i.bases i.bufs i.args (eb i) (init i)

/-- **Non-vacuity**: on every input of the contract, some machine state meets the entry
assumption for the words `code`. -/
def EntrySat (code : Array (BitVec 32)) (sp : EWSpec) : Prop :=
  ∀ i, ewC sp i → ∃ b st, AbiEntry code sp.params i.bases i.bufs i.args b st

/-- `EntrySat` from the size bounds of `abiEntry_sat`. -/
theorem entrySat_of_bounds {code : Array (BitVec 32)} {sp : EWSpec}
    (hcs : 4 * code.size + 128 ≤ ewCodeEnd - ewCodeBase) (hks : kargSize sp.params ≤ 4096) :
    EntrySat code sp :=
  fun i hi => abiEntry_sat hcs hks hi i.bufs i.args

/-! ## The level-1 content -/

/-- **The level-1 claim at the entry states** (module docstring): `EWCheckedSyncAt` and the
permitted access log. -/
structure AsmSync (D : Definition) (dl : DataLayout) (sp : EWSpec) (body : Array (BitVec 32))
    (eb : EWIn → Nat) (init : EWIn → Isa.cdna5.State cfg) (Full : Beh EWIn (Result TV3.Obs)) :
    Prop where
  checked : EWCheckedSyncAt D dl sp body eb init Full
  log : ∀ i, ewC sp i → ∀ inp : Inputs, NoExternalReleases inp →
    ∃ v, Reach (mstep cfg Table.forms5 inp) noExit (init i) (.halt v) ∧
      (∀ o, Reach (mstep cfg Table.forms5 inp) noExit (init i) o → o.Done → o = .halt v) ∧
      ∃ es : List RjIsa.Mem.Access,
        v.cu.mem.vm.log = (init i).cu.mem.vm.log ++ es.toArray ∧
        v.cu.mem.vm.faults = (init i).cu.mem.vm.faults ∧
        ∀ e ∈ es, EntryPermitted sp.params i.bases sp.out (key e)

/-- **The checked-sync evidence at the entry states** (module docstring): `AsmSync` against the
projected source, PR 03's per-work-item theorems, the proved `SourceFidelity` of the full
module `ewFullAt`, `AsmSync` against `ewFullAt fns decls …` for every module table that `envOk`
accepts and every family of layouts with `LayoutsWf`, and a family of such layouts. -/
structure AsmSyncEvidence (D : Definition) (dl : DataLayout) (sp : EWSpec)
    (body : Array (BitVec 32)) (eb : EWIn → Nat) (init : EWIn → Isa.cdna5.State cfg) : Prop where
  projected : AsmSync D dl sp body eb init (ewSrcAt D dl sp init).beh
  lane : LaneFidelity D dl sp
  fidelity : ∀ (fns : AssocMap FunctionId Definition) (decls : AssocMap FunctionId Declaration),
    (envOk : envOk fns decls = true) → ∀ Lf, (layoutsWf : LayoutsWf sp Lf) →
      SourceFidelity (ewC sp) (ewSrcAt D dl sp init).beh (ewFullAt fns decls D dl sp init Lf)
  full : ∀ (fns : AssocMap FunctionId Definition) (decls : AssocMap FunctionId Declaration),
    (envOk : envOk fns decls = true) → ∀ Lf, (layoutsWf : LayoutsWf sp Lf) →
      AsmSync D dl sp body eb init (ewFullAt fns decls D dl sp init Lf)
  layout_exists : ∃ Lf, LayoutsWf sp Lf

/-- **The asynchronous evidence at the entry states**: `EWCheckedAsyncAt` against the projected
source, and against the full module `ewFullAt fns decls D dl sp init Lf` for every module table
that `envOk` accepts and every family of layouts with `LayoutsWf`. -/
structure AsmAsyncEvidence (D : Definition) (dl : DataLayout) (sp : EWSpec)
    (body : Array (BitVec 32)) (eb : EWIn → Nat) (init : EWIn → Isa.cdna5.State cfg) : Prop where
  projected : ∃ P k0, Async.EWCheckedAsyncAt D dl sp body eb init (ewSrcAt D dl sp init).beh P k0
  full : ∀ (fns : AssocMap FunctionId Definition) (decls : AssocMap FunctionId Declaration),
    (envOk : envOk fns decls = true) → ∀ Lf, (layoutsWf : LayoutsWf sp Lf) →
      ∃ P k0, Async.EWCheckedAsyncAt D dl sp body eb init (ewFullAt fns decls D dl sp init Lf) P k0

/-- **The claim of each profile of the straight-line class** (`RjLLVM.Refinement.StrictAsm`,
module docstring). -/
def AsmClaimEW (src : Source) (code : Array (BitVec 32)) (entry : String) (c : ContractDesc) :
    Profile → Prop
  | .legacySync => ∃ sp, Bound src entry c sp ∧ ∃ body, code = ewText body ∧
      EntrySat code sp ∧ EWTV3E src.defn src.dl sp body
  | .checkedSync => ∃ sp, Bound src entry c sp ∧ ModuleEnv src entry ∧
      ∃ body, code = ewText body ∧ EntrySat code sp ∧ ∀ eb init, EntryOn code sp eb init →
        AsmSyncEvidence src.defn src.dl sp body eb init
  | .checkedAsync => ∃ sp, Bound src entry c sp ∧ ModuleEnv src entry ∧
      ∃ body, code = ewText body ∧ EntrySat code sp ∧ ∀ eb init, EntryOn code sp eb init →
        AsmSyncEvidence src.defn src.dl sp body eb init ∧
          AsmAsyncEvidence src.defn src.dl sp body eb init

/-! ## The evidence from the checks -/

variable {text : String} {D : Definition} {dl : DataLayout} {top : TopLevel} {name : String}
  {c : ContractDesc} {m : ModelVersion} {sp : EWSpec}
  {code body : Array (BitVec 32)} {r : TgtResult}

/-- **`AsmSync`** from the `TV3At` instance, the entry assumption on the contract, the target
analysis facts and the bundle of PR 03. -/
theorem AsmSync.of_tv3At {eb : EWIn → Nat} {init : EWIn → Isa.cdna5.State cfg}
    (h : TV3At D dl sp init) (hE : EntryOn (ewText body) sp eb init)
    (hptr : isPtrAt sp.params sp.out = true)
    (htgt : tgtAnalyze sp.params body = some r) (hfacts : ∀ b, BodyFacts b body 0 r.prog)
    (hkr : r.kargRead ≤ 4096) (hloads : ∀ k ∈ r.loads, isPtrAt sp.params k = true ∧ k ≠ sp.out)
    (hout : r.out = sp.out) {Full : Beh EWIn (Refinement.Result TV3.Obs)}
    (hF : SourceFidelity (ewC sp) (ewSrcAt D dl sp init).beh Full) :
    AsmSync D dl sp body eb init Full where
  checked := EWCheckedSyncAt.of_tv3At h hE hptr htgt hfacts hkr hloads hout hF
  log := h.log_permitted hE hptr htgt hfacts hkr hloads hout

/-- **The checked-sync evidence at the entry states** from the per-kernel checks. -/
theorem AsmSyncEvidence.of_checks (hsrc : srcAnalyze D dl = some sp)
    (htgt : tgtAnalyze sp.params body = some r) (hfacts : ∀ b, BodyFacts b body 0 r.prog)
    (hjoin : rnormE sp.expr = rnormE r.expr) (hout : r.out = sp.out) (hwf : sp.wf = true)
    (hkr : r.kargRead ≤ 4096) (hloads : ∀ k ∈ r.loads, isPtrAt sp.params k = true ∧ k ≠ sp.out)
    (hlen : sp.params.length ≤ 2 ^ 20) {eb : EWIn → Nat} {init : EWIn → Isa.cdna5.State cfg}
    (hE : EntryOn (ewText body) sp eb init) : AsmSyncEvidence D dl sp body eb init := by
  have hwf' : isPtrAt sp.params sp.out = true ∧ sp.expr.wf sp.params = true := by
    simpa [EWSpec.wf] using hwf
  have h : TV3At D dl sp init := (ew_tv3_entry hsrc (ew_kernel htgt hfacts) hjoin hout hwf hkr
    (fun k hk => (hloads k hk).1) hlen).toAt hE
  exact {
    projected := AsmSync.of_tv3At h hE hwf'.1 htgt hfacts hkr hloads hout
      ⟨Refines.refl _ _, h.src_defined hwf'.1⟩
    lane := LaneFidelity.of_analyze hsrc
    fidelity := fun _ _ henv _ hL => ewFullAt_fidelity hsrc henv hL
    full := fun _ _ henv _ hL => AsmSync.of_tv3At h hE hwf'.1 htgt hfacts hkr hloads hout
      (ewFullAt_fidelity hsrc henv hL)
    layout_exists := RjLLVM.Refinement.TV3.layout_exists hwf'.1 }

end RjLLVM.Strict
