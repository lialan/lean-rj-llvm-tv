-- SPDX-License-Identifier: MIT
import Lean
import RjLLVM.Refinement.CheckedSync
import RjLLVM.Refinement.Async
import RjLLVM.Refinement.StrictModel
import RjLLVM.LLVM.Projection
import RjLLVM.LLVM.Text
import RjLLVM.LLVM.SourceGate

/-!
# `StrictTV3`: the one certificate type (plan §1, §5.1, PR 07)

`StrictTV3 src hsaco entry contract profile model` is the type of every theorem that `rjtv`
issues, from the registry (`RjLLVM.Refinement.StrictExamples`) and from the generated
certificate (`RjLLVMCli.Gen`). The certificate file `Cert.lean` states this type with the user's
bytes, so the claim is fixed by the type, not by a theorem name:

```
theorem cert : StrictTV3 (ll_source% userSource "fill_i32") userTarget "fill_i32"
    { kernel := "fill_i32", args := [...] } .checkedSync { timingTable := "...", ... } := ...
```

## The indices

* `src : Source`: the IR text (`src.text`, byte for byte the user's file), the definition of the
  entry and the DataLayout. `ll_source% userSource "k"` makes it: at elaboration time it runs the
  source gate (`RjLLVM.SourceGate.findings`) and the checked module
  (`RjLLVM.CheckedModule.check`) on the text, and stops with an error if either rejects it; then
  it runs the parser (`ll_def_of%`, `ll_dl_of%`). The kernel does not relate `src.text` to
  `src.defn`: the parser, the gate and the checked module are trusted (they run at elaboration
  time; their loops are `partial`). So a `StrictTV3` type can be written only for a source
  without a gate finding (no `amdgpu-no-workitem-id-x` with a call of the intrinsic).
* `hsaco : ByteArray`: the code object, byte for byte. The claim is about these bytes: the loader
  (`RjIsa.Launch.launch`) runs on them (`EWCheckedSync.launch`, `ObjFacts`).
* `entry : String`: the kernel symbol.
* `contract : ContractDesc`: the variable part of the contract (`RjLLVM.Strict.ContractDesc`);
  it must be the canonical descriptor of the source (`Bound.contract`).
* `profile : Profile`: what is claimed (below).
* `model : ModelVersion`: the timing table, its assumptions, the environment assumptions, the
  toolchain and the dependency pins. It must be the model of the library (`model_current`), so
  a certificate of another model does not check.

## The claim of each profile (`Claim`)

Every profile has `Bound`: the source analysis gives the specification `sp`, and the contract is
the canonical descriptor of `sp` and the source accesses.

* `legacySync` (MODEL_ONLY): `EWTV3` (`RjLLVM.Gen.TV3`): the projected source, the
  synchronous ISA model, equal outputs and frame.
* `checkedSync` (SYNC_MODEL): `SyncEvidence`:
  - `projected`: `EWCheckedSync` against the projected source: the contract is satisfiable,
    the loader accepts the bytes, `Strict` (source defined, a target run exists, every target run
    completes, `Refines` over the common observation), access permissions, the environment model
    `NoExternalReleases`;
  - `lane`: the theorems of PR 03 for this source, per work-item: for every module table that
    `envOk` accepts and every family of layouts `Lf` with well-formed memories (`LayoutsWf`), the
    full call and the projected call have the same behaviours (`projection_refines_full`), and
    the full call is defined (`full_source_defined`). `envOk` and `LayoutsWf` are named
    hypotheses: the kernel does not check that the module's tables pass `envOk` (rjtv and
    `ll_source%` check it on the text);
  - `full`: `EWCheckedSync` against every full-module behaviour `Full` for which the hypothesis
    `fidelity : SourceFidelity …` holds. The lift of the per-work-item theorems to the 32
    work-items of the kernel (`SourceFidelity` over `EWIn`) is not proved: it is an open
    obligation, and the type shows it as a hypothesis.
* `checkedAsync` (ASYNC_MODEL): `SyncEvidence` and `AsyncEvidence`, the statement
  `EWCheckedAsync` of PR 06 (`RjLLVM.Refinement.Async`) for some body program `P` and prologue
  length `k0`: against the projected source (`projected`) and against every full-module
  behaviour that satisfies `fidelity` (`full`). `EWCheckedAsync` names its model assumptions
  (A-ASYNC, A-CAPTURE, A-WAIT0, A-STORE-VIS, A-PREFETCH, A-END; `Fair` for completion) and the
  environment model `NoExternalReleases`. The asynchronous machine is defined in this repository
  over the decoded instructions (`RjLLVM.Timing.Async`); it is not derived from lean-rj-isa.

## Constructors

`StrictTV3.legacy_of_checks`, `StrictTV3.sync_of_checks` and `StrictTV3.async_of_checks` take
the per-kernel checks of `ew_tv3`, `ew_checked_sync` and `ew_checked_async` (each one decided by
evaluation in a certificate) and the contract and model equations; `StrictTV3.async_of` takes
the `checked_async` theorems of `RjLLVM.Refinement.AsyncExamples`. The registry theorems and the generated certificates use them.
-/

set_option maxRecDepth 100000

namespace RjLLVM.Strict

open LeanNanoLlvm LeanNanoLlvm.AST LeanNanoLlvm.Semantics
open RjLLVM.Gen RjLLVM.Gen.Target RjLLVM.Gen.Source
open RjLLVM.Refinement RjLLVM.Refinement.TV3
open RjLLVM.LLVM.Projection
open RjLLVM.CheckedModule (envOk)

/-- The source of a certificate: the IR text, and the definition of the entry and the DataLayout
that the trusted parser gives for it (module docstring; `ll_source%`). -/
structure Source where
  text : String
  defn : Definition
  dl : DataLayout

/-- The layouts `Lf` of the full module have well-formed memories (the hypothesis `hLwf` of
PR 03's theorems). -/
def LayoutsWf (sp : EWSpec) (Lf : (bases : Nat → BitVec 64) → Layout sp bases) : Prop :=
  ∀ bases, SrcBases sp bases → ∀ bytes, ((Lf bases).M bytes).WellFormed

/-- **PR 03, per work-item.** For every module table that `envOk` accepts and every family of
layouts with well-formed memories: the full call and the projected call have the same
behaviours, and the full call is defined. -/
structure LaneFidelity (D : Definition) (dl : DataLayout) (sp : EWSpec) : Prop where
  projection_refines_full :
    ∀ (fns : AssocMap FunctionId Definition) (decls : AssocMap FunctionId Declaration),
      (envOk : envOk fns decls = true) →
      ∀ Lf, (layoutsWf : LayoutsWf sp Lf) →
        Equiv (LaneIn.ok sp) (fullBeh fns decls D dl sp Lf) (projBeh D dl sp)
  full_source_defined :
    ∀ (fns : AssocMap FunctionId Definition) (decls : AssocMap FunctionId Declaration),
      (envOk : envOk fns decls = true) →
      ∀ Lf, (layoutsWf : LayoutsWf sp Lf) →
        SourceDefined (LaneIn.ok sp) (fullBeh fns decls D dl sp Lf)

/-- **The checked-sync evidence** (module docstring). -/
structure SyncEvidence (D : Definition) (dl : DataLayout) (B : ByteArray) (name : String)
    (sp : EWSpec) {body : Array (BitVec 32)} (F : ObjFacts B name sp.params body) : Prop where
  projected : EWCheckedSync D dl B name sp F (ewSrc D dl sp F).beh
  lane : LaneFidelity D dl sp
  full : ∀ Full : Beh EWIn (Refinement.Result Obs),
    (fidelity : SourceFidelity (ewC sp) (ewSrc D dl sp F).beh Full) →
      EWCheckedSync D dl B name sp F Full

/-- **The asynchronous evidence** of an elementwise kernel (PR 06): `EWCheckedAsync` against
the projected source, and against every full-module behaviour `Full` under the hypothesis
`fidelity`. -/
structure AsyncEvidence (D : Definition) (dl : DataLayout) (B : ByteArray) (name : String)
    (sp : EWSpec) {body : Array (BitVec 32)} (F : ObjFacts B name sp.params body) : Prop where
  projected : ∃ P k0, Async.EWCheckedAsync D dl B name sp F (ewSrc D dl sp F).beh P k0
  full : ∀ Full : Beh EWIn (Refinement.Result Obs),
    (fidelity : SourceFidelity (ewC sp) (ewSrc D dl sp F).beh Full) →
      ∃ P k0, Async.EWCheckedAsync D dl B name sp F Full P k0

/-- The source binding of every profile: the analysis gives `sp`, and the contract is the
canonical descriptor of `sp` and of the source accesses. -/
structure Bound (src : Source) (entry : String) (c : ContractDesc) (sp : EWSpec) : Prop where
  spec : srcAnalyze src.defn src.dl = some sp
  contract : ∃ accs, srcAccesses src.defn sp = some accs ∧
    c = ContractDesc.ofSpec entry sp.params accs

/-- **The claim of each profile** (module docstring). -/
def Claim (src : Source) (B : ByteArray) (entry : String) (c : ContractDesc) : Profile → Prop
  | .legacySync => ∃ sp, Bound src entry c sp ∧
      ∃ body, ∃ F : ObjFacts B entry sp.params body, EWTV3 src.defn src.dl B entry sp F
  | .checkedSync => ∃ sp, Bound src entry c sp ∧
      ∃ body, ∃ F : ObjFacts B entry sp.params body, SyncEvidence src.defn src.dl B entry sp F
  | .checkedAsync => ∃ sp, Bound src entry c sp ∧
      ∃ body, ∃ F : ObjFacts B entry sp.params body,
        SyncEvidence src.defn src.dl B entry sp F ∧ AsyncEvidence src.defn src.dl B entry sp F

/-- **The certificate type** (module docstring). -/
structure StrictTV3 (src : Source) (hsaco : ByteArray) (entry : String) (contract : ContractDesc)
    (profile : Profile) (model : ModelVersion) : Prop where
  model_current : model = ModelVersion.current
  claim : Claim src hsaco entry contract profile

/-! ## Constructors -/

variable {text : String} {D : Definition} {dl : DataLayout} {B : ByteArray} {name : String}
  {c : ContractDesc} {m : ModelVersion} {sp : EWSpec}
  {body : Array (BitVec 32)} {r : TgtResult}

/-- The binding of the source and the contract from the analysis and the descriptor check. -/
theorem Bound.of_checks (hsrc : srcAnalyze D dl = some sp)
    (hc : (srcAccesses D sp).map (ContractDesc.ofSpec name sp.params) = some c) :
    Bound ⟨text, D, dl⟩ name c sp := by
  refine ⟨hsrc, ?_⟩
  cases h : srcAccesses D sp with
  | none => simp [h] at hc
  | some accs =>
    simp only [h, Option.map_some, Option.some.injEq] at hc
    exact ⟨accs, rfl, hc.symm⟩

/-- PR 03's theorems for an analysed source. -/
theorem LaneFidelity.of_analyze (hsrc : srcAnalyze D dl = some sp) : LaneFidelity D dl sp where
  projection_refines_full _ _ henv Lf hL :=
    RjLLVM.LLVM.Projection.projection_refines_full hsrc henv Lf hL
  full_source_defined _ _ henv Lf hL :=
    (RjLLVM.LLVM.Projection.full_source_defined hsrc henv Lf hL).1

/-- **The checked-sync evidence** from the per-kernel checks of `ew_checked_sync`. -/
theorem SyncEvidence.of_checks (hsrc : srcAnalyze D dl = some sp)
    (F : ObjFacts B name sp.params body) (htgt : tgtAnalyze sp.params body = some r)
    (hfacts : ∀ b, BodyFacts b body 0 r.prog) (hjoin : rnormE sp.expr = rnormE r.expr)
    (hout : r.out = sp.out) (hwf : sp.wf = true) (hkr : r.kargRead ≤ 4096)
    (hloads : ∀ k ∈ r.loads, isPtrAt sp.params k = true ∧ k ≠ sp.out)
    (hlen : sp.params.length ≤ 2 ^ 20) : SyncEvidence D dl B name sp F := by
  have hwf' : isPtrAt sp.params sp.out = true ∧ sp.expr.wf sp.params = true := by
    simpa [EWSpec.wf] using hwf
  have h : EWTV3 D dl B name sp F := ew_tv3 hsrc F (ew_kernel htgt hfacts) hjoin hout hwf hkr
    (fun k hk => (hloads k hk).1) hlen
  exact {
    projected := ew_checked_sync hsrc F htgt hfacts hjoin hout hwf hkr hloads hlen
      ⟨Refines.refl _ _, h.src_defined hwf'.1⟩
    lane := LaneFidelity.of_analyze hsrc
    full := fun _ hF => ew_checked_sync hsrc F htgt hfacts hjoin hout hwf hkr hloads hlen hF }

/-- **A `legacySync` certificate** from the checks of `ew_tv3`, the source accesses, and the
contract and model equations. -/
theorem StrictTV3.legacy_of_checks (hsrc : srcAnalyze D dl = some sp)
    (hc : (srcAccesses D sp).map (ContractDesc.ofSpec name sp.params) = some c)
    (hm : m = ModelVersion.current) (F : ObjFacts B name sp.params body)
    (htgt : tgtAnalyze sp.params body = some r) (hfacts : ∀ b, BodyFacts b body 0 r.prog)
    (hjoin : rnormE sp.expr = rnormE r.expr) (hout : r.out = sp.out) (hwf : sp.wf = true)
    (hkr : r.kargRead ≤ 4096) (hloads : ∀ k ∈ r.loads, isPtrAt sp.params k = true)
    (hlen : sp.params.length ≤ 2 ^ 20) :
    StrictTV3 ⟨text, D, dl⟩ B name c .legacySync m where
  model_current := hm
  claim := ⟨sp, Bound.of_checks hsrc hc, body, F,
    ew_tv3 hsrc F (ew_kernel htgt hfacts) hjoin hout hwf hkr hloads hlen⟩

/-- **A `checkedSync` certificate** from the checks of `ew_checked_sync`, the source accesses,
and the contract and model equations. -/
theorem StrictTV3.sync_of_checks (hsrc : srcAnalyze D dl = some sp)
    (hc : (srcAccesses D sp).map (ContractDesc.ofSpec name sp.params) = some c)
    (hm : m = ModelVersion.current) (F : ObjFacts B name sp.params body)
    (htgt : tgtAnalyze sp.params body = some r) (hfacts : ∀ b, BodyFacts b body 0 r.prog)
    (hjoin : rnormE sp.expr = rnormE r.expr) (hout : r.out = sp.out) (hwf : sp.wf = true)
    (hkr : r.kargRead ≤ 4096) (hloads : ∀ k ∈ r.loads, isPtrAt sp.params k = true ∧ k ≠ sp.out)
    (hlen : sp.params.length ≤ 2 ^ 20) :
    StrictTV3 ⟨text, D, dl⟩ B name c .checkedSync m where
  model_current := hm
  claim := ⟨sp, Bound.of_checks hsrc hc, body, F,
    SyncEvidence.of_checks hsrc F htgt hfacts hjoin hout hwf hkr hloads hlen⟩

/-- **A `checkedAsync` certificate** from the `checkedSync` evidence and a family of
`EWCheckedAsync` theorems, one for each full-module behaviour that satisfies `fidelity` (the form
of `RjLLVM.Refinement.Async.Examples.*.checked_async`), with the `EWTV3` instance for the
projected source. -/
theorem StrictTV3.async_of (hsrc : srcAnalyze D dl = some sp)
    (hc : (srcAccesses D sp).map (ContractDesc.ofSpec name sp.params) = some c)
    (hm : m = ModelVersion.current) (F : ObjFacts B name sp.params body)
    (hs : SyncEvidence D dl B name sp F) (h3 : EWTV3 D dl B name sp F)
    (hptr : isPtrAt sp.params sp.out = true) {P : List TI} {k0 : Nat}
    (ha : ∀ Full : Beh EWIn (Refinement.Result Obs),
      SourceFidelity (ewC sp) (ewSrc D dl sp F).beh Full →
        Async.EWCheckedAsync D dl B name sp F Full P k0) :
    StrictTV3 ⟨text, D, dl⟩ B name c .checkedAsync m where
  model_current := hm
  claim := ⟨sp, Bound.of_checks hsrc hc, body, F, hs,
    ⟨⟨P, k0, ha _ ⟨Refines.refl _ _, h3.src_defined hptr⟩⟩, fun Full hF => ⟨P, k0, ha Full hF⟩⟩⟩

/-- **A `checkedAsync` certificate** from the checks of `ew_checked_sync` and the Boolean timing
check `asyncOkB` of the kernel text (`ew_checked_async`). -/
theorem StrictTV3.async_of_checks (hsrc : srcAnalyze D dl = some sp)
    (hc : (srcAccesses D sp).map (ContractDesc.ofSpec name sp.params) = some c)
    (hm : m = ModelVersion.current) (F : ObjFacts B name sp.params body)
    (htgt : tgtAnalyze sp.params body = some r) (hfacts : ∀ b, BodyFacts b body 0 r.prog)
    (hjoin : rnormE sp.expr = rnormE r.expr) (hout : r.out = sp.out) (hwf : sp.wf = true)
    (hkr : r.kargRead ≤ 4096) (hloads : ∀ k ∈ r.loads, isPtrAt sp.params k = true ∧ k ≠ sp.out)
    (hlen : sp.params.length ≤ 2 ^ 20) {k0 : Nat}
    (hck : RjLLVM.Timing.Async.asyncOkB (ewText body) k0 r.prog = true) :
    StrictTV3 ⟨text, D, dl⟩ B name c .checkedAsync m := by
  have hwf' : isPtrAt sp.params sp.out = true ∧ sp.expr.wf sp.params = true := by
    simpa [EWSpec.wf] using hwf
  have h3 : EWTV3 D dl B name sp F := ew_tv3 hsrc F (ew_kernel htgt hfacts) hjoin hout hwf hkr
    (fun k hk => (hloads k hk).1) hlen
  exact StrictTV3.async_of hsrc hc hm F
    (SyncEvidence.of_checks hsrc F htgt hfacts hjoin hout hwf hkr hloads hlen) h3 hwf'.1
    (fun _ hF => Async.ew_checked_async
      (ew_checked_sync hsrc F htgt hfacts hjoin hout hwf hkr hloads hlen hF) h3 hwf'.1 htgt
      hfacts hkr hloads hout hck)

/-! ## Elementary facts -/

/-- A certificate is about the model of this library. -/
theorem StrictTV3.model_eq {src : Source} {p : Profile} (h : StrictTV3 src B name c p m) :
    m = ModelVersion.current :=
  h.model_current

/-- A `checkedSync` certificate gives `EWCheckedSync` against the projected source, with no
hypothesis. -/
theorem StrictTV3.checkedSync_projected {src : Source}
    (h : StrictTV3 src B name c .checkedSync m) :
    ∃ sp body, ∃ F : ObjFacts B name sp.params body,
      EWCheckedSync src.defn src.dl B name sp F (ewSrc src.defn src.dl sp F).beh := by
  obtain ⟨-, sp, -, body, F, hs⟩ := h
  exact ⟨sp, body, F, hs.projected⟩

end RjLLVM.Strict

/-! ## `ll_source%` -/

namespace RjLLVM.Strict.SourceElab

open Lean Elab Term Meta

/-- `ll_source% src "k"`: the `RjLLVM.Strict.Source` of the `String` constant `src` and the
entry `@k`. It stops with an error if the source gate (`RjLLVM.SourceGate.findings`) finds
something or the checked module (`RjLLVM.CheckedModule.check`) rejects the text. -/
elab "ll_source% " c:ident fn:str : term => do
  let n ← realizeGlobalConstNoOverloadWithInfo c
  let text ← RjLLVM.LLVM.Text.stringConstValue n
  let fs := RjLLVM.SourceGate.findings text
  unless fs.isEmpty do
    throwError "ll_source%: the source gate rejects {n}: {"; ".intercalate (fs.map (·.describe))}"
  match RjLLVM.CheckedModule.check text fn.getString with
  | .ok _ => pure ()
  | .error r => throwError "ll_source%: the checked module rejects {n}: {r.msg}"
  let d ← RjLLVM.LLVM.Text.definitionOf n fn.getString
  let pm ← RjLLVM.LLVM.Text.parse n
  return mkApp3 (mkConst ``RjLLVM.Strict.Source.mk) (mkConst n) (toExpr d) (toExpr pm.dataLayout)

end RjLLVM.Strict.SourceElab
