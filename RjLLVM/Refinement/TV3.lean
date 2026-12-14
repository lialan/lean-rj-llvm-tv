-- SPDX-License-Identifier: MIT
import RjLLVM.Gen.TV3
import RjLLVM.Refinement.Refines

/-!
# `EWTV3` as a refinement in the synchronous model (plan §3, PR 04)

This module lifts the TV3 statement of the elementwise kernels (`RjLLVM.Gen.EWTV3`) to the
refinement framework of `RjLLVM.Refinement` (`Refines`, `Strict`). `EWTV3` and the theorems that
prove it are not changed.

## The input and the contract

An input `i : EWIn` is the pointer bases, the 32 words of each buffer and the scalar arguments.
The contract `ewContract` is `EWLaunchContract` on the bases (alignment, no null pointer, no
overlap of the buffers with each other, with the code and with the kernarg segment). The buffer
words and the scalars are arbitrary. The contract is satisfiable (the first part of `EWTV3`).

## The common observation (`Obs`)

`Obs := Nat → MemByte`: one LLVM byte for every address. The observation covers every byte the
contract can see: the output buffer, every other buffer, and every byte outside the buffers (the
frame part of `EWTV3` speaks about all of them).

* Target (`tgtObs`): the byte `ofBits (mem x)` of the final machine memory of the `.halt`.
* Source (`srcObs`): at an address in the 128-byte window of pointer parameter `k` (`bufAt`), the
  byte of the LLVM object `k + 1` of the source's final memory; at every other address, the
  byte of the launch image (`env`). The projected LLVM model has no memory outside the parameter
  objects; a byte outside them is not accessible to the source, so the source leaves it as the
  launch gave it.

## The two systems

* Source (`srcSys`, a `Sys` over `EWIn × SrcSt`): the projected LLVM run. An initial state picks
  an order of the 32 work-items (any permutation of `List.range 32`). The work-items run one after
  another: each one is the LLVM configuration `laneCall` of the work-item, stepped by `llvmRel`;
  when it halts with `void` and the memory `memD … b`, the next work-item starts from the output
  bytes `b`. A final state is the end of the order. A configuration that cannot step and is not a
  `void` halt with such a memory (UB, an error, another return value) is stuck.
* Target (`tgtSys`, a `Sys` over `Inputs × State`): the synchronous single-wave gfx1250 machine
  `mstep` from the launched state `stR`. An initial state picks the machine environment
  `inp : Inputs` (clock streams, barrier, CU values: all are allowed) among those of the
  environment model `Env`. A final state is a state whose step is `.halt u`; its observation is
  the memory of `u`. A state whose step is a stall, a fault, an error or a model gap is stuck.

**Model assumption.** The environment model of the theorems is `NoExternalReleases`:
`∀ k, inp.releases k = []` (no wait-counter completion from outside the machine, i.e. no other
agent with memory operations). The ISA lifting (`ew_kernel_ids`, `RjIsa.Logic.Cdna5.Lift`) needs
it at every step and it is not discharged here; it is the scope "no other memory observer or
writer" of plan §0 and it is named in every statement (`ewTgt`, `EWCheckedSync.envModel`).

## Results

* `obs_eq`: the final machine observation is the source observation, from the per-byte facts of
  `EWTV3` (output bytes, frame, input bytes).
* `EWTV3.src_beh_iff`, `EWTV3.tgt_beh_iff`: on every input of the contract, both behaviours are
  the singleton `{done (ewObs i)}`.
* `EWTV3.sync_refines_projected`: `Refines` over the common observation, from
  `singleton_refines_of_eq`.
* `EWTV3.tgt_terminates`, `EWTV3.src_terminates`: real termination of all runs (no infinite run,
  no stuck state, every maximal run ends in the known state), from `DetPath`.
* `EWTV3.strict_projected`: `Strict` against the projected source.
* `SourceFidelity` (the hypothesis bundle of PR 03) and `EWTV3.strict_full`: `Strict` against the
  full source module.

The normal-form check (`rnormE sp.expr = rnormE r.expr`) is a premise of `ew_tv3`; when it fails
there is no `EWTV3` instance and the tool reports UNKNOWN (`RjLLVMCli.Gen.joinCheck`), not a
rejection.
-/

set_option maxRecDepth 100000

namespace RjLLVM.Refinement

/-- **The hypothesis bundle of PR 03 (source fidelity).** `Proj` is the projected source
behaviour that the TV proofs use; `Full` is the behaviour of the full source module (the module
of the source bytes, with its declarations, attributes and module initialization), over the same
inputs and the same common observation. PR 03 proves the two fields:

* `projection_refines_full`: every behaviour of the projection is a behaviour of the full module
  (`Projected ⊆ Full`, plan §1), on the inputs of `C`;
* `full_source_defined`: the full module is defined on the inputs of `C` (`full_source_defined`
  of plan §2 A2: a behaviour exists and every behaviour is a normal completion; no UB from the
  attributes, the declarations or the work-item ID range). -/
structure SourceFidelity {I O : Type} (C : I → Prop) (Proj Full : Beh I (Result O)) : Prop where
  projection_refines_full : Refines C Full Proj
  full_source_defined : SourceDefined C Full

/-- `Strict` against the projection and the bundle give `Strict` against the full module. -/
theorem Strict.toFull {I O σ : Type} {C : Contract I} {Proj Full : Beh I (Result O)}
    {T : Sys I σ O} (h : Strict C Proj T) (hF : SourceFidelity C.holds Proj Full) :
    Strict C Full T where
  sourceDefined := hF.full_source_defined
  hasExecution := h.hasExecution
  allComplete := h.allComplete
  refines := Refines.trans hF.projection_refines_full h.refines

end RjLLVM.Refinement

namespace RjLLVM.Refinement.TV3

open LeanNanoLlvm.AST (Definition DataLayout)
open LeanNanoLlvm.Semantics (MemByte MemoryState Config RegisterValue)
open RjIsa RjIsa.Launch RjIsa.Machine RjIsa.Exec RjIsa.Mem RjIsa.Logic RjIsa.Logic.Cdna5
open RjIsa.Logic.Cdna5.Lift (mstep noExit)
open RjLLVM.Gen RjLLVM.Gen.Source
open RjLLVM.LLVM.Add3K (bufOf bufObj)
open RjLLVM.LLVM.Fill (ofBits)

set_option warn.classDefReducibility false
attribute [local instance high] RjLLVM.ISA.fillRegs

set_option hygiene false in
local notation "cfg" => @WaveConfig.gfx1250R RjLLVM.ISA.fillRegs

/-! ## Inputs and the contract -/

/-- The logical input of an elementwise kernel: the pointer bases, the 32 words of each buffer,
the scalar arguments. -/
structure EWIn where
  bases : Nat → Nat
  bufs : Nat → Fin 32 → BitVec 32
  args : Nat → BitVec 32

/-- The source's pointer values. -/
abbrev EWIn.ptrs (i : EWIn) : Nat → BitVec 64 := fun k => BitVec.ofNat 64 (i.bases k)

/-- The contract: `EWLaunchContract` on the bases; buffer words and scalars arbitrary. -/
def ewContract (ps : List Param) (h : ∃ bases, EWLaunchContract ps bases) : Contract EWIn where
  holds i := EWLaunchContract ps i.bases
  sat := h.elim fun b hb => ⟨⟨b, fun _ _ => 0, fun _ => 0⟩, hb⟩

/-! ## The common observation -/

/-- The common observation: one LLVM byte per address. -/
abbrev Obs := Nat → MemByte

/-- The pointer parameter whose 128-byte window holds the address `x` (the first one). -/
def bufAt (ps : List Param) (bases : Nat → Nat) (x : Nat) : Option Nat :=
  (List.range ps.length).find? fun k =>
    isPtrAt ps k && (decide (bases k ≤ x) && decide (x < bases k + 128))

/-- Byte `n` of the LLVM object `k + 1` of the memory `m` (poison if there is none). -/
def objByte (m : MemoryState) (k n : Nat) : MemByte :=
  ((m.objects.get? (k + 1)).bind fun o => o.bytes[n]?).getD MemByte.poison

/-- The source observation of the final memory `m`: the buffer bytes from `m`, every other byte
from the launch image `env`. -/
def srcObs (ps : List Param) (bases : Nat → Nat) (env : Nat → BitVec 8) (m : MemoryState) :
    Obs := fun x =>
  match bufAt ps bases x with
  | some k => objByte m k (x - bases k)
  | none => ofBits (env x)

/-- The target observation of the final machine memory `mem`. -/
def tgtObs (mem : Nat → BitVec 8) : Obs := fun x => ofBits (mem x)

theorem bufAt_some {ps : List Param} {bases : Nat → Nat} {x k : Nat}
    (h : bufAt ps bases x = some k) :
    isPtrAt ps k = true ∧ bases k ≤ x ∧ x < bases k + 128 := by
  have := List.find?_some h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at this
  exact this

theorem bufAt_none {ps : List Param} {bases : Nat → Nat} {x : Nat} (h : bufAt ps bases x = none)
    {k : Nat} (hk : isPtrAt ps k = true) : x < bases k ∨ bases k + 128 ≤ x := by
  have := List.find?_eq_none.1 h k (List.mem_range.2 (lt_of_isPtrAt hk))
  simp only [hk, Bool.true_and, Bool.and_eq_true, decide_eq_true_eq, not_and] at this
  omega

theorem objByte_memD {sp : EWSpec} {bases : Nat → BitVec 64} {bufs : Nat → Fin 32 → BitVec 32}
    {b : Array MemByte} {k : Nat} (hk : isPtrAt sp.params k = true) (n : Nat) :
    objByte (memD sp bases bufs b) k n =
      ((if k = sp.out then b else bufOf (bufs k))[n]?).getD MemByte.poison := by
  simp only [objByte, memD, memOf_get _ _ hk, Option.bind_some, bufObj]

/-- **The observations agree.** The final machine memory `mem` and the source's final output
bytes `bo` give the same observation when the output bytes agree (`hbytes`), every byte outside
the output is the launch image's (`hframe`), and the source's other buffers are the image's bytes
(`hin`). -/
theorem obs_eq {sp : EWSpec} (hout : isPtrAt sp.params sp.out = true) {bases : Nat → Nat}
    (hc : EWLaunchContract sp.params bases) {bufs : Nat → Fin 32 → BitVec 32}
    {env mem : Nat → BitVec 8} {bo : Array MemByte}
    (hin : ∀ k, isPtrAt sp.params k = true → ∀ n < 128,
      (bufOf (bufs k))[n]? = some (ofBits (env (bases k + n))))
    (hbytes : ∀ n < 128, bo[n]? = some (ofBits (mem (bases sp.out + n))))
    (hframe : ∀ x, x < bases sp.out ∨ bases sp.out + 128 ≤ x → mem x = env x) :
    tgtObs mem =
      srcObs sp.params bases env (memD sp (fun k => BitVec.ofNat 64 (bases k)) bufs bo) := by
  funext x
  simp only [tgtObs, srcObs]
  split
  · rename_i k hk
    obtain ⟨hp, h1, h2⟩ := bufAt_some hk
    rw [objByte_memD hp]
    by_cases hko : k = sp.out
    · subst hko
      simp only [ite_true]
      rw [hbytes (x - bases sp.out) (by omega),
        show bases sp.out + (x - bases sp.out) = x by omega]
      rfl
    · simp only [hko, ite_false]
      have hx : x < bases sp.out ∨ bases sp.out + 128 ≤ x := by
        rcases hc.sep k sp.out hp hout hko with h | h <;> omega
      rw [hin k hp (x - bases k) (by omega), show bases k + (x - bases k) = x by omega,
        hframe x hx]
      rfl
  · rename_i hk
    rw [hframe x (bufAt_none hk hout)]

/-! ## Steps over a fibre -/

/-- A step relation that depends on a fixed parameter `a`, kept in the state. -/
def fib {α σ : Type} (step : α → σ → σ → Prop) (p q : α × σ) : Prop :=
  q.1 = p.1 ∧ step p.1 p.2 q.2

/-- A `DetPath` for the step of `a` is a `DetPath` of the fibred step from `(a, s)`. -/
theorem detPath_fib {α σ : Type} {step : α → σ → σ → Prop} {final : α → σ → Prop} {a : α}
    {f : σ} : ∀ {n : Nat} {s : σ}, DetPath (step a) (final a) f n s →
      DetPath (fib step) (fun p => final p.1 p.2) (a, f) n (a, s)
  | 0, _, ⟨rfl, hf, hns⟩ => ⟨rfl, hf, fun t ht => hns t.2 ht.2⟩
  | _ + 1, _, ⟨hnf, t, hst, hu, hp⟩ =>
    ⟨hnf, (a, t), ⟨rfl, hst⟩, fun _ ht' => Prod.ext ht'.1 (hu _ ht'.2), detPath_fib hp⟩

/-! ## The source system -/

/-- A state of the projected source run: between two work-items (the remaining order and the
output bytes), or inside the call of a work-item (the remaining order and the LLVM
configuration). -/
inductive SrcSt where
  | between (rest : List Nat) (b : Array MemByte)
  | lane (rest : List Nat) (c : Config)

section Source

variable (D : Definition) (dl : DataLayout) (sp : EWSpec)

/-- One step of the projected source run on input `i`. -/
def srcStep (i : EWIn) : SrcSt → SrcSt → Prop
  | .between (l :: rest) b, t => t = .lane rest (laneCall D dl sp i.ptrs i.bufs i.args b l)
  | .between [] _, _ => False
  | .lane rest c, .lane rest' c' => rest' = rest ∧ llvmRel c c'
  | .lane rest c, .between rest' b => rest' = rest ∧ c = .halted .void (memD sp i.ptrs i.bufs b)

/-- The end of the order. -/
def srcFinal : SrcSt → Prop
  | .between [] _ => True
  | _ => False

/-- The observation of a source state (only final states are observed). -/
def srcObsOf (env : EWIn → Nat → BitVec 8) : EWIn × SrcSt → Obs
  | (i, .between _ b) => srcObs sp.params i.bases (env i) (memD sp i.ptrs i.bufs b)
  | (_, .lane _ _) => fun _ => MemByte.poison

/-- **The projected source** as a step system (module docstring). -/
def srcSys (env : EWIn → Nat → BitVec 8) : Sys EWIn (EWIn × SrcSt) Obs where
  init i s := ∃ order : List Nat, order.Perm (List.range 32) ∧
    s = (i, .between order (bufOf (i.bufs sp.out)))
  step := fib (srcStep D dl sp)
  final p := srcFinal p.2
  obs := srcObsOf sp env

end Source

section SourcePaths

variable {D : Definition} {dl : DataLayout} {sp : EWSpec}

theorem memD_inj (hout : isPtrAt sp.params sp.out = true) {bases : Nat → BitVec 64}
    {bufs : Nat → Fin 32 → BitVec 32} {b b' : Array MemByte}
    (h : memD sp bases bufs b = memD sp bases bufs b') : b = b' := by
  have := congrArg (fun m : MemoryState => (m.objects.get? (sp.out + 1)).map (·.bytes)) h
  simp only [memD, memOf_get _ _ hout, Option.map_some, bufObj, ite_true, Option.some.injEq]
    at this
  exact this

/-- **One work-item, lifted.** A `DetPath` of the work-item's LLVM call to the `void` halt with
`memD … b₁`, followed by a `DetPath` from the state between work-items with `b₁`, is a `DetPath`
from inside the call. -/
theorem lane_detPath (hout : isPtrAt sp.params sp.out = true) (i : EWIn) {rest : List Nat}
    {b₁ : Array MemByte} {F : SrcSt} {K : Nat}
    (hK : DetPath (srcStep D dl sp i) srcFinal F K (.between rest b₁)) :
    ∀ {n : Nat} {c : Config},
      DetPath llvmRel (· = .halted .void (memD sp i.ptrs i.bufs b₁))
        (.halted .void (memD sp i.ptrs i.bufs b₁)) n c →
      ∃ K', DetPath (srcStep D dl sp i) srcFinal F K' (.lane rest c)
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
      rw [memD_inj hout hm]
  | _ + 1, c, ⟨_, t, hst, hu, hp⟩ => by
    obtain ⟨K', hK'⟩ := lane_detPath hout i hK hp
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

/-- **A sequential run is a `DetPath`.** Each work-item of a `SeqRun` has one behaviour
(`DetHalts`, through `llvm_detPath_of_detHalts`); the whole run is a `DetPath` of the source
system to the end of the order. -/
theorem seqRun_detPath (hout : isPtrAt sp.params sp.out = true) (i : EWIn) :
    ∀ {order : List Nat} {b b₂ : Array MemByte},
      SeqRun D dl sp i.ptrs i.bufs i.args order b b₂ →
      ∃ K, DetPath (srcStep D dl sp i) srcFinal (.between [] b₂) K (.between order b)
  | _, _, _, .nil b => ⟨0, rfl, trivial, fun t ht => by cases t <;> exact ht⟩
  | _, _, _, .cons (i := l) (is := is) (b := b) hd hr => by
    obtain ⟨K, hK⟩ := seqRun_detPath hout i hr
    obtain ⟨n, hn⟩ := llvm_detPath_of_detHalts hd
    obtain ⟨K', hK'⟩ := lane_detPath hout i hK hn
    exact ⟨K' + 1, by simp [srcFinal], .lane is (laneCall D dl sp i.ptrs i.bufs i.args b l), rfl,
      fun t ht => ht, hK'⟩

end SourcePaths

/-! ## The target system -/

/-- **The environment model**: no wait-counter completion from outside the machine. -/
def NoExternalReleases (inp : Inputs) : Prop := ∀ k, inp.releases k = []

/-- The observation of a target state: the memory of its `.halt` (only final states are
observed). -/
def tgtObsOf (p : Inputs × Isa.cdna5.State cfg) : Obs :=
  match mstep cfg Table.forms5 p.1 p.2 with
  | .halt u => tgtObs u.cu.mem.vm.mem.get
  | _ => fun _ => MemByte.poison

/-- **The synchronous target** from the initial machine state `init i`, for every environment of
the model `Env` (module docstring). -/
def tgtSys (init : EWIn → Isa.cdna5.State cfg) (Env : Inputs → Prop) :
    Sys EWIn (Inputs × Isa.cdna5.State cfg) Obs where
  init i p := Env p.1 ∧ p.2 = init i
  step := fib fun inp s t => mstep cfg Table.forms5 inp s = .next t
  final p := ∃ u, mstep cfg Table.forms5 p.1 p.2 = .halt u
  obs := tgtObsOf

/-- A no-exit ISA run that reaches `.halt u` is a `DetPath` to a state whose step halts (with
`u`), for the final states "the step halts". -/
theorem isa_detPath_halt {σ : Type} {step : σ → Logic.Step σ} {s u : σ}
    (h : Reach step (fun _ => false) s (.halt u)) :
    ∃ f n, DetPath (nextRel step) (fun t => ∃ u, step t = .halt u) f n s ∧ step f = .halt u := by
  obtain ⟨n, hn⟩ := h
  obtain ⟨k, f, hk, hf⟩ := steps_of_run_halt hn
  refine ⟨f, k, DetPath.of_det nextRel_det ?_ hk ⟨u, hf⟩, hf⟩
  rintro t ⟨u', hu'⟩ t' ht'
  unfold nextRel at ht'
  rw [hu'] at ht'
  cases ht'

/-! ## The elementwise kernels -/

section At

/-- The projected source of `D`, with the bytes of the entry states `init` outside the
buffers. -/
abbrev ewSrcAt (D : Definition) (dl : DataLayout) (sp : EWSpec)
    (init : EWIn → Isa.cdna5.State cfg) : Sys EWIn (EWIn × SrcSt) Obs :=
  srcSys D dl sp (fun i => (init i).cu.mem.vm.mem.get)

/-- The synchronous target from the entry states `init`, in the environment model
`NoExternalReleases`. -/
abbrev ewTgtAt (init : EWIn → Isa.cdna5.State cfg) : Sys EWIn (Inputs × Isa.cdna5.State cfg) Obs :=
  tgtSys init NoExternalReleases

/-- The contract of the parameters of `sp`. -/
abbrev ewC (sp : EWSpec) : EWIn → Prop := fun i => EWLaunchContract sp.params i.bases

/-- The observation the source allows on input `i`, with the entry states `init`. -/
def ewObsAt (sp : EWSpec) (init : EWIn → Isa.cdna5.State cfg) (i : EWIn) : Obs :=
  srcObs sp.params i.bases (init i).cu.mem.vm.mem.get
    (memD sp i.ptrs i.bufs (bufOf (outWords sp i.bufs i.args)))

/-- **The TV3 content over a family of entry states** `init` (no code object): the contract is
satisfiable, and on every input of the contract the source runs (`EWTV3`'s source part), the
source buffers are the bytes of `init i`, and the machine from `init i` halts with the output
bytes and the frame of `EWTV3`. -/
def TV3At (D : Definition) (dl : DataLayout) (sp : EWSpec) (init : EWIn → Isa.cdna5.State cfg) :
    Prop :=
  (∃ bases, EWLaunchContract sp.params bases) ∧
  ∀ i : EWIn, ewC sp i →
    (∀ order : List Nat, order.Perm (List.range 32) →
      SeqRun D dl sp i.ptrs i.bufs i.args order (bufOf (i.bufs sp.out))
        (bufOf (outWords sp i.bufs i.args))) ∧
    (∀ k, isPtrAt sp.params k = true → ∀ n < 128,
      (bufOf (i.bufs k))[n]? = some (ofBits ((init i).cu.mem.vm.mem.get (i.bases k + n)))) ∧
    ∀ inp : Inputs, (∀ k, inp.releases k = []) →
      ∃ v, Reach (mstep cfg Table.forms5 inp) noExit (init i) (.halt v) ∧
        (∀ o, Reach (mstep cfg Table.forms5 inp) noExit (init i) o → o.Done → o = .halt v) ∧
        (∀ n < 128, (bufOf (outWords sp i.bufs i.args))[n]? =
          some (ofBits (v.cu.mem.vm.mem.get (i.bases sp.out + n)))) ∧
        (∀ x, x < i.bases sp.out ∨ i.bases sp.out + 128 ≤ x →
          v.cu.mem.vm.mem.get x = (init i).cu.mem.vm.mem.get x)

/-- The family form of the statement at the entry: for every family of entry states `init`
that meet the entry assumption at the addresses `b` on the inputs of the contract. -/
theorem _root_.RjLLVM.Gen.EWTV3E.toAt {D : Definition} {dl : DataLayout} {sp : EWSpec}
    {body : Array (BitVec 32)} (h : EWTV3E D dl sp body) {b : EWIn → Nat}
    {init : EWIn → Isa.cdna5.State cfg}
    (hE : ∀ i, ewC sp i → AbiEntry (ewText body) sp.params i.bases i.bufs i.args (b i) (init i)) :
    TV3At D dl sp init :=
  ⟨h.1, fun i hi => h.2 i.bases i.bufs i.args (b i) (init i) hi (hE i hi)⟩

end At

section EW

variable {D : Definition} {dl : DataLayout} {B : ByteArray} {name : String} {sp : EWSpec}
  {body : Array (BitVec 32)} {F : ObjFacts B name sp.params body}

/-- The launched states of `F`. -/
abbrev stF (F : ObjFacts B name sp.params body) (i : EWIn) : Isa.cdna5.State cfg :=
  stR F i.bases i.bufs i.args

/-- The launch image of input `i`: the bytes the source does not own. -/
abbrev envOf (F : ObjFacts B name sp.params body) (i : EWIn) : Nat → BitVec 8 :=
  memR F i.bases i.bufs i.args

/-- The projected source of `D`, with the launch image of `F` outside the buffers. -/
abbrev ewSrc (D : Definition) (dl : DataLayout) (sp : EWSpec)
    (F : ObjFacts B name sp.params body) : Sys EWIn (EWIn × SrcSt) Obs :=
  ewSrcAt D dl sp (stF F)

/-- The synchronous target launched by `F`, in the environment model `NoExternalReleases`. -/
abbrev ewTgt (F : ObjFacts B name sp.params body) :
    Sys EWIn (Inputs × Isa.cdna5.State cfg) Obs :=
  ewTgtAt (stF F)

/-- The observation the source allows on input `i`. -/
abbrev ewObs (sp : EWSpec) (F : ObjFacts B name sp.params body) (i : EWIn) : Obs :=
  ewObsAt sp (stF F) i

/-- The launched states meet the entry assumption on the contract. -/
theorem stF_abiEntry (F : ObjFacts B name sp.params body) {i : EWIn} (hi : ewC sp i) :
    AbiEntry (ewText body) sp.params i.bases i.bufs i.args (ewCodeBase + F.entryVaddr) (stF F i) :=
  ew_launch_abiEntry F i.bufs i.args hi

/-- The TV3 content of an `EWTV3` instance over the launched states. -/
theorem _root_.RjLLVM.Gen.EWTV3.toAt (h : EWTV3 D dl B name sp F) : TV3At D dl sp (stF F) :=
  ⟨h.1, fun i hi => let ⟨hs, hin, _, ht⟩ := h.2 i.bases i.bufs i.args hi; ⟨hs, hin, ht⟩⟩

end EW

end RjLLVM.Refinement.TV3

namespace RjLLVM.Refinement.TV3.TV3At

open LeanNanoLlvm.AST (Definition DataLayout)
open LeanNanoLlvm.Semantics (MemByte MemoryState Config RegisterValue)
open RjIsa RjIsa.Launch RjIsa.Machine RjIsa.Exec RjIsa.Mem RjIsa.Logic RjIsa.Logic.Cdna5
open RjIsa.Logic.Cdna5.Lift (mstep noExit)
open RjLLVM.Gen RjLLVM.Gen.Source RjLLVM.Refinement RjLLVM.Refinement.TV3
open RjLLVM.LLVM.Add3K (bufOf bufObj)
open RjLLVM.LLVM.Fill (ofBits)

set_option warn.classDefReducibility false
attribute [local instance high] RjLLVM.ISA.fillRegs

set_option hygiene false in
local notation "cfg" => @WaveConfig.gfx1250R RjLLVM.ISA.fillRegs

variable {D : Definition} {dl : DataLayout} {sp : EWSpec} {init : EWIn → Isa.cdna5.State cfg}
  (h : TV3At D dl sp init) (hout : isPtrAt sp.params sp.out = true)
include h hout

/-- **The source behaviour is a singleton.** On every input of the contract, the projected
source allows exactly `done (ewObsAt sp init i)`: every order of the work-items is a `DetPath` to the
end with the output `bufOf (outWords …)`. -/
theorem src_beh_iff {i : EWIn} (hi : ewC sp i) (r : Refinement.Result TV3.Obs) :
    (ewSrcAt D dl sp init).beh i r ↔ r = .done (ewObsAt sp init i) := by
  have hseq := (h.2 i hi).1
  have hpath : ∀ order, order.Perm (List.range 32) →
      ∃ K, DetPath (ewSrcAt D dl sp init).step (ewSrcAt D dl sp init).final
        (i, .between [] (bufOf (outWords sp i.bufs i.args))) K
        (i, .between order (bufOf (i.bufs sp.out))) := fun order hp => by
    obtain ⟨K, hK⟩ := seqRun_detPath hout i (hseq order hp)
    exact ⟨K, detPath_fib (final := fun _ s => srcFinal s) hK⟩
  constructor
  · rintro ⟨s, ⟨order, hp, rfl⟩, hr⟩
    obtain ⟨K, hK⟩ := hpath order hp
    rw [hK.runResult_iff] at hr
    exact hr
  · rintro rfl
    obtain ⟨K, hK⟩ := hpath (List.range 32) (List.Perm.refl _)
    exact ⟨_, ⟨List.range 32, List.Perm.refl _, rfl⟩, (hK.runResult_iff _).2 rfl⟩

/-- **The source is defined** on the contract: one behaviour, a normal completion. -/
theorem src_defined : SourceDefined (ewC sp) (ewSrcAt D dl sp init).beh := fun _ hi =>
  ⟨⟨_, (src_beh_iff h hout hi _).2 rfl⟩, fun r hr => ⟨_, (src_beh_iff h hout hi r).1 hr⟩⟩

/-- **The launched machine halts on a `DetPath`** in every environment of the model, and the
observation of the halt is `ewObsAt sp init i` (`obs_eq`, from the output bytes, the frame and the
input bytes of `EWTV3`). -/
theorem tgt_detPath {i : EWIn} (hi : ewC sp i) {inp : Inputs} (hrel : NoExternalReleases inp) :
    ∃ f n v, DetPath (nextRel (mstep cfg Table.forms5 inp))
        (fun t => ∃ u, mstep cfg Table.forms5 inp t = .halt u) f n (init i) ∧
      mstep cfg Table.forms5 inp f = .halt v ∧
      tgtObs v.cu.mem.vm.mem.get = ewObsAt sp init i := by
  obtain ⟨-, hin, htgt⟩ := h.2 i hi
  obtain ⟨v, hrun, -, hbytes, hframe⟩ := htgt inp hrel
  obtain ⟨f, n, hp, hf⟩ := isa_detPath_halt hrun
  exact ⟨f, n, v, hp, hf, obs_eq hout hi hin hbytes hframe⟩

/-- **The target behaviour is a singleton.** On every input of the contract, every run of the
synchronous target from the launched state, in every environment of the model, completes with
the observation `ewObsAt sp init i`; there is a run. -/
theorem tgt_beh_iff {i : EWIn} (hi : ewC sp i) (r : Refinement.Result TV3.Obs) :
    (ewTgtAt init).beh i r ↔ r = .done (ewObsAt sp init i) := by
  have hpath : ∀ inp, NoExternalReleases inp → ∃ f n,
      DetPath (ewTgtAt init).step (ewTgtAt init).final (inp, f) n (inp, init i) ∧
        (ewTgtAt init).obs (inp, f) = ewObsAt sp init i := fun inp hrel => by
    obtain ⟨f, n, v, hp, hf, he⟩ := tgt_detPath h hout hi hrel
    refine ⟨f, n, detPath_fib (step := fun inp s t => mstep cfg Table.forms5 inp s = .next t)
      (final := fun inp t => ∃ u, mstep cfg Table.forms5 inp t = .halt u) hp, ?_⟩
    show tgtObsOf (inp, f) = _
    simp only [tgtObsOf, hf, he]
  constructor
  · rintro ⟨⟨inp, s⟩, ⟨hrel, hs⟩, hr⟩
    simp only at hs
    subst hs
    obtain ⟨f, n, hp, ho⟩ := hpath inp hrel
    rw [hp.runResult_iff, ho] at hr
    exact hr
  · rintro rfl
    have hrel : NoExternalReleases {} := fun _ => rfl
    obtain ⟨f, n, hp, ho⟩ := hpath {} hrel
    exact ⟨_, ⟨hrel, rfl⟩, (hp.runResult_iff _).2 (by rw [ho])⟩

/-- **`EWTV3.sync_refines_projected`.** The synchronous target refines the projected source over
the common observation, on the inputs of the contract. Both behaviours are the singleton of
`ewObs` (`src_beh_iff`, `tgt_beh_iff`); the inclusion is `singleton_refines_of_eq`. -/
theorem sync_refines_projected : Refines (ewC sp) (ewSrcAt D dl sp init).beh (ewTgtAt init).beh := by
  have hsing : Refines (ewC sp) (Beh.singleton fun i => Refinement.Result.done (ewObsAt sp init i))
      (Beh.singleton fun i => Refinement.Result.done (ewObsAt sp init i)) :=
    singleton_refines_of_eq fun _ _ => rfl
  intro i hi r hr
  exact (src_beh_iff h hout hi r).2 (hsing i hi r ((tgt_beh_iff h hout hi r).1 hr))

/-- **Termination of the target.** In every environment of the model, from the launched state:
no infinite run; no reachable stuck state (no stall, fault, error, model gap, or halt with a
state other than `v`); every maximal run ends, after exactly `n` steps, in the state `f` whose
step is `.halt v`; and the observation of `v` is `ewObsAt sp init i`. -/
theorem tgt_terminates {i : EWIn} (hi : ewC sp i) {inp : Inputs} (hrel : NoExternalReleases inp) :
    ∃ f n v, mstep cfg Table.forms5 inp f = .halt v ∧
      ¬ InfiniteRun (nextRel (mstep cfg Table.forms5 inp)) (init i) ∧
      (∀ u, Reachable (nextRel (mstep cfg Table.forms5 inp)) (init i) u →
        ¬ Stuck (nextRel (mstep cfg Table.forms5 inp)) (haltsTo (mstep cfg Table.forms5 inp) v) u) ∧
      (∀ k u, MaximalRun (nextRel (mstep cfg Table.forms5 inp)) (init i) k u →
        u = f ∧ k = n) ∧
      AllRunsComplete (nextRel (mstep cfg Table.forms5 inp)) (haltsTo (mstep cfg Table.forms5 inp) v)
        (init i) ∧
      tgtObs v.cu.mem.vm.mem.get = ewObsAt sp init i := by
  obtain ⟨-, hin, htgt⟩ := h.2 i hi
  obtain ⟨v, hrun, -, hbytes, hframe⟩ := htgt inp hrel
  obtain ⟨f, n, hp⟩ := isa_detPath_of_reach_halt hrun
  exact ⟨f, n, v, hp.final_f, hp.not_infiniteRun, fun u hu => hp.not_stuck hu,
    fun k u hm => hp.maximalRun_end hm, hp.allRunsComplete, obs_eq hout hi hin hbytes hframe⟩

/-- **Termination of the source.** From every initial state (every order of the work-items),
every run of the projected source is finite, no reachable state is stuck (no UB, no error, no
other return value, no other memory), and every run ends in the end of the order with the
output `bufOf (outWords …)`. Each work-item's call is a `DetPath` of `llvmRel`
(`llvm_detPath_of_detHalts`). -/
theorem src_terminates {i : EWIn} (hi : ewC sp i) {s : EWIn × SrcSt}
    (hs : (ewSrcAt D dl sp init).init i s) :
    ¬ InfiniteRun (ewSrcAt D dl sp init).step s ∧
    (∀ u, Reachable (ewSrcAt D dl sp init).step s u → ¬ Stuck (ewSrcAt D dl sp init).step
      (ewSrcAt D dl sp init).final u) ∧
    AllRunsComplete (ewSrcAt D dl sp init).step (ewSrcAt D dl sp init).final s ∧
    (∀ u, Reachable (ewSrcAt D dl sp init).step s u → (ewSrcAt D dl sp init).final u →
      u = (i, .between [] (bufOf (outWords sp i.bufs i.args)))) := by
  obtain ⟨order, hp, rfl⟩ := hs
  obtain ⟨K, hK⟩ := seqRun_detPath hout i ((h.2 i hi).1 order hp)
  have hK' := detPath_fib (final := fun _ s => srcFinal s) hK
  exact ⟨hK'.not_infiniteRun, fun u hu => hK'.not_stuck hu, hK'.allRunsComplete,
    fun u hu hf => hK'.reachable_final_eq hu hf⟩

/-- **`Strict` against the projected source**: source defined, target non-empty, all target runs
complete, refinement; on the contract of `EWTV3`. -/
theorem strict_projected :
    Strict (ewContract sp.params h.1) (ewSrcAt D dl sp init).beh (ewTgtAt init) := by
  refine Strict.of_detPath (src_defined h hout) (fun i _ => ⟨({}, init i),
    fun _ => rfl, rfl⟩) ?_
  rintro i hi ⟨inp, s⟩ ⟨hrel, hs⟩
  simp only at hs
  subst hs
  obtain ⟨f, n, v, hp, hf, he⟩ := tgt_detPath h hout hi hrel
  refine ⟨(inp, f), n, detPath_fib (step := fun inp s t => mstep cfg Table.forms5 inp s = .next t)
    (final := fun inp t => ∃ u, mstep cfg Table.forms5 inp t = .halt u) hp, ?_⟩
  rw [src_beh_iff h hout hi]
  show Refinement.Result.done (tgtObsOf (inp, f)) = _
  simp only [tgtObsOf, hf, he]

/-- **`Strict` against the full source module**, from the hypothesis bundle of PR 03. -/
theorem strict_full {Full : Beh EWIn (Refinement.Result TV3.Obs)}
    (hF : SourceFidelity (ewC sp) (ewSrcAt D dl sp init).beh Full) :
    Strict (ewContract sp.params h.1) Full (ewTgtAt init) :=
  (strict_projected h hout).toFull hF

end RjLLVM.Refinement.TV3.TV3At

namespace RjLLVM.Gen.EWTV3

open LeanNanoLlvm.AST (Definition DataLayout)
open RjIsa RjIsa.Launch RjIsa.Machine RjIsa.Exec RjIsa.Mem RjIsa.Logic RjIsa.Logic.Cdna5
open RjIsa.Logic.Cdna5.Lift (mstep noExit)
open RjLLVM.Gen RjLLVM.Gen.Source RjLLVM.Refinement RjLLVM.Refinement.TV3
open RjLLVM.LLVM.Add3K (bufOf)

set_option warn.classDefReducibility false
attribute [local instance high] RjLLVM.ISA.fillRegs

set_option hygiene false in
local notation "cfg" => @WaveConfig.gfx1250R RjLLVM.ISA.fillRegs

/-! The theorems of `TV3At` at the launched states of an `EWTV3` instance. -/

variable {D : Definition} {dl : DataLayout} {B : ByteArray} {name : String} {sp : EWSpec}
  {body : Array (BitVec 32)} {F : ObjFacts B name sp.params body}
  (h : EWTV3 D dl B name sp F) (hout : isPtrAt sp.params sp.out = true)
include h hout

theorem src_beh_iff {i : EWIn} (hi : ewC sp i) (r : Refinement.Result TV3.Obs) :
    (ewSrc D dl sp F).beh i r ↔ r = .done (ewObs sp F i) :=
  h.toAt.src_beh_iff hout hi r

theorem src_defined : SourceDefined (ewC sp) (ewSrc D dl sp F).beh :=
  h.toAt.src_defined hout

theorem tgt_detPath {i : EWIn} (hi : ewC sp i) {inp : Inputs} (hrel : NoExternalReleases inp) :
    ∃ f n v, DetPath (nextRel (mstep cfg Table.forms5 inp))
        (fun t => ∃ u, mstep cfg Table.forms5 inp t = .halt u) f n (stR F i.bases i.bufs i.args) ∧
      mstep cfg Table.forms5 inp f = .halt v ∧
      tgtObs v.cu.mem.vm.mem.get = ewObs sp F i :=
  h.toAt.tgt_detPath hout hi hrel

theorem tgt_beh_iff {i : EWIn} (hi : ewC sp i) (r : Refinement.Result TV3.Obs) :
    (ewTgt F).beh i r ↔ r = .done (ewObs sp F i) :=
  h.toAt.tgt_beh_iff hout hi r

theorem sync_refines_projected : Refines (ewC sp) (ewSrc D dl sp F).beh (ewTgt F).beh :=
  h.toAt.sync_refines_projected hout

theorem tgt_terminates {i : EWIn} (hi : ewC sp i) {inp : Inputs} (hrel : NoExternalReleases inp) :
    ∃ f n v, mstep cfg Table.forms5 inp f = .halt v ∧
      ¬ InfiniteRun (nextRel (mstep cfg Table.forms5 inp)) (stR F i.bases i.bufs i.args) ∧
      (∀ u, Reachable (nextRel (mstep cfg Table.forms5 inp)) (stR F i.bases i.bufs i.args) u →
        ¬ Stuck (nextRel (mstep cfg Table.forms5 inp)) (haltsTo (mstep cfg Table.forms5 inp) v) u) ∧
      (∀ k u, MaximalRun (nextRel (mstep cfg Table.forms5 inp)) (stR F i.bases i.bufs i.args) k u →
        u = f ∧ k = n) ∧
      AllRunsComplete (nextRel (mstep cfg Table.forms5 inp)) (haltsTo (mstep cfg Table.forms5 inp) v)
        (stR F i.bases i.bufs i.args) ∧
      tgtObs v.cu.mem.vm.mem.get = ewObs sp F i :=
  h.toAt.tgt_terminates hout hi hrel

theorem src_terminates {i : EWIn} (hi : ewC sp i) {s : EWIn × SrcSt}
    (hs : (ewSrc D dl sp F).init i s) :
    ¬ InfiniteRun (ewSrc D dl sp F).step s ∧
    (∀ u, Reachable (ewSrc D dl sp F).step s u → ¬ Stuck (ewSrc D dl sp F).step
      (ewSrc D dl sp F).final u) ∧
    AllRunsComplete (ewSrc D dl sp F).step (ewSrc D dl sp F).final s ∧
    (∀ u, Reachable (ewSrc D dl sp F).step s u → (ewSrc D dl sp F).final u →
      u = (i, .between [] (bufOf (outWords sp i.bufs i.args)))) :=
  h.toAt.src_terminates hout hi hs

theorem strict_projected :
    Strict (ewContract sp.params h.1) (ewSrc D dl sp F).beh (ewTgt F) :=
  h.toAt.strict_projected hout

theorem strict_full {Full : Beh EWIn (Refinement.Result TV3.Obs)}
    (hF : SourceFidelity (ewC sp) (ewSrc D dl sp F).beh Full) :
    Strict (ewContract sp.params h.1) Full (ewTgt F) :=
  h.toAt.strict_full hout hF

end RjLLVM.Gen.EWTV3
