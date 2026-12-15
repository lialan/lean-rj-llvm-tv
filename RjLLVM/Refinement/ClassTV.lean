-- SPDX-License-Identifier: MIT
import RjLLVM.Refinement.FullModule
import RjLLVM.Refinement.CheckedSync
import RjLLVM.Refinement.TgtLog
import RjLLVM.Refinement.StrictTV3

/-!
# The kernel classes over one contract and one output

The straight-line results (`TV3At`, `EWCheckedSyncAt`, `ewFullAt_fidelity`, `AsmSync`) are about
the contract `ewC sp` and the output words `outWords sp` of an elementwise specification. This
module states and proves them for any kernel class that has:

* a contract `C : EWIn → Prop` inside `ewC sp` (the class with definedness obligations adds
  `OblsHold obls`, a precondition on the inputs);
* output words `ow : EWIn → Fin 32 → BitVec 32` (the control-flow class: `cfOutWords`);
* a source theorem: the projected run (`SeqRun`) and the full-module run (`SeqRunE`) of the 32
  work-items in any order end with `out = bufOf (ow i)`, for every input of `C`;
* a body theorem of the form `KernelV` (the conclusion of `EWKernel` and of `CFKernel`, with the
  stored value of lane `l` given by a function `val` of the lane's environment) and a join: `val`
  in the lane's environment is word `l` of `ow i`.

The proofs are the proofs of the straight-line class with `ow` for `outWords sp` and `C` for
`ewC sp`; the straight-line theorems are the instance `C = ewC sp`, `ow i = outWords sp i.bufs
i.args`.

* `KernelV`, `entry_haltV`, `tv3AtW_of`: from the entry assumption to the halt, and the TV3
  content `TV3AtW` over a family of entry states.
* `TV3AtW.strict_projected`, `TV3AtW.strict_full`, `TV3AtW.tgt_terminates`,
  `TV3AtW.src_terminates`: `Strict` and termination.
* `fullAtW_fidelity`: the `SourceFidelity` of the full module `ewFullAt` from the full-module
  source theorem.
* `ClassSyncAt`: the level-1 content of a class (refinement against a source behaviour,
  termination, the environment model, the permitted access log).
-/

set_option maxRecDepth 100000

namespace RjLLVM.Gen

open RjIsa RjIsa.Launch RjIsa.Machine RjIsa.Exec RjIsa.Mem RjIsa.Logic RjIsa.Logic.Cdna5
open RjIsa.Logic.Examples.Cdna5 (Ready execOf)
open RjIsa.Logic.Cdna5.MemLift (MInv AccessOk Bytes wordOf)
open RjLLVM.ISA
open RjIsa.Logic.Cdna5.Lift
open RjLLVM.Fill (dwordByte kernAddr)
open RjLLVM.Gen.Target (argPtr tgtEnv ewBodyBase ewEndBase EWKernel TgtResult VSharpOk)
open RjLLVM.LLVM.Add3K (bufOf)
open RjLLVM.LLVM.Fill (ofBits)

attribute [local instance high] RjLLVM.ISA.fillRegs
set_option warn.classDefReducibility false

set_option hygiene false in
local notation "cfg" => @WaveConfig.gfx1250R RjLLVM.ISA.fillRegs

/-- **The form of a body theorem** (the conclusion of `EWKernel` and of
`RjLLVM.Gen.CFG.Target.CFKernel`): from every entry state of the body that meets the run
invariant, the machine halts, the output bytes of lane `l` are `val` in the lane's environment,
and every other byte is kept. The body reads `kargRead` kernarg bytes, the buffers `loads`, and
writes the buffer `out`. The entry state has the full wave32 EXEC and the V# of each buffer
resource parameter of the contract's shape (`VSharpOk`). -/
def KernelV (ps : List Param) (body : Array (BitVec 32)) (kargRead : Nat) (loads : List Nat)
    (out : Nat) (val : Env → BitVec 32) : Prop :=
  ∀ {inp : Inputs}, (∀ k, inp.releases k = []) →
  ∀ {b : BitVec 64} {w0 : WaitCounters} {L : Layout} {st : Isa.cdna5.State cfg}
    {s : WaveState cfg} {M : Bytes} (_Pr _Pb _Pe : Isa.cdna5.State cfg → Prop),
    MInv inp b RjLLVM.Fill.prologueCode w0 L st s M → s.pc = b →
    Loaded (ewBodyBase b) body st → Loaded (ewEndBase b body) RjLLVM.Fill.endCode st →
    w0.empty = true →
    (∀ l < 32, s.readCell (.vgpr 0 l) = BitVec.ofNat 32 l) →
    (∀ l < 32, (execOf s).getLsbD l = true) →
    AccessOk L ⟨.read, kernAddr s, kargRead⟩ →
    (∀ k ∈ loads, AccessOk L ⟨.read, argPtr ps M s k, 128⟩) →
    AccessOk L ⟨.write, argPtr ps M s out, 128⟩ →
    execOf s = 0xFFFFFFFF#64 → VSharpOk ps M s →
    ∃ v, Reach (mstep cfg Table.forms5 inp) noExit st (.halt v) ∧
      (∀ o, Reach (mstep cfg Table.forms5 inp) noExit st o → o.Done → o = .halt v) ∧
      (∀ l < 32, ∀ j < 4,
        v.cu.mem.vm.mem.get ((argPtr ps M s out).toNat + 4 * l + j) =
          dwordByte (val (tgtEnv ps M s l)) j) ∧
      (∀ x, x < (argPtr ps M s out).toNat ∨ (argPtr ps M s out).toNat + 128 ≤ x →
        v.cu.mem.vm.mem.get x = M x)

/-- The straight-line body theorem has the form `KernelV`. -/
theorem EWKernel.toV {ps : List Param} {body : Array (BitVec 32)} {r : TgtResult}
    (hk : EWKernel ps body r) : KernelV ps body r.kargRead r.loads r.out (fun ρ => r.expr.eval ρ) :=
  hk

section Entry
variable {code body : Array (BitVec 32)} {ps : List Param} {bases : Nat → Nat}
  {bufs : Nat → Fin 32 → BitVec 32} {args : Nat → BitVec 32} {b : Nat}
  {st : Isa.cdna5.State cfg}

set_option maxHeartbeats 1000000 in
/-- **From the entry to the halt** (`ew_entry_halt` for a body theorem of the form `KernelV`). -/
theorem entry_haltV (hc : EWLaunchContract ps bases)
    (hE : AbiEntry (ewText body) ps bases bufs args b st) {kr : Nat} {loads : List Nat}
    {out : Nat} {val : RjLLVM.Gen.Env → BitVec 32}
    (hk : KernelV ps body kr loads out val) (hkr : kr ≤ 4096)
    (hloads : ∀ k ∈ loads, isPtrAt ps k = true) (hout : isPtrAt ps out = true)
    {inp : Inputs} (hrel : ∀ k, inp.releases k = []) :
    ∃ v, Reach (mstep cfg Table.forms5 inp) noExit st (.halt v) ∧
      (∀ o, Reach (mstep cfg Table.forms5 inp) noExit st o → o.Done → o = .halt v) ∧
      (∀ l < 32, ∀ j < 4, v.cu.mem.vm.mem.get (bases out + 4 * l + j) =
        dwordByte (val (tgtEnv ps st.cu.mem.vm.mem.get (s0E st inp) l)) j) ∧
      (∀ x, x < bases out ∨ bases out + 128 ≤ x →
        v.cu.mem.vm.mem.get x = st.cu.mem.vm.mem.get x) := by
  have hacc : ∀ {k}, isPtrAt ps k = true → ∀ kind, (kind = .read ∨ kind = .write) →
      AccessOk st.cu.mem.vm.layout ⟨kind, argPtr ps st.cu.mem.vm.mem.get (s0E st inp) k, 128⟩ :=
    fun hk kind hkind => by
      rw [s0E_argPtr hc hE inp hk]
      exact abiEntry_bufAcc hc hE hk kind hkind
  obtain ⟨v, hrun, huniq, hbytes, hframe⟩ := hk hrel (fun _ => True) (fun _ => True)
    (fun _ => True) (abiEntry_minv hE inp) hE.pc (abiEntry_body hE) (abiEntry_end hE) (by decide)
    (fun l hl => by rw [s0E_readCell]; exact hE.v0 l hl)
    (fun l hl => by rw [s0E_exec hE]; revert l; decide)
    (abiEntry_kargAcc hE inp hkr)
    (fun k hk => hacc (hloads k hk) .read (.inl rfl))
    (hacc hout .write (.inr rfl)) (s0E_exec hE inp) (s0E_vsharp hc hE inp)
  have hf := hc.fits out hout
  have hP := s0E_argPtr hc hE inp hout
  refine ⟨v, hrun, huniq, fun l hl j hj => ?_, fun x hx => ?_⟩
  · have := hbytes l hl j hj
    rw [hP, toNat_ofNat_of_fits hf] at this
    exact this
  · exact hframe x (by rw [hP, toNat_ofNat_of_fits hf]; exact hx)

end Entry

end RjLLVM.Gen

namespace RjLLVM.Refinement.TV3

open LeanNanoLlvm.AST (Definition DataLayout)
open LeanNanoLlvm.Semantics (MemByte MemoryState Config RegisterValue)
open RjIsa RjIsa.Launch RjIsa.Machine RjIsa.Exec RjIsa.Mem RjIsa.Logic RjIsa.Logic.Cdna5
open RjIsa.Logic.Cdna5.Lift (mstep noExit)
open RjLLVM.Gen RjLLVM.Gen.Source
open RjLLVM.Gen.Target (tgtEnv)
open RjLLVM.LLVM.Add3K (bufOf bufObj)
open RjLLVM.LLVM.Fill (ofBits)

set_option warn.classDefReducibility false
attribute [local instance high] RjLLVM.ISA.fillRegs

set_option hygiene false in
local notation "cfg" => @WaveConfig.gfx1250R RjLLVM.ISA.fillRegs

/-! ## The content over a contract and an output -/

/-- The output words of a kernel class on each input. -/
abbrev OutW := EWIn → Fin 32 → BitVec 32

/-- The contract `C` with its witness. -/
def contractOf (C : EWIn → Prop) (h : ∃ i, C i) : Contract EWIn := ⟨C, h⟩

/-- The observation the source allows on input `i` (`ewObsAt` with the output words `ow i`). -/
def ewObsAtW (sp : EWSpec) (ow : OutW) (init : EWIn → Isa.cdna5.State cfg) (i : EWIn) : Obs :=
  srcObs sp.params i.bases (init i).cu.mem.vm.mem.get (memD sp i.ptrs i.bufs (bufOf (ow i)))

/-- **The TV3 content over the contract `C` and the output `ow`** (`TV3At` with `C` for `ewC sp`
and `ow i` for `outWords sp i.bufs i.args`): `C` is inside the launch contract; on every input of
`C` the source runs to `bufOf (ow i)`, the source buffers are the bytes of `init i`, and the
machine from `init i` halts with the output bytes `bufOf (ow i)` and keeps every other byte. -/
def TV3AtW (D : Definition) (dl : DataLayout) (sp : EWSpec) (C : EWIn → Prop) (ow : OutW)
    (init : EWIn → Isa.cdna5.State cfg) : Prop :=
  (∀ i, C i → ewC sp i) ∧
  ∀ i : EWIn, C i →
    (∀ order : List Nat, order.Perm (List.range 32) →
      SeqRun D dl sp i.ptrs i.bufs i.args order (bufOf (i.bufs sp.out)) (bufOf (ow i))) ∧
    (∀ k, isPtrAt sp.params k = true → ∀ n < 128,
      (bufOf (i.bufs k))[n]? = some (ofBits ((init i).cu.mem.vm.mem.get (i.bases k + n)))) ∧
    ∀ inp : Inputs, (∀ k, inp.releases k = []) →
      ∃ v, Reach (mstep cfg Table.forms5 inp) noExit (init i) (.halt v) ∧
        (∀ o, Reach (mstep cfg Table.forms5 inp) noExit (init i) o → o.Done → o = .halt v) ∧
        (∀ n < 128, (bufOf (ow i))[n]? =
          some (ofBits (v.cu.mem.vm.mem.get (i.bases sp.out + n)))) ∧
        (∀ x, x < i.bases sp.out ∨ i.bases sp.out + 128 ≤ x →
          v.cu.mem.vm.mem.get x = (init i).cu.mem.vm.mem.get x)

/-- **`TV3AtW` from the per-kernel facts** (`ew_tv3_entry` for a class): the contract inside the
launch contract, the source run, a body theorem of the form `KernelV`, its output, bounds, and the
join: `val` in an environment that agrees with work-item `l`'s environment on the parameters is
word `l` of the output. -/
theorem tv3AtW_of {D : Definition} {dl : DataLayout} {sp : EWSpec} {C : EWIn → Prop} {ow : OutW}
    {body : Array (BitVec 32)} {kr : Nat} {loads : List Nat} {out : Nat} {val : RjLLVM.Gen.Env → BitVec 32}
    {eb : EWIn → Nat} {init : EWIn → Isa.cdna5.State cfg}
    (hC : ∀ i, C i → ewC sp i)
    (hseq : ∀ i, C i → ∀ order : List Nat, order.Perm (List.range 32) →
      SeqRun D dl sp i.ptrs i.bufs i.args order (bufOf (i.bufs sp.out)) (bufOf (ow i)))
    (hk : KernelV sp.params body kr loads out val) (hout : out = sp.out)
    (hptr : isPtrAt sp.params sp.out = true) (hkr : kr ≤ 4096)
    (hloads : ∀ k ∈ loads, isPtrAt sp.params k = true)
    (hval : ∀ i, C i → ∀ (l : Fin 32) (ρ : RjLLVM.Gen.Env),
      (∀ k, isPtrAt sp.params k = true → ρ.buf k = i.bufs k l) →
      (∀ j, isI32At sp.params j = true → ρ.arg j = i.args j) →
      ρ.lane = BitVec.ofNat 32 l.val →
      (∀ k, isRsrcAt sp.params k = true → ∀ j (hj : j < 32), ρ.bword k j = i.bufs k ⟨j, hj⟩) →
      val ρ = ow i l)
    (hE : ∀ i, C i → AbiEntry (ewText body) sp.params i.bases i.bufs i.args (eb i) (init i)) :
    TV3AtW D dl sp C ow init := by
  refine ⟨hC, fun i hi => ⟨hseq i hi, fun k hk n hn => ?_, fun inp hrel => ?_⟩⟩
  · have hE' := hE i hi
    rw [bufOf_get _ hn, hE'.buf k hk n hn]
  have hc := hC i hi
  have hE' := hE i hi
  obtain ⟨v, hrun, huniq, hbytes, hframe⟩ :=
    entry_haltV hc hE' hk hkr hloads (hout ▸ hptr) hrel
  rw [hout] at hbytes hframe
  refine ⟨v, hrun, huniq, fun n hn => ?_, hframe⟩
  have hl : n / 4 < 32 := by omega
  have := hbytes (n / 4) hl (n % 4) (by omega)
  rw [show i.bases sp.out + 4 * (n / 4) + n % 4 = i.bases sp.out + n by omega] at this
  rw [this, bufOf_get _ hn]
  congr 2
  show BitVec.ofNat 8 _ = BitVec.ofNat 8 _
  congr 2
  rw [hval i hi ⟨n / 4, hl⟩ _ (fun k hk => s0E_buf hc hE' inp hk ⟨n / 4, hl⟩)
    (fun j hj => s0E_arg hE' inp hj _) rfl
    (fun k hk j hj => s0E_bword hc hE' inp (isPtrAt_of_isRsrcAt hk) hj _)]

end RjLLVM.Refinement.TV3

namespace RjLLVM.Refinement.TV3.TV3AtW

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

variable {D : Definition} {dl : DataLayout} {sp : EWSpec} {C : EWIn → Prop} {ow : OutW}
  {init : EWIn → Isa.cdna5.State cfg}
  (h : TV3AtW D dl sp C ow init) (hout : isPtrAt sp.params sp.out = true)
include h hout

/-- **The source behaviour is a singleton** on the contract (`TV3At.src_beh_iff`). -/
theorem src_beh_iff {i : EWIn} (hi : C i) (r : Refinement.Result TV3.Obs) :
    (ewSrcAt D dl sp init).beh i r ↔ r = .done (ewObsAtW sp ow init i) := by
  have hseq := (h.2 i hi).1
  have hpath : ∀ order, order.Perm (List.range 32) →
      ∃ K, DetPath (ewSrcAt D dl sp init).step (ewSrcAt D dl sp init).final
        (i, .between [] (bufOf (ow i))) K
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

/-- **The source is defined** on the contract. -/
theorem src_defined : SourceDefined C (ewSrcAt D dl sp init).beh := fun _ hi =>
  ⟨⟨_, (src_beh_iff h hout hi _).2 rfl⟩, fun r hr => ⟨_, (src_beh_iff h hout hi r).1 hr⟩⟩

/-- **The machine halts on a `DetPath`** with the observation `ewObsAtW sp ow init i`. -/
theorem tgt_detPath {i : EWIn} (hi : C i) {inp : Inputs} (hrel : NoExternalReleases inp) :
    ∃ f n v, DetPath (nextRel (mstep cfg Table.forms5 inp))
        (fun t => ∃ u, mstep cfg Table.forms5 inp t = .halt u) f n (init i) ∧
      mstep cfg Table.forms5 inp f = .halt v ∧
      tgtObs v.cu.mem.vm.mem.get = ewObsAtW sp ow init i := by
  obtain ⟨-, hin, htgt⟩ := h.2 i hi
  obtain ⟨v, hrun, -, hbytes, hframe⟩ := htgt inp hrel
  obtain ⟨f, n, hp, hf⟩ := isa_detPath_halt hrun
  exact ⟨f, n, v, hp, hf, obs_eq hout (h.1 i hi) hin hbytes hframe⟩

/-- **The target behaviour is a singleton** on the contract. -/
theorem tgt_beh_iff {i : EWIn} (hi : C i) (r : Refinement.Result TV3.Obs) :
    (ewTgtAt init).beh i r ↔ r = .done (ewObsAtW sp ow init i) := by
  have hpath : ∀ inp, NoExternalReleases inp → ∃ f n,
      DetPath (ewTgtAt init).step (ewTgtAt init).final (inp, f) n (inp, init i) ∧
        (ewTgtAt init).obs (inp, f) = ewObsAtW sp ow init i := fun inp hrel => by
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

/-- **Refinement against the projected source** over the common observation, on the
contract. -/
theorem sync_refines_projected : Refines C (ewSrcAt D dl sp init).beh (ewTgtAt init).beh := by
  intro i hi r hr
  exact (src_beh_iff h hout hi r).2 ((tgt_beh_iff h hout hi r).1 hr)

/-- **Termination of the target** (`TV3At.tgt_terminates`). -/
theorem tgt_terminates {i : EWIn} (hi : C i) {inp : Inputs} (hrel : NoExternalReleases inp) :
    ∃ f n v, mstep cfg Table.forms5 inp f = .halt v ∧
      ¬ InfiniteRun (nextRel (mstep cfg Table.forms5 inp)) (init i) ∧
      (∀ u, Reachable (nextRel (mstep cfg Table.forms5 inp)) (init i) u →
        ¬ Stuck (nextRel (mstep cfg Table.forms5 inp)) (haltsTo (mstep cfg Table.forms5 inp) v) u) ∧
      (∀ k u, MaximalRun (nextRel (mstep cfg Table.forms5 inp)) (init i) k u →
        u = f ∧ k = n) ∧
      AllRunsComplete (nextRel (mstep cfg Table.forms5 inp)) (haltsTo (mstep cfg Table.forms5 inp) v)
        (init i) ∧
      tgtObs v.cu.mem.vm.mem.get = ewObsAtW sp ow init i := by
  obtain ⟨-, hin, htgt⟩ := h.2 i hi
  obtain ⟨v, hrun, -, hbytes, hframe⟩ := htgt inp hrel
  obtain ⟨f, n, hp⟩ := isa_detPath_of_reach_halt hrun
  exact ⟨f, n, v, hp.final_f, hp.not_infiniteRun, fun u hu => hp.not_stuck hu,
    fun k u hm => hp.maximalRun_end hm, hp.allRunsComplete, obs_eq hout (h.1 i hi) hin hbytes hframe⟩

/-- **Termination of the source** (`TV3At.src_terminates`). -/
theorem src_terminates {i : EWIn} (hi : C i) {s : EWIn × SrcSt}
    (hs : (ewSrcAt D dl sp init).init i s) :
    ¬ InfiniteRun (ewSrcAt D dl sp init).step s ∧
    (∀ u, Reachable (ewSrcAt D dl sp init).step s u → ¬ Stuck (ewSrcAt D dl sp init).step
      (ewSrcAt D dl sp init).final u) ∧
    AllRunsComplete (ewSrcAt D dl sp init).step (ewSrcAt D dl sp init).final s ∧
    (∀ u, Reachable (ewSrcAt D dl sp init).step s u → (ewSrcAt D dl sp init).final u →
      u = (i, .between [] (bufOf (ow i)))) := by
  obtain ⟨order, hp, rfl⟩ := hs
  obtain ⟨K, hK⟩ := seqRun_detPath hout i ((h.2 i hi).1 order hp)
  have hK' := detPath_fib (final := fun _ s => srcFinal s) hK
  exact ⟨hK'.not_infiniteRun, fun u hu => hK'.not_stuck hu, hK'.allRunsComplete,
    fun u hu hf => hK'.reachable_final_eq hu hf⟩

/-- **`Strict` against the projected source** on the contract `C`. -/
theorem strict_projected (hsat : ∃ i, C i) :
    Strict (contractOf C hsat) (ewSrcAt D dl sp init).beh (ewTgtAt init) := by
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

/-- **`Strict` against any source `Full`** with `SourceFidelity` on the contract. -/
theorem strict_full (hsat : ∃ i, C i) {Full : Beh EWIn (Refinement.Result TV3.Obs)}
    (hF : SourceFidelity C (ewSrcAt D dl sp init).beh Full) :
    Strict (contractOf C hsat) Full (ewTgtAt init) :=
  (strict_projected h hout hsat).toFull hF

end RjLLVM.Refinement.TV3.TV3AtW

namespace RjLLVM.Refinement.TV3

open LeanNanoLlvm LeanNanoLlvm.AST LeanNanoLlvm.Semantics
open RjLLVM.Gen RjLLVM.Gen.Source
open RjLLVM.LLVM.Projection
open RjLLVM.LLVM.Add3K (bufOf bufObj)
open RjLLVM.LLVM.Fill (ofBits)
open RjLLVM.CheckedModule (envOk)
open RjIsa RjIsa.Machine

set_option warn.classDefReducibility false
attribute [local instance high] RjLLVM.ISA.fillRegs

set_option hygiene false in
local notation "cfg" => @WaveConfig.gfx1250R RjLLVM.ISA.fillRegs

/-! ## The full module of a class -/

section Full

variable {fns : AssocMap FunctionId Definition} {decls : AssocMap FunctionId Declaration}
  {D : Definition} {dl : DataLayout} {sp : EWSpec} {C : EWIn → Prop} {ow : OutW}
  {Lf : (bases : Nat → BitVec 64) → Layout sp bases} {init : EWIn → Isa.cdna5.State cfg}

/-- **The full module's behaviour is a singleton** on the contract, from the full-module source
theorem (`ewFullAt_beh_iff` of a class). -/
theorem fullAtW_beh_iff (hout : isPtrAt sp.params sp.out = true)
    (hseqE : ∀ i, C i → ∀ order : List Nat, order.Perm (List.range 32) →
      SeqRunE fns decls D dl (Lf i.ptrs) i.bufs i.args order (bufOf (i.bufs sp.out))
        (bufOf (ow i)))
    {i : EWIn} (hi : C i) (r : Result Obs) :
    ewFullAt fns decls D dl sp init Lf i r ↔ r = .done (ewObsAtW sp ow init i) := by
  have hobs : fullObsOf sp Lf (fun i => (init i).cu.mem.vm.mem.get)
      (i, .between [] (bufOf (ow i))) = ewObsAtW sp ow init i :=
    srcObsL_memL _ _ _ _ _
  have hpath : ∀ order, order.Perm (List.range 32) →
      ∃ K, DetPath (fullSys fns decls D dl sp Lf (fun i => (init i).cu.mem.vm.mem.get)).step
        (fullSys fns decls D dl sp Lf (fun i => (init i).cu.mem.vm.mem.get)).final
        (i, .between [] (bufOf (ow i))) K
        (i, .between order (bufOf (i.bufs sp.out))) := fun order hp => by
    obtain ⟨K, hK⟩ := seqRunE_detPath hout i (hseqE i hi order hp)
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

/-- **The projected source's behaviour is a singleton** on the contract, from the projected
source theorem (`ewSrcAt_beh_iff` of a class). -/
theorem srcAtW_beh_iff (hout : isPtrAt sp.params sp.out = true)
    (hseq : ∀ i, C i → ∀ order : List Nat, order.Perm (List.range 32) →
      SeqRun D dl sp i.ptrs i.bufs i.args order (bufOf (i.bufs sp.out)) (bufOf (ow i)))
    {i : EWIn} (hi : C i) (r : Result Obs) :
    (ewSrcAt D dl sp init).beh i r ↔ r = .done (ewObsAtW sp ow init i) := by
  have hpath : ∀ order, order.Perm (List.range 32) →
      ∃ K, DetPath (ewSrcAt D dl sp init).step (ewSrcAt D dl sp init).final
        (i, .between [] (bufOf (ow i))) K
        (i, .between order (bufOf (i.bufs sp.out))) := fun order hp => by
    obtain ⟨K, hK⟩ := seqRun_detPath hout i (hseq i hi order hp)
    exact ⟨K, detPath_fib (final := fun _ s => srcFinal s) hK⟩
  constructor
  · rintro ⟨s, ⟨order, hp, rfl⟩, hr⟩
    obtain ⟨K, hK⟩ := hpath order hp
    rw [hK.runResult_iff] at hr
    exact hr
  · rintro rfl
    obtain ⟨K, hK⟩ := hpath (List.range 32) (List.Perm.refl _)
    exact ⟨_, ⟨List.range 32, List.Perm.refl _, rfl⟩, (hK.runResult_iff _).2 rfl⟩

/-- **Source fidelity of the full module of a class** (`ewFullAt_fidelity` of a class): the
projected source and the full module have the same behaviour on the contract, and the full
module is defined there. -/
theorem fullAtW_fidelity (hout : isPtrAt sp.params sp.out = true)
    (hseq : ∀ i, C i → ∀ order : List Nat, order.Perm (List.range 32) →
      SeqRun D dl sp i.ptrs i.bufs i.args order (bufOf (i.bufs sp.out)) (bufOf (ow i)))
    (hseqE : ∀ i, C i → ∀ order : List Nat, order.Perm (List.range 32) →
      SeqRunE fns decls D dl (Lf i.ptrs) i.bufs i.args order (bufOf (i.bufs sp.out))
        (bufOf (ow i))) :
    SourceFidelity C (ewSrcAt D dl sp init).beh (ewFullAt fns decls D dl sp init Lf) where
  projection_refines_full _ hi r hr :=
    (fullAtW_beh_iff hout hseqE hi r).2 ((srcAtW_beh_iff hout hseq hi r).1 hr)
  full_source_defined _ hi :=
    ⟨⟨_, (fullAtW_beh_iff hout hseqE hi _).2 rfl⟩,
      fun r hr => ⟨_, (fullAtW_beh_iff hout hseqE hi r).1 hr⟩⟩

end Full

end RjLLVM.Refinement.TV3
