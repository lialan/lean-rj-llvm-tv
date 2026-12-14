-- SPDX-License-Identifier: MIT
import RjLLVM.Gen.Launch
import RjLLVM.Gen.Target
import RjLLVM.Gen.Source
import RjLLVM.Gen.Ring
import RjLLVM.ISA.LoadedBytes

/-!
# The TV3 theorem of the elementwise kernels

`ew_tv3` is the kernel certificate (plan §6) of every elementwise kernel that the three
analyses accept. Its premises are the per-kernel checks that a deterministic generator
(`rjtv prove`) writes and the kernel decides by evaluation:

* `hsrc : srcAnalyze D dl = some sp`: the LLVM function computes `sp.expr` (`ew_kernel_source`);
* `F : ObjFacts B name sp.params body`: the parse of the code object (`ew_launch`);
* `hk : EWKernel sp.params body r`: the machine body computes `r.expr` (`ew_kernel`, from
  `tgtAnalyze sp.params body = some r` and the per-instruction facts);
* `hjoin : rnormE sp.expr = rnormE r.expr`, `hout : r.out = sp.out`, and three bounds.

The statement (`EWTV3`), for the source `D` (with DataLayout `dl`) and the code object `B`:

1. **Contract satisfiable**: some pointer bases meet `EWLaunchContract`.
2. For every `bases` that meet it, all buffer words `bufs` and all scalars `args`:
   * **Source**: every order of the 32 work-items runs to the end, each work-item with exactly
     one behaviour, and `out` ends as `bufOf (outWords sp bufs args)`;
   * **Inputs related**: byte `n < 128` of each source buffer stands for byte `n` of the
     machine's buffer in the launched state (`ofBits`); the scalars are the same `args`;
   * **Launch**: `launch (ewInputs B name sp.params bases bufs args)` succeeds;
   * **Target**: the launched machine reaches a halt `v`, and every finished run reaches it;
   * **Observation**: byte `n < 128` of `out` in `v` stands for byte `n` of the source's final
     `out`, and every byte outside `out` is the launched state's byte.

The join is by values, not by syntax: the machine's expression `r.expr` and the source's
`sp.expr` have the same ring normal form, so the same value in every environment
(`eval_eq_of_rnormE_eq`); the machine's environment of lane `l` (`tgtEnv` of the launched wave
and memory) agrees with the source's (`laneEnv bufs args l`) on every leaf a well-formed
expression reads (`LExpr.eval_congr`).
-/

set_option maxRecDepth 100000

namespace RjLLVM.Gen

open RjIsa RjIsa.Launch RjIsa.Machine RjIsa.Exec RjIsa.Mem RjIsa.Logic RjIsa.Logic.Cdna5
open RjIsa.Logic.Examples.Cdna5 (Ready execOf)
open RjIsa.Logic.Cdna5.MemLift (MInv AccessOk Bytes wordOf)
open RjIsa.Verify.MachineMem (Scripted DataOk)
open RjLLVM.ISA
open RjIsa.Logic.Cdna5.Lift
open RjLLVM.Fill (dwordByte kernAddr kernAddr_eq loaded_sub wordOf_of_nat ReadyOn)
open RjLLVM.Gen.Target (TgtResult EWKernel argPtr tgtEnv kargOff)
open RjLLVM.LLVM.Add3K (bufOf)
open RjLLVM.LLVM.Fill (ofBits valByte valByte_eq_ofBits)

attribute [local instance high] RjLLVM.ISA.fillRegs
set_option warn.classDefReducibility false

set_option hygiene false in
local notation "cfg" => @WaveConfig.gfx1250R RjLLVM.ISA.fillRegs

/-! ## Expressions read only their leaves -/

theorem LExpr.eval_congr {ps : List Param} {ρ ρ' : Env}
    (hb : ∀ k, isPtrAt ps k = true → ρ.buf k = ρ'.buf k)
    (ha : ∀ i, isI32At ps i = true → ρ.arg i = ρ'.arg i) (hl : ρ.lane = ρ'.lane) :
    ∀ e : LExpr, e.wf ps = true → e.eval ρ = e.eval ρ' := by
  intro e
  induction e with
  | buf k => exact fun h => hb k h
  | arg i => exact fun h => ha i h
  | lane => exact fun _ => hl
  | const _ => exact fun _ => rfl
  | ac o a b iha ihb =>
    intro h; simp only [LExpr.wf, Bool.and_eq_true] at h
    simp only [LExpr.eval, iha h.1, ihb h.2]
  | sub a b iha ihb =>
    intro h; simp only [LExpr.wf, Bool.and_eq_true] at h
    simp only [LExpr.eval, iha h.1, ihb h.2]
  | not a ih => intro h; simp only [LExpr.wf] at h; simp only [LExpr.eval, ih h]
  | shl a k ih | lshr a k ih | ashr a k ih =>
    intro h; simp only [LExpr.wf, Bool.and_eq_true] at h; simp only [LExpr.eval, ih h.1]
  | shlv a b iha ihb | lshrv a b iha ihb | ashrv a b iha ihb =>
    intro h; simp only [LExpr.wf, Bool.and_eq_true] at h
    simp only [LExpr.eval, iha h.1, ihb h.2]

/-! ## Parameters -/

theorem kargOffsetsFrom_length : ∀ (o : Nat) (ps : List Param),
    (kargOffsetsFrom o ps).length = ps.length
  | _, [] => rfl
  | o, _ :: ps => by simp [kargOffsetsFrom, kargOffsetsFrom_length _ ps]

theorem lt_of_isPtrAt {ps : List Param} {k : Nat} (h : isPtrAt ps k = true) : k < ps.length := by
  unfold isPtrAt at h
  rcases hk : ps[k]? with _ | p
  · simp [hk] at h
  · exact (List.getElem?_eq_some_iff.mp hk).1

theorem lt_of_isI32At {ps : List Param} {k : Nat} (h : isI32At ps k = true) : k < ps.length := by
  unfold isI32At at h
  rcases hk : ps[k]? with _ | p
  · simp [hk] at h
  · exact (List.getElem?_eq_some_iff.mp hk).1

theorem ptr_of_isPtrAt {ps : List Param} {k : Nat} (h : isPtrAt ps k = true) : ps[k]? = some .ptr := by
  unfold isPtrAt at h
  rcases hk : ps[k]? with _ | p
  · simp [hk] at h
  · cases p
    · rfl
    · simp [hk, Param.isPtr] at h

theorem i32_of_isI32At {ps : List Param} {k : Nat} (h : isI32At ps k = true) : ps[k]? = some .i32 := by
  unfold isI32At at h
  rcases hk : ps[k]? with _ | p
  · simp [hk] at h
  · cases p
    · simp [hk, Param.isPtr] at h
    · rfl

theorem kargOffsets_some {ps : List Param} {k : Nat} (hk : k < ps.length) :
    (kargOffsets ps)[k]? = some (kargOff ps k) := by
  have hl : k < (kargOffsets ps).length := by
    rw [kargOffsets, kargOffsetsFrom_length]; exact hk
  rw [List.getElem?_eq_getElem hl]
  simp [kargOff, List.getD, List.getElem?_eq_getElem hl]

/-! ## Words from bytes -/

theorem toNat_ofNat_of_fits {A : Nat} (h : A + 128 ≤ 2 ^ 64) : (BitVec.ofNat 64 A).toNat = A := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

/-- A 64-bit pointer whose eight bytes are those of `A`. -/
theorem ptr_of_bytes {m : Backing} {a A : Nat} (hA : A < 2 ^ 64)
    (h : ∀ i < 8, m.get (a + i) = BitVec.ofNat 8 (A >>> (8 * i))) :
    pack (wordOf m.get (a + 4)) (wordOf m.get a) = BitVec.ofNat 64 A := by
  have hlo : wordOf m.get a = BitVec.ofNat 32 A :=
    wordOf_of_nat fun i hi => h i (by omega)
  have hhi : wordOf m.get (a + 4) = BitVec.ofNat 32 (A >>> 32) := by
    refine wordOf_of_nat fun i hi => ?_
    rw [show a + 4 + i = a + (4 + i) by omega, h (4 + i) (by omega), ← Nat.shiftRight_add]
    congr 2
    omega
  rw [hlo, hhi, ← pack_hi_lo (BitVec.ofNat 64 A)]
  have hA64 : A % 2 ^ 64 = A := Nat.mod_eq_of_lt hA
  congr 1 <;> apply BitVec.eq_of_toNat_eq <;>
    simp only [hi32, lo32, BitVec.extractLsb'_toNat, BitVec.toNat_ofNat, hA64,
      Nat.shiftRight_zero]

/-- Byte `n < 128` of `bufOf xs`. -/
theorem bufOf_get (xs : Fin 32 → BitVec 32) {n : Nat} (hn : n < 128) :
    (bufOf xs)[n]? =
      some (ofBits (BitVec.ofNat 8 ((xs ⟨n / 4, by omega⟩).toNat >>> (8 * (n % 4))))) := by
  rw [show BitVec.ofNat 8 ((xs ⟨n / 4, by omega⟩).toNat >>> (8 * (n % 4))) =
      (xs ⟨n / 4, by omega⟩).extractLsb' (8 * (n % 4)) 8 from rfl,
    ← valByte_eq_ofBits _ _ (by omega)]
  simp [bufOf, hn]

/-! ## The text regions -/

theorem ewText_size (body : Array (BitVec 32)) :
    (ewText body).size = RjLLVM.Fill.prologueCode.size + body.size + RjLLVM.Fill.endCode.size := by
  simp [ewText, Nat.add_assoc]

theorem ewText_prologue (body : Array (BitVec 32)) (k : Nat) (hk : k < RjLLVM.Fill.prologueCode.size) :
    RjLLVM.Fill.prologueCode[k] = (ewText body)[0 + k]'(by rw [ewText_size]; omega) := by
  simp only [ewText, Nat.zero_add]
  rw [Array.getElem_append_left (by simp; omega), Array.getElem_append_left hk]

theorem ewText_body (body : Array (BitVec 32)) (k : Nat) (hk : k < body.size) :
    body[k] = (ewText body)[RjLLVM.Fill.prologueCode.size + k]'(by rw [ewText_size]; omega) := by
  simp only [ewText]
  rw [Array.getElem_append_left (by simp; omega), Array.getElem_append_right (by omega)]
  simp

theorem ewText_end (body : Array (BitVec 32)) (k : Nat) (hk : k < RjLLVM.Fill.endCode.size) :
    RjLLVM.Fill.endCode[k] =
      (ewText body)[RjLLVM.Fill.prologueCode.size + body.size + k]'(by rw [ewText_size]; omega) := by
  simp only [ewText]
  rw [Array.getElem_append_right (by simp)]
  simp

/-! ## The launched state as a state of the `cfg` machine -/

theorem readCell_withClocks' {c : WaveConfig} (inp : Inputs) (k : EnvCursor) (w : WaveState c)
    (x : Cell) : (withClocks inp k w).readCell x = w.readCell x := by
  cases x <;> rfl

section
variable {B : ByteArray} {name : String} {ps : List Param} {body : Array (BitVec 32)}
  (F : ObjFacts B name ps body) (bases : Nat → Nat) (bufs : Nat → Fin 32 → BitVec 32)
  (args : Nat → BitVec 32)

/-- The launched machine state (`ObjFacts.state`), as a state of the `cfg` machine. -/
abbrev stR : Isa.cdna5.State cfg := F.state bases bufs args

/-- The launched memory. -/
abbrev memR : Bytes := (stR F bases bufs args).cu.mem.vm.mem.get

/-- The entry wave with the inputs' clocks. -/
abbrev s0R (inp : Inputs) : WaveState cfg :=
  withClocks inp (stR F bases bufs args).cu.cursor (stR F bases bufs args).slot.wave

theorem s0R_readCell (inp : Inputs) (x : Cell) :
    (s0R F bases bufs args inp).readCell x = F.wave.readCell x := by
  show (withClocks inp _ (F.state bases bufs args).slot.wave).readCell x = _
  rw [readCell_withClocks']
  rfl

theorem s0R_exec (inp : Inputs) : execOf (s0R F bases bufs args inp) = 0xFFFFFFFF#64 := by
  have he : ∀ x, (x = Cell.execHi ∨ x = Cell.execLo) →
      (s0R F bases bufs args inp).readCell x = refWave.readCell x := by
    rintro x (rfl | rfl) <;>
    · rw [s0R_readCell]
      show (ewWave F.ko (kargSize ps) F.eoff F.rsrc3).readCell _ = _
      rw [ewWave_eq]
      rfl
  rw [Examples.Cdna5.execOf_eq, he _ (.inl rfl), he _ (.inr rfl)]
  decide +kernel

end

/-! ## From the launch to the halt -/

section
variable {B : ByteArray} {name : String} {ps : List Param} {body : Array (BitVec 32)}
  {F : ObjFacts B name ps body} {bases : Nat → Nat} (h : EWLaunchContract ps bases)
  (bufs : Nat → Fin 32 → BitVec 32) (args : Nat → BitVec 32)
include h

theorem s0R_kernAddr (inp : Inputs) :
    kernAddr (s0R F bases bufs args inp) = BitVec.ofNat 64 ewKargAddr := by
  obtain ⟨-, -, -, -, -, hs0, hs1, -⟩ := ew_launch F h bufs args
  rw [kernAddr_eq, s0R_readCell, s0R_readCell, hs0, hs1]
  decide

theorem s0R_argPtr (inp : Inputs) {k : Nat} (hk : isPtrAt ps k = true) :
    argPtr ps (memR F bases bufs args) (s0R F bases bufs args inp) k = BitVec.ofNat 64 (bases k) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hptr, -⟩ := ew_launch F h bufs args
  have hf := h.fits k hk
  unfold argPtr
  rw [s0R_kernAddr h bufs args inp, show (BitVec.ofNat 64 ewKargAddr).toNat = ewKargAddr from rfl]
  exact ptr_of_bytes (by omega) fun i hi => by
    rw [Nat.add_assoc]
    exact hptr k _ (ptr_of_isPtrAt hk) (kargOffsets_some (lt_of_isPtrAt hk)) i hi

theorem s0R_buf (inp : Inputs) {k : Nat} (hk : isPtrAt ps k = true) (l : Fin 32) :
    (tgtEnv ps (memR F bases bufs args) (s0R F bases bufs args inp) l).buf k = bufs k l := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hbuf, -⟩ := ew_launch F h bufs args
  have hf := h.fits k hk
  show wordOf _ ((argPtr ps _ _ k).toNat + 4 * l) = _
  rw [s0R_argPtr h bufs args inp hk, toNat_ofNat_of_fits hf]
  have := wordOf_of_nat (m := (stR F bases bufs args).cu.mem.vm.mem) (a := bases k + 4 * l)
    (x := (bufs k l).toNat) fun i hi => by
      rw [Nat.add_assoc, hbuf k hk (4 * l + i) (by omega)]
      congr 3
      · congr 1; apply Fin.ext; show (4 * l.val + i) / 4 = l.val; omega
      · omega
  rw [this, BitVec.ofNat_toNat, BitVec.setWidth_eq]

theorem s0R_arg (inp : Inputs) {i : Nat} (hi : isI32At ps i = true) (l : Nat) :
    (tgtEnv ps (memR F bases bufs args) (s0R F bases bufs args inp) l).arg i = args i := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h32, -⟩ := ew_launch F h bufs args
  show wordOf _ ((kernAddr _).toNat + kargOff ps i) = _
  rw [s0R_kernAddr h bufs args inp, show (BitVec.ofNat 64 ewKargAddr).toNat = ewKargAddr from rfl]
  have := wordOf_of_nat (m := (stR F bases bufs args).cu.mem.vm.mem) (a := ewKargAddr + kargOff ps i)
    (x := (args i).toNat) fun j hj => by
      rw [Nat.add_assoc]
      exact h32 i _ (i32_of_isI32At hi) (kargOffsets_some (lt_of_isI32At hi)) j hj
  rw [this, BitVec.ofNat_toNat, BitVec.setWidth_eq]

set_option maxHeartbeats 1000000 in
/-- **From the code object to the halt**: the launched machine runs the kernel to a unique halt;
the output bytes are those of the machine expression `r.expr` in the launched environment, the
other bytes are the launched state's. -/
theorem ew_launch_halt {r : TgtResult} (hk : EWKernel ps body r) (hkr : r.kargRead ≤ 4096)
    (hloads : ∀ k ∈ r.loads, isPtrAt ps k = true) (hout : isPtrAt ps r.out = true)
    {inp : Inputs} (hrel : ∀ k, inp.releases k = []) :
    ∃ v, Reach (mstep cfg Table.forms5 inp) noExit (stR F bases bufs args) (.halt v) ∧
      (∀ o, Reach (mstep cfg Table.forms5 inp) noExit (stR F bases bufs args) o → o.Done →
        o = .halt v) ∧
      (∀ l < 32, ∀ j < 4, v.cu.mem.vm.mem.get (bases r.out + 4 * l + j) =
        dwordByte (r.expr.eval
          (tgtEnv ps (memR F bases bufs args) (s0R F bases bufs args inp) l)) j) ∧
      (∀ x, x < bases r.out ∨ bases r.out + 128 ≤ x →
        v.cu.mem.vm.mem.get x = memR F bases bufs args x) := by
  obtain ⟨-, -, -, -, hpc, -, -, hv0, -, -, hwait, hready, -, hidle, hloaded, hscr, -, -, -, -, -,
    hkacc, hbacc⟩ := ew_launch F h bufs args
  let b : BitVec 64 := BitVec.ofNat 64 (ewCodeBase + F.entryVaddr)
  have hl : Loaded b (ewText body) (stR F bases bufs args) := hloaded
  have hlp : Loaded b RjLLVM.Fill.prologueCode (stR F bases bufs args) := by
    have := loaded_sub hl 0 (by rw [ewText_size]; omega) (ewText_prologue body)
    simpa using this
  have hlb : Loaded (Target.ewBodyBase b) body (stR F bases bufs args) :=
    loaded_sub hl _ (by rw [ewText_size]; omega) (ewText_body body)
  have hle : Loaded (Target.ewEndBase b body) RjLLVM.Fill.endCode (stR F bases bufs args) := by
    have := loaded_sub hl _ (by rw [ewText_size]; exact Nat.le_refl _) (ewText_end body)
    rw [Nat.mul_add, BitVec.ofNat_add, ← BitVec.add_assoc] at this
    exact this
  have hJ : MInv inp b RjLLVM.Fill.prologueCode {} (stR F bases bufs args).cu.mem.vm.layout
      (stR F bases bufs args) (s0R F bases bufs args inp) (memR F bases bufs args) :=
    ⟨rfl, rfl, ⟨hready.iss, hready.bank, hready.wm, hready.pend⟩, hwait, hidle, hlp, hscr, rfl⟩
  have hacc : ∀ {k}, isPtrAt ps k = true → ∀ kind, (kind = .read ∨ kind = .write) →
      AccessOk (stR F bases bufs args).cu.mem.vm.layout
        ⟨kind, argPtr ps (memR F bases bufs args) (s0R F bases bufs args inp) k, 128⟩ := by
    intro k hk kind hkind
    have hf := h.fits k hk
    rw [s0R_argPtr (F := F) h bufs args inp hk]
    refine ⟨by simp only [toNat_ofNat_of_fits hf]; omega, fun i hi => ?_⟩
    simp only [toNat_ofNat_of_fits hf]
    rcases hkind with rfl | rfl
    · exact (hbacc k hk i hi).1
    · exact (hbacc k hk i hi).2
  obtain ⟨v, hrun, huniq, hbytes, hframe⟩ := hk hrel (fun _ => True) (fun _ => True)
    (fun _ => True) hJ hpc hlb hle (by decide)
    (fun l hl => by rw [s0R_readCell]; exact hv0 l hl)
    (fun l hl => by rw [s0R_exec]; revert l; decide)
    (by
      rw [s0R_kernAddr (F := F) h bufs args inp]
      exact ⟨by show ewKargAddr + _ ≤ _; simp only [ewKargAddr]; omega,
        fun i hi => hkacc i (by dsimp only at hi; omega)⟩)
    (fun k hk => hacc (hloads k hk) .read (.inl rfl))
    (hacc hout .write (.inr rfl))
  have hf := h.fits r.out hout
  have hP := s0R_argPtr (F := F) h bufs args inp hout
  refine ⟨v, hrun, huniq, fun l hl j hj => ?_, fun x hx => ?_⟩
  · have := hbytes l hl j hj
    rw [hP, toNat_ofNat_of_fits hf] at this
    exact this
  · exact hframe x (by rw [hP, toNat_ofNat_of_fits hf]; exact hx)

end

/-! ## The contract -/

/-- Pointer bases that meet `EWLaunchContract` for every parameter list of at most `2^20`
parameters. -/
def satBases (k : Nat) : Nat := 0x1000000 + 256 * k

theorem satBases_ok {ps : List Param} (hlen : ps.length ≤ 2 ^ 20) :
    EWLaunchContract ps satBases := by
  refine ⟨fun k _ => ?_, fun k _ => ?_, fun k hk => ?_, fun k _ => ?_, fun k _ => ?_,
    fun j k _ _ hjk => ?_⟩ <;> simp only [satBases, ewCodeBase, ewCodeEnd, ewKargAddr]
  · omega
  · omega
  · have := lt_of_isPtrAt hk; omega
  · omega
  · omega
  · omega

/-- The source contract of the launch contract's bases. -/
theorem srcBases_of {sp : EWSpec} {bases : Nat → Nat} (h : EWLaunchContract sp.params bases) :
    Source.SrcBases sp (fun k => BitVec.ofNat 64 (bases k)) := by
  refine ⟨fun k hk => ?_, fun k hk => ?_, fun k hk => ?_, fun j k hj hk hjk => ?_⟩
  · rw [toNat_ofNat_of_fits (h.fits k hk)]; exact h.align k hk
  · intro e
    have := congrArg BitVec.toNat e
    rw [toNat_ofNat_of_fits (h.fits k hk)] at this
    exact h.nonnull k hk this
  · rw [toNat_ofNat_of_fits (h.fits k hk)]; exact h.fits k hk
  · rw [toNat_ofNat_of_fits (h.fits j hj), toNat_ofNat_of_fits (h.fits k hk)]
    exact h.sep j k hj hk hjk

/-! ## The theorem -/

/-- **The TV3 statement of an elementwise kernel** (module docstring). -/
def EWTV3 (D : LeanNanoLlvm.AST.Definition) (dl : LeanNanoLlvm.AST.DataLayout) (B : ByteArray)
    (name : String) (sp : EWSpec) {body : Array (BitVec 32)} (F : ObjFacts B name sp.params body) :
    Prop :=
  (∃ bases, EWLaunchContract sp.params bases) ∧
  ∀ (bases : Nat → Nat) (bufs : Nat → Fin 32 → BitVec 32) (args : Nat → BitVec 32),
    EWLaunchContract sp.params bases →
    (∀ order : List Nat, order.Perm (List.range 32) →
      Source.SeqRun D dl sp (fun k => BitVec.ofNat 64 (bases k)) bufs args order
        (bufOf (bufs sp.out)) (bufOf (outWords sp bufs args))) ∧
    (∀ k, isPtrAt sp.params k = true → ∀ n < 128,
      (bufOf (bufs k))[n]? = some (ofBits (memR F bases bufs args (bases k + n)))) ∧
    launch (ewInputs B name sp.params bases bufs args) = .ok (F.launchOf bases bufs args) ∧
    ∀ inp : Inputs, (∀ k, inp.releases k = []) →
      ∃ v, Reach (mstep cfg Table.forms5 inp) noExit (stR F bases bufs args) (.halt v) ∧
        (∀ o, Reach (mstep cfg Table.forms5 inp) noExit (stR F bases bufs args) o → o.Done →
          o = .halt v) ∧
        (∀ n < 128, (bufOf (outWords sp bufs args))[n]? =
          some (ofBits (v.cu.mem.vm.mem.get (bases sp.out + n)))) ∧
        (∀ x, x < bases sp.out ∨ bases sp.out + 128 ≤ x →
          v.cu.mem.vm.mem.get x = memR F bases bufs args x)

/-- **`ew_tv3`**: the TV3 theorem of an elementwise kernel from the per-kernel checks. -/
theorem ew_tv3 {D : LeanNanoLlvm.AST.Definition} {dl : LeanNanoLlvm.AST.DataLayout}
    {B : ByteArray} {name : String} {sp : EWSpec} {body : Array (BitVec 32)} {r : TgtResult}
    (hsrc : Source.srcAnalyze D dl = some sp) (F : ObjFacts B name sp.params body)
    (hk : EWKernel sp.params body r) (hjoin : rnormE sp.expr = rnormE r.expr)
    (hout : r.out = sp.out) (hwf : sp.wf = true) (hkr : r.kargRead ≤ 4096)
    (hloads : ∀ k ∈ r.loads, isPtrAt sp.params k = true) (hlen : sp.params.length ≤ 2 ^ 20) :
    EWTV3 D dl B name sp F := by
  have hwf' : isPtrAt sp.params sp.out = true ∧ sp.expr.wf sp.params = true := by
    simpa [EWSpec.wf] using hwf
  refine ⟨⟨satBases, satBases_ok hlen⟩, fun bases bufs args h => ?_⟩
  obtain ⟨hlaunch, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hbuf, -⟩ :=
    ew_launch F h bufs args
  refine ⟨fun order hperm => Source.ew_kernel_source hsrc (srcBases_of h) bufs args order hperm,
    fun k hk n hn => ?_, hlaunch, fun inp hrel => ?_⟩
  · rw [bufOf_get _ hn]
    simp only [memR, stR]
    rw [hbuf k hk n hn]
  obtain ⟨v, hrun, huniq, hbytes, hframe⟩ :=
    ew_launch_halt h bufs args hk hkr hloads (hout ▸ hwf'.1) hrel
  rw [hout] at hbytes hframe
  refine ⟨v, hrun, huniq, fun n hn => ?_, hframe⟩
  have hl : n / 4 < 32 := by omega
  have := hbytes (n / 4) hl (n % 4) (by omega)
  rw [show bases sp.out + 4 * (n / 4) + n % 4 = bases sp.out + n by omega] at this
  rw [this, bufOf_get _ hn]
  congr 2
  show BitVec.ofNat 8 _ = BitVec.ofNat 8 _
  congr 2
  -- the machine's value of lane `n / 4` is the source's
  rw [← eval_eq_of_rnormE_eq hjoin]
  show (sp.expr.eval (laneEnv bufs args ⟨n / 4, hl⟩)).toNat = _
  congr 1
  refine LExpr.eval_congr (ps := sp.params) (ρ := laneEnv bufs args ⟨n / 4, hl⟩)
    (ρ' := tgtEnv sp.params (memR F bases bufs args) (s0R F bases bufs args inp) (n / 4))
    (fun k hk => ?_) (fun i hi => ?_) rfl _ hwf'.2
  · exact (s0R_buf h bufs args inp hk ⟨n / 4, hl⟩).symm
  · exact (s0R_arg h bufs args inp hi _).symm

end RjLLVM.Gen
