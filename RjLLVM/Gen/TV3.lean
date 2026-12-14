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
    (ha : ∀ i, isI32At ps i = true → ρ.arg i = ρ'.arg i) (hl : ρ.lane = ρ'.lane)
    (hw : ∀ k, isRsrcAt ps k = true → ∀ j < 32, ρ.bword k j = ρ'.bword k j) :
    ∀ e : LExpr, e.wf ps = true → e.eval ρ = e.eval ρ' := by
  intro e
  induction e with
  | bld k c =>
    intro h
    simp only [LExpr.wf, Bool.and_eq_true, decide_eq_true_eq] at h
    simp only [LExpr.eval, ← hl]
    split
    · rw [hw k h.1.1 _ (by omega)]
    · rfl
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

theorem ptr_of_isPtrAt {ps : List Param} {k : Nat} (h : isPtrAt ps k = true) :
    ps[k]? = some .ptr ∨ ps[k]? = some .rsrc := by
  unfold isPtrAt at h
  rcases hk : ps[k]? with _ | p
  · simp [hk] at h
  · cases p
    · exact .inl rfl
    · simp [hk, Param.isPtr] at h
    · exact .inr rfl

theorem i32_of_isI32At {ps : List Param} {k : Nat} (h : isI32At ps k = true) : ps[k]? = some .i32 := by
  unfold isI32At at h
  rcases hk : ps[k]? with _ | p
  · simp [hk] at h
  · cases p <;> simp_all

theorem rsrc_of_isRsrcAt {ps : List Param} {k : Nat} (h : isRsrcAt ps k = true) :
    ps[k]? = some .rsrc := by
  unfold isRsrcAt at h
  rcases hk : ps[k]? with _ | p
  · simp [hk] at h
  · cases p <;> simp_all [Param.isRsrc]

theorem lt_of_isRsrcAt {ps : List Param} {k : Nat} (h : isRsrcAt ps k = true) : k < ps.length :=
  (List.getElem?_eq_some_iff.mp (rsrc_of_isRsrcAt h)).1

theorem isPtrAt_of_isRsrcAt {ps : List Param} {k : Nat} (h : isRsrcAt ps k = true) :
    isPtrAt ps k = true := by
  simp [isPtrAt, rsrc_of_isRsrcAt h, Param.isPtr]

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

/-- The low 8 bytes of the V# `rsrcVal B` are those of `B`. -/
theorem rsrcVal_byte (B : Nat) {i : Nat} (hi : i < 8) :
    BitVec.ofNat 8 (rsrcVal B >>> (8 * i)) = BitVec.ofNat 8 (B >>> (8 * i)) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofNat, rsrcVal, Nat.shiftRight_eq_div_pow]
  have e : 2 ^ 64 = 2 ^ (8 * i) * (2 ^ 8 * 2 ^ (56 - 8 * i)) := by
    rw [← Nat.pow_add, ← Nat.pow_add]; congr 1; omega
  rw [e, Nat.add_mul_div_left _ _ (Nat.two_pow_pos _), Nat.add_mul_mod_self_left]

/-- Dword `j < 4` of the V# `rsrcVal B`. -/
theorem rsrcVal_word {m : Backing} {a B : Nat}
    (h : ∀ i < 16, m.get (a + i) = BitVec.ofNat 8 (rsrcVal B >>> (8 * i))) {j : Nat} (hj : j < 4) :
    wordOf m.get (a + 4 * j) = BitVec.ofNat 32 (rsrcVal B >>> (32 * j)) := by
  refine wordOf_of_nat fun i hi => ?_
  rw [Nat.add_assoc, h _ (by omega), ← Nat.shiftRight_add]
  congr 2
  omega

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

/-! ## The entry state -/

theorem readCell_withClocks' {c : WaveConfig} (inp : Inputs) (k : EnvCursor) (w : WaveState c)
    (x : Cell) : (withClocks inp k w).readCell x = w.readCell x := by
  cases x <;> rfl

/-- The entry wave of the machine state `st` with the inputs' clocks. -/
abbrev s0E (st : Isa.cdna5.State cfg) (inp : Inputs) : WaveState cfg :=
  withClocks inp st.cu.cursor st.slot.wave

theorem s0E_readCell (st : Isa.cdna5.State cfg) (inp : Inputs) (x : Cell) :
    (s0E st inp).readCell x = st.slot.wave.readCell x :=
  readCell_withClocks' _ _ _ _

/-! ## From the entry assumption to the halt -/

section Entry
variable {code body : Array (BitVec 32)} {ps : List Param} {bases : Nat → Nat}
  {bufs : Nat → Fin 32 → BitVec 32} {args : Nat → BitVec 32} {b : Nat}
  {st : Isa.cdna5.State cfg}

theorem s0E_exec (hE : AbiEntry code ps bases bufs args b st) (inp : Inputs) :
    execOf (s0E st inp) = 0xFFFFFFFF#64 := by
  rw [Examples.Cdna5.execOf_eq, s0E_readCell, s0E_readCell]
  show pack (hi32 st.slot.wave.exec) (lo32 st.slot.wave.exec) &&& _ = _
  rw [hE.exec]
  decide +kernel

theorem s0E_kernAddr (hE : AbiEntry code ps bases bufs args b st) (inp : Inputs) :
    kernAddr (s0E st inp) = BitVec.ofNat 64 ewKargAddr := by
  rw [kernAddr_eq, s0E_readCell, s0E_readCell, hE.s0, hE.s1]
  decide

theorem s0E_argPtr (hc : EWLaunchContract ps bases) (hE : AbiEntry code ps bases bufs args b st)
    (inp : Inputs) {k : Nat} (hk : isPtrAt ps k = true) :
    argPtr ps st.cu.mem.vm.mem.get (s0E st inp) k = BitVec.ofNat 64 (bases k) := by
  have hf := hc.fits k hk
  unfold argPtr
  rw [s0E_kernAddr hE inp, show (BitVec.ofNat 64 ewKargAddr).toNat = ewKargAddr from rfl]
  exact ptr_of_bytes (by omega) fun i hi => by
    rw [Nat.add_assoc]
    rcases ptr_of_isPtrAt hk with hp | hp
    · exact hE.kargPtr k _ hp (kargOffsets_some (lt_of_isPtrAt hk)) i hi
    · rw [hE.kargRsrc k _ hp (kargOffsets_some (lt_of_isPtrAt hk)) i (by omega)]
      exact rsrcVal_byte _ hi

/-- The kernarg V# of a buffer resource parameter has the contract's shape (`VSharpOk`). -/
theorem s0E_vsharp (hc : EWLaunchContract ps bases) (hE : AbiEntry code ps bases bufs args b st)
    (inp : Inputs) : Target.VSharpOk ps st.cu.mem.vm.mem.get (s0E st inp) := by
  intro k hk
  have h57 := hc.rsrc57 k hk
  have hw := fun j (hj : j < 4) => rsrcVal_word (m := st.cu.mem.vm.mem)
    (a := ewKargAddr + kargOff ps k) (B := bases k) (fun i hi => by
      rw [Nat.add_assoc]
      exact hE.kargRsrc k _ (rsrc_of_isRsrcAt hk) (kargOffsets_some (lt_of_isRsrcAt hk)) i hi) hj
  rw [s0E_kernAddr hE inp, show (BitVec.ofNat 64 ewKargAddr).toNat = ewKargAddr from rfl]
  have h1 := hw 1 (by omega)
  have h2 := hw 2 (by omega)
  have h3 := hw 3 (by omega)
  simp only [Nat.mul_one] at h1
  rw [show 4 * 2 = 8 from rfl] at h2
  rw [show 4 * 3 = 12 from rfl] at h3
  rw [h1, h2, h3]
  simp only [rsrcVal, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMul]
  refine ⟨by omega, ?_, ?_⟩ <;> apply BitVec.eq_of_toNat_eq <;> simp only [BitVec.toNat_ofNat]
  · show _ = 1; omega
  · show _ = 0; omega


theorem s0E_buf (hc : EWLaunchContract ps bases) (hE : AbiEntry code ps bases bufs args b st)
    (inp : Inputs) {k : Nat} (hk : isPtrAt ps k = true) (l : Fin 32) :
    (tgtEnv ps st.cu.mem.vm.mem.get (s0E st inp) l).buf k = bufs k l := by
  have hf := hc.fits k hk
  show wordOf _ ((argPtr ps _ _ k).toNat + 4 * l) = _
  rw [s0E_argPtr hc hE inp hk, toNat_ofNat_of_fits hf]
  have := wordOf_of_nat (m := st.cu.mem.vm.mem) (a := bases k + 4 * l)
    (x := (bufs k l).toNat) fun i hi => by
      rw [Nat.add_assoc, hE.buf k hk (4 * l + i) (by omega)]
      congr 3
      · congr 1; apply Fin.ext; show (4 * l.val + i) / 4 = l.val; omega
      · omega
  rw [this, BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- Word `j < 32` of the buffer of a pointer parameter, as `tgtEnv` reads it for `bld`. -/
theorem s0E_bword (hc : EWLaunchContract ps bases) (hE : AbiEntry code ps bases bufs args b st)
    (inp : Inputs) {k : Nat} (hk : isPtrAt ps k = true) {j : Nat} (hj : j < 32) (l : Nat) :
    (tgtEnv ps st.cu.mem.vm.mem.get (s0E st inp) l).bword k j = bufs k ⟨j, hj⟩ := by
  have := s0E_buf hc hE inp hk ⟨j, hj⟩
  exact this

theorem s0E_arg (hE : AbiEntry code ps bases bufs args b st) (inp : Inputs) {i : Nat}
    (hi : isI32At ps i = true) (l : Nat) :
    (tgtEnv ps st.cu.mem.vm.mem.get (s0E st inp) l).arg i = args i := by
  show wordOf _ ((kernAddr _).toNat + kargOff ps i) = _
  rw [s0E_kernAddr hE inp, show (BitVec.ofNat 64 ewKargAddr).toNat = ewKargAddr from rfl]
  have := wordOf_of_nat (m := st.cu.mem.vm.mem) (a := ewKargAddr + kargOff ps i)
    (x := (args i).toNat) fun j hj => by
      rw [Nat.add_assoc]
      exact hE.kargI32 i _ (i32_of_isI32At hi) (kargOffsets_some (lt_of_isI32At hi)) j hj
  rw [this, BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- The PC of an entry state as a `BitVec`. -/
theorem abiEntry_pc (hE : AbiEntry code ps bases bufs args b st) :
    st.slot.wave.pc = BitVec.ofNat 64 b := hE.pc

/-- The prologue of the text at the entry. -/
theorem abiEntry_prologue (hE : AbiEntry (ewText body) ps bases bufs args b st) :
    Loaded (BitVec.ofNat 64 b) RjLLVM.Fill.prologueCode st := by
  have := loaded_sub hE.loaded 0 (by rw [ewText_size]; omega) (ewText_prologue body)
  simpa using this

/-- The body of the text at its base. -/
theorem abiEntry_body (hE : AbiEntry (ewText body) ps bases bufs args b st) :
    Loaded (Target.ewBodyBase (BitVec.ofNat 64 b)) body st :=
  loaded_sub hE.loaded _ (by rw [ewText_size]; omega) (ewText_body body)

/-- `s_endpgm` of the text at its base. -/
theorem abiEntry_end (hE : AbiEntry (ewText body) ps bases bufs args b st) :
    Loaded (Target.ewEndBase (BitVec.ofNat 64 b) body) RjLLVM.Fill.endCode st := by
  have := loaded_sub hE.loaded _ (by rw [ewText_size]; exact Nat.le_refl _) (ewText_end body)
  rw [Nat.mul_add, BitVec.ofNat_add, ← BitVec.add_assoc] at this
  exact this

/-- The invariant of the prologue region at the entry. -/
theorem abiEntry_minv (hE : AbiEntry (ewText body) ps bases bufs args b st) (inp : Inputs) :
    MInv inp (BitVec.ofNat 64 b) RjLLVM.Fill.prologueCode {} st.cu.mem.vm.layout st (s0E st inp)
      st.cu.mem.vm.mem.get :=
  ⟨rfl, rfl, ⟨hE.ready.iss, hE.ready.bank, hE.ready.wm, hE.ready.pend⟩, hE.wait, hE.idle,
    abiEntry_prologue hE, hE.scripted, rfl⟩

/-- A buffer of a pointer parameter may be read and written. -/
theorem abiEntry_bufAcc (hc : EWLaunchContract ps bases) (hE : AbiEntry code ps bases bufs args b st)
    {k : Nat} (hk : isPtrAt ps k = true) (kind : AccessKind) (hkind : kind = .read ∨ kind = .write) :
    AccessOk st.cu.mem.vm.layout ⟨kind, BitVec.ofNat 64 (bases k), 128⟩ := by
  have hf := hc.fits k hk
  refine ⟨by simp only [toNat_ofNat_of_fits hf]; omega, fun i hi => ?_⟩
  simp only [toNat_ofNat_of_fits hf]
  rcases hkind with rfl | rfl
  · exact (hE.bufOk k hk i hi).1
  · exact (hE.bufOk k hk i hi).2

/-- The first `n ≤ 4096` kernarg bytes may be read. -/
theorem abiEntry_kargAcc (hE : AbiEntry code ps bases bufs args b st) (inp : Inputs) {n : Nat}
    (hn : n ≤ 4096) :
    AccessOk st.cu.mem.vm.layout ⟨.read, kernAddr (s0E st inp), n⟩ := by
  rw [s0E_kernAddr hE inp]
  exact ⟨by show ewKargAddr + _ ≤ _; simp only [ewKargAddr]; omega,
    fun i hi => hE.kargOk i (by dsimp only at hi; omega)⟩

set_option maxHeartbeats 1000000 in
/-- **From the entry to the halt**: from a machine state that meets the entry assumption, the
machine runs the kernel to a unique halt; the output bytes are those of the machine expression
`r.expr` in the entry environment, the other bytes are the entry state's. -/
theorem ew_entry_halt (hc : EWLaunchContract ps bases)
    (hE : AbiEntry (ewText body) ps bases bufs args b st) {r : TgtResult}
    (hk : EWKernel ps body r) (hkr : r.kargRead ≤ 4096)
    (hloads : ∀ k ∈ r.loads, isPtrAt ps k = true) (hout : isPtrAt ps r.out = true)
    {inp : Inputs} (hrel : ∀ k, inp.releases k = []) :
    ∃ v, Reach (mstep cfg Table.forms5 inp) noExit st (.halt v) ∧
      (∀ o, Reach (mstep cfg Table.forms5 inp) noExit st o → o.Done → o = .halt v) ∧
      (∀ l < 32, ∀ j < 4, v.cu.mem.vm.mem.get (bases r.out + 4 * l + j) =
        dwordByte (r.expr.eval (tgtEnv ps st.cu.mem.vm.mem.get (s0E st inp) l)) j) ∧
      (∀ x, x < bases r.out ∨ bases r.out + 128 ≤ x →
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
  have hf := hc.fits r.out hout
  have hP := s0E_argPtr hc hE inp hout
  refine ⟨v, hrun, huniq, fun l hl j hj => ?_, fun x hx => ?_⟩
  · have := hbytes l hl j hj
    rw [hP, toNat_ofNat_of_fits hf] at this
    exact this
  · exact hframe x (by rw [hP, toNat_ofNat_of_fits hf]; exact hx)

end Entry

/-! ## The launched state of the ELF path -/

section
variable {B : ByteArray} {name : String} {ps : List Param} {body : Array (BitVec 32)}
  (F : ObjFacts B name ps body) (bases : Nat → Nat) (bufs : Nat → Fin 32 → BitVec 32)
  (args : Nat → BitVec 32)

/-- The launched machine state (`ObjFacts.state`), as a state of the `cfg` machine. -/
abbrev stR : Isa.cdna5.State cfg := F.state bases bufs args

/-- The launched memory. -/
abbrev memR : Bytes := (stR F bases bufs args).cu.mem.vm.mem.get

/-- The entry wave with the inputs' clocks. -/
abbrev s0R (inp : Inputs) : WaveState cfg := s0E (stR F bases bufs args) inp

theorem s0R_readCell (inp : Inputs) (x : Cell) :
    (s0R F bases bufs args inp).readCell x = F.wave.readCell x :=
  s0E_readCell _ _ _

/-- **The ELF path is a special case of the entry assumption.** The launched state of a code
object with `ObjFacts` (`EWLaunched`) meets `AbiEntry` for its text, at the entry address. -/
theorem abiEntry_of_launched (h : EWLaunched F bases bufs args) :
    AbiEntry (ewText body) ps bases bufs args (ewCodeBase + F.entryVaddr) (stR F bases bufs args) := by
  unfold EWLaunched at h
  obtain ⟨-, -, -, -, hpc, hs0, hs1, hv0, hex, hmode, hwait, hready, -, hidle, hloaded, hscr, hk,
    hkp, hki, -, hbuf, hkacc, hbacc⟩ := h
  have hin := F.textIn
  exact ⟨⟨by simp only [ewCodeBase]; omega, hin⟩, hpc, hloaded, hs0, hs1, hv0, hex, hmode, hwait,
    hready, hidle, hscr, hk, hkp, hki,
    fun _ _ hp ho _ hi => kargRsrc_of_page F.ksz_le hk hp ho hi, hbuf, hkacc, hbacc⟩

/-- The launched state meets the entry assumption, under the contract (`ew_launch`). -/
theorem ew_launch_abiEntry {bases : Nat → Nat} (h : EWLaunchContract ps bases) :
    AbiEntry (ewText body) ps bases bufs args (ewCodeBase + F.entryVaddr) (stR F bases bufs args) :=
  abiEntry_of_launched F bases bufs args (ew_launch F h bufs args)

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

section
variable {B : ByteArray} {name : String} {ps : List Param} {body : Array (BitVec 32)}
  {F : ObjFacts B name ps body} {bases : Nat → Nat} (h : EWLaunchContract ps bases)
  (bufs : Nat → Fin 32 → BitVec 32) (args : Nat → BitVec 32)
include h

theorem s0R_kernAddr (inp : Inputs) :
    kernAddr (s0R F bases bufs args inp) = BitVec.ofNat 64 ewKargAddr :=
  s0E_kernAddr (ew_launch_abiEntry F bufs args h) inp

theorem s0R_argPtr (inp : Inputs) {k : Nat} (hk : isPtrAt ps k = true) :
    argPtr ps (memR F bases bufs args) (s0R F bases bufs args inp) k = BitVec.ofNat 64 (bases k) :=
  s0E_argPtr h (ew_launch_abiEntry F bufs args h) inp hk

theorem s0R_buf (inp : Inputs) {k : Nat} (hk : isPtrAt ps k = true) (l : Fin 32) :
    (tgtEnv ps (memR F bases bufs args) (s0R F bases bufs args inp) l).buf k = bufs k l :=
  s0E_buf h (ew_launch_abiEntry F bufs args h) inp hk l

theorem s0R_arg (inp : Inputs) {i : Nat} (hi : isI32At ps i = true) (l : Nat) :
    (tgtEnv ps (memR F bases bufs args) (s0R F bases bufs args inp) l).arg i = args i :=
  s0E_arg (ew_launch_abiEntry F bufs args h) inp hi l

/-- **From the code object to the halt** (`ew_entry_halt` at the launched state). -/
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
        v.cu.mem.vm.mem.get x = memR F bases bufs args x) :=
  ew_entry_halt h (ew_launch_abiEntry F bufs args h) hk hkr hloads hout hrel

end

/-! ## The contract -/

/-- Pointer bases that meet `EWLaunchContract` for every parameter list of at most `2^20`
parameters. -/
def satBases (k : Nat) : Nat := 0x1000000 + 256 * k

theorem satBases_ok {ps : List Param} (hlen : ps.length ≤ 2 ^ 20) :
    EWLaunchContract ps satBases := by
  refine ⟨fun k _ => ?_, fun k _ => ?_, fun k hk => ?_, fun k _ => ?_, fun k _ => ?_,
    fun j k _ _ hjk => ?_, fun k hk => ?_⟩ <;> simp only [satBases, ewCodeBase, ewCodeEnd, ewKargAddr]
  · omega
  · omega
  · have := lt_of_isPtrAt hk; omega
  · omega
  · omega
  · omega
  · have := lt_of_isRsrcAt hk; omega

/-- The source contract of the launch contract's bases. -/
theorem srcBases_of {sp : EWSpec} {bases : Nat → Nat} (h : EWLaunchContract sp.params bases) :
    Source.SrcBases sp (fun k => BitVec.ofNat 64 (bases k)) := by
  refine ⟨fun k hk => ?_, fun k hk => ?_, fun k hk => ?_, fun j k hj hk hjk => ?_, fun k hk => ?_⟩
  · rw [toNat_ofNat_of_fits (h.fits k hk)]; exact h.align k hk
  · intro e
    have := congrArg BitVec.toNat e
    rw [toNat_ofNat_of_fits (h.fits k hk)] at this
    exact h.nonnull k hk this
  · rw [toNat_ofNat_of_fits (h.fits k hk)]; exact h.fits k hk
  · rw [toNat_ofNat_of_fits (h.fits j hj), toNat_ofNat_of_fits (h.fits k hk)]
    exact h.sep j k hj hk hjk
  · rw [toNat_ofNat_of_fits (h.fits k (isPtrAt_of_isRsrcAt hk))]; exact h.rsrc57 k hk

/-! ## The theorem at the entry -/

/-- **The TV3 statement at the entry** (no code object): the contract is satisfiable; for every
input of the contract and every machine state `st` that meets the entry assumption `AbiEntry`
for the text `ewText body` at some address `b`:
* **Source**: every order of the 32 work-items runs to the end, each work-item with exactly one
  behaviour, and `out` ends as `bufOf (outWords sp bufs args)`;
* **Inputs related**: byte `n < 128` of each source buffer stands for byte `n` of the buffer in
  `st`;
* **Target**: the machine reaches a halt `v` from `st`, and every finished run reaches it;
* **Observation**: byte `n < 128` of `out` in `v` stands for byte `n` of the source's final
  `out`, and every byte outside `out` is the byte of `st`. -/
def EWTV3E (D : LeanNanoLlvm.AST.Definition) (dl : LeanNanoLlvm.AST.DataLayout) (sp : EWSpec)
    (body : Array (BitVec 32)) : Prop :=
  (∃ bases, EWLaunchContract sp.params bases) ∧
  ∀ (bases : Nat → Nat) (bufs : Nat → Fin 32 → BitVec 32) (args : Nat → BitVec 32) (b : Nat)
    (st : Isa.cdna5.State cfg),
    EWLaunchContract sp.params bases → AbiEntry (ewText body) sp.params bases bufs args b st →
    (∀ order : List Nat, order.Perm (List.range 32) →
      Source.SeqRun D dl sp (fun k => BitVec.ofNat 64 (bases k)) bufs args order
        (bufOf (bufs sp.out)) (bufOf (outWords sp bufs args))) ∧
    (∀ k, isPtrAt sp.params k = true → ∀ n < 128,
      (bufOf (bufs k))[n]? = some (ofBits (st.cu.mem.vm.mem.get (bases k + n)))) ∧
    ∀ inp : Inputs, (∀ k, inp.releases k = []) →
      ∃ v, Reach (mstep cfg Table.forms5 inp) noExit st (.halt v) ∧
        (∀ o, Reach (mstep cfg Table.forms5 inp) noExit st o → o.Done → o = .halt v) ∧
        (∀ n < 128, (bufOf (outWords sp bufs args))[n]? =
          some (ofBits (v.cu.mem.vm.mem.get (bases sp.out + n)))) ∧
        (∀ x, x < bases sp.out ∨ bases sp.out + 128 ≤ x →
          v.cu.mem.vm.mem.get x = st.cu.mem.vm.mem.get x)

/-- **`ew_tv3_entry`**: the TV3 theorem at the entry, from the per-kernel checks (no code
object). -/
theorem ew_tv3_entry {D : LeanNanoLlvm.AST.Definition} {dl : LeanNanoLlvm.AST.DataLayout}
    {sp : EWSpec} {body : Array (BitVec 32)} {r : TgtResult}
    (hsrc : Source.srcAnalyze D dl = some sp)
    (hk : EWKernel sp.params body r) (hjoin : rnormE sp.expr = rnormE r.expr)
    (hout : r.out = sp.out) (hwf : sp.wf = true) (hkr : r.kargRead ≤ 4096)
    (hloads : ∀ k ∈ r.loads, isPtrAt sp.params k = true) (hlen : sp.params.length ≤ 2 ^ 20) :
    EWTV3E D dl sp body := by
  have hwf' : isPtrAt sp.params sp.out = true ∧ sp.expr.wf sp.params = true := by
    simpa [EWSpec.wf] using hwf
  refine ⟨⟨satBases, satBases_ok hlen⟩, fun bases bufs args b st h hE => ?_⟩
  refine ⟨fun order hperm => Source.ew_kernel_source hsrc (srcBases_of h) bufs args order hperm,
    fun k hk n hn => ?_, fun inp hrel => ?_⟩
  · rw [bufOf_get _ hn, hE.buf k hk n hn]
  obtain ⟨v, hrun, huniq, hbytes, hframe⟩ :=
    ew_entry_halt h hE hk hkr hloads (hout ▸ hwf'.1) hrel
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
    (ρ' := tgtEnv sp.params st.cu.mem.vm.mem.get (s0E st inp) (n / 4))
    (fun k hk => ?_) (fun i hi => ?_) rfl (fun k hk j hj => ?_) _ hwf'.2
  · exact (s0E_buf h hE inp hk ⟨n / 4, hl⟩).symm
  · exact (s0E_arg hE inp hi _).symm
  · show (if h : j < 32 then bufs k ⟨j, h⟩ else 0) = _
    rw [dif_pos hj]
    exact (s0E_bword h hE inp (isPtrAt_of_isRsrcAt hk) hj _).symm

/-! ## The theorem of the ELF path -/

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

/-- The ELF statement from the statement at the entry and the launch theorem. -/
theorem EWTV3E.toEWTV3 {D : LeanNanoLlvm.AST.Definition} {dl : LeanNanoLlvm.AST.DataLayout}
    {B : ByteArray} {name : String} {sp : EWSpec} {body : Array (BitVec 32)}
    (h : EWTV3E D dl sp body) (F : ObjFacts B name sp.params body) : EWTV3 D dl B name sp F := by
  refine ⟨h.1, fun bases bufs args hc => ?_⟩
  obtain ⟨hs, hin, ht⟩ := h.2 bases bufs args _ _ hc (ew_launch_abiEntry F bufs args hc)
  exact ⟨hs, hin, (ew_launch F hc bufs args).1, ht⟩

/-- **`ew_tv3`**: the TV3 theorem of an elementwise kernel from the per-kernel checks
(`ew_tv3_entry` and the launch theorem). -/
theorem ew_tv3 {D : LeanNanoLlvm.AST.Definition} {dl : LeanNanoLlvm.AST.DataLayout}
    {B : ByteArray} {name : String} {sp : EWSpec} {body : Array (BitVec 32)} {r : TgtResult}
    (hsrc : Source.srcAnalyze D dl = some sp) (F : ObjFacts B name sp.params body)
    (hk : EWKernel sp.params body r) (hjoin : rnormE sp.expr = rnormE r.expr)
    (hout : r.out = sp.out) (hwf : sp.wf = true) (hkr : r.kargRead ≤ 4096)
    (hloads : ∀ k ∈ r.loads, isPtrAt sp.params k = true) (hlen : sp.params.length ≤ 2 ^ 20) :
    EWTV3 D dl B name sp F :=
  (ew_tv3_entry hsrc hk hjoin hout hwf hkr hloads hlen).toEWTV3 F

end RjLLVM.Gen
