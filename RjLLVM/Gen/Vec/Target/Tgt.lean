-- SPDX-License-Identifier: MIT
import RjLLVM.Gen.Vec.Target.Kernel
import RjLLVM.Gen.Vec.Entry
import RjLLVM.Gen.TV3

/-!
# The vector class, target side: the target obligation

**`vTgtOk_of_analyze`**: for a body that `vTgtAnalyze ps` accepts (result `sp`), with the step
facts of its decoded list (`vtgt_body`) and accesses that pass `footOk ps bv`, the text
`ewText body` meets `VTgtOk (ewText body) ps bv sp.stores`.

The steps:

* the entry assumption `VAbiEntry` gives the run invariant of the prologue, the pointers of the
  kernarg segment (`vs0E_argPtr`), the scalar arguments (`vs0E_arg`) and the access permission
  of every access of the analysis (`vabiEntry_acc`);
* `vec_kernel_log` gives the halt, its uniqueness and its bytes `stMem` of the stores;
* `stMem_at`: with `footOk`, byte `n` of buffer `k` after the stores is the byte of the one store
  that covers it (`VStore.hit`), else the entry byte: this is `outByte`; the leaves of the stored
  values read bytes inside their buffers (`VSpec.leavesOk`), so the environment of the machine
  (`venv`) and the environment of the observation (`laneEnv`) give the same values
  (`eval_congr_wf`).
-/

set_option maxRecDepth 100000

namespace RjLLVM.Gen.Vec.Target

open RjLLVM.Gen.Vec
open RjIsa RjIsa.Launch RjIsa.Machine RjIsa.Exec RjIsa.Mem RjIsa.Logic RjIsa.Logic.Cdna5
  RjIsa.Logic.Examples.Cdna5 RjIsa.Logic.Cdna5.Auto
open RjIsa.Logic.Cdna5.MemLift hiding cfg
open RjLLVM.ISA
open RjIsa.Logic.Cdna5.Lift
open RjLLVM.Fill (kernAddr kernAddr_eq loaded_sub wordOf_of_nat)
open RjLLVM.Gen.Target (argPtr kargOff)
open RjIsa.Verify.MachineMem (DataOk)

set_option warn.classDefReducibility false
attribute [local instance high] RjLLVM.ISA.fillRegs
set_option hygiene false in
local notation "cfg" => @WaveConfig.gfx1250R RjLLVM.ISA.fillRegs

/-! ## Expressions read only their leaves and the arguments of their parameters -/

/-- `VExpr.eval_congr` for a well-formed expression: the environments need to agree only on the
arguments of `i32` parameters. -/
theorem eval_congr_wf {ps : List Param} {ρ ρ' : VEnv} (hl : ρ.lane = ρ'.lane)
    (ha : ∀ i, isI32At ps i = true → ρ.arg i = ρ'.arg i) :
    ∀ e : VExpr, e.wf ps = true → (∀ x ∈ e.lds, ρ.mem x.1 (x.2.1 * ρ.lane + x.2.2) =
      ρ'.mem x.1 (x.2.1 * ρ'.lane + x.2.2)) → e.eval ρ = e.eval ρ'
  | .ld p s o, _, h => by simp only [VExpr.eval]; rw [h (p, s, o) (by simp [VExpr.lds])]
  | .arg i, hw, _ => by
    simp only [VExpr.wf] at hw
    simp only [VExpr.eval, ha i hw]
  | .lane, _, _ => by simp only [VExpr.eval, hl]
  | .const .., _, _ => rfl
  | .concat a b, hw, h => by
    simp only [VExpr.wf, Bool.and_eq_true] at hw
    have h1 := eval_congr_wf hl ha a hw.1 fun x hx => h x (by simp [VExpr.lds, hx])
    have h2 := eval_congr_wf hl ha b hw.2 fun x hx => h x (by simp [VExpr.lds, hx])
    simp only [VExpr.eval, h1, h2]
  | .bin _ a b, hw, h => by
    simp only [VExpr.wf, Bool.and_eq_true] at hw
    have h1 := eval_congr_wf hl ha a hw.1.2 fun x hx => h x (by simp [VExpr.lds, hx])
    have h2 := eval_congr_wf hl ha b hw.2 fun x hx => h x (by simp [VExpr.lds, hx])
    simp only [VExpr.eval, h1, h2]
  | .slice _ _ a, hw, h | .sext _ a, hw, h | .shl a _, hw, h | .lshr a _, hw, h
  | .ashr a _, hw, h | .ucvtF32 a, hw, h => by
    simp only [VExpr.wf, Bool.and_eq_true] at hw
    have h1 := eval_congr_wf hl ha a hw.2 fun x hx => h x (by simpa [VExpr.lds] using hx)
    simp only [VExpr.eval, h1]
  | .zext _ a, hw, h | .not a, hw, h => by
    simp only [VExpr.wf] at hw
    have h1 := eval_congr_wf hl ha a hw fun x hx => h x (by simpa [VExpr.lds] using hx)
    simp only [VExpr.eval, h1]

/-! ## The entry state -/

section Entry
variable {code body : Array (BitVec 32)} {ps : List Param} {bv : Nat → VBuf}
  {bases : Nat → Nat} {mem : Nat → Nat → BitVec 8} {args : Nat → BitVec 32} {b : Nat}
  {st : Isa.cdna5.State cfg}

theorem vs0E_exec (hE : VAbiEntry code ps bv bases mem args b st) (inp : Inputs) :
    execOf (s0E st inp) = 0xFFFFFFFF#64 := by
  rw [RjIsa.Logic.Examples.Cdna5.execOf_eq, s0E_readCell, s0E_readCell]
  show pack (hi32 st.slot.wave.exec) (lo32 st.slot.wave.exec) &&& _ = _
  rw [hE.exec]
  decide +kernel

theorem vs0E_kernAddr (hE : VAbiEntry code ps bv bases mem args b st) (inp : Inputs) :
    kernAddr (s0E st inp) = BitVec.ofNat 64 ewKargAddr := by
  rw [kernAddr_eq, s0E_readCell, s0E_readCell, hE.s0, hE.s1]
  decide

/-- The kernarg pointer of a pointer parameter is its base. -/
theorem vs0E_argPtr (hE : VAbiEntry code ps bv bases mem args b st) (inp : Inputs) {k : Nat}
    (hk : isPtrAt ps k = true) (hlt : bases k < 2 ^ 64) :
    argPtr ps st.cu.mem.vm.mem.get (s0E st inp) k = BitVec.ofNat 64 (bases k) := by
  unfold argPtr
  rw [vs0E_kernAddr hE inp, show (BitVec.ofNat 64 ewKargAddr).toNat = ewKargAddr from rfl]
  exact ptr_of_bytes hlt fun i hi => by
    rw [Nat.add_assoc]
    rcases ptr_of_isPtrAt hk with hp | hp
    · exact hE.kargPtr k _ hp (kargOffsets_some (lt_of_isPtrAt hk)) i hi
    · rw [hE.kargRsrc k _ hp (kargOffsets_some (lt_of_isPtrAt hk)) i (by omega)]
      exact rsrcVal_byte _ hi

theorem vs0E_argPtr_toNat (hc : VLaunchContract ps bv bases)
    (hE : VAbiEntry code ps bv bases mem args b st) (inp : Inputs) {k : Nat}
    (hk : isPtrAt ps k = true) (hpos : 0 < (bv k).size) :
    (argPtr ps st.cu.mem.vm.mem.get (s0E st inp) k).toNat = bases k := by
  have hf := hc.fits k hk
  rw [vs0E_argPtr hE inp hk (by omega), BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

/-- The kernarg dword of an `i32` parameter is its argument. -/
theorem vs0E_arg (hE : VAbiEntry code ps bv bases mem args b st) (inp : Inputs) {i : Nat}
    (hi : isI32At ps i = true) :
    wordOf st.cu.mem.vm.mem.get ((kernAddr (s0E st inp)).toNat + kargOff ps i) = args i := by
  rw [vs0E_kernAddr hE inp, show (BitVec.ofNat 64 ewKargAddr).toNat = ewKargAddr from rfl]
  have := wordOf_of_nat (m := st.cu.mem.vm.mem) (a := ewKargAddr + kargOff ps i)
    (x := (args i).toNat) fun j hj => by
      rw [Nat.add_assoc]
      exact hE.kargI32 i _ (i32_of_isI32At hi) (kargOffsets_some (lt_of_isI32At hi)) j hj
  rw [this, BitVec.ofNat_toNat, BitVec.setWidth_eq]

theorem vabiEntry_prologue (hE : VAbiEntry (ewText body) ps bv bases mem args b st) :
    Loaded (BitVec.ofNat 64 b) RjLLVM.Fill.prologueCode st := by
  have := loaded_sub hE.loaded 0 (by rw [ewText_size]; omega) (ewText_prologue body)
  simpa using this

theorem vabiEntry_body (hE : VAbiEntry (ewText body) ps bv bases mem args b st) :
    Loaded (RjLLVM.Gen.Target.ewBodyBase (BitVec.ofNat 64 b)) body st :=
  loaded_sub hE.loaded _ (by rw [ewText_size]; omega) (ewText_body body)

theorem vabiEntry_end (hE : VAbiEntry (ewText body) ps bv bases mem args b st) :
    Loaded (RjLLVM.Gen.Target.ewEndBase (BitVec.ofNat 64 b) body) RjLLVM.Fill.endCode st := by
  have := loaded_sub hE.loaded _ (by rw [ewText_size]; exact Nat.le_refl _) (ewText_end body)
  rw [Nat.mul_add, BitVec.ofNat_add, ← BitVec.add_assoc] at this
  exact this

theorem vabiEntry_minv (hE : VAbiEntry (ewText body) ps bv bases mem args b st) (inp : Inputs) :
    MInv inp (BitVec.ofNat 64 b) RjLLVM.Fill.prologueCode {} st.cu.mem.vm.layout st (s0E st inp)
      st.cu.mem.vm.mem.get :=
  ⟨rfl, rfl, ⟨hE.ready.iss, hE.ready.bank, hE.ready.wm, hE.ready.pend⟩, hE.wait, hE.idle,
    vabiEntry_prologue hE, hE.scripted, rfl⟩

theorem vabiEntry_kargAcc (hE : VAbiEntry code ps bv bases mem args b st) (inp : Inputs) :
    AccessOk st.cu.mem.vm.layout ⟨.read, kernAddr (s0E st inp), 4096⟩ := by
  rw [vs0E_kernAddr hE inp]
  exact ⟨by show ewKargAddr + _ ≤ _; simp only [ewKargAddr]; omega,
    fun i hi => hE.kargOk i (by dsimp only at hi; omega)⟩

/-- Every access that passes `footOk` is allowed, at every lane, and fits the address space. -/
theorem vabiEntry_acc (hc : VLaunchContract ps bv bases)
    (hE : VAbiEntry code ps bv bases mem args b st) (inp : Inputs) {accs : List VAcc}
    (hfoot : footOk ps bv accs = true) :
    ∀ a ∈ accs, ∀ l < 32,
      AccessOk st.cu.mem.vm.layout ⟨accKind a.kind,
        BitVec.ofNat 64 (accAddr ps st.cu.mem.vm.mem.get (s0E st inp) a l), a.size⟩ ∧
      accAddr ps st.cu.mem.vm.mem.get (s0E st inp) a l + a.size ≤ 2 ^ 64 := by
  intro a ha l hl
  obtain ⟨h1, -, -⟩ := footOk_parts hfoot
  obtain ⟨hp, hsz, hin⟩ := h1 a ha
  simp only [VAcc.inBuf, decide_eq_true_eq] at hin
  have hf := hc.fits a.param hp
  have hsl : a.stride * l ≤ a.stride * 31 := Nat.mul_le_mul_left _ (by omega)
  have hA := vs0E_argPtr_toNat hc hE inp hp (by omega)
  have haddr : accAddr ps st.cu.mem.vm.mem.get (s0E st inp) a l =
      bases a.param + (a.stride * l + a.off) := by
    simp only [accAddr, hA]; omega
  rw [haddr]
  have hfit : bases a.param + (a.stride * l + a.off) + a.size ≤ 2 ^ 64 := by omega
  refine ⟨⟨?_, fun i hi => ?_⟩, hfit⟩
  · show (BitVec.ofNat 64 _).toNat + a.size ≤ _
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact hfit
  · show DataOk _ (accKind a.kind) ((BitVec.ofNat 64 _).toNat + i)
    have hi' : i < a.size := hi
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.add_assoc]
    have hb := hE.bufOk a.param hp (a.stride * l + a.off + i) (by omega)
    cases hk : a.kind
    · exact hb.1
    · exact hb.2

end Entry

/-! ## The bytes after the stores -/

section Stores
variable {ps : List Param} {bv : Nat → VBuf} {bases : Nat → Nat} {M : Bytes}
  {s0 : WaveState cfg}

/-- The facts of one store that `footOk` gives: its parameter is a pointer, its lane windows
are inside the buffer and of one stride, and its pointer is the base. -/
structure StFit (ps : List Param) (bv : Nat → VBuf) (bases : Nat → Nat) (M : Bytes)
    (s0 : WaveState cfg) (st : VStore) : Prop where
  ptr : isPtrAt ps st.param = true
  pos : 0 < st.stride
  win : st.off + st.size ≤ st.stride
  inBuf : st.stride * 31 + st.off + st.size ≤ (bv st.param).size
  base : (argPtr ps M s0 st.param).toNat = bases st.param

/-- Two stores to one buffer have one stride and do not overlap at work-item 0. -/
def StApart (s t : VStore) : Prop :=
  s.param = t.param → s.stride = t.stride ∧ (s.off + s.size ≤ t.off ∨ t.off + t.size ≤ s.off)

/-- The buffers are apart. -/
def BufSep (ps : List Param) (bv : Nat → VBuf) (bases : Nat → Nat) : Prop :=
  ∀ j k, isPtrAt ps j = true → isPtrAt ps k = true → j ≠ k →
    bases j + (bv j).size ≤ bases k ∨ bases k + (bv k).size ≤ bases j

theorem hit_some {st : VStore} {k n l j : Nat} (h : st.hit k n = some (l, j)) :
    st.param = k ∧ 0 < st.stride ∧ l = n / st.stride ∧ l < 32 ∧ st.off ≤ n % st.stride ∧
      n % st.stride < st.off + st.size ∧ j = n % st.stride - st.off := by
  unfold VStore.hit at h
  split at h
  · rename_i hc
    cases h
    exact ⟨hc.1, hc.2.1, rfl, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2, rfl⟩
  · cases h

/-- A lane of a store that covers byte `n` of its buffer is the lane of `hit`. -/
theorem hit_of_cover {st : VStore} {k n l : Nat} (hp : st.param = k) (hpos : 0 < st.stride)
    (hw : st.off + st.size ≤ st.stride) (hl : l < 32)
    (h1 : st.stride * l + st.off ≤ n) (h2 : n < st.stride * l + st.off + st.size) :
    st.hit k n = some (l, n - st.stride * l - st.off) := by
  have hq := div_of_window hw h1 h2
  have hdm := Nat.div_add_mod n st.stride
  rw [hq] at hdm
  have hr : n % st.stride = n - st.stride * l := by omega
  unfold VStore.hit
  rw [ite_cond_eq_true _ _ (eq_true ⟨hp, hpos, by rw [hq]; exact hl, by rw [hr]; omega,
    by rw [hr]; omega⟩), hq, hr]

theorem stStep_out {N : Bytes} {st : VStore} {x : Nat}
    (h : ∀ l < 32, ¬ (stAddrs ps M s0 st l ≤ x ∧ x < stAddrs ps M s0 st l + st.size)) :
    stStep ps M s0 N st x = N x :=
  lstoreMem_out fun l hl _ => h l hl

/-- **The bytes of a buffer after the stores** (module docstring). -/
theorem stMem_at (hex : ∀ l < 32, (execOf s0).getLsbD l = true) (hsep : BufSep ps bv bases)
    {k n : Nat} (hk : isPtrAt ps k = true) (hn : n < (bv k).size) :
    ∀ (S : List VStore) (N : Bytes), (∀ st ∈ S, StFit ps bv bases M s0 st) →
      S.Pairwise StApart →
      stMem ps M s0 S N (bases k + n) =
        match S.findSome? (fun s => (s.hit k n).map fun lj => (s, lj)) with
        | some (s, l, j) => stBytes ps M s0 s l j
        | none => N (bases k + n)
  | [], N, _, _ => rfl
  | st :: S, N, hF, hpw => by
    rw [List.pairwise_cons] at hpw
    have hF0 := hF st (List.mem_cons_self ..)
    have ih := stMem_at hex hsep hk hn S (stStep ps M s0 N st)
      (fun t ht => hF t (List.mem_cons_of_mem _ ht)) hpw.2
    show stMem ps M s0 S (stStep ps M s0 N st) (bases k + n) = _
    rw [ih, List.findSome?_cons]
    cases hh : st.hit k n with
    | some lj =>
      obtain ⟨l, j⟩ := lj
      obtain ⟨hpk, hpos, rfl, hl, ho1, ho2, rfl⟩ := hit_some hh
      -- no later store covers the byte
      have hnone : S.findSome? (fun s => (s.hit k n).map fun lj => (s, lj)) = none := by
        rw [List.findSome?_eq_none_iff]
        intro t ht
        cases ht' : t.hit k n with
        | none => rfl
        | some lj' =>
          exfalso
          obtain ⟨l', j'⟩ := lj'
          obtain ⟨htk, -, -, -, h1, h2, -⟩ := hit_some ht'
          obtain ⟨hs, hap⟩ := hpw.1 t ht (hpk.trans htk.symm)
          rw [← hs] at h1 h2
          omega
      simp only [Option.map_some, hnone]
      -- the store's lane
      have hA : ∀ l, stAddrs ps M s0 st l = bases k + (st.stride * l + st.off) := fun l => by
        rw [← hpk]; simp only [stAddrs, hF0.base]; omega
      have hdm := Nat.div_add_mod n st.stride
      generalize hq : n / st.stride = q at hdm hl ⊢
      generalize n % st.stride = r at hdm ho1 ho2 ⊢
      show lstoreMem N (execOf s0) (stAddrs ps M s0 st) st.size (stBytes ps M s0 st)
        (bases k + n) = _
      rw [lstoreMem_lane (l := q) hl (hex q hl) (by rw [hA]; omega) (fun l' hl' _ hc => by
        rw [hA] at hc
        exact (div_of_window hF0.win (n := n) (l := l') (by omega) (by omega)).symm.trans hq)]
      rw [hA]
      congr 1
      omega
    | none =>
      simp only [Option.map_none]
      cases hfs : S.findSome? (fun s => (s.hit k n).map fun lj => (s, lj)) with
      | some _ => rfl
      | none =>
        refine stStep_out fun l hl hc => ?_
        have hsl : st.stride * l ≤ st.stride * 31 := Nat.mul_le_mul_left _ (by omega)
        have hA : stAddrs ps M s0 st l = bases st.param + (st.stride * l + st.off) := by
          simp only [stAddrs, hF0.base]; omega
        rw [hA] at hc
        by_cases hpk : st.param = k
        · subst hpk
          have := hit_of_cover rfl hF0.pos hF0.win hl (n := n) (by omega) (by omega)
          rw [hh] at this
          cases this
        · have hin := hF0.inBuf
          rcases hsep _ _ hF0.ptr hk hpk with h | h <;> omega

/-- **The frame of the stores**: a byte outside every buffer keeps its value. -/
theorem stMem_frame (S : List VStore) (hF : ∀ st ∈ S, StFit ps bv bases M s0 st) {x : Nat}
    (hx : ∀ k, isPtrAt ps k = true → x < bases k ∨ bases k + (bv k).size ≤ x) (N : Bytes) :
    stMem ps M s0 S N x = N x := by
  refine stMem_out S N fun st hst l hl _ hc => ?_
  have hF0 := hF st hst
  have hsl : st.stride * l ≤ st.stride * 31 := Nat.mul_le_mul_left _ (by omega)
  have hA : stAddrs ps M s0 st l = bases st.param + (st.stride * l + st.off) := by
    simp only [stAddrs, hF0.base]; omega
  rw [hA] at hc
  have hin := hF0.inBuf
  rcases hx st.param hF0.ptr with h | h <;> omega

end Stores

/-! ## The facts of `footOk` for the stores -/

/-- The writes of a list that passes `footOk` are pairwise apart. -/
theorem footOk_pairwise {ps : List Param} {bv : Nat → VBuf} {accs : List VAcc}
    (h : footOk ps bv accs = true) :
    accs.Pairwise fun a b => a.kind = .write → b.kind = .write → a.param = b.param →
      a.stride = b.stride ∧ a.apart b = true := by
  obtain ⟨-, hwin, hap⟩ := footOk_parts h
  rw [List.pairwise_iff_getElem]
  intro i j hi hj hij hka hkb hp
  have hma : accs[i] ∈ accs := List.getElem_mem hi
  have hmb : accs[j] ∈ accs := List.getElem_mem hj
  exact ⟨((hwin _ hma (written_of_mem hma hka)).2 _ hmb hp.symm).symm,
    hap i j _ _ (by omega) (List.getElem?_eq_getElem hi) (List.getElem?_eq_getElem hj) hka hkb hp⟩

theorem stores_pairwise {ps : List Param} {bv : Nat → VBuf} {sp : VSpec}
    (h : footOk ps bv sp.accs = true) (hsub : (sp.stores.map VStore.acc).Sublist sp.accs) :
    sp.stores.Pairwise StApart := by
  have := (footOk_pairwise h).sublist hsub
  rw [List.pairwise_map] at this
  refine this.imp fun {s t} hst hp => ?_
  obtain ⟨h1, h2⟩ := hst rfl rfl hp
  simp only [VAcc.apart, VStore.acc, Bool.or_eq_true] at h2
  rcases h2 with h2 | h2
  · exact ⟨h1, .inl (of_decide_eq_true h2)⟩
  · exact ⟨h1, .inr (of_decide_eq_true h2)⟩

/-! ## The target obligation -/

set_option maxHeartbeats 1000000 in
/-- **The target obligation of an analysed body** (module docstring). -/
theorem vTgtOk_of_analyze {ps : List Param} {body : Array (BitVec 32)} {sp : VSpec}
    (htgt : vTgtAnalyze ps body = some sp)
    (hfacts : ∀ P, vTgtDecode body = some P → ∀ b, VBodyFacts b body 0 P)
    {bv : Nat → VBuf} (hfoot : footOk ps bv sp.accs = true) :
    VTgtOk (ewText body) ps bv sp.stores := by
  intro bases mem args b st hc hE inp hrel
  obtain ⟨-, P, A, hP, hA, hsp, -, hso, hlv⟩ := vTgtAnalyze_spec htgt
  have hsub : (sp.stores.map VStore.acc).Sublist sp.accs := by
    rw [hsp]; exact run_sub P hA (List.nil_sublist _)
  have hm : (s0E st inp).mode = 0xF0#32 := hE.mode
  obtain ⟨v, hrun, huniq, hmem, -⟩ := vec_kernel_log hrel (fun _ => True) (fun _ => True)
    (fun _ => True) (vabiEntry_minv hE inp) hE.pc (vabiEntry_body hE) (vabiEntry_end hE)
    (by decide) (fun l hl => by rw [s0E_readCell]; exact hE.v0 l hl)
    (fun l hl => by rw [vs0E_exec hE]; revert l; decide) hm htgt hP (hfacts P hP)
    (vabiEntry_kargAcc hE inp) (vabiEntry_acc hc hE inp hfoot)
  -- the facts of the stores
  obtain ⟨h1, hwin, -⟩ := footOk_parts hfoot
  have hF : ∀ st' ∈ sp.stores,
      StFit ps bv bases st.cu.mem.vm.mem.get (s0E st inp) st' := fun st' hst => by
    have hm' : st'.acc ∈ sp.accs := hsub.subset (List.mem_map_of_mem hst)
    obtain ⟨hp, hsz, hin⟩ := h1 _ hm'
    obtain ⟨hw, -⟩ := hwin _ hm' (written_of_mem hm' rfl)
    simp only [VAcc.inBuf, VAcc.windowed, VStore.acc, Bool.and_eq_true] at hin hw hsz hp
    have hin' := of_decide_eq_true hin
    exact ⟨hp, of_decide_eq_true hw.1, of_decide_eq_true hw.2, hin',
      vs0E_argPtr_toNat hc hE inp hp (by omega)⟩
  have hpw := stores_pairwise hfoot hsub
  have hex : ∀ l < 32, (execOf (s0E st inp)).getLsbD l = true := fun l hl => by
    rw [vs0E_exec hE]; revert l; decide
  refine ⟨v, hrun, huniq, fun k hk n hn => ?_, fun x hx => ?_⟩
  · rw [hmem, stMem_at hex hc.sep hk hn _ _ hF hpw]
    unfold outByte
    cases hfs : sp.stores.findSome? (fun s => (s.hit k n).map fun lj => (s, lj)) with
    | none => exact hE.buf k hk n hn
    | some x =>
      obtain ⟨s, l, j⟩ := x
      obtain ⟨s', hs', he⟩ := List.exists_of_findSome?_eq_some hfs
      cases hh : s'.hit k n with
      | none => rw [hh] at he; cases he
      | some lj =>
        rw [hh] at he
        cases he
        obtain ⟨-, -, -, hl, -⟩ := hit_some hh
        have hps : sp.params = ps := by rw [hsp]
        have hwf : s.val.wf ps = true := by
          simp only [VSpec.storesOk, List.all_eq_true, Bool.and_eq_true] at hso
          have := (hso s hs').1
          simp only [VStore.wf, Bool.and_eq_true, hps] at this
          exact this.1
        have hleaf : ∀ x ∈ s.val.lds, ∃ a ∈ sp.accs, a.param = x.1 ∧ a.stride = x.2.1 ∧
            a.off ≤ x.2.2 ∧ x.2.2 < a.off + a.size := by
          intro x hx
          obtain ⟨p, s1, o⟩ := x
          simp only [VSpec.leavesOk, List.all_eq_true] at hlv
          have := hlv s hs' (p, s1, o) hx
          simp only [List.any_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at this
          obtain ⟨a, ha, hh⟩ := this
          exact ⟨a, ha, hh.1.1.1.1, hh.1.1.2, hh.1.2, hh.2⟩
        have hval : s.val.eval (venv ps st.cu.mem.vm.mem.get (s0E st inp) l) =
            s.val.eval (laneEnv mem args l) := by
          refine eval_congr_wf (ρ := venv ps st.cu.mem.vm.mem.get (s0E st inp) l)
            (ρ' := laneEnv mem args l) rfl (fun i hi => vs0E_arg hE inp hi) s.val hwf fun x hx => ?_
          obtain ⟨a, ha, hp1, hs1, ho1, ho2⟩ := hleaf x hx
          obtain ⟨p, s1, o⟩ := x
          dsimp only at hp1 hs1 ho1 ho2 ⊢
          subst hp1 hs1
          obtain ⟨hp, hlt⟩ := footOk_inBuf hfoot ha hl (n := a.stride * l + o) ⟨by omega, by omega⟩
          show st.cu.mem.vm.mem.get ((argPtr ps _ _ a.param).toNat + (a.stride * l + o)) =
            mem a.param (a.stride * l + o)
          rw [vs0E_argPtr_toNat hc hE inp hp (by omega)]
          exact hE.buf _ hp _ hlt
        simp only [stBytes, VExpr.byte, VExpr.eval, hval]
  · rw [hmem, stMem_frame _ hF hx]

/-- **The target obligation from two Boolean checks**: the step facts of the decoded body
(`vtgt_body`) and `footOk` of the analysis result (`decide +kernel`). -/
theorem vTgtOk_of_check {ps : List Param} {body : Array (BitVec 32)} {bv : Nat → VBuf}
    (hfacts : ∀ P, vTgtDecode body = some P → ∀ b, VBodyFacts b body 0 P)
    (hc : ((vTgtAnalyze ps body).map fun sp => footOk ps bv sp.accs) = some true) :
    ∃ sp, vTgtAnalyze ps body = some sp ∧ VTgtOk (ewText body) ps bv sp.stores := by
  cases h : vTgtAnalyze ps body with
  | none => rw [h] at hc; cases hc
  | some sp =>
    rw [h, Option.map_some, Option.some.injEq] at hc
    exact ⟨sp, rfl, vTgtOk_of_analyze h hfacts hc⟩

end RjLLVM.Gen.Vec.Target
