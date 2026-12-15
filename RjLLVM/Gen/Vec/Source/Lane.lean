-- SPDX-License-Identifier: MIT
import RjLLVM.Gen.Vec.Source.Steps
import RjLLVM.Gen.Vec.Source.Values

/-!
# One work-item of the vector class

`vrun_detHalts`: from a state whose only frame runs the decoded instructions `is` (registers that
agree with the abstract context, `VCtxOk`), the run is the call's only behaviour and ends with the
memory whose `out` bytes are those of the launch window `b` with the one store of the kernel
written at byte `stride * l` (`storeBytes`), if `absRun` maps `is` to the final abstract state.
The proof is an induction over `is`; each shape has one step rule.
-/

set_option linter.unusedSimpArgs false

namespace RjLLVM.Gen.Vec.Source

open LeanNanoLlvm LeanNanoLlvm.AST LeanNanoLlvm.Semantics RjLLVM.LLVM RjLLVM.Gen.Vec
open RjLLVM.LLVM.Fill (ofBits wrBytes laneCfg)
open RjLLVM.Gen.Source (basePtr MM isWid_eq leaf_reg detHalts_next detHalts_exec exec_gep ncf_gep
  ncf_wid conv_ok DlFacts SInstr widName)
open RjLLVM.LLVM.Projection (exec_widE)
open RjLLVM.CheckedModule (libNames)

/-! ## Decoding -/

theorem decodeLid_sound {e : Exp} {r : RawId} (h : decodeLid e = some r) : e = lid r := by
  unfold decodeLid at h; split at h <;> cases h; rfl

theorem VElem.ofTy_sound {t : LlvmType} {e : VElem} (h : VElem.ofTy t = some e) : e.ty = t := by
  unfold VElem.ofTy at h
  split at h
  · split at h <;> cases h; rfl
  · cases h; rfl
  · cases h

theorem VElem.ofTy_intOk {t : LlvmType} {w : Nat} (h : VElem.ofTy t = some (.int w)) :
    VElem.intOk w = true := by
  unfold VElem.ofTy at h
  split at h
  · split at h
    · cases h; assumption
    · cases h
  · cases h
  · cases h

theorem decode_sound {dl : DataLayout} {x : InstructionId × Instruction} {v : VI}
    (h : decode dl x = some v) :
    v.enc = x := by
  unfold decode at h
  split at h
  · split at h <;> cases h; rename_i hw; rw [isWid_eq hw]; rfl
  · split at h
    · split at h
      · rename_i hc; obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hc; cases h; rfl
      · cases h
    · cases h
  · split at h <;> cases h; rfl
  · split at h
    · rename_i hc; obtain ⟨rfl, rfl⟩ := hc; cases h; rfl
    · cases h
  · split at h <;> cases h; rfl
  · cases h; rfl
  · obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.1 h
    simp [VI.enc, VElem.ofTy_sound he, lid]
  · cases h

theorem decodeAll_sound {dl : DataLayout} :
    ∀ {xs : List (InstructionId × Instruction)} {vs : List VI}, decodeAll dl xs = some vs →
      vs.map VI.enc = xs
  | [], vs, h => by simp only [decodeAll, Option.some.injEq] at h; subst h; rfl
  | x :: xs, vs, h => by
    simp only [decodeAll] at h
    split at h
    · rename_i s ss' h1 h2
      cases h
      simp [decode_sound h1, decodeAll_sound h2]
    · cases h

/-! ## The abstract run -/

/-- The parts of the abstract state that grow. -/
def AState.Le (s t : AState) : Prop :=
  s.accs <+: t.accs ∧ s.stores <+: t.stores ∧ s.aligns <+: t.aligns

theorem AState.Le.refl (s : AState) : s.Le s :=
  ⟨List.prefix_refl _, List.prefix_refl _, List.prefix_refl _⟩

theorem AState.Le.trans {s t u : AState} (h1 : s.Le t) (h2 : t.Le u) : s.Le u :=
  ⟨h1.1.trans h2.1, h1.2.1.trans h2.2.1, h1.2.2.trans h2.2.2⟩

theorem absStep_le {s s' : AState} {i : VI} (h : absStep s i = some s') : s.Le s' := by
  cases i <;> simp only [absStep] at h <;> (repeat' split at h) <;>
    first
    | (cases h; exact ⟨List.prefix_refl _, List.prefix_refl _, List.prefix_refl _⟩)
    | (cases h; exact ⟨List.prefix_append _ _, List.prefix_refl _, List.prefix_append _ _⟩)
    | (cases h; exact ⟨List.prefix_append _ _, List.prefix_append _ _, List.prefix_append _ _⟩)
    | cases h

theorem absRun_le : ∀ (is : List VI) (s sf : AState), absRun s is = some sf → s.Le sf
  | [], s, sf, h => by simp only [absRun, Option.some.injEq] at h; subst h; exact .refl _
  | i :: is, s, sf, h => by
    simp only [absRun] at h
    split at h
    · rename_i s' hs; exact (absStep_le hs).trans (absRun_le is s' sf h)
    · cases h

/-! ## Concrete registers -/

/-- The value of an abstract register in work-item `l`, buffer `k` at allocation `ι k + 1`. -/
def VAV.conc (ι : Nat → Nat) (ρ : VEnv) (bases : Nat → BitVec 64) (l : Nat) : VAV → RegisterValue
  | .lane => .bv 32 (.value (BitVec.ofNat 32 l))
  | .idx => .bv 64 (.value (BitVec.ofNat 64 l))
  | .ptr k => .ptr 1 (.value (basePtr (ι k) (bases k)))
  | .slot k S => .ptr 1 (.value (vslotP (ι k) (bases k) (S * l)))
  | .vec e xs => .vector e.ty (xs.map fun x => e.val (x.eval ρ))

/-- The pointers name pointer parameters; the elements of a vector have the element width. -/
def VAV.okIn (ps : List Param) : VAV → Prop
  | .ptr k => isPtrAt ps k = true
  | .slot k _ => isPtrAt ps k = true
  | .vec e xs => 0 < e.bits ∧ e.bits % 8 = 0 ∧ ∀ x ∈ xs, x.width = e.bits
  | _ => True

/-- The register's value is known: a slot whose 32 work-items stay inside the buffer and below
`2 ^ 63` (an unused slot may be out of bounds; its value is then not needed). -/
def VAV.good (bv : Nat → VBuf) : VAV → Prop
  | .slot k S => S * 31 < (bv k).size ∧ S * 31 < 2 ^ 63
  | _ => True

/-- The registers agree with the abstract registers. -/
structure VCtxOk (ι : Nat → Nat) (ps : List Param) (bv : Nat → VBuf) (ρ : VEnv) (bases : Nat → BitVec 64) (l : Nat)
    (Γ : VCtx) (regs : AssocMap Identifier RegisterValue) : Prop where
  get : ∀ r a, look Γ r = some a → a.good bv → regs.get? (.local_id r) = some (a.conc ι ρ bases l)
  ok : ∀ r a, look Γ r = some a → a.okIn ps

theorem VCtxOk.nil (ι : Nat → Nat) (ps : List Param) (bv : Nat → VBuf) (ρ : VEnv)
    (bases : Nat → BitVec 64) (l : Nat) (regs : AssocMap Identifier RegisterValue) :
    VCtxOk ι ps bv ρ bases l [] regs :=
  ⟨fun _ _ h => by simp [look] at h, fun _ _ h => by simp [look] at h⟩

theorem look_cons (Γ : VCtx) (r r' : RawId) (a : VAV) :
    look ((r, a) :: Γ) r' = if r' = r then some a else look Γ r' := by
  simp only [look, List.lookup]
  by_cases h : r' = r
  · subst h; simp
  · have h' : (r' == r) = false := by simpa using h
    simp [h, h']

theorem VCtxOk.cons {ι : Nat → Nat} {ps : List Param} {bv : Nat → VBuf} {ρ : VEnv} {bases : Nat → BitVec 64}
    {l : Nat} {Γ : VCtx} {regs : AssocMap Identifier RegisterValue}
    (h : VCtxOk ι ps bv ρ bases l Γ regs) (r : RawId) (a : VAV) (v : RegisterValue)
    (hv : a.good bv → v = a.conc ι ρ bases l) (ha : a.okIn ps) :
    VCtxOk ι ps bv ρ bases l ((r, a) :: Γ) (regs.insert (.local_id r) v) := by
  constructor
  · intro r' a' h' hg
    rw [look_cons] at h'
    rw [AssocMap.get?_insert]
    by_cases hr : r' = r
    · subst hr; simp at h' ⊢; subst h'; exact hv hg
    · rw [ite_eq_right hr] at h'
      rw [ite_eq_right (by simpa using Ne.symm hr)]
      exact h.get r' a' h' hg
  · intro r' a' h'
    rw [look_cons] at h'
    by_cases hr : r' = r
    · subst hr; simp at h'; subst h'; exact ha
    · rw [ite_eq_right hr] at h'; exact h.ok r' a' h'

/-! ## The state of a work-item -/

/-- The only frame runs `is` of `D`; the call of the work-item intrinsic is the semantics'
work-item ID and the calls of the intrinsics of `libNames` are the semantics' intrinsics; the
memory is `mem`. -/
structure VLaneSt (D : Definition) (dl : DataLayout) (l : Nat) (st : MachineState)
    (fr : CallFrame) (is : List VI) (mem : MemoryState) : Prop where
  frames : st.frames = [fr]
  code : fr.remainingCode = is.map VI.enc
  defn : fr.defn = D
  term : fr.terminator.2 = .retVoid
  allocas : fr.frameAllocas = []
  allow : st.allowLibcallsFor widName = true
  lib : ∀ f ∈ libNames, st.allowLibcallsFor f = true
  cfg : st.config = laneCfg l
  dl : st.dataLayout = dl
  mem : st.memory = mem

theorem VLaneSt.step {D : Definition} {dl : DataLayout} {l : Nat} {st : MachineState}
    {fr : CallFrame} {i : VI} {is : List VI} {mem : MemoryState}
    (h : VLaneSt D dl l st fr (i :: is) mem) (regs : AssocMap Identifier RegisterValue)
    {mem' mem'' : MemoryState} (hm : mem'' = mem') :
    VLaneSt D dl l (st.withFramesAndMemory [fr.advance (is.map VI.enc) regs fr.frameAllocas] mem'')
      (fr.advance (is.map VI.enc) regs fr.frameAllocas) is mem' := by
  subst hm
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := h
  rcases st with ⟨⟩
  rcases fr with ⟨⟩
  exact ⟨rfl, rfl, h3, h4, h5, h6, h7, h8, h9, rfl⟩

theorem advance_regs (fr : CallFrame) (c : Code) (regs : AssocMap Identifier RegisterValue)
    (a : List AllocId) : (fr.advance c regs a).registers = regs := by
  rcases fr with ⟨⟩; rfl


/-! ## Helpers of the steps -/

/-- The instruction is one `decode` gives: the name of a min/max call is its operation's. -/
def VI.decOk : VI → Prop
  | .mm _ f k n w .. => vmmName f = some (k, n, w)
  | _ => True

theorem decode_ok {dl : DataLayout} {x : InstructionId × Instruction} {v : VI}
    (h : decode dl x = some v) : v.decOk := by
  unfold decode at h
  split at h
  · split at h <;> cases h; trivial
  · split at h
    · rename_i k n' w' hk
      split at h
      · rename_i hc; obtain ⟨rfl, rfl, -, -, -, -⟩ := hc; cases h; exact hk
      · cases h
    · cases h
  · split at h <;> cases h; trivial
  · split at h
    · cases h; trivial
    · cases h
  · split at h <;> cases h; trivial
  · cases h; trivial
  · obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.1 h; trivial
  · cases h

theorem decodeAll_ok {dl : DataLayout} : ∀ {xs : List (InstructionId × Instruction)} {vs : List VI},
    decodeAll dl xs = some vs → ∀ v ∈ vs, v.decOk
  | [], vs, h => by simp only [decodeAll, Option.some.injEq] at h; subst h; simp
  | x :: xs, vs, h => by
    simp only [decodeAll] at h
    split at h
    · rename_i s ss' h1 h2
      cases h
      intro v hv
      rcases List.mem_cons.1 hv with rfl | hv
      · exact decode_ok h1
      · exact decodeAll_ok h2 v hv
    · cases h

/-- The facts `footOk` gives on one access. -/
theorem acc_facts {ps : List Param} {bv : Nat → VBuf} {accs : List VAcc}
    (h : footOk ps bv accs = true) {a : VAcc} (ha : a ∈ accs) :
    isPtrAt ps a.param = true ∧ 0 < a.size ∧ a.stride * 31 + a.off + a.size ≤ (bv a.param).size := by
  obtain ⟨h1, -, -⟩ := footOk_parts h
  obtain ⟨hp, hs, hb⟩ := h1 a ha
  simp only [VAcc.inBuf, decide_eq_true_eq] at hb
  exact ⟨hp, hs, hb⟩

theorem align_of {aligns : List (Nat × Nat)} {bv : Nat → VBuf} (h : alignOk bv aligns = true)
    {k a : Nat} (hm : (k, a) ∈ aligns) : (bv k).align % a = 0 := by
  simp only [alignOk, List.all_eq_true, beq_iff_eq] at h
  exact h _ hm

theorem vslot_addr (B : BitVec 64) (a : Nat) (h : B.toNat + a < 2 ^ 64) :
    (B + BitVec.ofNat 64 a).toNat = B.toNat + a := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : a < 2 ^ 64),
    Nat.mod_eq_of_lt h]

/-- **An access of `sz` bytes at slot `S * l` of buffer `k`** is valid. -/
theorem verify_slotV {ps : List Param} {out : Nat} {bv : Nat → VBuf} {bases : Nat → BitVec 64}
    (L : VLayout ps out bv bases)
    (bytes : Nat → Array MemByte) (hB : VSrcBases ps bv bases) {k S sz a l : Nat}
    (hk : isPtrAt ps k = true) (hl : l < 32) (hbd : S * 31 + sz ≤ (bv k).size) (hsz : 0 < sz)
    (ha : 0 < a) (hSa : S % a = 0) (hal : (bv k).align % a = 0) (isStore : Bool) :
    (L.M bytes).verifyMemAccess (vslotP (L.ι k) (bases k) (S * l)) sz a isStore =
      .ok (vbufObj (L.ι k + 1) (bases k) (bv k) (bytes k), S * l) := by
  have hSl : S * l ≤ S * 31 := Nat.mul_le_mul_left _ (by omega)
  have hfit := hB.fits k hk
  apply verify_acc _ (L.ι k) _ _ _ _ _ _ _ _ (L.get bytes k hk) (L.inacc bytes) rfl
    (vslot_addr _ _ (by omega)) ha _ (by omega)
  have h1 : a ∣ (bases k).toNat :=
    Nat.dvd_trans (Nat.dvd_of_mod_eq_zero hal) (Nat.dvd_of_mod_eq_zero (hB.align k hk))
  have h2 : a ∣ S * l := Nat.dvd_trans (Nat.dvd_of_mod_eq_zero hSa) (Nat.dvd_mul_right S l)
  exact Nat.mod_eq_zero_of_dvd (Nat.dvd_add h1 h2)

theorem slotOf_reg {ι : Nat → Nat} {ps : List Param} {bv : Nat → VBuf} {ρ : VEnv}
    {bases : Nat → BitVec 64}
    {l : Nat} {Γ : VCtx} {regs : AssocMap Identifier RegisterValue}
    (hΓ : VCtxOk ι ps bv ρ bases l Γ regs) {q : RawId} {k S : Nat}
    (h : slotOf (look Γ q) = some (k, S)) (hg : S * 31 < (bv k).size ∧ S * 31 < 2 ^ 63) :
    isPtrAt ps k = true ∧
      regs.get? (.local_id q) = some (.ptr 1 (.value (vslotP (ι k) (bases k) (S * l)))) := by
  cases hq : look Γ q with
  | none => rw [hq] at h; cases h
  | some a =>
    rw [hq] at h
    cases a with
    | slot k' S' =>
      simp only [slotOf, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨hΓ.ok q _ hq, hΓ.get q _ hq hg⟩
    | ptr k' =>
      simp only [slotOf, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      refine ⟨hΓ.ok q _ hq, ?_⟩
      rw [hΓ.get q _ hq trivial, Nat.zero_mul, vslotP_zero]; rfl
    | lane => cases h
    | idx => cases h
    | vec _ _ => cases h

/-- The bytes of the store `s` in the environment `ρ`. -/
def storeBytes (s : VStore) (ρ : VEnv) : Array MemByte :=
  Array.ofFn (n := s.size) fun j => ofBits (BitVec.ofNat 8 ((s.val.byte j).eval ρ))

theorem ofFn_congr {α : Type} {n m : Nat} (h : n = m) (f : Nat → α) :
    Array.ofFn (n := n) (fun j => f j.val) = Array.ofFn (n := m) (fun j => f j.val) := by
  subst h; rfl

theorem zip_bin (ρ : VEnv) (o : VBin) {w : Nat} :
    ∀ xs ys : List VExpr, (∀ x ∈ xs, x.width = w) →
      (List.zipWith (VExpr.bin o) xs ys).map (fun z => BitVec.ofNat w (z.eval ρ)) =
        List.zipWith o.f (xs.map fun x => BitVec.ofNat w (x.eval ρ))
          (ys.map fun y => BitVec.ofNat w (y.eval ρ))
  | [], _, _ => rfl
  | _ :: _, [], _ => rfl
  | x :: xs, y :: ys, h => by
    simp only [List.zipWith_cons_cons, List.map_cons]
    rw [bin_bv ρ o x y (h x (by simp)), zip_bin ρ o xs ys (fun z hz => h z (by simp [hz]))]

theorem zip_bin_width (o : VBin) {w : Nat} :
    ∀ xs ys : List VExpr, (∀ x ∈ xs, x.width = w) →
      ∀ z ∈ List.zipWith (VExpr.bin o) xs ys, z.width = w
  | [], _, _ => by simp
  | _ :: _, [], _ => by simp
  | x :: xs, y :: ys, h => by
    intro z hz
    simp only [List.zipWith_cons_cons, List.mem_cons] at hz
    rcases hz with rfl | hz
    · exact h x (by simp)
    · exact zip_bin_width o xs ys (fun z hz => h z (by simp [hz])) z hz

theorem zipWith_length_eq {α β γ : Type} (f : α → β → γ) (xs : List α) (ys : List β) (n : Nat)
    (hx : xs.length = n) (hy : ys.length = n) : (List.zipWith f xs ys).length = n := by
  simp [List.length_zipWith, hx, hy]

theorem isLE_of {dl : DataLayout} (hdl : DlFacts dl) : dl.isLittleEndian = true := by
  simp [DataLayout.isLittleEndian, hdl.le]


/-! ## Reading the launch bytes -/

theorem read_vbuf (id : Nat) (B : BitVec 64) (b : VBuf) (bs : Array MemByte) (off len t : Nat)
    (ht : t < len) :
    (MemoryState.readObjectBytes (vbufObj id B b bs) off len).getD t MemByte.poison =
      bs.getD (off + t) MemByte.poison := by
  simp [MemoryState.readObjectBytes, vbufObj, Array.getD_eq_getD_getElem?, ht]

theorem bytesOf_getD (bv : Nat → VBuf) (mem : Nat → Nat → BitVec 8) (k n : Nat)
    (hn : n < (bv k).size) : (bytesOf bv mem k).getD n MemByte.poison = ofBits (mem k n) := by
  simp [bytesOf, Array.getD_eq_getD_getElem?, hn]

theorem idx_split {w c : Nat} (hw : w = 8 * c) (i kk : Nat) :
    (i * w + kk) / 8 = i * c + kk / 8 ∧ (i * w + kk) % 8 = kk % 8 := by
  subst hw
  have : i * (8 * c) + kk = kk + 8 * (i * c) := by rw [Nat.mul_left_comm]; omega
  rw [this, Nat.add_mul_div_left _ _ (by decide), Nat.add_mul_mod_self_left]
  exact ⟨by omega, rfl⟩

theorem intOk_cases {w : Nat} (h : VElem.intOk w = true) : w = 8 ∨ w = 16 ∨ w = 32 := by
  simp only [VElem.intOk, Bool.or_eq_true, beq_iff_eq] at h
  omega

theorem prefix_single {α : Type} {xs : List α} {x y : α} (h : xs ++ [x] <+: [y]) :
    xs = [] ∧ x = y := by
  have hl := h.length_le
  simp only [List.length_append, List.length_cons, List.length_nil] at hl
  have hx : xs = [] := List.eq_nil_of_length_eq_zero (by omega)
  subst hx
  have := h.eq_of_length rfl
  simp only [List.nil_append, List.cons.injEq] at this
  exact ⟨rfl, this.1⟩


/-! ## The run of a work-item -/

/-- The memory of work-item `l` in abstract state `s`: the `out` bytes `b` before the store,
`bF` after it. -/
abbrev laneMem {ps : List Param} {out : Nat} {bv : Nat → VBuf} {bases : Nat → BitVec 64}
    (L : VLayout ps out bv bases)
    (mem : Nat → Nat → BitVec 8) (b bF : Array MemByte) (s : AState) : MemoryState :=
  vmemE L mem (if s.stores.isEmpty then b else bF)

/-- The hypotheses of the run of work-item `l` that do not change along the run. -/
structure RunHyp (D : Definition) (dl : DataLayout) (ps : List Param) (out : Nat)
    (bv : Nat → VBuf) (bases : Nat → BitVec 64) (mem : Nat → Nat → BitVec 8)
    (b : Array MemByte) (l : Nat) (sf : AState) (st0 : VStore) : Prop where
  hl : l < 32
  phi : D.phisChoiceFree = true
  nr : D.prototype.isNoReturn = false
  ret : D.retType? = some .void
  hdl : DlFacts dl
  hB : VSrcBases ps bv bases
  foot : footOk ps bv sf.accs = true
  al : alignOk bv sf.aligns = true
  str : ∀ a ∈ sf.accs, a.stride * 31 < 2 ^ 63
  hsf : sf.stores = [st0]
  hout : st0.param = out
  launch : ∀ a ∈ sf.accs, a.param = out → a.kind = .read → ∀ n, a.Covers l n →
    b[n]? = some (ofBits (mem out n))

/-- The launch bytes of a read window of work-item `l`. -/
theorem RunHyp.byte {D : Definition} {dl : DataLayout} {ps : List Param} {out : Nat}
    {bv : Nat → VBuf} {bases : Nat → BitVec 64} {mem : Nat → Nat → BitVec 8}
    {b : Array MemByte} {l : Nat} {sf : AState} {st0 : VStore}
    (H : RunHyp D dl ps out bv bases mem b l sf st0) {k S sz : Nat}
    (ha : (⟨k, .read, S, 0, sz⟩ : VAcc) ∈ sf.accs) {t : Nat} (ht : t < sz) :
    (if k = out then b else bytesOf bv mem k).getD (S * l + t) MemByte.poison =
      ofBits (mem k (S * l + t)) := by
  obtain ⟨-, -, hin⟩ := acc_facts H.foot ha
  have hSl : S * l ≤ S * 31 := Nat.mul_le_mul_left _ (by have := H.hl; omega)
  by_cases hk : k = out
  · subst hk
    rw [if_pos rfl, Array.getD_eq_getD_getElem?,
      H.launch _ ha rfl rfl (S * l + t) ⟨by simp, by simp; omega⟩]
    rfl
  · rw [if_neg hk]
    exact bytesOf_getD bv mem k _ (by simp at hin; omega)

/-- **The bits of a vector load** of `<n x iw>` at `slot k S` in work-item `l`. -/
theorem load_bits {D : Definition} {dl : DataLayout} {ps : List Param} {out : Nat}
    {bv : Nat → VBuf} {bases : Nat → BitVec 64} {mem : Nat → Nat → BitVec 8}
    {args : Nat → BitVec 32} {b : Array MemByte} {l : Nat} {sf : AState} {st0 : VStore}
    (H : RunHyp D dl ps out bv bases mem b l sf st0) {k S n w : Nat} (hw : VElem.intOk w = true)
    (ha : (⟨k, .read, S, 0, n * (w / 8)⟩ : VAcc) ∈ sf.accs) (id : Nat) (B : BitVec 64) :
    ∀ i kk, i < n → kk < w →
      getLogicalBit dl (MemoryState.readObjectBytes
          (vbufObj id B (bv k) (if k = out then b else bytesOf bv mem k)) (S * l) (n * (w / 8)))
        (i * w + kk) =
      .concrete (((ldElem k S w i).eval (laneEnv mem args l)).testBit kk) none := by
  intro i kk hi hk
  have hw8 : w = 8 * (w / 8) := by rcases intOk_cases hw with rfl | rfl | rfl <;> rfl
  obtain ⟨h1, h2⟩ := idx_split hw8 i kk
  have ht : i * (w / 8) + kk / 8 < n * (w / 8) := by
    have : (i + 1) * (w / 8) ≤ n * (w / 8) := Nat.mul_le_mul_right _ hi
    rw [Nat.succ_mul] at this
    have : kk / 8 < w / 8 := by omega
    omega
  rw [getLogicalBit_le (isLE_of H.hdl), h1, h2, read_vbuf _ _ _ _ _ _ _ ht, H.byte ha ht,
    getBit_ofBits _ (Nat.mod_lt _ (by decide)), ldElem,
    ldN_testBit _ _ _ _ _ _ (by omega)]
  simp only [laneEnv]


/-- **The run of work-item `l`** (module docstring). -/
theorem vrun_detHalts {D : Definition} {dl : DataLayout} {ps : List Param} {out : Nat}
    {bv : Nat → VBuf} {bases : Nat → BitVec 64} {mem : Nat → Nat → BitVec 8}
    {args : Nat → BitVec 32} {b : Array MemByte} {l : Nat} {sf : AState} {st0 : VStore}
    (L : VLayout ps out bv bases) (H : RunHyp D dl ps out bv bases mem b l sf st0) :
    ∀ (is : List VI) (s : AState) (st : MachineState) (fr : CallFrame),
      absRun s is = some sf → (∀ v ∈ is, v.decOk) → (∀ v ∈ is, v.dlOk dl = true) →
      (s.stored = false → s.stores = []) →
      VLaneSt D dl l st fr is (laneMem L mem b
        (wrBytes b (st0.stride * l + st0.off) (storeBytes st0 (laneEnv mem args l))) s) →
      VCtxOk L.ι ps bv (laneEnv mem args l) bases l s.Γ fr.registers →
      Config.WellFormed (.running st) →
      DetHalts .void (vmemE L mem
        (wrBytes b (st0.stride * l + st0.off) (storeBytes st0 (laneEnv mem args l)))) (.running st)
  | [], s, st, fr, hrun, _, _, _, hS, _, hwf => by
    simp only [absRun, Option.some.injEq] at hrun
    subst hrun
    have hiff := Step.retVoid_top_iff (tid := fr.terminator.1) hS.frames
      (by rw [hS.code]; rfl) (by rw [hS.defn]; exact H.ret) (by rw [← hS.term])
      (hnr := by rw [hS.defn]; exact H.nr)
    refine detHalts_next hiff hwf fun _ => ?_
    rw [hS.allocas, freeAllocaList, hS.mem, laneMem, H.hsf]
    exact .halted
  | i :: is, s, st, fr, hrun, hdec, hdlo, hinv, hS, hΓ, hwf => by
    simp only [absRun] at hrun
    cases hs : absStep s i with
    | none => rw [hs] at hrun; cases hrun
    | some s' =>
    rw [hs] at hrun
    have hle := absRun_le is s' sf hrun
    have hdec' : ∀ v ∈ is, v.decOk := fun v hv => hdec v (List.mem_cons_of_mem _ hv)
    have hdlo' : ∀ v ∈ is, v.dlOk dl = true := fun v hv => hdlo v (List.mem_cons_of_mem _ hv)
    have hdi := hdec i List.mem_cons_self
    have hdli := hdlo i List.mem_cons_self
    have hphi' : fr.defn.phisChoiceFree = true := by rw [hS.defn]; exact H.phi
    have hl := H.hl
    cases i with
    | wid dst fmf nr site =>
      simp only [absStep, Option.some.injEq] at hs
      subst hs
      refine detHalts_exec (ncf_wid (fmf := fmf) (nr := nr) (site := site) hS.frames
        (by rw [hS.code]; rfl) hphi') (fun o => by
        rw [exec_widE o hS.frames (by rw [hS.code]; rfl) hS.allocas hS.allow
          (by rw [hS.cfg]; rfl) (by omega)]
        exact ⟨rfl, rfl⟩) hwf fun hwf' => ?_
      exact vrun_detHalts L H is _ _ _ hrun hdec' hdlo' hinv (hS.step _ hS.mem)
        (by rw [advance_regs]; exact hΓ.cons dst .lane _ (fun _ => rfl) trivial) hwf'
    | ext dst op src =>
      simp only [absStep] at hs
      split at hs
      · rename_i hc
        simp only [Option.some.injEq] at hs
        subst hs
        simp only [Bool.and_eq_true, beq_iff_eq] at hc
        obtain ⟨hop, hsrc⟩ := hc
        have hiff := Step.conversionOp_leaf_iff hS.frames (by rw [hS.code]; rfl)
          (leaf_reg (hΓ.get src _ hsrc trivial))
          (fun o => conv_ok _ _ _ op hop l hl o)
        refine detHalts_next hiff hwf fun hwf' => ?_
        exact vrun_detHalts L H is _ _ _ hrun hdec' hdlo' hinv (hS.step _ hS.mem)
          (by rw [advance_regs]; exact hΓ.cons dst .idx _ (fun _ => rfl) trivial) hwf'
      · cases hs
    | gep dst flags bt S p i =>
      simp only [absStep] at hs
      split at hs
      · rename_i k hp hi
        simp only [Option.some.injEq] at hs
        subst hs
        have hk : isPtrAt ps k = true := hΓ.ok p _ hp
        have hSz : dl.typeAllocSize bt = S := by
          simpa [VI.dlOk] using hdli
        have hobj : st.memory.resolveObject? (basePtr (L.ι k) (bases k)) =
            some (vbufObj (L.ι k + 1) (bases k) (bv k)
              (if k = out then (if s.stores.isEmpty then b else
                wrBytes b (st0.stride * l + st0.off) (storeBytes st0 (laneEnv mem args l)))
              else bytesOf bv mem k)) := by
          rw [hS.mem]; exact L.get _ k hk
        have hpv := hΓ.get p _ hp trivial
        have hiv := hΓ.get i _ hi trivial
        by_cases hg : S * 31 < (bv k).size ∧ S * 31 < 2 ^ 63
        · have hSl : S * l ≤ S * 31 := Nat.mul_le_mul_left _ (by omega)
          have hgv := vgep_val st.dataLayout (by rw [hS.dl]; exact H.hdl.idx1) bt S
            (by rw [hS.dl]; exact hSz) st.memory flags (L.ι k) (bases k) l _ hobj rfl
            (by simp only [vbufObj]; omega) (H.hB.fits k hk) (by omega) hl
          refine detHalts_exec (ncf_gep (bt := bt) (it := .int 64) hS.frames
            (by rw [hS.code]; rfl) hphi') (fun o => by
            rw [exec_gep (bt := bt) (it := .int 64) o hS.frames
              (by rw [hS.code]; rfl) hpv hiv hgv]
            exact ⟨rfl, rfl⟩) hwf fun hwf' => ?_
          exact vrun_detHalts L H is _ _ _ hrun hdec' hdlo' hinv (hS.step _ hS.mem)
            (by rw [advance_regs]; exact hΓ.cons dst (.slot k S) _ (fun _ => rfl) hk) hwf'
        · obtain ⟨r, hr⟩ := gep_ok st.dataLayout st.memory flags bt (basePtr (L.ι k) (bases k))
            (BitVec.ofNat 64 l)
          refine detHalts_exec (ncf_gep (bt := bt) (it := .int 64) hS.frames
            (by rw [hS.code]; rfl) hphi') (fun o => by
            rw [exec_gep (bt := bt) (it := .int 64) o hS.frames
              (by rw [hS.code]; rfl) hpv hiv hr]
            exact ⟨rfl, rfl⟩) hwf fun hwf' => ?_
          exact vrun_detHalts L H is _ _ _ hrun hdec' hdlo' hinv (hS.step _ hS.mem)
            (by rw [advance_regs]; exact hΓ.cons dst (.slot k S) _ (fun h => absurd h hg) hk)
            hwf'
      · cases hs
    | load dst n w q a =>
      simp only [absStep] at hs
      split at hs
      · rename_i k S hq
        split at hs
        · rename_i hc
          simp only [Option.some.injEq] at hs
          subst hs
          simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, beq_iff_eq] at hc
          obtain ⟨⟨⟨⟨hns, hw⟩, hn⟩, ha⟩, hSa⟩ := hc
          have hacc : (⟨k, .read, S, 0, n * (w / 8)⟩ : VAcc) ∈ sf.accs :=
            hle.1.subset (by simp)
          have halg : (k, a) ∈ sf.aligns := hle.2.2.subset (by simp)
          obtain ⟨hk, hpos, hin⟩ := acc_facts H.foot hacc
          have hst := H.str _ hacc
          simp only at hin hst hpos
          obtain ⟨-, hqv⟩ := slotOf_reg hΓ hq ⟨by omega, hst⟩
          simp only [VI.dlOk, Bool.and_eq_true, beq_iff_eq] at hdli
          obtain ⟨hbits, hstore⟩ := hdli
          have hm : st.memory = vmemE L mem b := by
            rw [hS.mem, laneMem, hinv hns]; rfl
          have hver := verify_slotV L (fun j => if j = out then b else bytesOf bv mem j)
            H.hB hk hl (sz := n * (w / 8)) (by omega) hpos ha hSa (align_of H.al halg) false
          have hw8 : n * w % 8 = 0 := by rcases intOk_cases hw with rfl | rfl | rfl <;> omega
          refine detHalts_load (rv := .vector (.int w) ((List.range n).map fun i =>
              .bv w (.value (BitVec.ofNat w ((ldElem k S w i).eval (laneEnv mem args l))))))
            hS.frames (by rw [hS.code]; rfl) (leaf_reg hqv)
            (by rw [hS.dl, hstore, hm]; exact hver) (fun o => ?_)
            (loadValueChecks_vec _ _ _ _ _) hwf fun hwf' => ?_
          · rw [hS.dl, hstore]
            exact bytesToValue_vec (isLE_of H.hdl) _ _ n w hbits hw8 _
              (load_bits H hw hacc _ _) o
          · refine vrun_detHalts L H is _ _ _ hrun hdec' hdlo' hinv
              (hS.step _ (by rw [hS.mem]; exact bindWildcard_concrete' _ _ _))
              (by
                rw [advance_regs]
                refine hΓ.cons dst _ _ (fun _ => ?_) ?_
                · simp [VAV.conc, VElem.ty, VElem.val, List.map_map]
                · refine ⟨by rcases intOk_cases hw with rfl | rfl | rfl <;> decide,
                    by rcases intOk_cases hw with rfl | rfl | rfl <;> decide, ?_⟩
                  intro x hx
                  simp only [List.mem_map, List.mem_range] at hx
                  obtain ⟨i, -, rfl⟩ := hx
                  simp only [VElem.bits, ldElem, ldN_width]
                  rcases intOk_cases hw with rfl | rfl | rfl <;> rfl) hwf'
        · cases hs
      · cases hs
    | mm dst f k n w fmf a b' nr site =>
      simp only [absStep] at hs
      split at hs
      · rename_i w1 xs w2 ys ha hb
        split at hs
        · rename_i hc
          obtain ⟨hw1, hw2, hxl, hyl⟩ := hc
          subst w1 w2
          simp only [Option.some.injEq] at hs
          subst hs
          have hname : vmmName f = some (k, n, w) := hdi
          obtain ⟨hpos, h8, hxw⟩ := hΓ.ok a _ ha
          obtain ⟨-, -, hyw⟩ := hΓ.ok b' _ hb
          have hav : fr.registers.get? (.local_id a) =
              some (vecVal w (xs.map fun x => BitVec.ofNat w (x.eval (laneEnv mem args l)))) := by
            rw [hΓ.get a _ ha trivial]; simp [VAV.conc, VElem.ty, VElem.val, vecVal, List.map_map]
          have hbv : fr.registers.get? (.local_id b') =
              some (vecVal w (ys.map fun x => BitVec.ofNat w (x.eval (laneEnv mem args l)))) := by
            rw [hΓ.get b' _ hb trivial]; simp [VAV.conc, VElem.ty, VElem.val, vecVal, List.map_map]
          refine detHalts_exec (ncf_vmm hS.frames (by rw [hS.code]; rfl) hphi' hname) (fun o => by
            rw [exec_vmm o hS.frames (by rw [hS.code]; rfl) hS.allocas (hS.lib _ (vmm_lib hname)) hname
              (by simp [hxl, hyl]) hav hbv]
            exact ⟨rfl, rfl⟩) hwf fun hwf' => ?_
          refine vrun_detHalts L H is _ _ _ hrun hdec' hdlo' hinv (hS.step _ hS.mem)
            (by
              rw [advance_regs]
              refine hΓ.cons dst _ _ (fun _ => ?_) ⟨hpos, h8, zip_bin_width _ xs ys hxw⟩
              simp only [VAV.conc, VElem.ty, VElem.val, vecVal]
              rw [← zip_bin (laneEnv mem args l) k.vop (w := w) xs ys hxw, List.map_map]
              rfl) hwf'
        · cases hs
      · cases hs
    | utof dst n src =>
      simp only [absStep] at hs
      split at hs
      · rename_i xs hsrc
        split at hs
        · rename_i hxl
          simp only [Option.some.injEq] at hs
          subst hs
          obtain ⟨-, -, hxw⟩ := hΓ.ok src _ hsrc
          have hsv : fr.registers.get? (.local_id src) =
              some (.vector (.int 8) ((xs.map fun x => BitVec.ofNat 8 (x.eval (laneEnv mem args l))).map
                fun x => .bv 8 (.value x))) := by
            rw [hΓ.get src _ hsrc trivial]; simp [VAV.conc, VElem.ty, VElem.val, List.map_map]
          have hiff := Step.conversionOp_leaf_iff hS.frames (by rw [hS.code]; rfl)
            (leaf_reg hsv) (fun o => uitofp_vec_le24 _ _ _ (by decide) n _ o)
          refine detHalts_next hiff hwf fun hwf' => ?_
          refine vrun_detHalts L H is _ _ _ hrun hdec' hdlo' hinv (hS.step _ hS.mem)
            (by
              rw [advance_regs]
              refine hΓ.cons dst _ _ (fun _ => ?_) ⟨by decide, by decide, ?_⟩
              · simp only [VAV.conc, VElem.ty, VElem.val, List.map_map]
                congr 1
                apply List.map_congr_left
                intro x hx
                simp only [Function.comp, BitVec.toNat_ofNat]
                rw [ucvt_eval (laneEnv mem args l) x (hxw x hx)]
                simp
              · intro x hx
                simp only [List.mem_map] at hx
                obtain ⟨y, -, rfl⟩ := hx
                rfl) hwf'
        · cases hs
      · cases hs
    | store iid n e v q a =>
      simp only [absStep] at hs
      split at hs
      · rename_i e' xs k S hv hq
        split at hs
        · rename_i hc
          simp only [Option.some.injEq] at hs
          subst hs
          simp only [beq_iff_eq] at hc
          obtain ⟨rfl, hxl, hn, ha, hSa⟩ := hc
          obtain ⟨hs0, hst0⟩ := prefix_single (H.hsf ▸ hle.2.1)
          have hko : k = out := by rw [← H.hout, ← hst0]
          subst hko
          have hacc : (⟨k, .write, S, 0, n * (e'.bits / 8)⟩ : VAcc) ∈ sf.accs :=
            hle.1.subset (by simp)
          have halg : (k, a) ∈ sf.aligns := hle.2.2.subset (by simp)
          obtain ⟨hk, hpos, hin⟩ := acc_facts H.foot hacc
          have hst := H.str _ hacc
          simp only at hin hst hpos
          obtain ⟨-, hqv⟩ := slotOf_reg hΓ hq ⟨by omega, hst⟩
          simp only [VI.dlOk, Bool.and_eq_true, beq_iff_eq] at hdli
          obtain ⟨hbits, hstore⟩ := hdli
          obtain ⟨hepos, he8, hxw⟩ := hΓ.ok v _ hv
          have hm : st.memory = vmemE L mem b := by
            rw [hS.mem, laneMem, hs0]; rfl
          have hver := verify_slotV L (fun j => if j = k then b else bytesOf bv mem j)
            H.hB hk hl (sz := n * (e'.bits / 8)) (by omega) hpos ha hSa (align_of H.al halg) true
          refine detHalts_store hS.frames (by rw [hS.code]; rfl) (leaf_reg (hΓ.get v _ hv trivial))
            (leaf_reg hqv) (by rw [hS.dl, hstore, hm]; exact hver) hwf fun hwf' => ?_
          refine vrun_detHalts L H is _ _ _ hrun hdec' hdlo' (fun h => by simp at h) (hS.step _ ?_)
            (by rw [advance_regs]; exact hΓ) hwf'
          · have hval : (VAV.vec e' xs).conc L.ι (laneEnv mem args l) bases l =
                .vector e'.ty ((xs.map (VExpr.eval (laneEnv mem args l))).map e'.val) := by
              simp [VAV.conc, List.map_map]
            have hV := valueToBytes_vec (isLE_of H.hdl) st.config e' hbits hepos he8
              (xs.map (VExpr.eval (laneEnv mem args l))) n (by simp [hxl]) hstore ((VExpr.ofElems xs).eval (laneEnv mem args l))
              (fun bb _ => (ofElems_testBit (laneEnv mem args l) e'.bits hepos xs hxw bb).symm)
            rw [hS.mem, laneMem, hs0, hval]
            simp only [vslotP, vbufObj, List.isEmpty_nil, ite_true]
            rw [bindWildcard_concrete', hS.dl, hV, L.write]
            simp only [List.nil_append, List.isEmpty_cons, Bool.false_eq_true, ite_false]
            apply congrArg L.M
            funext j
            by_cases hj : j = k
            · subst hj
              simp only [ite_true]
              rw [← hst0]
              simp only [storeBytes, VStore.size, byte_bv, Nat.add_zero]
              have hsz : (VExpr.ofElems xs).width / 8 = n * (e'.bits / 8) := by
                rw [ofElems_width e'.bits xs hxw, hxl,
                  Nat.mul_div_assoc _ (Nat.dvd_of_mod_eq_zero he8)]
              exact congrArg _ (ofFn_congr hsz.symm
                (fun j => ofBits (BitVec.ofNat 8 ((VExpr.ofElems xs).eval (laneEnv mem args l) /
                  2 ^ (8 * j)))))
            · simp only [hj, ite_false]
        · cases hs
      · cases hs

end RjLLVM.Gen.Vec.Source
