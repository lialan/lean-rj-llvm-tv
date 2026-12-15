-- SPDX-License-Identifier: MIT
import RjLLVM.Gen.Vec.Source.Frame

/-!
# The source semantics of a kernel of the vector class

`v_kernel_source`: for a definition that `vSrcAnalyze` accepts, with a footprint that `footOk`
accepts and alignments that `alignOk` accepts, the 32 work-items run one after another in any
order, each call has exactly one behaviour, and buffer `out` ends with the bytes `outByte`
(`VKernelSource`).

* `vanalyzed`: the facts `vSrcAnalyze` checks;
* `seqBytes done`: the `out` bytes after the work-items of `done` ran: byte `n` is the byte of
  the store of work-item `l` that covers it if `l ∈ done`, else the launch byte;
* `wr_seq`: the store of work-item `l ∉ done` takes `seqBytes done` to `seqBytes (l :: done)`;
* `seq_launch`: the read windows of work-item `l ∉ done` in `out` still hold launch bytes
  (`footOk_cross`: no other work-item writes them);
* `v_lane`: one work-item (`ventry`, `vrun_detHalts`), for any tables that `envAllow` accepts
  and any layout of well-formed memories (`VLayout`);
* `vseqRun_of`: induction over the order;
* `v_kernel_sourceA`: the sequence for tables that `envAllow` accepts; `v_kernel_sourceE`: for
  tables that `envOk` accepts and any family of well-formed layouts (`VKernelSourceE`, the full
  module); `v_kernel_source`: the projected environment (empty tables, `vstdLayout`,
  `vLaneCall_eq`);
* `v_layout_exists`: a family of well-formed layouts exists (`vstdLayout`).
-/

set_option linter.unusedSimpArgs false

namespace RjLLVM.Gen.Vec.Source

open LeanNanoLlvm LeanNanoLlvm.AST LeanNanoLlvm.Semantics RjLLVM.LLVM RjLLVM.Gen.Vec
open RjLLVM.LLVM.Fill (ofBits wrBytes wrBytes_get? wrBytes_size laneCfg)
open RjLLVM.Gen.Source (DlFacts)
open RjLLVM.LLVM.Projection (envAllow envAllow_of_envOk envAllow_empty argValsI_id)

theorem vretType_void {D : Definition} {argTys : List LlvmType}
    (h : D.prototype.type = .function .void argTys false) : D.retType? = some .void := by
  simp [Definition.retType?, h]

/-! ## The facts of the analysis -/

/-- The facts `vSrcAnalyze` checks. -/
structure VAnalyzed (D : Definition) (dl : DataLayout) (r : VSrc) (argTys : List LlvmType)
    (bid : BlockId) (code : Code) (tid : InstructionId) (is : List VI) (s : AState)
    (st0 : VStore) : Prop where
  hdl : RjLLVM.Gen.Source.dlOk dl = true
  scal : D.prototype.hasScalable = false
  nr : D.prototype.isNoReturn = false
  phi : D.phisChoiceFree = true
  attrs : D.prototype.argAttrs.all (·.all attrOk) = true
  nd : D.args.Nodup
  ty : D.prototype.type = .function .void argTys false
  blocks : D.blocks = [⟨bid, code, (tid, .retVoid)⟩]
  ps : paramsOf argTys = some r.spec.params
  dec : decodeAll dl code = some is
  len : D.args.length = r.spec.params.length
  dlo : is.all (VI.dlOk dl) = true
  run : absRun ⟨initCtx 0 D.args r.spec.params [], [], [], [], false⟩ is = some s
  accs : r.spec.accs = s.accs
  stores : r.spec.stores = [st0]
  sstores : s.stores = [st0]
  aligns : r.aligns = s.aligns
  out : r.out = st0.param
  storesOk : r.spec.storesOk = true
  stride : strideOk s.accs = true

theorem vanalyzed {D : Definition} {dl : DataLayout} {r : VSrc} (h : vSrcAnalyze D dl = some r) :
    ∃ argTys bid code tid is s st0, VAnalyzed D dl r argTys bid code tid is s st0 := by
  unfold vSrcAnalyze at h
  split at h
  · rename_i hc
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hc
    obtain ⟨⟨⟨⟨⟨hdl, hsc⟩, hnr⟩, hphi⟩, hat⟩, hnd⟩ := hc
    split at h
    · rename_i argTys bid code tid hty hbl
      split at h
      · rename_i ps is hps hdec
        split at h
        · rename_i hc2
          simp only [Bool.and_eq_true, beq_iff_eq] at hc2
          split at h
          · rename_i s hrun
            split at h
            · rename_i st0 hst
              dsimp only at h
              split at h
              · rename_i hc3
                simp only [Bool.and_eq_true] at hc3
                cases h
                exact ⟨argTys, bid, code, tid, is, s, st0, ⟨hdl, hsc, hnr, hphi, hat, hnd, hty, hbl,
                  hps, hdec, hc2.1, hc2.2, hrun, rfl, hst, hst, rfl, rfl, hc3.1.1, hc3.2⟩⟩
              · cases h
            · cases h
          · cases h
        · cases h
      · cases h
    · cases h
  · cases h


/-! ## The `out` bytes after a set of work-items -/

/-- Byte `n` of `out` after the work-items of `done` ran. -/
def seqByte (mem : Nat → Nat → BitVec 8) (args : Nat → BitVec 32) (st0 : VStore) (out : Nat)
    (done : List Nat) (n : Nat) : BitVec 8 :=
  match st0.hit out n with
  | some (l, j) => if l ∈ done then BitVec.ofNat 8 ((st0.val.byte j).eval (laneEnv mem args l))
    else mem out n
  | none => mem out n

/-- The `out` bytes after the work-items of `done` ran. -/
def seqBytes (bv : Nat → VBuf) (mem : Nat → Nat → BitVec 8) (args : Nat → BitVec 32)
    (st0 : VStore) (out : Nat) (done : List Nat) : Array MemByte :=
  Array.ofFn (n := (bv out).size) fun n => ofBits (seqByte mem args st0 out done n.val)

theorem seqBytes_get? (bv : Nat → VBuf) (mem : Nat → Nat → BitVec 8) (args : Nat → BitVec 32)
    (st0 : VStore) (out : Nat) (done : List Nat) (n : Nat) :
    (seqBytes bv mem args st0 out done)[n]? =
      if n < (bv out).size then some (ofBits (seqByte mem args st0 out done n)) else none := by
  simp only [seqBytes, Array.getElem?_ofFn]
  split <;> rfl

theorem hit_some {s : VStore} {k n l j : Nat} (h : s.hit k n = some (l, j)) :
    s.param = k ∧ l < 32 ∧ s.stride * l + s.off ≤ n ∧ n < s.stride * l + s.off + s.size ∧
      j = n - (s.stride * l + s.off) := by
  unfold VStore.hit at h
  split at h
  · rename_i hc
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨h1, h2, h3, h4, h5⟩ := hc
    have hd := Nat.div_add_mod n s.stride
    refine ⟨h1, h3, ?_, ?_, ?_⟩ <;> omega
  · cases h

theorem hit_of_window {s : VStore} {k n l : Nat} (hk : s.param = k) (hS : 0 < s.stride)
    (hw : s.off + s.size ≤ s.stride) (hl : l < 32) (h1 : s.stride * l + s.off ≤ n)
    (h2 : n < s.stride * l + s.off + s.size) :
    s.hit k n = some (l, n - (s.stride * l + s.off)) := by
  have hdiv := div_of_window hw h1 h2
  have hd := Nat.div_add_mod n s.stride
  rw [hdiv] at hd
  unfold VStore.hit
  rw [if_pos ⟨hk, hS, by omega, by omega, by omega⟩, hdiv]
  congr 2
  omega

/-- **The store of work-item `l`** takes the bytes after `done` to the bytes after `l :: done`. -/
theorem wr_seq (bv : Nat → VBuf) (mem : Nat → Nat → BitVec 8) (args : Nat → BitVec 32)
    (st0 : VStore) (out : Nat) (done : List Nat) {l : Nat} (hl : l < 32) (hnd : l ∉ done)
    (hk : st0.param = out) (hS : 0 < st0.stride) (hw : st0.off + st0.size ≤ st0.stride) :
    wrBytes (seqBytes bv mem args st0 out done) (st0.stride * l + st0.off)
        (storeBytes st0 (laneEnv mem args l)) = seqBytes bv mem args st0 out (l :: done) := by
  apply Array.ext_getElem?
  intro n
  have hsz : (seqBytes bv mem args st0 out done).size = (bv out).size := by simp [seqBytes]
  have hsb : (storeBytes st0 (laneEnv mem args l)).size = st0.size := by simp [storeBytes]
  rw [wrBytes_get?, hsz, hsb, seqBytes_get? bv mem args st0 out (l :: done)]
  by_cases hin : st0.stride * l + st0.off ≤ n ∧ n < st0.stride * l + st0.off + st0.size ∧
      n < (bv out).size
  · obtain ⟨h1, h2, h3⟩ := hin
    rw [if_pos ⟨h1, h2, h3⟩, if_pos h3]
    simp only [seqByte, hit_of_window hk hS hw hl h1 h2, List.mem_cons_self, ite_true,
      storeBytes, Array.getD_eq_getD_getElem?, Array.getElem?_ofFn]
    rw [dif_pos (by omega)]
    rfl
  · rw [if_neg hin, seqBytes_get?]
    by_cases h3 : n < (bv out).size
    · rw [if_pos h3, if_pos h3]
      congr 2
      simp only [seqByte]
      split
      · rename_i l' j hh
        obtain ⟨-, -, h1, h2, -⟩ := hit_some hh
        have hne : l' ≠ l := by rintro rfl; exact hin ⟨h1, h2, h3⟩
        simp [hne]
      · rfl
    · rw [if_neg h3, if_neg h3]

/-- **The read windows of work-item `l ∉ done` in `out` hold launch bytes.** -/
theorem seq_launch {ps : List Param} {bv : Nat → VBuf} {accs : List VAcc}
    (hfoot : footOk ps bv accs = true) (mem : Nat → Nat → BitVec 8) (args : Nat → BitVec 32)
    (st0 : VStore) (out : Nat) (done : List Nat) (hst : st0.acc ∈ accs) (hk : st0.param = out)
    {l : Nat} (hl : l < 32) (hnd : l ∉ done) :
    ∀ a ∈ accs, a.param = out → a.kind = .read → ∀ n, a.Covers l n →
      (seqBytes bv mem args st0 out done)[n]? = some (ofBits (mem out n)) := by
  intro a ha hpa _ n hc
  obtain ⟨-, hn⟩ := footOk_inBuf hfoot ha hl hc
  rw [hpa] at hn
  rw [seqBytes_get?, if_pos hn]
  congr 2
  simp only [seqByte]
  split
  · rename_i l' j hh
    obtain ⟨-, -, h1, h2, -⟩ := hit_some hh
    by_cases hll : l' = l
    · subst hll; simp [hnd]
    · exact absurd (footOk_cross hfoot hst rfl ha (by rw [hpa, ← hk]; rfl) hll ⟨h1, h2⟩ hc) id
  · rfl

theorem outByte_single (s : VStore) (mem : Nat → Nat → BitVec 8) (args : Nat → BitVec 32)
    (k n : Nat) :
    outByte [s] mem args k n = match s.hit k n with
      | some (l, j) => BitVec.ofNat 8 ((s.val.byte j).eval (laneEnv mem args l))
      | none => mem k n := by
  unfold outByte
  cases h : s.hit k n with
  | none => simp [List.findSome?, h]
  | some lj => obtain ⟨l, j⟩ := lj; simp [List.findSome?, h]

theorem seqBytes_nil (bv : Nat → VBuf) (mem : Nat → Nat → BitVec 8) (args : Nat → BitVec 32)
    (st0 : VStore) (out : Nat) : seqBytes bv mem args st0 out [] = bytesOf bv mem out := by
  simp only [seqBytes, bytesOf, seqByte]
  congr 1
  funext n
  split <;> simp

theorem seqBytes_all (bv : Nat → VBuf) (mem : Nat → Nat → BitVec 8) (args : Nat → BitVec 32)
    (st0 : VStore) (out : Nat) (done : List Nat) (hall : ∀ l, l < 32 → l ∈ done) :
    seqBytes bv mem args st0 out done = bytesOf bv (outByte [st0] mem args) out := by
  simp only [seqBytes, bytesOf, seqByte, outByte_single]
  congr 1
  funext n
  split
  · rename_i l j hh
    rw [if_pos (hall l (hit_some hh).2.1)]
  · rfl


/-! ## One work-item and the sequence -/

/-- The facts of the store and the footprint that the sequence needs. -/
theorem store_facts {D : Definition} {dl : DataLayout} {r : VSrc} {argTys : List LlvmType}
    {bid : BlockId} {code : Code} {tid : InstructionId} {is : List VI} {s : AState}
    {st0 : VStore} (hA : VAnalyzed D dl r argTys bid code tid is s st0) {bv : Nat → VBuf}
    (hfoot : footOk r.spec.params bv r.spec.accs = true) :
    st0.acc ∈ r.spec.accs ∧ isPtrAt r.spec.params r.out = true ∧ 0 < st0.stride ∧
      st0.off + st0.size ≤ st0.stride := by
  have hso := hA.storesOk
  simp only [VSpec.storesOk, hA.stores, List.all_cons, List.all_nil, Bool.and_true,
    Bool.and_eq_true, List.contains_iff_mem] at hso
  have hm : st0.acc ∈ r.spec.accs := hso.2
  obtain ⟨hp, -, -⟩ := acc_facts hfoot hm
  obtain ⟨-, hwin, -⟩ := footOk_parts hfoot
  have hw := (hwin _ hm (written_of_mem hm rfl)).1
  simp only [VAcc.windowed, Bool.and_eq_true, decide_eq_true_eq] at hw
  refine ⟨hm, ?_, hw.1, hw.2⟩
  rw [hA.out]; exact hp

/-- **One work-item** `l ∉ done`, from the `out` bytes after `done`, with tables that
`envAllow` accepts and a layout of well-formed memories. -/
theorem v_lane {D : Definition} {dl : DataLayout} {r : VSrc} {argTys : List LlvmType}
    {bid : BlockId} {code : Code} {tid : InstructionId} {is : List VI} {s : AState}
    {st0 : VStore} (hA : VAnalyzed D dl r argTys bid code tid is s st0) {bv : Nat → VBuf}
    (hfoot : footOk r.spec.params bv r.spec.accs = true) (hal : alignOk bv r.aligns = true)
    {bases : Nat → BitVec 64} (hB : VSrcBases r.spec.params bv bases)
    (L : VLayout r.spec.params r.out bv bases) (hLwf : ∀ bytes, (L.M bytes).WellFormed)
    {fns : AssocMap FunctionId Definition} {decls : AssocMap FunctionId Declaration}
    (henv : envAllow fns decls = true)
    (mem : Nat → Nat → BitVec 8) (args : Nat → BitVec 32) (done : List Nat) {l : Nat}
    (hl : l < 32) (hnd : l ∉ done) :
    DetHalts .void (vmemE L mem (seqBytes bv mem args st0 r.out (l :: done)))
      (vCallE fns decls L D dl mem args (seqBytes bv mem args st0 r.out done) l) := by
  obtain ⟨hstm, -, hS, hw⟩ := store_facts hA hfoot
  obtain ⟨st, fr, hc, hL, hctx⟩ := ventry (DlFacts.of hA.hdl) hA.scal hA.attrs hA.nd hA.ty
    hA.blocks hA.ps hA.dec hA.len hB L henv mem args (seqBytes bv mem args st0 r.out done) l
  rw [hc, ← wr_seq bv mem args st0 r.out done hl hnd hA.out.symm hS hw]
  have hwf : Config.WellFormed (.running st) := by
    show MemoryState.WellFormed st.memory
    rw [hL.mem]
    exact hLwf _
  have hstr : ∀ a ∈ s.accs, a.stride * 31 < 2 ^ 63 := by
    have := hA.stride
    simp only [strideOk, List.all_eq_true, decide_eq_true_eq] at this
    exact this
  have H : RunHyp D dl r.spec.params r.out bv bases mem (seqBytes bv mem args st0 r.out done) l
      s st0 :=
    ⟨hl, hA.phi, hA.nr, vretType_void hA.ty, DlFacts.of hA.hdl, hB, hA.accs ▸ hfoot,
      hA.aligns ▸ hal, hstr, hA.sstores, hA.out.symm,
      hA.accs ▸ seq_launch hfoot mem args st0 r.out done hstm hA.out.symm hl hnd⟩
  exact vrun_detHalts L H is _ st fr hA.run (decodeAll_ok hA.dec) (List.all_eq_true.1 hA.dlo)
    (fun _ => rfl) hL hctx hwf

/-- **The work-items of `order`** run one after another from the bytes after `done`. -/
theorem vseqRun_of {D : Definition} {dl : DataLayout} {r : VSrc} {argTys : List LlvmType}
    {bid : BlockId} {code : Code} {tid : InstructionId} {is : List VI} {s : AState}
    {st0 : VStore} (hA : VAnalyzed D dl r argTys bid code tid is s st0) {bv : Nat → VBuf}
    (hfoot : footOk r.spec.params bv r.spec.accs = true) (hal : alignOk bv r.aligns = true)
    {bases : Nat → BitVec 64} (hB : VSrcBases r.spec.params bv bases)
    (L : VLayout r.spec.params r.out bv bases) (hLwf : ∀ bytes, (L.M bytes).WellFormed)
    {fns : AssocMap FunctionId Definition} {decls : AssocMap FunctionId Declaration}
    (henv : envAllow fns decls = true)
    (mem : Nat → Nat → BitVec 8) (args : Nat → BitVec 32) :
    ∀ (order done : List Nat), (∀ i ∈ order, i < 32) → order.Nodup → (∀ i ∈ order, i ∉ done) →
      VSeqRunE fns decls L D dl mem args order
        (seqBytes bv mem args st0 r.out done) (seqBytes bv mem args st0 r.out (order.reverse ++ done))
  | [], done, _, _, _ => by simpa using VSeqRunE.nil _
  | i :: order, done, hlt, hnd, hdis => by
    have hnd' := List.nodup_cons.1 hnd
    have ih := vseqRun_of hA hfoot hal hB L hLwf henv mem args order (i :: done)
      (fun j hj => hlt j (List.mem_cons_of_mem _ hj)) hnd'.2 (fun j hj => by
        simp only [List.mem_cons, not_or]
        exact ⟨fun h => hnd'.1 (h ▸ hj), hdis j (List.mem_cons_of_mem _ hj)⟩)
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append]
    exact .cons (v_lane hA hfoot hal hB L hLwf henv mem args done (hlt i List.mem_cons_self)
      (hdis i List.mem_cons_self)) ih

/-- **The source semantics with tables that `envAllow` accepts**: for every layout of
well-formed memories, the statement of `VKernelSourceE`. -/
theorem v_kernel_sourceA {D : Definition} {dl : DataLayout} {r : VSrc} {bv : Nat → VBuf}
    (h : vSrcAnalyze D dl = some r) (hfoot : footOk r.spec.params bv r.spec.accs = true)
    (hal : alignOk bv r.aligns = true) {fns : AssocMap FunctionId Definition}
    {decls : AssocMap FunctionId Declaration} (henv : envAllow fns decls = true)
    {bases : Nat → BitVec 64} (hB : VSrcBases r.spec.params bv bases)
    (L : VLayout r.spec.params r.out bv bases) (hLwf : ∀ bytes, (L.M bytes).WellFormed)
    (mem : Nat → Nat → BitVec 8) (args : Nat → BitVec 32) (order : List Nat)
    (hperm : order.Perm (List.range 32)) :
    VSeqRunE fns decls L D dl mem args order (bytesOf bv mem r.out)
      (bytesOf bv (outByte r.spec.stores mem args) r.out) := by
  obtain ⟨argTys, bid, code, tid, is, s, st0, hA⟩ := vanalyzed h
  have hr := vseqRun_of hA hfoot hal hB L hLwf henv mem args order []
    (fun i hi => List.mem_range.1 (hperm.subset hi)) (hperm.nodup_iff.2 List.nodup_range)
    (fun _ _ => List.not_mem_nil)
  rw [seqBytes_nil, seqBytes_all bv mem args st0 r.out _ (fun l hl => by
    simpa using hperm.mem_iff.2 (List.mem_range.2 hl))] at hr
  rw [hA.stores]
  exact hr

/-- **The source semantics of a kernel of the vector class in the full module**: for every
tables that `envOk` accepts and every family of well-formed layouts (`VKernelSourceE`). -/
theorem v_kernel_sourceE {D : Definition} {dl : DataLayout} {r : VSrc} {bv : Nat → VBuf}
    (h : vSrcAnalyze D dl = some r) (hfoot : footOk r.spec.params bv r.spec.accs = true)
    (hal : alignOk bv r.aligns = true) : VKernelSourceE D dl r bv :=
  fun _ _ henv _ hLf bases hB mem args order hperm =>
    v_kernel_sourceA h hfoot hal (envAllow_of_envOk henv) hB _ (hLf bases hB) mem args order hperm

/-! ## The projected environment is an instance -/

/-- **`vLaneCall` is the call in the projected environment**: empty tables, `vstdLayout`. -/
theorem vLaneCall_eq (D : Definition) (dl : DataLayout) (ps : List Param) (out : Nat)
    (bv : Nat → VBuf) (bases : Nat → BitVec 64) (mem : Nat → Nat → BitVec 8)
    (args : Nat → BitVec 32) (b : Array MemByte) (l : Nat) :
    vLaneCall D dl ps out bv bases mem args b l =
      vCallE ∅ ∅ (vstdLayout ps out bv bases) D dl mem args b l := by
  simp only [vLaneCall, vCallE, vstdLayout, argValsI_id]

theorem vseqRun_of_E {D : Definition} {dl : DataLayout} {ps : List Param} {out : Nat}
    {bv : Nat → VBuf} {bases : Nat → BitVec 64} {mem : Nat → Nat → BitVec 8}
    {args : Nat → BitVec 32} {order : List Nat} {b b' : Array MemByte}
    (h : VSeqRunE ∅ ∅ (vstdLayout ps out bv bases) D dl mem args order b b') :
    VSeqRun D dl ps out bv bases mem args order b b' := by
  induction h with
  | nil b => exact .nil b
  | cons hd _ ih => exact .cons (by rw [vLaneCall_eq]; exact hd) ih

/-- **The source semantics of a kernel of the vector class** (module docstring): the instance of
`v_kernel_sourceA` with the empty tables and `vstdLayout`. -/
theorem v_kernel_source {D : Definition} {dl : DataLayout} {r : VSrc} {bv : Nat → VBuf}
    (h : vSrcAnalyze D dl = some r) (hfoot : footOk r.spec.params bv r.spec.accs = true)
    (hal : alignOk bv r.aligns = true) : VKernelSource D dl r bv := by
  obtain ⟨argTys, bid, code, tid, is, s, st0, hA⟩ := vanalyzed h
  obtain ⟨-, hout, -, -⟩ := store_facts hA hfoot
  intro bases hB mem args order hperm
  exact vseqRun_of_E (v_kernel_sourceA h hfoot hal envAllow_empty hB _
    (vstdLayout_wf hout bases hB) mem args order hperm)

/-- **A family of well-formed layouts exists** for an analysed kernel (`vstdLayout`). -/
theorem v_layout_exists {D : Definition} {dl : DataLayout} {r : VSrc} {bv : Nat → VBuf}
    (h : vSrcAnalyze D dl = some r) (hfoot : footOk r.spec.params bv r.spec.accs = true) :
    ∃ Lf : (bases : Nat → BitVec 64) → VLayout r.spec.params r.out bv bases,
      VLayoutsWf r.spec.params r.out bv Lf := by
  obtain ⟨argTys, bid, code, tid, is, s, st0, hA⟩ := vanalyzed h
  obtain ⟨-, hout, -, -⟩ := store_facts hA hfoot
  exact vlayout_exists hout

end RjLLVM.Gen.Vec.Source
