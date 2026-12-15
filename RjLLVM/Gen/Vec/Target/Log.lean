-- SPDX-License-Identifier: MIT
import RjLLVM.Gen.Vec.Target.Tgt

/-!
# The vector class, target side: the access log

**`vec_log_permitted`**: for a body that `vTgtAnalyze ps` accepts (result `sp`), whose accesses
pass `footOk ps bv` and the permissions `perm` (`permOk`), every run from a state of the entry
assumption to a halt appends to the log only entries that are complete and whose bytes are
permitted (`VTgtEntryOk`): a write only to a buffer of a pointer parameter that `perm`
allows to be written, a read (of kind `read`) only from the 4096 kernarg bytes or from a buffer
that `perm` allows to be read. The faults do not change.

`vkeys_cover`: every byte of every key of the body's run is a byte of an access of the analysis
at a lane below 32 (`accAddr`), of the same kind, or a kernarg byte below `kmax`.
-/

set_option maxRecDepth 100000

namespace RjLLVM.Gen.Vec.Target

open RjLLVM.Gen.Vec
open RjIsa RjIsa.Launch RjIsa.Machine RjIsa.Exec RjIsa.Mem RjIsa.Logic RjIsa.Logic.Cdna5
  RjIsa.Logic.Examples.Cdna5 RjIsa.Logic.Cdna5.Auto
open RjIsa.Logic.Cdna5.MemLift hiding cfg
open RjLLVM.ISA
open RjIsa.Logic.Cdna5.Lift
open RjIsa.Verify.AccessLog (LogKey LogExt key mem_transferKeys)
open RjLLVM.Fill (kernAddr prologueWave kernAddr_prologueWave execOf_prologueWave
  prologueWave_vgpr0)
open RjLLVM.Gen.Target (argPtr argPtr_prologueWave sA_toNat accessOk_sub)
open RjLLVM.Gen.Source (AccKind)
open RjIsa.Verify.AccessLog (laneKeys)

set_option warn.classDefReducibility false
attribute [local instance high] RjLLVM.ISA.fillRegs
set_option hygiene false in
local notation "cfg" => @WaveConfig.gfx1250R RjLLVM.ISA.fillRegs

/-! ## The bytes of the keys -/

/-- Byte `x` of a key with the operation and kind of `k` is a byte of an access of `accs` of the
same kind at a lane below 32, or (a read) a kernarg byte below `kmax`. -/
def VCov (ps : List Param) (M : Bytes) (s0 : WaveState cfg) (accs : List VAcc) (kmax : Nat)
    (k : LogKey) (x : Nat) : Prop :=
  (k.op = .write ∧ ∃ a ∈ accs, a.kind = .write ∧ ∃ l < 32,
      accAddr ps M s0 a l ≤ x ∧ x < accAddr ps M s0 a l + a.size) ∨
  (k.op = .read ∧ k.kind = some .read ∧
    (((kernAddr s0).toNat ≤ x ∧ x < (kernAddr s0).toNat + kmax) ∨
      ∃ a ∈ accs, a.kind = .read ∧ ∃ l < 32,
        accAddr ps M s0 a l ≤ x ∧ x < accAddr ps M s0 a l + a.size))

theorem vcov_mono {ps : List Param} {M : Bytes} {s0 : WaveState cfg} {accs accs' : List VAcc}
    {kmax kmax' : Nat} (ha : ∀ a ∈ accs, a ∈ accs') (hk : kmax ≤ kmax') {k : LogKey} {x : Nat}
    (h : VCov ps M s0 accs kmax k x) : VCov ps M s0 accs' kmax' k x := by
  rcases h with ⟨h1, a, hm, h2⟩ | ⟨h1, h2, ⟨h3, h4⟩ | ⟨a, hm, h5⟩⟩
  · exact .inl ⟨h1, a, ha a hm, h2⟩
  · exact .inr ⟨h1, h2, .inl ⟨h3, by omega⟩⟩
  · exact .inr ⟨h1, h2, .inr ⟨a, ha a hm, h5⟩⟩

/-- The keys of a lane memory access of the analysis cover only its bytes. -/
theorem laneKeys_cover {ps : List Param} {L : Layout} {M : Bytes} {s0 : WaveState cfg}
    {A : VAState} {t : WaveState cfg} {Mt : Bytes} {S V sz p st off pb : Nat} {kd : AccKind}
    (hR : VRel ps M s0 A t Mt) (h : laneAcc ps A S V sz = some (p, st))
    (hB : ∀ l < 32, AccessOk L ⟨accKind kd, BitVec.ofNat 64
        (accAddr ps M s0 ⟨p, kd, st, off, sz⟩ l), sz⟩ ∧
      accAddr ps M s0 ⟨p, kd, st, off, sz⟩ l + sz ≤ 2 ^ 64)
    {k : LogKey} (hk : k ∈ laneKeys pb (accKind kd) (execOf t)
      (laneAddrs t S V 1 (VTI.io off)) sz) :
    k.outcome = .complete ∧ (k.op = .write ∧ kd = .write ∨ k.op = .read ∧ k.kind = some .read ∧
      kd = .read) ∧ ∀ j < k.size, ∃ l < 32,
        accAddr ps M s0 ⟨p, kd, st, off, sz⟩ l ≤ k.addr + j ∧
        k.addr + j < accAddr ps M s0 ⟨p, kd, st, off, sz⟩ l + sz := by
  obtain ⟨-, -, -, -, -, -, -, hsz, -⟩ := laneAcc_spec h
  obtain ⟨ha, -, -⟩ := acc_pre (kd := kd) hR h hB
  obtain ⟨m1, -, m3, m4⟩ := mem_laneKeys hsz hk
  refine ⟨m1, ?_, fun j hj => ?_⟩
  · cases kd
    · rcases m3 with ⟨-, -, h⟩ | ⟨h1, h2, -⟩
      · cases h
      · exact .inr ⟨h1, h2, rfl⟩
    · rcases m3 with ⟨h1, -, -⟩ | ⟨-, -, h⟩
      · exact .inl ⟨h1, rfl⟩
      · exact absurd rfl h
  · obtain ⟨l, hl, h1, h2⟩ := m4 j hj
    obtain ⟨hl32, -⟩ := RjIsa.Verify.MachineMem.mem_lanesOf.1 hl
    rw [ha l hl32] at h1 h2
    exact ⟨l, hl32, h1, h2⟩

/-- **Every byte of every key of the run is covered** (module docstring). -/
theorem vkeys_cover {ps : List Param} {M : Bytes} {s0 : WaveState cfg} {L : Layout} (pb : Nat)
    (hex : ∀ l < 32, (execOf s0).getLsbD l = true) :
    ∀ (P : List VTI) {A Af : VAState} {t : WaveState cfg} {Mt : Bytes}, A.run ps P = some Af →
      VRel ps M s0 A t Mt → VBnd ps L M s0 Af →
      ∀ k ∈ vprogKeys pb P (t, Mt), k.outcome = .complete ∧
        ∀ j < k.size, VCov ps M s0 Af.accs Af.kmax k (k.addr + j)
  | [], _, _, _, _, _, _, _, k, hk => by simp [vprogKeys] at hk
  | i :: P, A, Af, t, Mt, h, hR, hB, k, hk => by
    simp only [VAState.run] at h
    split at h
    case h_2 => cases h
    rename_i A' hA'
    have hle := run_le P h
    have hB' : VBnd ps L M s0 A' := hB.of_le hle
    obtain ⟨-, hR'⟩ := vstep_sound hex hA' hR hB'
    simp only [vprogKeys, List.mem_append] at hk
    rcases hk with hk | hk
    · have hmono := fun {k : LogKey} {x : Nat} (hc : VCov ps M s0 A'.accs A'.kmax k x) =>
        vcov_mono hle.accs hle.kmax hc
      cases i with
      | ti i =>
        cases i with
        | sload cls n D cnt S off =>
          simp only [VAState.step] at hA'
          split at hA'
          · rename_i e1 e2
            split at hA'
            · rename_i hc
              cases hA'
              have h0 : t.readCell (.sgpr S) = s0.readCell (.sgpr 0) := by
                have := hR.sg S; rw [e1] at this; exact this
              have h1 : t.readCell (.sgpr (S + 1)) = s0.readCell (.sgpr 1) := by
                have := hR.sg (S + 1); rw [e2] at this; exact this
              have hk' : (kernAddr s0).toNat + max A.kmax (off + 4 * cnt) ≤ 2 ^ 64 := hB'.karg.1
              have hkm : off + 4 * cnt ≤ max A.kmax (off + 4 * cnt) := Nat.le_max_right _ _
              have hA := sA_toNat h0 h1 hc.1 (by omega)
              simp only [VTI.keys, RjLLVM.Gen.Target.TI.keys] at hk
              rw [hA] at hk
              obtain ⟨m1, m2, m3, -, m5⟩ := mem_transferKeys hk
              refine ⟨m3, fun j hj => hmono ?_⟩
              rcases m5 with ⟨-, -, h⟩ | ⟨h1, h2, -⟩
              · cases h
              · exact .inr ⟨h1, h2, .inl ⟨by omega, by dsimp only; omega⟩⟩
            · cases hA'
          · cases hA'
        | wait | nop | vmov | vbin =>
          simp [VTI.keys, RjLLVM.Gen.Target.TI.keys] at hk
        | smov | vtern | lload | lstore | bload | bstore => simp [VAState.step] at hA'
      | gload n D S V sz off =>
        simp only [VAState.step] at hA'
        split at hA'
        case isFalse => cases hA'
        obtain ⟨⟨p, st⟩, hp, hA'⟩ := Option.bind_eq_some_iff.mp hA'
        obtain ⟨A1, -, rfl⟩ := Option.map_eq_some_iff.mp hA'
        have hm : (⟨p, .read, st, off, sz⟩ : VAcc) ∈ A.accs ++ [⟨p, .read, st, off, sz⟩] :=
          List.mem_append_right _ (List.mem_singleton_self _)
        obtain ⟨m1, m2, m3⟩ := laneKeys_cover (kd := .read) hR hp (hB'.acc _ hm) hk
        refine ⟨m1, fun j hj => hmono ?_⟩
        obtain ⟨l, hl, h1, h2⟩ := m3 j hj
        rcases m2 with ⟨-, h⟩ | ⟨h1', h2', -⟩
        · cases h
        · exact .inr ⟨h1', h2', .inr ⟨_, hm, rfl, l, hl, h1, h2⟩⟩
      | gstore n S V R sz off =>
        simp only [VAState.step] at hA'
        obtain ⟨⟨p, st⟩, hp, hA'⟩ := Option.bind_eq_some_iff.mp hA'
        obtain ⟨e, -, hA'⟩ := Option.bind_eq_some_iff.mp hA'
        split at hA'
        case isFalse => cases hA'
        cases hA'
        have hm : (⟨p, .write, st, off, sz⟩ : VAcc) ∈ A.accs ++ [⟨p, .write, st, off, sz⟩] :=
          List.mem_append_right _ (List.mem_singleton_self _)
        obtain ⟨m1, m2, m3⟩ := laneKeys_cover (kd := .write) hR hp (hB'.acc _ hm) hk
        refine ⟨m1, fun j hj => hmono ?_⟩
        obtain ⟨l, hl, h1, h2⟩ := m3 j hj
        rcases m2 with ⟨h1', -⟩ | ⟨-, -, h⟩
        · exact .inl ⟨h1', _, hm, rfl, l, hl, h1, h2⟩
        · cases h
      | pkmax | cvtu16 | cvtbyte => simp [VTI.keys] at hk
    · exact vkeys_cover pb hex P h hR' hB k hk

/-! ## Permitted entries -/

/-- **A log entry the contract permits** (module docstring). With `ps = c.params`,
`bv = c.buf` and `perm = c.perm` it is `VEntryPermitted c` of the claim of the vector class. -/
def VTgtEntryOk (ps : List Param) (bv : Nat → VBuf) (bases : Nat → Nat)
    (perm : Nat → RjLLVM.Gen.Source.Perm) (k : LogKey) : Prop :=
  k.outcome = .complete ∧ ∀ j < k.size,
    (k.op = .read ∧ k.kind = some .read ∧ ewKargAddr ≤ k.addr + j ∧
      k.addr + j < ewKargAddr + 4096) ∨
    ∃ p, isPtrAt ps p = true ∧ bases p ≤ k.addr + j ∧ k.addr + j < bases p + (bv p).size ∧
      ((k.op = .write ∧ (perm p).allows .write = true) ∨
        (k.op = .read ∧ k.kind = some .read ∧ (perm p).allows .read = true))

set_option maxHeartbeats 1000000 in
/-- **Every entry the machine logs is permitted** (module docstring). -/
theorem vec_log_permitted {ps : List Param} {body : Array (BitVec 32)} {sp : VSpec}
    (htgt : vTgtAnalyze ps body = some sp)
    (hfacts : ∀ P, vTgtDecode body = some P → ∀ b, VBodyFacts b body 0 P)
    {bv : Nat → VBuf} (hfoot : footOk ps bv sp.accs = true) {perm : Nat → RjLLVM.Gen.Source.Perm}
    (hperm : permOk perm sp.accs = true) {bases : Nat → Nat} {mem : Nat → Nat → BitVec 8}
    {args : Nat → BitVec 32} {b : Nat} {st : Isa.cdna5.State cfg}
    (hc : VLaunchContract ps bv bases) (hE : VAbiEntry (ewText body) ps bv bases mem args b st)
    {inp : Inputs} (hrel : ∀ k, inp.releases k = []) :
    ∀ v, Reach (mstep cfg Table.forms5 inp) noExit st (.halt v) →
      ∃ es : List Access,
        v.cu.mem.vm.log = st.cu.mem.vm.log ++ es.toArray ∧
        v.cu.mem.vm.faults = st.cu.mem.vm.faults ∧
        ∀ e ∈ es, VTgtEntryOk ps bv bases perm (key e) := by
  intro v hv
  obtain ⟨-, P, A, hP, hA, hsp, hkm, -, -⟩ := vTgtAnalyze_spec htgt
  have hm : (s0E st inp).mode = 0xF0#32 := hE.mode
  have hacc := vabiEntry_acc hc hE inp hfoot
  obtain ⟨v', hv', -, -, ⟨⟨es, hlog, hkeys⟩, hf, -⟩⟩ := vec_kernel_log hrel (fun _ => True)
    (fun _ => True) (fun _ => True) (vabiEntry_minv hE inp) hE.pc (vabiEntry_body hE)
    (vabiEntry_end hE) (by decide) (fun l hl => by rw [s0E_readCell]; exact hE.v0 l hl)
    (fun l hl => by rw [vs0E_exec hE]; revert l; decide) hm htgt hP (hfacts P hP)
    (vabiEntry_kargAcc hE inp) hacc
  have e : Outcome.halt v = Outcome.halt v' := noexit_unique hv hv' trivial trivial
  injection e with e
  subst e
  refine ⟨es, hlog, hf, fun e he => ?_⟩
  -- the cover of the body's keys from the prologue's exit wave
  have hex : ∀ l < 32, (execOf (prologueWave (s0E st inp))).getLsbD l = true := fun l hl => by
    rw [execOf_prologueWave, vs0E_exec hE]; revert l; decide
  have hB : VBnd ps st.cu.mem.vm.layout st.cu.mem.vm.mem.get (prologueWave (s0E st inp)) A := by
    refine ⟨?_, fun a ha l hl => ?_, ?_⟩
    · rw [kernAddr_prologueWave]
      exact accessOk_sub (vabiEntry_kargAcc hE inp) (d := 0) rfl (by omega)
    · rw [accAddr_prologueWave]
      exact hacc a (hsp ▸ ha) l hl
    · show (prologueWave (s0E st inp)).mode = _
      rw [RjLLVM.Fill.prologueWave_mode_of_ready (vabiEntry_minv hE inp).ready, hm]
      decide
  have hk : key e ∈ vprogKeys st.cu.mem.vm.layout.pageBytes P (prologueWave (s0E st inp), st.cu.mem.vm.mem.get) := by
    rw [← hkeys]; exact List.mem_map_of_mem he
  obtain ⟨m1, m2⟩ := vkeys_cover _ hex P hA
    (vrel_init ps st.cu.mem.vm.mem.get fun l hl => by
      rw [prologueWave_vgpr0, s0E_readCell]; exact hE.v0 l hl) hB _ hk
  refine ⟨m1, fun j hj => ?_⟩
  -- an access byte is a byte of its buffer
  have hbuf : ∀ a ∈ A.accs, ∀ l < 32, accAddr ps st.cu.mem.vm.mem.get (prologueWave (s0E st inp)) a l ≤ (key e).addr + j →
      (key e).addr + j < accAddr ps st.cu.mem.vm.mem.get (prologueWave (s0E st inp)) a l + a.size →
      isPtrAt ps a.param = true ∧ (perm a.param).allows a.kind = true ∧
        bases a.param ≤ (key e).addr + j ∧ (key e).addr + j < bases a.param + (bv a.param).size := by
    intro a ha l hl h1 h2
    have ha' : a ∈ sp.accs := hsp ▸ ha
    obtain ⟨h1', -, -⟩ := footOk_parts hfoot
    obtain ⟨hp, hsz, hin⟩ := h1' a ha'
    simp only [VAcc.inBuf, decide_eq_true_eq] at hin
    have hsl : a.stride * l ≤ a.stride * 31 := Nat.mul_le_mul_left _ (by omega)
    rw [accAddr_prologueWave] at h1 h2
    simp only [accAddr, vs0E_argPtr_toNat hc hE inp hp (by omega)] at h1 h2
    simp only [permOk, List.all_eq_true] at hperm
    exact ⟨hp, hperm a ha', by omega, by omega⟩
  rcases m2 j hj with ⟨h1, a, ha, hka, l, hl, h2, h3⟩ | ⟨h1, h2, ⟨h3, h4⟩ | ⟨a, ha, hka, l, hl, h5, h6⟩⟩
  · obtain ⟨hp, hal, hb1, hb2⟩ := hbuf a ha l hl h2 h3
    rw [hka] at hal
    exact .inr ⟨a.param, hp, hb1, hb2, .inl ⟨h1, hal⟩⟩
  · rw [kernAddr_prologueWave, vs0E_kernAddr hE inp] at h3 h4
    have : (BitVec.ofNat 64 ewKargAddr).toNat = ewKargAddr := rfl
    rw [this] at h3 h4
    exact .inl ⟨h1, h2, h3, by omega⟩
  · obtain ⟨hp, hal, hb1, hb2⟩ := hbuf a ha l hl h5 h6
    rw [hka] at hal
    exact .inr ⟨a.param, hp, hb1, hb2, .inr ⟨h1, h2, hal⟩⟩

/-- **The access log for a contract descriptor**: `vec_log_permitted` with the layout and the
permissions of `c`, from `c.accsOk`. Its statement is `VContractLog (ewText body) c` of the claim
of the vector class, unfolded. -/
theorem vec_contract_log {c : VContractDesc} {body : Array (BitVec 32)} {sp : VSpec}
    (htgt : vTgtAnalyze c.params body = some sp)
    (hfacts : ∀ P, vTgtDecode body = some P → ∀ b, VBodyFacts b body 0 P)
    (hacc : c.accsOk sp.accs = true) :
    ∀ (bases : Nat → Nat) (mem : Nat → Nat → BitVec 8) (args : Nat → BitVec 32) (b : Nat)
      (st : Isa.cdna5.State cfg),
      VLaunchContract c.params c.buf bases →
      VAbiEntry (ewText body) c.params c.buf bases mem args b st →
      ∀ inp : Inputs, (∀ k, inp.releases k = []) → ∀ v,
        Reach (mstep cfg Table.forms5 inp) noExit st (.halt v) →
        ∃ es : List Access,
          v.cu.mem.vm.log = st.cu.mem.vm.log ++ es.toArray ∧
          v.cu.mem.vm.faults = st.cu.mem.vm.faults ∧
          ∀ e ∈ es, VTgtEntryOk c.params c.buf bases c.perm (key e) := by
  intro bases mem args b st hc hE inp hrel
  simp only [VContractDesc.accsOk, Bool.and_eq_true] at hacc
  exact vec_log_permitted htgt hfacts hacc.1.1 hacc.1.2 hc hE hrel

end RjLLVM.Gen.Vec.Target
