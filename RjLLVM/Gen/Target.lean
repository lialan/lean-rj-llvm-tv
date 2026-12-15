-- SPDX-License-Identifier: MIT
import RjLLVM.Gen.Target.Sound
import RjLLVM.Gen.Target.Check
import RjLLVM.ISA.FillKernel

/-!
# Elementwise kernels, target side: the kernel theorem

`tgtAnalyze ps body` (`RjLLVM.Gen.Target.Analyze`) reads the body words of an elementwise kernel
whose prologue and end are those of `fill_i32` (`RjLLVM.Fill.prologueCode`,
`RjLLVM.Fill.endCode`; all fixtures have them). On success it gives a `TgtResult`: the output
pointer parameter `out`, the stored per-lane value `expr` (an `LExpr`), the kernarg bytes the
scalar loads read (`kargRead`), the pointer parameters the per-lane loads read (`loads`), and
the body as a list of instructions (`prog`).

`ew_kernel_ids` is the kernel theorem for every body that `tgtAnalyze` accepts. Its per-kernel
hypotheses are `tgtAnalyze ps body = some r` (closed by `kernel_rfl` or `decide +kernel`) and
`∀ b, BodyFacts b body 0 r.prog` (closed by the tactic `tgt_facts`); the others are those of
`RjLLVM.Add3Kernel.add3_kernel_ids`, with the accesses that `r` names.

* `ew_body_reach`: the body region, from the run invariant at its base to its exit
  (`trun_reach` with the run-time requirements and the exit values of `run_sound`).
* `ew_kernel_reach`: the prologue, a body run given as a hypothesis, the end (as
  `RjLLVM.Add3Kernel.add3_kernel_reach`, for any body).
-/

set_option maxRecDepth 100000

namespace RjLLVM.Gen.Target

open RjIsa RjIsa.Machine RjIsa.Exec RjIsa.Mem RjIsa.Logic RjIsa.Logic.Cdna5
open RjIsa.Logic.Examples.Cdna5 (Ready execOf)
open RjIsa.Logic.Cdna5.MemLift (MInv AccessOk Bytes wordOf)
open RjIsa.Verify.MachineMem (DataOk)
open RjLLVM.ISA
open RjIsa.Logic.Cdna5.Lift
open RjLLVM.Fill (prologueWave dwordByte EndPre endPre_of_minv waitCounters_eq_of_empty
  prologueWave_pc prologueWave_vgpr0 execOf_prologueWave kernAddr_prologueWave prologue_reach
  end_reach kernAddr)

attribute [local instance high] RjLLVM.ISA.fillRegs
set_option hygiene false in
local notation "cfg" => @WaveConfig.gfx1250R RjLLVM.ISA.fillRegs

variable {inp : Inputs}

/-! ## The result of the analysis -/

theorem tgtAnalyze_spec {ps : List Param} {body : Array (BitVec 32)} {r : TgtResult}
    (h : tgtAnalyze ps body = some r) :
    body.size < 2 ^ 32 ∧ ∃ A, AState.init.run ps r.prog = some A ∧ A.out = some (r.out, r.expr) ∧
      A.kmax = r.kargRead ∧ A.loads = r.loads := by
  unfold tgtAnalyze at h
  split at h
  · rename_i hs
    refine ⟨hs, ?_⟩
    split at h
    · cases h
    · rename_i P _
      split at h
      · cases h
      · rename_i A hA
        split at h
        · rename_i p e ho
          cases h
          exact ⟨A, hA, ho, rfl, rfl⟩
        · cases h
  · cases h

/-! ## The entry relation -/

theorem rel_init (ps : List Param) (M : Bytes) {s0 : WaveState cfg}
    (hv : ∀ l < 32, s0.readCell (.vgpr 0 l) = BitVec.ofNat 32 l) :
    Rel ps M s0 AState.init s0 M := by
  refine ⟨rfl, fun j => ?_, fun r e he l hl => ?_, fun _ => rfl, fun p e h => by cases h⟩
  · simp only [AState.init]
    by_cases h0 : j = 0
    · subst h0; rfl
    · by_cases h1 : j = 1
      · subst h1; rfl
      · simp only [h0, h1, ↓reduceIte, SVOk]
  · simp only [AState.init] at he
    by_cases h0 : r = 0
    · subst h0
      simp only [↓reduceIte, Option.some.injEq] at he
      subst he
      exact hv l hl
    · simp [h0] at he

/-! ## The body region -/

/-- **The body region of an elementwise kernel.** From the run invariant at the body's base `b`
(wave `s0`, bytes `M`, empty counters), with `v0[l] = l` and the 32 lanes in EXEC, the kernarg
bytes that the scalar loads read readable, 128 readable bytes at each loaded pointer and 128
writable bytes at the output pointer, the region reaches its exit `u` with the run invariant (wave
`w`, bytes `Mt`), where byte `j` of slot `l` at `argPtr r.out + 4 l` is byte `j` of the lane's
value `r.expr` and every byte outside the 128 output bytes is the entry byte. -/
theorem ew_body_reach (hrel : ∀ k, inp.releases k = []) {ps : List Param}
    {body : Array (BitVec 32)} {r : TgtResult} (htgt : tgtAnalyze ps body = some r)
    {b : BitVec 64} (hfacts : BodyFacts b body 0 r.prog) {L : Layout}
    (Pr : Isa.cdna5.State cfg → Prop) {st : Isa.cdna5.State cfg} {s0 : WaveState cfg} {M : Bytes}
    (hJ : MInv inp b body {} L st s0 M) (hpc : s0.pc = b)
    (hv : ∀ l < 32, s0.readCell (.vgpr 0 l) = BitVec.ofNat 32 l)
    (hex : ∀ l < 32, (execOf s0).getLsbD l = true)
    (hload : AccessOk L ⟨.read, kernAddr s0, r.kargRead⟩)
    (hin : ∀ k ∈ r.loads, AccessOk L ⟨.read, argPtr ps M s0 k, 128⟩)
    (hout : AccessOk L ⟨.write, argPtr ps M s0 r.out, 128⟩)
    (hx32 : execOf s0 = 0xFFFFFFFF#64) (hvs : VSharpOk ps M s0) :
    ∃ u w Mt, Reach ((mregion b body.size Pr).sys (mmachine cfg Table.forms5 inp))
        ((mregion b body.size Pr).exitTest (mmachine cfg Table.forms5 inp)) st (.exit u) ∧
      MInv inp b body {} L u w Mt ∧
      (∀ l < 32, ∀ j < 4, Mt ((argPtr ps M s0 r.out).toNat + 4 * l + j) =
        dwordByte (r.expr.eval (tgtEnv ps M s0 l)) j) ∧
      (∀ x, x < (argPtr ps M s0 r.out).toNat ∨ (argPtr ps M s0 r.out).toNat + 128 ≤ x →
        Mt x = M x) := by
  obtain ⟨hs, A, hA, hout', hkm, hld⟩ := tgtAnalyze_spec htgt
  have hB : Bnd ps L M s0 A :=
    ⟨by rw [hkm]; exact hload, fun p hp => hin p (hld ▸ hp), fun p e he => by
      rw [hout', Option.some.injEq, Prod.mk.injEq] at he
      obtain ⟨rfl, -⟩ := he
      exact hout, hx32, hvs⟩
  obtain ⟨hT, hR⟩ := run_sound (L := L) hex r.prog hA (rel_init ps M hv) hB
  have hroom : (({} : WaitCounters).kmcnt.toNat < 30 ∧ ({} : WaitCounters).lgkmcnt.toNat < 62 ∧
      ({} : WaitCounters).vmcnt.toNat < 63 ∧ ({} : WaitCounters).vscnt.toNat < 63) := by decide
  have hpc0 : s0.pc = b + BitVec.ofNat 64 (4 * 0) := by rw [hpc]; exact (BitVec.add_zero b).symm
  obtain ⟨u, hu, hJu⟩ := trun_reach hrel hs hroom Pr r.prog 0 st s0 M hfacts hJ hpc0 hT
  obtain ⟨a, byte, ha, hbyte, hmem⟩ := hR.mem1 r.out r.expr hout'
  have hP := hout.1
  have hasc : LaneAsc (execOf s0) a 4 := by
    intro p l hpl hl _ _
    rw [ha p (by omega), ha l hl]
    omega
  refine ⟨u, _, _, hu, hJu, fun l hl j hj => ?_, fun x hx => ?_⟩
  · rw [hmem, ← ha l hl, lstoreMem_asc hasc hl (hex l hl) hj, hbyte l hl j hj]
  · rw [hmem]
    refine lstoreMem_out fun l hl _ hc => ?_
    rw [ha l hl] at hc
    omega

/-! ## The kernel run -/

/-- The body region starts at the prologue's exit PC. -/
abbrev ewBodyBase (b : BitVec 64) : BitVec 64 := b + BitVec.ofNat 64 (4 * RjLLVM.Fill.prologueCode.size)

/-- The end region starts at the body's exit PC. -/
abbrev ewEndBase (b : BitVec 64) (body : Array (BitVec 32)) : BitVec 64 :=
  ewBodyBase b + BitVec.ofNat 64 (4 * body.size)

/-- **The kernel run, launch state to completion, for any body** (as
`RjLLVM.Add3Kernel.add3_kernel_reach`). -/
theorem ew_kernel_reach (hrel : ∀ k, inp.releases k = []) {body : Array (BitVec 32)}
    {b : BitVec 64} {w0 : WaitCounters} {L : Mem.Layout} {st : Isa.cdna5.State cfg}
    {s : WaveState cfg} {M : MemLift.Bytes} (Pr Pb Pe : Isa.cdna5.State cfg → Prop)
    (hJ : MemLift.MInv inp b RjLLVM.Fill.prologueCode w0 L st s M) (hpc : s.pc = b)
    (hlb : Loaded (ewBodyBase b) body st)
    (hbody : ∀ t, MemLift.MInv inp (ewBodyBase b) body w0 L t (prologueWave s) M →
      ∃ u, Reach ((mregion (ewBodyBase b) body.size Pb).sys (mmachine cfg Table.forms5 inp))
          ((mregion (ewBodyBase b) body.size Pb).exitTest (mmachine cfg Table.forms5 inp)) t
          (.exit u) ∧ EndPre (ewEndBase b body) u) :
    ∃ t u v,
      MemLift.MInv inp (ewBodyBase b) body w0 L t (prologueWave s) M ∧
      Reach ((mregion (ewBodyBase b) body.size Pb).sys (mmachine cfg Table.forms5 inp))
        ((mregion (ewBodyBase b) body.size Pb).exitTest (mmachine cfg Table.forms5 inp)) t
        (.exit u) ∧
      Reach (mstep cfg Table.forms5 inp) noExit st (.halt v) ∧
      v.cu.mem.vm.mem = u.cu.mem.vm.mem ∧
      ∀ o, Reach (mstep cfg Table.forms5 inp) noExit st o → o.Done → o = .halt v := by
  obtain ⟨t, ht, -, -, -, -, hJt⟩ := prologue_reach hrel Pr hJ hpc
  have hJ' := hJt _ _ hlb
  obtain ⟨u, hu, hE⟩ := hbody t hJ'
  have hpcu : u.slot.wave.pc = ewEndBase b body := mregion_exit_pc hu
  obtain ⟨v, hv, -, hvm, -, -⟩ := end_reach hrel Pe hE hpcu
  rw [mregion_sys] at ht hu hv
  have hvn : Reach (mstep cfg Table.forms5 inp) noExit u (.halt v) :=
    reach_noexit_of_not_exit hv (fun _ h => by cases h)
  have hrun : Reach (mstep cfg Table.forms5 inp) noExit st (.halt v) :=
    reach_noexit_seq ht (reach_noexit_seq hu hvn)
  rw [← mregion_sys (ewBodyBase b) body.size Pb] at hu
  exact ⟨t, u, v, hJ', hu, hrun, hvm, fun o ho hd => noexit_unique ho hrun hd trivial⟩

theorem argPtr_prologueWave (ps : List Param) (M : Bytes) (s : WaveState cfg) (k : Nat) :
    argPtr ps M (prologueWave s) k = argPtr ps M s k := by
  simp only [argPtr, kernAddr_prologueWave]

theorem tgtEnv_prologueWave (ps : List Param) (M : Bytes) (s : WaveState cfg) (l : Nat) :
    tgtEnv ps M (prologueWave s) l = tgtEnv ps M s l := by
  simp only [tgtEnv, argPtr_prologueWave, kernAddr_prologueWave]

/-- **An elementwise kernel, from the entry state to the halt.** For a body that `tgtAnalyze`
accepts (`r`), placed between the prologue and the end of `fill_i32`: from a state `st` at the
kernel entry `b` that meets the run invariant of the prologue (wave `s` with the inputs' clocks,
bytes `M`, counters `w0` all zero, layout `L`), with the body and end code loaded at their bases,
`v0[l] = l` and EXEC holding lanes 0-31, the `r.kargRead` kernarg bytes readable, 128 readable
bytes at each pointer `r.loads` names and 128 writable bytes at the output pointer, the full wave32
EXEC and the V# of each buffer resource parameter of the contract's shape (`VSharpOk`), the machine
run with no exit test halts in `v`, its only finished outcome, and

* byte `j < 4` of each slot `l < 32` at `argPtr ps M s r.out + 4 l` is byte `j` (little-endian)
  of `r.expr` evaluated in lane `l`'s environment `tgtEnv ps M s l` (the entry bytes);
* every byte outside `[argPtr ps M s r.out, + 128)` is the entry byte. -/
theorem ew_kernel_ids (hrel : ∀ k, inp.releases k = []) {ps : List Param}
    {body : Array (BitVec 32)} {r : TgtResult} {b : BitVec 64} {w0 : WaitCounters}
    {L : Layout} {st : Isa.cdna5.State cfg} {s : WaveState cfg} {M : Bytes}
    (Pr Pb Pe : Isa.cdna5.State cfg → Prop)
    (hJ : MInv inp b RjLLVM.Fill.prologueCode w0 L st s M) (hpc : s.pc = b)
    (hlb : Loaded (ewBodyBase b) body st) (hle : Loaded (ewEndBase b body) RjLLVM.Fill.endCode st)
    (hw0 : w0.empty = true)
    (hv : ∀ l < 32, s.readCell (.vgpr 0 l) = BitVec.ofNat 32 l)
    (hex : ∀ l < 32, (execOf s).getLsbD l = true)
    (htgt : tgtAnalyze ps body = some r) (hfacts : ∀ b, BodyFacts b body 0 r.prog)
    (hload : AccessOk L ⟨.read, kernAddr s, r.kargRead⟩)
    (hin : ∀ k ∈ r.loads, AccessOk L ⟨.read, argPtr ps M s k, 128⟩)
    (hout : AccessOk L ⟨.write, argPtr ps M s r.out, 128⟩)
    (hx32 : execOf s = 0xFFFFFFFF#64) (hvs : VSharpOk ps M s) :
    ∃ v, Reach (mstep cfg Table.forms5 inp) noExit st (.halt v) ∧
      (∀ o, Reach (mstep cfg Table.forms5 inp) noExit st o → o.Done → o = .halt v) ∧
      (∀ l < 32, ∀ j < 4,
        v.cu.mem.vm.mem.get ((argPtr ps M s r.out).toNat + 4 * l + j) =
          dwordByte (r.expr.eval (tgtEnv ps M s l)) j) ∧
      (∀ x, x < (argPtr ps M s r.out).toNat ∨ (argPtr ps M s r.out).toNat + 128 ≤ x →
        v.cu.mem.vm.mem.get x = M x) := by
  have hw : w0 = {} := waitCounters_eq_of_empty hw0
  subst hw
  -- the body's premises, read on the prologue's exit wave
  have hpc' : (prologueWave s).pc = ewBodyBase b := by rw [prologueWave_pc, hpc]
  have hload' : AccessOk L ⟨.read, kernAddr (prologueWave s), r.kargRead⟩ := by
    rw [kernAddr_prologueWave]; exact hload
  have hv' : ∀ l < 32, (prologueWave s).readCell (.vgpr 0 l) = BitVec.ofNat 32 l := fun l hl => by
    rw [prologueWave_vgpr0]; exact hv l hl
  have hex' : ∀ l < 32, (execOf (prologueWave s)).getLsbD l = true := fun l hl => by
    rw [execOf_prologueWave]; exact hex l hl
  have hin' : ∀ k ∈ r.loads, AccessOk L ⟨.read, argPtr ps M (prologueWave s) k, 128⟩ :=
    fun k hk => by rw [argPtr_prologueWave]; exact hin k hk
  have hout' : AccessOk L ⟨.write, argPtr ps M (prologueWave s) r.out, 128⟩ := by
    rw [argPtr_prologueWave]; exact hout
  have hx32' : execOf (prologueWave s) = 0xFFFFFFFF#64 := by rw [execOf_prologueWave]; exact hx32
  have hvs' : VSharpOk ps M (prologueWave s) := by
    simp only [VSharpOk, kernAddr_prologueWave]; exact hvs
  -- a code byte is not an output byte
  have hcode : ∀ x, L.isCode x = true →
      x < (argPtr ps M s r.out).toNat ∨ (argPtr ps M s r.out).toNat + 128 ≤ x := by
    intro x hx
    by_cases h1 : x < (argPtr ps M s r.out).toNat
    · exact .inl h1
    by_cases h2 : (argPtr ps M s r.out).toNat + 128 ≤ x
    · exact .inr h2
    exfalso
    have hd := (hout.2 (x - (argPtr ps M s r.out).toNat) (show _ < 128 by omega)).2
    rw [show (argPtr ps M s r.out).toNat + (x - (argPtr ps M s r.out).toNat) = x by omega, hx] at hd
    cases hd
  obtain ⟨t, u, v, hJt, hu, hrun, hvm, huniq⟩ :=
    ew_kernel_reach hrel Pr Pb Pe hJ hpc hlb fun t hJt => by
      obtain ⟨u, w, Mt, hu, hJu, -, hframe⟩ := ew_body_reach hrel htgt (hfacts _) Pb hJt hpc' hv'
        hex' hload' hin' hout' hx32' hvs'
      refine ⟨u, hu, endPre_of_minv hJu rfl (loaded_of_code_bytes hle ?_ ?_)⟩
      · rw [hJu.layout, hJ.layout]
      · intro x hx
        rw [hJ.layout] at hx
        rw [hJu.mem, hframe x (by rw [argPtr_prologueWave]; exact hcode x hx), hJ.mem]
  -- the body's exit is the one `ew_body_reach` describes
  obtain ⟨u', w, Mt, hu', hJu', hbytes, hframe⟩ := ew_body_reach hrel htgt (hfacts _) Pb hJt hpc'
    hv' hex' hload' hin' hout' hx32' hvs'
  have he : Outcome.exit u = Outcome.exit u' := Reach.det hu hu' trivial trivial
  injection he with he
  subst he
  refine ⟨v, hrun, huniq, fun l hl j hj => ?_, fun x hx => ?_⟩
  · rw [hvm, hJu'.mem, ← argPtr_prologueWave ps M s r.out, hbytes l hl j hj, tgtEnv_prologueWave]
  · rw [hvm, hJu'.mem]
    exact hframe x (by rw [argPtr_prologueWave]; exact hx)

/-! ## The per-kernel statement -/

/-- **The statement of `ew_kernel_ids` for parameters `ps`, body `body` and result `r`**: for
every launch that meets the hypotheses, the run halts in a unique `v` whose output bytes are those
of `r.expr` in each lane and whose other bytes are the entry bytes. -/
def EWKernel (ps : List Param) (body : Array (BitVec 32)) (r : TgtResult) : Prop :=
  ∀ {inp : Inputs}, (∀ k, inp.releases k = []) →
  ∀ {b : BitVec 64} {w0 : WaitCounters} {L : Layout} {st : Isa.cdna5.State cfg}
    {s : WaveState cfg} {M : Bytes} (_Pr _Pb _Pe : Isa.cdna5.State cfg → Prop),
    MInv inp b RjLLVM.Fill.prologueCode w0 L st s M → s.pc = b →
    Loaded (ewBodyBase b) body st → Loaded (ewEndBase b body) RjLLVM.Fill.endCode st →
    w0.empty = true →
    (∀ l < 32, s.readCell (.vgpr 0 l) = BitVec.ofNat 32 l) →
    (∀ l < 32, (execOf s).getLsbD l = true) →
    AccessOk L ⟨.read, kernAddr s, r.kargRead⟩ →
    (∀ k ∈ r.loads, AccessOk L ⟨.read, argPtr ps M s k, 128⟩) →
    AccessOk L ⟨.write, argPtr ps M s r.out, 128⟩ →
    execOf s = 0xFFFFFFFF#64 → VSharpOk ps M s →
    ∃ v, Reach (mstep cfg Table.forms5 inp) noExit st (.halt v) ∧
      (∀ o, Reach (mstep cfg Table.forms5 inp) noExit st o → o.Done → o = .halt v) ∧
      (∀ l < 32, ∀ j < 4,
        v.cu.mem.vm.mem.get ((argPtr ps M s r.out).toNat + 4 * l + j) =
          dwordByte (r.expr.eval (tgtEnv ps M s l)) j) ∧
      (∀ x, x < (argPtr ps M s r.out).toNat ∨ (argPtr ps M s r.out).toNat + 128 ≤ x →
        v.cu.mem.vm.mem.get x = M x)

/-- **The kernel theorem of a body**: `ew_kernel_ids` with the two per-kernel facts. -/
theorem ew_kernel {ps : List Param} {body : Array (BitVec 32)} {r : TgtResult}
    (htgt : tgtAnalyze ps body = some r) (hfacts : ∀ b, BodyFacts b body 0 r.prog) :
    EWKernel ps body r :=
  by
  intro _ hrel _ _ _ _ _ _ Pr Pb Pe hJ hpc hlb hle hw0 hv hex hload hin hout hx32 hvs
  exact ew_kernel_ids hrel Pr Pb Pe hJ hpc hlb hle hw0 hv hex htgt hfacts hload hin hout hx32 hvs

end RjLLVM.Gen.Target
