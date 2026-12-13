-- SPDX-License-Identifier: MIT
import LeanNanoLlvm.Semantics.Exec.Soundness
import LeanNanoLlvm.Semantics.DeterminismInstr
import LeanNanoLlvm.Semantics.Behaviours
import LeanNanoLlvm.Semantics.StepLemmas
import RjLLVM.Tactic

/-!
# Deterministic LLVM runs

`DetHalts v m c`: from `c`, every `Step` is silent and unique, and the unique run halts with the
return value `v` and the final memory `m`. From it follow all of `c`'s behaviours
(`DetHalts.terminates`, `DetHalts.not_abortsAfter`, `DetHalts.not_staticError`,
`DetHalts.not_diverges`, `DetHalts.terminates_unique`): the source program has exactly one
behaviour, normal termination with `v` and `m`.

`DetOk n c v m` is the checkable form: the interpreter (`execStep`) under the default oracle
takes `n` silent steps from `c` to `.halted v m`, each from a running configuration whose next
step is choice-free (`Config.nextChoiceFree`) and whose interpreter step does not depend on the
oracle. For a concrete program with symbolic arguments every conjunct reduces by `rfl`.
`DetOk.detHalts` turns it into `DetHalts` (soundness `execStep_sound`, completeness
`Step.det_of_exec`).
-/

namespace RjLLVM.LLVM

open LeanNanoLlvm LeanNanoLlvm.Semantics

/-- The unique run from `c` halts silently with `v` and `m`. -/
inductive DetHalts (v : RegisterValue) (m : MemoryState) : Config → Prop where
  | halted : DetHalts v m (.halted v m)
  | step {c c' : Config} : Step c none c' → (∀ ev c'', Step c ev c'' → ev = none ∧ c'' = c') →
      DetHalts v m c' → DetHalts v m c

namespace DetHalts

variable {v : RegisterValue} {m : MemoryState}

theorem not_step_halted {v' : RegisterValue} {m' : MemoryState} {ev : Option TraceEvent}
    {c : Config} : ¬ Step (.halted v' m') ev c := by
  intro h; cases h

/-- Every run from a `DetHalts` configuration is silent and stays in `DetHalts`. -/
theorem star {c d : Config} {tr : List TraceEvent} (h : DetHalts v m c) (hs : StarStep c tr d) :
    tr = [] ∧ DetHalts v m d := by
  induction hs with
  | refl _ => exact ⟨rfl, h⟩
  | step hstep _ ih =>
    cases h with
    | halted => exact absurd hstep not_step_halted
    | step _ huniq hnext =>
      obtain ⟨rfl, rfl⟩ := huniq _ _ hstep
      obtain ⟨htr, hd⟩ := ih hnext
      exact ⟨by simp [htr], hd⟩

/-- A configuration in `DetHalts` is running or the final one. -/
theorem cases_cfg {c : Config} (h : DetHalts v m c) :
    c = .halted v m ∨ ∃ st, c = .running st := by
  cases h with
  | halted => exact Or.inl rfl
  | step hs _ _ => cases hs <;> exact Or.inr ⟨_, rfl⟩

theorem terminates {c : Config} (h : DetHalts v m c) : Terminates c [] v m := by
  induction h with
  | halted => exact StarStep.refl _
  | step hs _ _ ih => simpa [Terminates] using StarStep.step hs ih

theorem terminates_unique {c : Config} (h : DetHalts v m c) {tr : List TraceEvent}
    {v' : RegisterValue} {m' : MemoryState} (ht : Terminates c tr v' m') :
    tr = [] ∧ v' = v ∧ m' = m := by
  obtain ⟨htr, hd⟩ := h.star ht
  rcases hd.cases_cfg with he | ⟨st, he⟩
  · cases he; exact ⟨htr, rfl, rfl⟩
  · cases he

theorem not_abortsAfter {c : Config} (h : DetHalts v m c) (tr : List TraceEvent) :
    ¬ AbortsAfter c tr := by
  rintro (⟨msg, hs⟩ | ⟨err, hs⟩)
  · rcases (h.star hs).2.cases_cfg with he | ⟨_, he⟩ <;> cases he
  · rcases (h.star hs).2.cases_cfg with he | ⟨_, he⟩ <;> cases he

theorem not_staticError {c : Config} (h : DetHalts v m c) (tr : List TraceEvent) (msg : String) :
    ¬ StarStep c tr (.staticError msg) := by
  intro hs
  rcases (h.star hs).2.cases_cfg with he | ⟨_, he⟩ <;> cases he

theorem not_diverges {c : Config} (h : DetHalts v m c) : ¬ Diverges c := by
  induction h with
  | halted =>
    rintro ⟨f, ev, h0, hf⟩
    have := hf 0
    rw [h0] at this
    exact not_step_halted this
  | step _ huniq _ ih =>
    rintro ⟨f, ev, h0, hf⟩
    have h1 := hf 0
    rw [h0] at h1
    obtain ⟨_, he⟩ := huniq _ _ h1
    exact ih ⟨fun n => f (n + 1), fun n => ev (n + 1), he, fun n => hf (n + 1)⟩

end DetHalts

/-- `c` is a running configuration. -/
def isRunning : Config → Bool
  | .running _ => true
  | _ => false

/-- The checkable form of `DetHalts`: `n` interpreter steps under the default oracle. -/
def DetOk : Nat → Config → RegisterValue → MemoryState → Prop
  | 0, c, v, m => c = .halted v m
  | n + 1, c, v, m =>
    isRunning c = true ∧ c.nextChoiceFree = true ∧
    (∀ o, (execStep o c).1 = none ∧ (execStep o c).2.1 = (execStep default c).2.1) ∧
    DetOk n (execStep default c).2.1 v m

theorem erase_eq_of_running_or_halted {v : RegisterValue} {m : MemoryState} {c d : Config} (he : c.erase = d.erase)
    (hd : d = .halted v m ∨ ∃ st, d = .running st) : c = d := by
  rcases hd with rfl | ⟨st, rfl⟩ <;> cases c <;> simp_all [Config.erase]

theorem DetOk.cfg {n : Nat} {c : Config} {v : RegisterValue} {m : MemoryState}
    (h : DetOk n c v m) : c = .halted v m ∨ ∃ st, c = .running st := by
  cases n with
  | zero => exact Or.inl h
  | succ n =>
    obtain ⟨h1, -⟩ := h
    cases c <;> simp_all [isRunning]

/-- **Soundness of the checkable form.** -/
theorem DetOk.detHalts : ∀ {n : Nat} {c : Config} {v : RegisterValue} {m : MemoryState},
    Config.WellFormed c → DetOk n c v m → DetHalts v m c
  | 0, c, v, m, _, h => by cases h; exact .halted
  | n + 1, c, v, m, hwf, ⟨hrun, hcf, hind, hrest⟩ => by
    obtain ⟨st, rfl⟩ : ∃ st, c = .running st := by
      cases c <;> simp_all [isRunning]
    have hs : Step (.running st) (execStep default (.running st)).1
        (execStep default (.running st)).2.1 :=
      execStep_sound (o' := (execStep default (.running st)).2.2) hwf rfl
    have hev : (execStep default (.running st)).1 = none := (hind default).1
    rw [hev] at hs
    refine .step hs (fun ev c'' hs'' => ?_) (DetOk.detHalts (Step.preserves_wf hwf hs) hrest)
    obtain ⟨h1, h2⟩ := Step.det_of_exec hcf
      (fun o => ⟨by rw [(hind o).1, hev], by rw [(hind o).2]⟩) hs''
    exact ⟨h1.trans hev, erase_eq_of_running_or_halted h2 hrest.cfg⟩

/-! ## Deterministic prefixes and hand-checked steps

`DetTo n c d`: `n` interpreter steps from `c` reach `d`, each checked as in `DetOk`. It splits a
run where one step cannot be checked by evaluation (a memory access at a symbolic address): the
steps before it by `det_to`, that step by a lemma (`detHalts_store`), the rest by `det_ok`. -/

/-- `n` checked interpreter steps from `c` reach `d`. -/
def DetTo : Nat → Config → Config → Prop
  | 0, c, d => c = d
  | n + 1, c, d =>
    isRunning c = true ∧ c.nextChoiceFree = true ∧
    (∀ o, (execStep o c).1 = none ∧ (execStep o c).2.1 = (execStep default c).2.1) ∧
    DetTo n (execStep default c).2.1 d

theorem DetTo.detHalts {v : RegisterValue} {m : MemoryState} :
    ∀ {n : Nat} {c d : Config}, Config.WellFormed c → DetTo n c d →
      (Config.WellFormed d → DetHalts v m d) → DetHalts v m c
  | 0, c, d, hwf, h, hd => by cases h; exact hd hwf
  | n + 1, c, d, hwf, ⟨hrun, hcf, hind, hrest⟩, hd => by
    obtain ⟨st, rfl⟩ : ∃ st, c = .running st := by
      cases c <;> simp_all [isRunning]
    have hs : Step (.running st) (execStep default (.running st)).1
        (execStep default (.running st)).2.1 :=
      execStep_sound (o' := (execStep default (.running st)).2.2) hwf rfl
    have hev : (execStep default (.running st)).1 = none := (hind default).1
    rw [hev] at hs
    have hnext := DetTo.detHalts (Step.preserves_wf hwf hs) hrest hd
    refine .step hs (fun ev c'' hs'' => ?_) hnext
    obtain ⟨h1, h2⟩ := Step.det_of_exec hcf
      (fun o => ⟨by rw [(hind o).1, hev], by rw [(hind o).2]⟩) hs''
    exact ⟨h1.trans hev, erase_eq_of_running_or_halted h2 hnext.cases_cfg⟩

/-- **A store step** at a pointer whose access `verifyMemAccess` accepts: the only step from
`.running st` is silent and writes the value's bytes at the access's object and offset. -/
theorem detHalts_store {v : RegisterValue} {m : MemoryState} {st : MachineState}
    {frame : CallFrame} {callers : List CallFrame} {iid : AST.InstructionId}
    {valTy : AST.LlvmType} {valExp : AST.Exp} {ptrTy : AST.LlvmType}
    {ptrExp : AST.Exp} {align? : Option Nat} {rest : AST.Code}
    {val : RegisterValue} {as : Nat} {p : Pointer} {mo : MemoryObject} {off : Nat}
    (hf : st.frames = frame :: callers)
    (hc : frame.remainingCode = (iid, .store valTy valExp ptrTy ptrExp align? false) :: rest)
    (h1 : evalPureLeafExp? st.dataLayout st.config frame.registers st.memory valTy valExp =
      some (.ok val))
    (h2 : evalPureLeafExp? st.dataLayout st.config frame.registers st.memory ptrTy ptrExp =
      some (.ok (.ptr as (.value p))))
    (hver : st.memory.verifyMemAccess p (st.dataLayout.typeStoreSize valTy)
      (align?.getD (st.dataLayout.typeABIAlign valTy)) true = .ok (mo, off))
    (hwf : Config.WellFormed (.running st))
    (hrest : Config.WellFormed (finishVoidInstr st frame callers rest
        ((st.memory.bindWildcard p.prov mo.allocId).writeObjectBytes mo.allocId off
          (valueToBytes st.dataLayout st.config val valTy))) →
      DetHalts v m (finishVoidInstr st frame callers rest
        ((st.memory.bindWildcard p.prov mo.allocId).writeObjectBytes mo.allocId off
          (valueToBytes st.dataLayout st.config val valTy)))) :
    DetHalts v m (.running st) := by
  have hiff := Step.store_leaf_iff hf hc h1 h2
  have hs : Step (.running st) none (finishVoidInstr st frame callers rest
      ((st.memory.bindWildcard p.prov mo.allocId).writeObjectBytes mo.allocId off
        (valueToBytes st.dataLayout st.config val valTy))) := by
    rw [hiff, hver]
    exact ⟨by simp, rfl⟩
  refine .step hs (fun ev c'' hs'' => ?_) (hrest (Step.preserves_wf hwf hs))
  have := (hiff ev c'').1 hs''
  rw [hver] at this
  obtain ⟨he, hc'⟩ := this
  exact ⟨by simpa using he, hc'⟩

/-- Prove `DetTo n c d` with `d` the configuration after `n` default interpreter steps. -/
macro "det_to" : tactic => `(tactic| (
  repeat refine ⟨by kernel_rfl, by kernel_rfl,
    fun o => by cases o; exact ⟨by kernel_rfl, by kernel_rfl⟩, ?_⟩
  rfl))

/-- Prove `DetOk n c v m` by evaluating the interpreter on the (symbolic) configuration: each
step's conjuncts by definitional unfolding, the oracle by cases. -/
macro "det_ok" : tactic => `(tactic| (
  repeat refine ⟨by kernel_rfl, by kernel_rfl,
    fun o => by cases o; exact ⟨by kernel_rfl, by kernel_rfl⟩, ?_⟩
  show _ = _
  kernel_rfl))

end RjLLVM.LLVM
