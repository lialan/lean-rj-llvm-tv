-- SPDX-License-Identifier: MIT
import RjLLVM.Gen.CFG.Source.Walk

/-!
# The paths of a work-item through a single-block loop

`loopSum` (`RjLLVM.Gen.CFG.Source.Analyze`) describes all iterations of a single-block loop at
once. Iteration `j` (from 0) runs in the environment `ρ.iter (a j) j` (`Env.iter`) of the lane
environment `ρ`, with `a j = accAt step ρ init j` the accumulator: the phis hold their forms
(`loopForms`) in that environment.

* `body_ok`: the body (`bodyRun`) from a state whose registers agree with `Γ` and `Δ` reaches
  the terminator, with registers that agree with the result of `bodyRun`;
* `loop_iter`: by induction on the iterations left, from the start of iteration `j` of a loop
  that runs `T = eqCount (E.eval ρ)` iterations (`cntOf_sound`), the work-item halts as the
  continuation from the exit (`JumpOk`) says, in the environment `ρ.setArg xBase (b.val ρ)`;
* `loopSum_ok`: the jump into the loop;
* `walk_k`, `walk_ok`: `walk D lp n` has the properties `KOk` and `JumpOk`, by induction over the
  fuel `n`, for every argument function (the iterations and the exit change the placeholder
  arguments).

The registers and conditions from before the loop do not read the placeholders, so their values
are the same in every iteration (`CtxOk.agree`, `DOk.agree`).
-/

set_option linter.unusedSimpArgs false
set_option linter.deprecated false

namespace RjLLVM.Gen.CFG

open LeanNanoLlvm LeanNanoLlvm.AST LeanNanoLlvm.Semantics RjLLVM.LLVM RjLLVM.Gen RjLLVM.Gen.Source
open RjLLVM.LLVM.Fill (valByte valBytes wrBytes laneCfg)
open RjLLVM.LLVM.Add3K (bufOf bufObj)

/-! ## Environments -/

theorem EnvAgree.mono {f g : Nat → Bool} {ρ ρ' : Env} (h : EnvAgree g ρ ρ')
    (hfg : ∀ i, f i = true → g i = true) : EnvAgree f ρ ρ' :=
  ⟨h.buf, h.lane, fun i hi => h.arg i (hfg i hi)⟩

theorem okX_noLV {i : Nat} (h : okX i = true) : noLV i = true := by
  simp only [okX, Bool.and_eq_true] at h; exact h.1

theorem laneEnv_eta {bufs : Nat → Fin 32 → BitVec 32} {args : Nat → BitVec 32} {l : Fin 32}
    {ρ : Env} (h : EnvAgree (fun _ => false) (laneEnv bufs args l) ρ) : laneEnv bufs ρ.arg l = ρ := by
  obtain ⟨hb, hl, -⟩ := h
  rcases ρ with ⟨b, a, ln⟩
  simp only at hb hl
  rw [← hb, ← hl]
  rfl

theorem AVal.conc_agree {f : Nat → Bool} {ρ ρ' : Env} (h : EnvAgree f ρ ρ') (bases : Nat → BitVec 64)
    (l : Nat) : ∀ {a : AVal}, a.argsAll f = true → a.conc ρ bases l = a.conc ρ' bases l
  | .val e, hf => by simp only [AVal.conc, LExpr.eval_agree h hf]
  | .idx, _ | .ptr _, _ | .slot _, _ => rfl

theorem look_mem {Γ : Ctx} {r : RawId} {a : AVal} (h : look Γ r = some a) : (r, a) ∈ Γ := by
  induction Γ with
  | nil => simp [look] at h
  | cons x Γ ih =>
    rw [show x = (x.1, x.2) from rfl, look_cons] at h
    split at h
    · rename_i hr; cases h; subst hr; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih h)

theorem lookup_mem {β : Type} {Δ : List (RawId × β)} {r : RawId} {b : β} (h : Δ.lookup r = some b) :
    (r, b) ∈ Δ := by
  induction Δ with
  | nil => simp at h
  | cons x Δ ih =>
    rcases x with ⟨r', b'⟩
    by_cases hr : r = r'
    · subst hr; simp at h; subst h; exact List.mem_cons_self
    · rw [lookup_cons'] at h; rw [if_neg hr] at h; exact List.mem_cons_of_mem _ (ih h)

/-- With distinct names, a member is what `lookup` finds. -/
theorem lookup_of_mem {β : Type} {Δ : List (RawId × β)} (hnd : (Δ.map (·.1)).Nodup) {r : RawId} {b : β}
    (h : (r, b) ∈ Δ) : Δ.lookup r = some b := by
  induction Δ with
  | nil => cases h
  | cons x Δ ih =>
    rcases x with ⟨r', b'⟩
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnd
    rcases List.mem_cons.1 h with he | h'
    · cases he; simp
    · have hr : r ≠ r' := by
        rintro rfl; exact hnd.1 ⟨(r, b), h', rfl⟩
      rw [lookup_cons', if_neg hr]
      exact ih hnd.2 h'

theorem _root_.RjLLVM.Gen.Source.CtxOk.agree {ps : List Param} {ρ ρ' : Env} {bases : Nat → BitVec 64}
    {l : Nat} {Γ : Ctx} {regs : AssocMap Identifier RegisterValue} {f : Nat → Bool}
    (h : CtxOk ps ρ bases l Γ regs) (hΓ : Γ.all (fun x => x.2.argsAll f) = true)
    (he : EnvAgree f ρ ρ') : CtxOk ps ρ' bases l Γ regs := by
  refine ⟨fun r a ha => ?_, h.ok⟩
  rw [h.get r a ha]
  have := List.all_eq_true.1 hΓ _ (look_mem ha)
  rw [AVal.conc_agree he bases l this]

theorem DOk.agree {ρ ρ' : Env} {Δ : Conds} {regs : AssocMap Identifier RegisterValue}
    {f : Nat → Bool} (h : DOk ρ Δ regs) (hΔ : Δ.all (fun x => x.2.argsAll f) = true)
    (he : EnvAgree f ρ ρ') : DOk ρ' Δ regs := by
  intro r b hb
  rw [h r b hb]
  have := List.all_eq_true.1 hΔ _ (lookup_mem hb)
  rw [BExpr.eval_agree he this]

/-- An argument function that agrees with the lane's arguments outside `okX` gives the same
memory, when the stored value does not read the placeholders. -/
theorem outAt_agree {bufs : Nat → Fin 32 → BitVec 32} {args args' : Nat → BitVec 32}
    {w : Fin 32 → BitVec 32} {l : Fin 32}
    (he : EnvAgree okX (laneEnv bufs args l) (laneEnv bufs args' l)) :
    ∀ (st : Stored), storedOk st = true → outAt bufs args w l st = outAt bufs args' w l st
  | none, _ => rfl
  | some (k, e), hf => by simp only [outAt, LExpr.eval_agree he (show e.argsAll okX = true from hf)]

/-! ## The body -/

theorem bodyRun_ext {ok : Obl → Bool} : ∀ (cs : List CInstr) (Γ : Ctx) (Δ : Conds) (st : Stored)
    (Γ' : Ctx) (Δ' : Conds), bodyRun ok cs Γ Δ st = some (Γ', Δ') →
      (∃ p, Γ' = p ++ Γ) ∧ ∃ q, Δ' = q ++ Δ
  | [], Γ, Δ, st, Γ', Δ', h => by
    simp only [bodyRun, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨⟨[], rfl⟩, ⟨[], rfl⟩⟩
  | .base s :: cs, Γ, Δ, st, Γ', Δ', h => by
    simp only [bodyRun] at h
    split at h
    · split at h
      · rename_i Γ1 st1 hs
        split at h
        · obtain ⟨⟨p, hp⟩, hq⟩ := bodyRun_ext cs _ _ _ _ _ h
          rcases absStep_dst hs with ⟨-, rfl⟩ | ⟨d, a, -, rfl⟩
          · exact ⟨⟨p, hp⟩, hq⟩
          · exact ⟨⟨p ++ [(d, a)], by simp [hp]⟩, hq⟩
        · cases h
      · cases h
    · cases h
  | .icmp dst ss p a b :: cs, Γ, Δ, st, Γ', Δ', h => by
    simp only [bodyRun] at h
    split at h
    · rename_i ea eb _ _
      split at h
      · obtain ⟨hp, ⟨q, hq⟩⟩ := bodyRun_ext cs _ _ _ _ _ h
        exact ⟨hp, ⟨q ++ [(dst, BExpr.cmp (cmpOf p) ea eb)], by simp [hq]⟩⟩
      · cases h
    · cases h
  | .sel .. :: _, _, _, _, _, _, h => by simp [bodyRun] at h

section Body

variable {D : Definition} {dl : DataLayout} {sp : EWSpec} {bases : Nat → BitVec 64}
  {bufs : Nat → Fin 32 → BitVec 32} {args : Nat → BitVec 32} {w : Fin 32 → BitVec 32}
  {l : Fin 32}

/-- **The body of a loop.** -/
theorem body_ok (hphi : D.phisChoiceFree = true) (hdl : DlFacts dl) (hB : SrcBases sp bases)
    (hw : w l = bufs sp.out l) {ok : Obl → Bool}
    (hok : ∀ o, ok o = true → o.holds (laneEnv bufs args l) = true) {v : RegisterValue}
    {M : MemoryState} {cur : BlockId} {term : Terminator} {stored : Stored}
    (hout : ∀ k e, stored = some (k, e) → k = sp.out) :
    ∀ (cs : List CInstr) (Γ : Ctx) (Δ : Conds) (Γ' : Ctx) (Δ' : Conds) (st : MachineState)
      (fr : CallFrame), bodyRun ok cs Γ Δ stored = some (Γ', Δ') →
      CSt D dl l.val st fr cur term cs (memAt sp bases bufs args w l stored) →
      CtxOk sp.params (laneEnv bufs args l) bases l.val Γ fr.registers →
      DOk (laneEnv bufs args l) Δ fr.registers → Config.WellFormed (.running st) →
      (∀ st' fr', CSt D dl l.val st' fr' cur term [] (memAt sp bases bufs args w l stored) →
        CtxOk sp.params (laneEnv bufs args l) bases l.val Γ' fr'.registers →
        DOk (laneEnv bufs args l) Δ' fr'.registers → Config.WellFormed (.running st') →
        DetHalts v M (.running st')) →
      DetHalts v M (.running st)
  | [], Γ, Δ, Γ', Δ', st, fr, h, hS, hΓ, hΔ, hwf, K => by
    simp only [bodyRun, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact K st fr hS hΓ hΔ hwf
  | .base s :: cs, Γ, Δ, Γ', Δ', st, fr, h, hS, hΓ, hΔ, hwf, K => by
    simp only [bodyRun] at h
    split at h
    · rename_i hc
      simp only [Bool.and_eq_true, List.all_eq_true] at hc
      split at h
      · rename_i Γ1 st1 hs
        split at h
        · rename_i hst
          subst hst
          exact base_step hphi hdl hB hw hs hc.1.2 (fun o ho => hok o (hc.2 o ho)) hout hS hΓ hΔ
            hwf (fun st'' fr'' hS' hΓ' hΔ' hwf' =>
              body_ok hphi hdl hB hw hok hout cs _ _ _ _ st'' fr'' h hS' hΓ' hΔ' hwf' K)
        · cases h
      · cases h
    · cases h
  | .icmp dst ss p a b :: cs, Γ, Δ, Γ', Δ', st, fr, h, hS, hΓ, hΔ, hwf, K => by
    simp only [bodyRun] at h
    split at h
    · rename_i ea eb ha hb
      split at h
      · rename_i hc
        simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at hc
        exact icmp_step ha hb hc.1 hc.2 hS hΓ hΔ hwf (fun st' fr' hS' hΓ' hΔ' hwf' =>
          body_ok hphi hdl hB hw hok hout cs _ _ _ _ st' fr' h hS' hΓ' hΔ' hwf' K)
      · cases h
    · cases h
  | .sel .. :: _, _, _, _, _, _, _, h, _, _, _, _, _ => by simp [bodyRun] at h

end Body

/-! ## Obligations in an iteration -/

theorem defOk_add_small {nuw nsw : Bool} {x y : BitVec 32} (h : x.toNat + y.toNat < 2 ^ 31) :
    defOk (.add nuw nsw) x y = true := by
  have hx := BitVec.toInt_eq_toNat_cond x
  have hy := BitVec.toInt_eq_toNat_cond y
  have hs : BitVec.saddOverflow x y = false := by
    simp only [BitVec.saddOverflow, Bool.or_eq_false_iff, decide_eq_false_iff_not]
    split at hx <;> split at hy <;> constructor <;> omega
  have hu : BitVec.uaddOverflow x y = false := by
    simp only [BitVec.uaddOverflow, decide_eq_false_iff_not]
    omega
  simp [defOk, evalIntBinaryScalarPure, add, hs, hu]
  rfl

theorem addIdxOk_sound {U : Nat} {a : LExpr} {c : Nat} (h : addIdxOk U a c = true) {ρ : Env}
    {j : Nat} (hj : j < U) (hρ : ρ.arg idxIx = BitVec.ofNat 32 j) {nuw nsw : Bool} :
    defOk (.add nuw nsw) (a.eval ρ) ((LExpr.const c).eval ρ) = true := by
  unfold addIdxOk at h
  split at h
  · rename_i e0 ha
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨-, hae⟩ := affIdx_sound ha
    apply defOk_add_small
    rw [hae, if_pos rfl, hρ, LExpr.eval_ground h.1 ρ env0]
    simp only [LExpr.eval, BitVec.toNat_add, BitVec.toNat_ofNat]
    have := (e0.eval env0).isLt
    rw [Nat.mod_eq_of_lt (a := j) (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  · cases h

theorem oblLoop_sound {U : Nat} {o : Obl} (h : oblLoop U o = true) {ρ : Env} {j : Nat}
    (hj : j < U) (hρ : ρ.arg idxIx = BitVec.ofNat 32 j) : o.holds ρ = true := by
  unfold oblLoop at h
  split at h
  · rename_i nuw nsw a c
    rcases Bool.or_eq_true_iff.1 h with h | h
    · exact Obl.holds_of_groundOk h ρ
    · exact addIdxOk_sound h hj hρ
  · exact Obl.holds_of_groundOk h ρ

/-! ## Lists of bindings -/

theorem pushUps_eq : ∀ (Γ : Ctx) (ups : List (RawId × LExpr)),
    pushUps Γ ups = (ups.map fun u => (u.1, AVal.val u.2)).reverse ++ Γ
  | _, [] => rfl
  | Γ, (r, e) :: ups => by
    simp only [pushUps, pushUps_eq _ ups, List.map_cons, List.reverse_cons, List.append_assoc,
      List.singleton_append]

theorem CtxOk.suffix {ps : List Param} {ρ : Env} {bases : Nat → BitVec 64} {l : Nat}
    {Γ Γ2 p : Ctx} {regs : AssocMap Identifier RegisterValue} (h : CtxOk ps ρ bases l Γ2 regs)
    (hnd : (Γ2.map (·.1)).Nodup) (he : Γ2 = p ++ Γ) : CtxOk ps ρ bases l Γ regs := by
  have hl : ∀ r a, look Γ r = some a → look Γ2 r = some a := fun r a ha =>
    lookup_of_mem hnd (by rw [he]; exact List.mem_append_right _ (look_mem ha))
  exact ⟨fun r a ha => h.get r a (hl r a ha), fun r a ha => h.ok r a (hl r a ha)⟩

theorem DOk.suffix {ρ : Env} {Δ Δ2 q : Conds} {regs : AssocMap Identifier RegisterValue}
    (h : DOk ρ Δ2 regs) (hnd : (Δ2.map (·.1)).Nodup) (he : Δ2 = q ++ Δ) : DOk ρ Δ regs :=
  fun r b hb => h r b (lookup_of_mem hnd (by rw [he]; exact List.mem_append_right _ (lookup_mem hb)))

theorem lookup_append_none {β : Type} {q Δ : List (RawId × β)} {r : RawId}
    (h : (q ++ Δ).lookup r = none) : Δ.lookup r = none := by
  induction q with
  | nil => exact h
  | cons x q ih =>
    rcases x with ⟨r', b'⟩
    rw [List.cons_append, lookup_cons'] at h
    split at h
    · cases h
    · exact ih h

theorem backOk_keys {acc : Option RawId} : ∀ {ups bs : List (RawId × LExpr)}, backOk acc ups bs = true →
    ups.map (·.1) = bs.map (·.1)
  | [], [], _ => rfl
  | u :: us, b :: bs, h => by
    simp only [backOk, Bool.and_eq_true, beq_iff_eq] at h
    simp only [List.map_cons, h.1.1, backOk_keys h.2]
  | [], _ :: _, h | _ :: _, [], h => by simp [backOk] at h

/-- The phi values of the back edge are the forms of the next iteration. -/
theorem ups_next {acc : Option RawId} {ρ : Env} {a a' : BitVec 32} {j : Nat}
    {bases : Nat → BitVec 64} {l : Nat} :
    ∀ {ups bs : List (RawId × LExpr)}, backOk acc ups bs = true →
      (∀ b ∈ bs, acc = some b.1 → b.2.eval (ρ.iter a j) = a') →
      (∀ u ∈ ups, u.2.argsAll noLV = true) →
      upsConc (ρ.iter a j) bases l bs = upsConc (ρ.iter a' (j + 1)) bases l (loopForms acc ups)
  | [], [], _, _, _ => rfl
  | u :: us, b :: bs, h, hb, hu => by
    simp only [backOk, Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true] at h
    obtain ⟨⟨hk, hv⟩, hrest⟩ := h
    simp only [upsConc, loopForms, List.map_cons, List.cons.injEq] at ⊢
    refine ⟨?_, ups_next hrest (fun b' hb' => hb b' (List.mem_cons_of_mem _ hb'))
      (fun u' hu' => hu u' (List.mem_cons_of_mem _ hu'))⟩
    refine Prod.ext hk.symm ?_
    simp only [AVal.conc]
    by_cases ha : acc = some u.1
    · simp only [ha, ite_true, LExpr.eval, iter_acc]
      rw [hb b List.mem_cons_self (by rw [← hk]; exact ha)]
    · simp only [ha, ite_false, LExpr.eval, ACOp.f]
      rcases hv with hv | hv
      · exact absurd hv ha
      · rw [eval_eq_of_rnorm hv]
        have hu0 := hu u List.mem_cons_self
        simp only [LExpr.eval, ACOp.f, iter_idx,
          ← LExpr.eval_agree (agree_iter ρ a j) hu0, ← LExpr.eval_agree (agree_iter ρ a' (j + 1)) hu0]
        have : BitVec.ofNat 32 j + BitVec.ofNat 32 1 = BitVec.ofNat 32 (j + 1) := by
          apply BitVec.eq_of_toNat_eq
          simp [BitVec.toNat_add, Nat.add_mod]
        rw [this]
  | [], _ :: _, h, _, _ | _ :: _, [], h, _, _ => by simp [backOk] at h

/-- The phi values on entry are the forms of iteration 0. -/
theorem ups_entry {acc : Option RawId} {ρ : Env} {a0 : BitVec 32} {bases : Nat → BitVec 64}
    {l : Nat} : ∀ {ups : List (RawId × LExpr)}, (∀ u ∈ ups, acc = some u.1 → u.2.eval ρ = a0) →
      (∀ u ∈ ups, u.2.argsAll noLV = true) →
      upsConc ρ bases l ups = upsConc (ρ.iter a0 0) bases l (loopForms acc ups)
  | [], _, _ => rfl
  | u :: us, hb, hu => by
    simp only [upsConc, loopForms, List.map_cons, List.cons.injEq]
    refine ⟨?_, ups_entry (fun u' hu' => hb u' (List.mem_cons_of_mem _ hu'))
      (fun u' hu' => hu u' (List.mem_cons_of_mem _ hu'))⟩
    by_cases ha : acc = some u.1
    · simp only [ha, ite_true, AVal.conc, LExpr.eval, iter_acc, hb u List.mem_cons_self ha]
    · have hu0 := hu u List.mem_cons_self
      simp only [ha, ite_false, AVal.conc, LExpr.eval, ACOp.f, iter_idx,
        ← LExpr.eval_agree (agree_iter ρ a0 0) hu0]
      simp

/-- The value of a key in a list with distinct keys. -/
theorem stepOf_eq {acc : Option RawId} {bs : List (RawId × LExpr)} (hnd : (bs.map (·.1)).Nodup)
    {b : RawId × LExpr} (hb : b ∈ bs) (ha : acc = some b.1) : stepOf acc bs = b.2 := by
  subst ha
  simp only [stepOf, lookup_of_mem hnd hb, Option.getD_some]

theorem initOf_eq {acc : Option RawId} {ups : List (RawId × LExpr)} (hnd : (ups.map (·.1)).Nodup)
    {u : RawId × LExpr} (hu : u ∈ ups) (ha : acc = some u.1) : initOf acc ups = u.2 := by
  subst ha
  simp only [initOf, lookup_of_mem hnd hu, Option.getD_some]

/-! ## The exit -/

theorem mem_exitCtx {step : LExpr} : ∀ {Γ : Ctx} {r : RawId} {a : AVal}, (r, a) ∈ exitCtx step Γ →
    ∃ a', (r, a') ∈ Γ ∧ ((a = a' ∧ a'.argsAll okX = true) ∨ (a' = .val step ∧ a = .val (.arg xBase)))
  | [], _, _, h => by cases h
  | (r', a') :: Γ, r, a, h => by
    simp only [exitCtx] at h
    split at h
    · rename_i hok
      rcases List.mem_cons.1 h with he | h
      · cases he; exact ⟨a', List.mem_cons_self, .inl ⟨rfl, hok⟩⟩
      · obtain ⟨a'', h1, h2⟩ := mem_exitCtx h
        exact ⟨a'', List.mem_cons_of_mem _ h1, h2⟩
    · split at h
      · rename_i hst
        rcases List.mem_cons.1 h with he | h
        · cases he; exact ⟨a', List.mem_cons_self, .inr ⟨hst, rfl⟩⟩
        · obtain ⟨a'', h1, h2⟩ := mem_exitCtx h
          exact ⟨a'', List.mem_cons_of_mem _ h1, h2⟩
      · obtain ⟨a'', h1, h2⟩ := mem_exitCtx h
        exact ⟨a'', List.mem_cons_of_mem _ h1, h2⟩

/-- **The registers after the loop.** -/
theorem exitCtx_ok {ps : List Param} {ρ ρX : Env} {bases : Nat → BitVec 64} {l : Nat}
    {Γ : Ctx} {regs : AssocMap Identifier RegisterValue} {step : LExpr}
    (h : CtxOk ps ρ bases l Γ regs) (hnd : (Γ.map (·.1)).Nodup) (he : EnvAgree okX ρ ρX)
    (hx : step.eval ρ = ρX.arg xBase) : CtxOk ps ρX bases l (exitCtx step Γ) regs := by
  constructor
  · intro r a ha
    obtain ⟨a', h1, h2⟩ := mem_exitCtx (look_mem ha)
    rw [h.get r a' (lookup_of_mem hnd h1)]
    rcases h2 with ⟨rfl, hok⟩ | ⟨rfl, rfl⟩
    · rw [AVal.conc_agree he bases l hok]
    · simp only [AVal.conc, LExpr.eval, hx]
  · intro r a ha
    obtain ⟨a', h1, h2⟩ := mem_exitCtx (look_mem ha)
    rcases h2 with ⟨rfl, -⟩ | ⟨rfl, rfl⟩
    · exact h.ok r a (lookup_of_mem hnd h1)
    · trivial

theorem DOk.filter {ρ ρX : Env} {Δ : Conds} {regs : AssocMap Identifier RegisterValue}
    (h : DOk ρ Δ regs) (hnd : (Δ.map (·.1)).Nodup) (he : EnvAgree okX ρ ρX) :
    DOk ρX (Δ.filter (fun x => x.2.argsAll okX)) regs := by
  intro r b hb
  have hm := lookup_mem hb
  rw [List.mem_filter] at hm
  rw [h r b (lookup_of_mem hnd hm.1), BExpr.eval_agree he hm.2]

/-! ## The iterations -/

theorem selfLoop_spec {blk : Block} {c : RawId} {X : BlockId} {pos : Bool}
    (h : selfLoop blk = some (c, X, pos)) :
    ∃ t f, blk.terminator.2 = .condBr (.identifier (.local_id c)) t f ∧
      (if pos then t = blk.id ∧ f = X else f = blk.id ∧ t = X) := by
  unfold selfLoop at h
  split at h
  next c' t f ht =>
    split at h
    · rename_i h1
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨h0, h2, h3⟩ := h
      subst h3 h0
      exact ⟨t, f, ht, h1.1, h2⟩
    · split at h
      · rename_i h2
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨h0, h4, h3⟩ := h
        subst h3 h0
        exact ⟨t, f, ht, h2.1, h4⟩
      · cases h
  next => cases h

theorem findBlock?_id {D : Definition} {dest : BlockId} {blk : Block}
    (h : D.findBlock? dest = some blk) : blk.id = dest := by
  unfold Definition.findBlock? at h
  have := List.find?_some h
  simpa using this

section Iter

variable {D : Definition} {dl : DataLayout} {sp : EWSpec} {bases : Nat → BitVec 64}
  {bufs : Nat → Fin 32 → BitVec 32} {args : Nat → BitVec 32} {w : Fin 32 → BitVec 32}
  {l : Fin 32}

/-- A `br i1` whose condition register holds `cb`, to a block with the phi values `ups`. -/
theorem condBr_jump {st : MachineState} {fr : CallFrame} {cur : BlockId} {term : Terminator}
    {mem : MemoryState} {c : RawId} {t f : BlockId} {cb : Bool} {blk' : Block}
    {ups : List (RawId × RegisterValue)} {v : RegisterValue} {M : MemoryState}
    (hS : CSt D dl l.val st fr cur term [] mem)
    (hterm : term = .condBr (.identifier (.local_id c)) t f)
    (hreg : fr.registers.get? (.local_id c) = some (.bv 1 (.value (BitVec.ofBool cb))))
    (hfind : D.findBlock? (if cb then t else f) = some blk')
    (hphis : ∀ res, EvalPhis st.dataLayout st.config fr.registers fr.curBlock st.memory
      (splitPhis blk'.code).1 res ↔ res = .ok (ups, st.memory))
    (hwf : Config.WellFormed (.running st))
    (hK : Config.WellFormed (.running (st.withFramesAndMemory
        [fr.jumpTo blk'.id (splitPhis blk'.code).2 blk'.terminator
          (commitPhiUpdates fr.registers ups)] st.memory)) →
      DetHalts v M (.running (st.withFramesAndMemory
        [fr.jumpTo blk'.id (splitPhis blk'.code).2 blk'.terminator
          (commitPhiUpdates fr.registers ups)] st.memory))) :
    DetHalts v M (.running st) := by
  have hc : fr.remainingCode = [] := hS.code
  have hcond := leaf_reg (dl := st.dataLayout) (cfg := st.config) (mem := st.memory)
    (ty := .i1) hreg
  subst hterm
  cases cb
  · have hiff := Step.condBr_val_det_iff hS.frames hc (term_eq hS.term) hcond
      (by rw [hS.defn]; exact hfind) rfl hphis
    exact detHalts_next hiff hwf hK
  · have hiff := Step.condBr_val_det_iff hS.frames hc (term_eq hS.term) hcond
      (by rw [hS.defn]; exact hfind) rfl hphis
    exact detHalts_next hiff hwf hK

theorem keys_mem {ups bs : List (RawId × LExpr)} (hk : ups.map (·.1) = bs.map (·.1))
    {u : RawId × LExpr} (hu : u ∈ ups) : ∃ b ∈ bs, b.1 = u.1 := by
  have : u.1 ∈ bs.map (·.1) := by rw [← hk]; exact List.mem_map_of_mem hu
  simpa using this

theorem loopForms_keys (acc : Option RawId) (ups : List (RawId × LExpr)) :
    (loopForms acc ups).map (·.1) = ups.map (·.1) := by
  simp [loopForms, List.map_map, Function.comp_def]

/-- **The iterations of a loop**, by induction on the iterations left: from the start of
iteration `j` (the phis hold their forms in `ρ.iter (a j) j`), the work-item halts as the exit
continuation says, in the environment `ρX` where `arg xBase` is the loop's result. -/
theorem loop_iter (hphi : D.phisChoiceFree = true) (hdl : DlFacts dl) (hB : SrcBases sp bases)
    (hw : w l = bufs sp.out l)
    {blk : Block} {c : RawId} {X : BlockId} {pos : Bool} {cs : List CInstr} {Γ : Ctx}
    {Δ : Conds} {st : Stored} {acc : Option RawId} {ups bs : List (RawId × LExpr)}
    {E : LExpr} {U : Nat} {Γ2 : Ctx} {Δ2 : Conds} {bc : BExpr} {J : Jump} {v : CExpr}
    {ρ ρX : Env} {a0 : BitVec 32} {T : Nat}
    (hρ : ρ = laneEnv bufs args l) (hT : T = eqCount (E.eval ρ))
    (hρX : ρX = ρ.setArg xBase (accAt (stepOf acc bs) ρ a0 T))
    (hfind : D.findBlock? blk.id = some blk)
    (hsl : selfLoop blk = some (c, X, pos))
    (hcs : decodeAllC (splitPhis blk.code).2 = some cs)
    (hΓ0 : Γ.all (fun x => x.2.argsAll noLV) = true)
    (hΔ0 : Δ.all (fun x => x.2.argsAll okX) = true)
    (hu0 : ∀ u ∈ ups, u.2.argsAll noLV = true)
    (hund : (ups.map (·.1)).Nodup)
    (hst : storedOk st = true)
    (hkout : ∀ k e, st = some (k, e) → k = sp.out)
    (hcnt : CntOk (if pos then bc else .not bc) E U)
    (hbody : bodyRun (oblLoop U) cs (pushUps Γ (loopForms acc ups)) Δ st = some (Γ2, Δ2))
    (hbs : phiUps Γ2 Δ2 blk.id (splitPhis blk.code).1 = some bs)
    (hbc : Δ2.lookup c = some bc) (hback : backOk acc ups bs = true)
    (hnd2 : (Γ2.map (·.1)).Nodup) (hnd2' : (Δ2.map (·.1)).Nodup)
    (hJ : JumpOk D dl sp bases bufs ρX.arg w l J)
    (hres : J blk.id X (exitCtx (stepOf acc bs) Γ2) (Δ2.filter (fun x => x.2.argsAll okX)) st =
      some (sp.out, v)) :
    ∀ m j, j + m + 1 = T → ∀ (st' : MachineState) (fr : CallFrame),
      CSt D dl l.val st' fr blk.id blk.terminator.2 cs (memAt sp bases bufs args w l st) →
      CtxOk sp.params (ρ.iter (accAt (stepOf acc bs) ρ a0 j) j) bases l.val
        (pushUps Γ (loopForms acc ups)) fr.registers →
      DOk (ρ.iter (accAt (stepOf acc bs) ρ a0 j) j) Δ fr.registers →
      Config.WellFormed (.running st') →
      DetHalts .void (memFin sp bases bufs w l (v.eval ρX)) (.running st') := by
  obtain ⟨t, f, hterm, htf⟩ := selfLoop_spec hsl
  obtain ⟨⟨p2, hp2⟩, ⟨q2, hq2⟩⟩ := bodyRun_ext _ _ _ _ _ _ hbody
  have hbk := backOk_keys hback
  have hbnd : (bs.map (·.1)).Nodup := by rw [← hbk]; exact hund
  have hTU : T ≤ U := by rw [hT]; exact ((hcnt.2 ρ).1)
  have hagX : EnvAgree okX ρ ρX := by rw [hρX]; exact EnvAgree.setArg ρ (by decide) _
  have hetaX : laneEnv bufs ρX.arg l = ρX := laneEnv_eta (by
    rw [← hρ]; exact hagX.mono (fun _ h => by cases h))
  have hmemX : memAt sp bases bufs ρX.arg w l st = memAt sp bases bufs args w l st := by
    unfold memAt
    rw [outAt_agree (args := ρX.arg) (args' := args) (by rw [hetaX, ← hρ]; exact hagX.symm) st hst]
  intro m
  induction m with
  | zero => ?_
  | succ m ih => ?_
  all_goals
    intro j hj st' fr hS hΓ hΔ hwf
    have hag : EnvAgree noLV ρ (ρ.iter (accAt (stepOf acc bs) ρ a0 j) j) := agree_iter ρ _ j
    have heta : laneEnv bufs (ρ.iter (accAt (stepOf acc bs) ρ a0 j) j).arg l =
        ρ.iter (accAt (stepOf acc bs) ρ a0 j) j :=
      laneEnv_eta (by rw [← hρ]; exact hag.mono (fun _ h => by cases h))
    have hjT : j < T := by omega
    have hjU : j < U := by omega
    have hmem : memAt sp bases bufs (ρ.iter (accAt (stepOf acc bs) ρ a0 j) j).arg w l st =
        memAt sp bases bufs args w l st := by
      unfold memAt
      rw [outAt_agree (args := (ρ.iter (accAt (stepOf acc bs) ρ a0 j) j).arg) (args' := args)
        (by rw [heta, ← hρ]; exact (hag.mono (fun _ h => okX_noLV h)).symm)
        st hst]
    have hcont := (hcnt.2 ρ).2 (accAt (stepOf acc bs) ρ a0 j) j (by rw [← hT]; exact hjT)
    rw [← hT] at hcont
    refine body_ok (args := (ρ.iter (accAt (stepOf acc bs) ρ a0 j) j).arg) hphi hdl hB hw
      (ok := oblLoop U) (fun o ho => by rw [heta]; exact oblLoop_sound ho hjU (iter_idx _ _ _))
      hkout cs _ _ _ _ st' fr hbody (by rw [hmem]; exact hS) (by rw [heta]; exact hΓ)
      (by rw [heta]; exact hΔ) hwf (fun st2 fr2 hS2 hΓ2 hΔ2 hwf2 => ?_)
    rw [heta] at hΓ2 hΔ2
    rw [hmem] at hS2
    have hreg := hΔ2 c bc hbc
  · -- the last iteration: the exit
    have hlast : j + 1 = T := by omega
    have hcb : (if bc.eval (ρ.iter (accAt (stepOf acc bs) ρ a0 j) j) then t else f) = X := by
      have hc0 : (if pos then bc else .not bc).eval (ρ.iter (accAt (stepOf acc bs) ρ a0 j) j) =
          false := by rw [hcont]; simp [hlast]
      cases pos
      · simp only [Bool.false_eq_true, ite_false] at htf hc0
        simp only [BExpr.eval, Bool.not_eq_false'] at hc0
        simp only [hc0, ite_true, htf.2]
      · simp only [ite_true] at htf hc0
        simp only [hc0, Bool.false_eq_true, ite_false, htf.2]
    have hx : (stepOf acc bs).eval (ρ.iter (accAt (stepOf acc bs) ρ a0 j) j) = ρX.arg xBase := by
      rw [hρX]
      simp only [Env.setArg, ite_true, ← hlast]
      rfl
    have hagj : EnvAgree okX (ρ.iter (accAt (stepOf acc bs) ρ a0 j) j) ρX :=
      (hag.symm.mono (fun _ h => okX_noLV h)).trans hagX
    obtain ⟨blk', upsX, hfX, hphX, hKX⟩ := hJ blk.id X _ _ st v hres st2 fr2 _
      (by rw [hmemX]; exact hS2) (by rw [hetaX]; exact exitCtx_ok hΓ2 hnd2 hagj hx)
      (by rw [hetaX]; exact DOk.filter hΔ2 hnd2' hagj)
    rw [hetaX] at hKX
    exact condBr_jump hS2 hterm hreg (by rw [hcb]; exact hfX) hphX hwf2 hKX
  · -- another iteration
    have hnext : j + 1 < T := by omega
    have hcb : (if bc.eval (ρ.iter (accAt (stepOf acc bs) ρ a0 j) j) then t else f) = blk.id := by
      have hc0 : (if pos then bc else .not bc).eval (ρ.iter (accAt (stepOf acc bs) ρ a0 j) j) =
          true := by rw [hcont]; simp [hnext]
      cases pos
      · simp only [Bool.false_eq_true, ite_false] at htf hc0
        simp only [BExpr.eval, Bool.not_eq_true'] at hc0
        simp only [hc0, Bool.false_eq_true, ite_false, htf.1]
      · simp only [ite_true] at htf hc0
        simp only [hc0, ite_true, htf.1]
    obtain ⟨hphis, hfr⟩ := phiUps_sound (dl := st2.dataLayout) (cfg := st2.config)
      (mem := st2.memory) hΓ2 _ bs hbs
    have hun : upsConc (ρ.iter (accAt (stepOf acc bs) ρ a0 j) j) bases l.val bs =
        upsConc (ρ.iter (accAt (stepOf acc bs) ρ a0 (j + 1)) (j + 1)) bases l.val
          (loopForms acc ups) :=
      ups_next hback (fun b hb ha => by rw [stepOf_eq hbnd hb ha]; rfl) hu0
    rw [hun] at hphis
    refine condBr_jump hS2 hterm hreg (by rw [hcb]; exact hfind)
      (by rw [hS2.cur]; exact hphis) hwf2 (fun hwf3 => ?_)
    obtain ⟨hS3, hregs⟩ := hS2.jump blk (decodeAllC_sound hcs)
      (commitPhiUpdates fr2.registers (upsConc (ρ.iter (accAt (stepOf acc bs) ρ a0 (j + 1)) (j + 1))
        bases l.val (loopForms acc ups)))
    have hag' : EnvAgree noLV (ρ.iter (accAt (stepOf acc bs) ρ a0 j) j)
        (ρ.iter (accAt (stepOf acc bs) ρ a0 (j + 1)) (j + 1)) := hag.symm.trans (agree_iter ρ _ _)
    have hΓh : Γ2 = (p2 ++ (loopForms acc ups |>.map fun u => (u.1, AVal.val u.2)).reverse) ++ Γ := by
      rw [hp2, pushUps_eq, List.append_assoc]
    have hΔh : Δ2 = q2 ++ Δ := hq2
    refine ih (j + 1) (by omega) _ _ hS3 ?_ ?_ hwf3
    · rw [hregs]
      exact pushUps_ok _ Γ _ ((CtxOk.suffix hΓ2 hnd2 hΓh).agree hΓ0 hag')
    · rw [hregs]
      refine commit_DOk _ _ ((DOk.suffix hΔ2 hnd2' hΔh).agree hΔ0 (hag'.mono fun _ h => okX_noLV h))
        (fun u hu => ?_)
      rw [← loopForms_keys acc ups] at hbk
      obtain ⟨b, hb, hbu⟩ := keys_mem hbk hu
      have := hfr b hb
      rw [hΔh, hbu] at this
      exact lookup_append_none this

end Iter

/-! ## The jump into a loop -/

/-- What `loopSumAcc` checked. -/
theorem loopSumAcc_spec {J : Jump} {blk : Block} {pred : BlockId} {Γ : Ctx} {Δ : Conds}
    {st : Stored} {acc : Option RawId} {r : Nat × CExpr}
    (h : loopSumAcc J blk pred Γ Δ st acc = some r) :
    ∃ c X pos ups cs bc E U Γ2 Δ2 bs k v,
      selfLoop blk = some (c, X, pos) ∧ phiUps Γ Δ pred (splitPhis blk.code).1 = some ups ∧
      decodeAllC (splitPhis blk.code).2 = some cs ∧
      Γ.all (fun x => x.2.argsAll noLV) = true ∧ Δ.all (fun x => x.2.argsAll okX) = true ∧
      (∀ u ∈ ups, u.2.argsAll noLV = true) ∧ (ups.map (·.1)).Nodup ∧
      storedOk st = true ∧
      cntOf (if pos then bc else .not bc) = some (E, U) ∧
      bodyRun (oblLoop U) cs (pushUps Γ (loopForms acc ups)) Δ st = some (Γ2, Δ2) ∧
      phiUps Γ2 Δ2 blk.id (splitPhis blk.code).1 = some bs ∧
      Δ2.lookup c = some bc ∧ backOk acc ups bs = true ∧
      (Γ2.map (·.1)).Nodup ∧ (Δ2.map (·.1)).Nodup ∧
      J blk.id X (exitCtx (stepOf acc bs) Γ2) (Δ2.filter (fun x => x.2.argsAll okX)) st =
        some (k, v) ∧
      r = (k, .fold ⟨xBase, E, initOf acc ups, stepOf acc bs⟩ v) := by
  unfold loopSumAcc at h
  cases hsl : selfLoop blk with
  | none => simp [hsl] at h
  | some x =>
  obtain ⟨c, X, pos⟩ := x
  cases hups : phiUps Γ Δ pred (splitPhis blk.code).1 with
  | none => simp [hsl, hups] at h
  | some ups =>
  cases hcs : decodeAllC (splitPhis blk.code).2 with
  | none => simp [hsl, hups, hcs] at h
  | some cs =>
  simp only [hsl, hups, hcs] at h
  split at h
  · rename_i hchk
    simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hchk
    obtain ⟨⟨⟨⟨hΓ0, hΔ0⟩, hu0⟩, hund⟩, hst⟩ := hchk
    cases hb1 : bodyRun (fun _ => true) cs (pushUps Γ (loopForms acc ups)) Δ st with
    | none => simp [hb1] at h
    | some y =>
    obtain ⟨Γ1, Δ1⟩ := y
    cases hbc1 : Δ1.lookup c with
    | none => simp [hb1, hbc1] at h
    | some bc =>
    cases hcnt : cntOf (if pos then bc else .not bc) with
    | none => simp [hb1, hbc1, hcnt] at h
    | some z =>
    obtain ⟨E, U⟩ := z
    cases hbody : bodyRun (oblLoop U) cs (pushUps Γ (loopForms acc ups)) Δ st with
    | none => simp [hb1, hbc1, hcnt, hbody] at h
    | some y2 =>
    obtain ⟨Γ2, Δ2⟩ := y2
    cases hbs : phiUps Γ2 Δ2 blk.id (splitPhis blk.code).1 with
    | none => simp [hb1, hbc1, hcnt, hbody, hbs] at h
    | some bs =>
    simp only [hb1, hbc1, hcnt, hbody, hbs] at h
    split at h
    · rename_i hchk2
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hchk2
      obtain ⟨⟨⟨hbc, hback⟩, hnd2⟩, hnd2'⟩ := hchk2
      cases hres : J blk.id X (exitCtx (stepOf acc bs) Γ2) (Δ2.filter (fun x => x.2.argsAll okX)) st with
      | none => simp [hres] at h
      | some y3 =>
      obtain ⟨k, v⟩ := y3
      simp only [hres, Option.some.injEq] at h
      exact ⟨c, X, pos, ups, cs, bc, E, U, Γ2, Δ2, bs, k, v, rfl, rfl, rfl,
        List.all_eq_true.2 hΓ0, List.all_eq_true.2 hΔ0, hu0, hund, hst, hcnt, hbody,
        hbs, hbc, hback, hnd2, hnd2', hres, h.symm⟩
    · cases h
  · cases h

theorem findSome?_some {α β : Type} {f : α → Option β} :
    ∀ {xs : List α} {b : β}, xs.findSome? f = some b → ∃ x ∈ xs, f x = some b
  | [], _, h => by simp at h
  | x :: xs, b, h => by
    rw [List.findSome?_cons] at h
    split at h
    · rename_i b' hx
      cases h
      exact ⟨x, List.mem_cons_self, hx⟩
    · obtain ⟨y, hy, hfy⟩ := findSome?_some h
      exact ⟨y, List.mem_cons_of_mem _ hy, hfy⟩

theorem loopSum_k {J : Jump} (hJ : KOk J) {blk : Block} {pred : BlockId} {Γ : Ctx}
    {Δ : Conds} {k : Nat} {e : LExpr} {r : Nat × CExpr}
    (h : loopSum J blk pred Γ Δ (some (k, e)) = some r) : r.1 = k := by
  obtain ⟨acc, -, h⟩ := findSome?_some h
  obtain ⟨c, X, pos, ups, cs, bc, E, U, Γ2, Δ2, bs, k', v, -, -, -, -, -, -, -, -, -, -, -, -, -,
    -, -, hres, rfl⟩ := loopSumAcc_spec h
  exact hJ _ _ _ _ _ _ (k', v) hres

section Entry

variable {D : Definition} {dl : DataLayout} {sp : EWSpec} {bases : Nat → BitVec 64}
  {bufs : Nat → Fin 32 → BitVec 32} {w : Fin 32 → BitVec 32} {l : Fin 32}

/-- **The jump into a single-block loop.** -/
theorem loopSum_ok (hphi : D.phisChoiceFree = true) (hdl : DlFacts dl) (hB : SrcBases sp bases)
    (hw : w l = bufs sp.out l) {J : Jump} (hJ : ∀ args, JumpOk D dl sp bases bufs args w l J)
    (hJk : KOk J) {args : Nat → BitVec 32} {pred dest : BlockId} {blk : Block} {Γ : Ctx}
    {Δ : Conds} {stored : Stored} {V : CExpr}
    (hfind : D.findBlock? dest = some blk)
    (h : loopSum J blk pred Γ Δ stored = some (sp.out, V)) :
    ∀ st fr term, CSt D dl l.val st fr pred term [] (memAt sp bases bufs args w l stored) →
    CtxOk sp.params (laneEnv bufs args l) bases l.val Γ fr.registers →
    DOk (laneEnv bufs args l) Δ fr.registers →
    ∃ blk ups, D.findBlock? dest = some blk ∧
      (∀ res, EvalPhis st.dataLayout st.config fr.registers fr.curBlock st.memory
        (splitPhis blk.code).1 res ↔ res = .ok (ups, st.memory)) ∧
      (Config.WellFormed (.running (st.withFramesAndMemory
          [fr.jumpTo blk.id (splitPhis blk.code).2 blk.terminator
            (commitPhiUpdates fr.registers ups)] st.memory)) →
        DetHalts .void (memFin sp bases bufs w l (V.eval (laneEnv bufs args l)))
          (.running (st.withFramesAndMemory
            [fr.jumpTo blk.id (splitPhis blk.code).2 blk.terminator
              (commitPhiUpdates fr.registers ups)] st.memory))) := by
  intro st fr term hS hΓ hΔ
  obtain ⟨acc, -, h⟩ := findSome?_some h
  obtain ⟨c, X, pos, ups, cs, bc, E, U, Γ2, Δ2, bs, k, v, hsl, hups, hcs, hΓ0, hΔ0, hu0, hund,
    hst, hcnt, hbody, hbs, hbc, hback, hnd2, hnd2', hres, hr⟩ := loopSumAcc_spec h
  simp only [Prod.mk.injEq] at hr
  obtain ⟨rfl, rfl⟩ := hr
  have hkout : ∀ k e, stored = some (k, e) → k = sp.out := fun k e he => by
    subst he; exact (hJk _ _ _ _ _ _ _ hres).symm
  have hid := findBlock?_id hfind
  obtain ⟨hphis, hfr⟩ := phiUps_sound (dl := st.dataLayout) (cfg := st.config)
    (mem := st.memory) hΓ _ ups hups
  refine ⟨blk, upsConc (laneEnv bufs args l) bases l.val ups, hfind,
    by rw [hS.cur]; exact hphis, fun hwf => ?_⟩
  have hbk := backOk_keys hback
  have hbnd : (bs.map (·.1)).Nodup := by rw [← hbk]; exact hund
  have hun : upsConc (laneEnv bufs args l) bases l.val ups =
      upsConc ((laneEnv bufs args l).iter ((initOf acc ups).eval (laneEnv bufs args l)) 0)
        bases l.val (loopForms acc ups) :=
    ups_entry (fun u hu ha => by rw [initOf_eq hund hu ha]) hu0
  obtain ⟨hS', hregs⟩ := hS.jump blk (decodeAllC_sound hcs)
    (commitPhiUpdates fr.registers (upsConc (laneEnv bufs args l) bases l.val ups))
  have hT := eqCount_pos (E.eval (laneEnv bufs args l))
  have hag := agree_iter (laneEnv bufs args l) ((initOf acc ups).eval (laneEnv bufs args l)) 0
  refine loop_iter (args := args) hphi hdl hB hw rfl rfl rfl (by rw [hid]; exact hfind) hsl hcs
    hΓ0 hΔ0 hu0 hund hst hkout (cntOf_sound hcnt) hbody hbs hbc hback hnd2 hnd2'
    (hJ _) hres (eqCount (E.eval (laneEnv bufs args l)) - 1) 0 (by omega) _ _ hS' ?_ ?_ hwf
  · rw [hregs, hun]
    exact pushUps_ok _ Γ _ (hΓ.agree hΓ0 hag)
  · rw [hregs, hun]
    refine commit_DOk _ _ (hΔ.agree hΔ0 (hag.mono fun _ h => okX_noLV h)) (fun u hu => ?_)
    have hk := loopForms_keys acc ups
    obtain ⟨u', hu', hk'⟩ := keys_mem hk hu
    rw [← hk']
    exact hfr u' hu'

end Entry

/-! ## The walk -/

theorem walk_k (D : Definition) (lp : Bool) : ∀ n, KOk (walk D lp n)
  | 0 => fun _ _ _ _ _ _ _ h => by simp [walk] at h
  | n + 1 => fun pred dest Γ Δ k e r h => by
    simp only [walk] at h
    split at h
    · split at h
      · rename_i r' hl
        cases h
        split at hl
        · exact loopSum_k (walk_k D lp n) hl
        · cases hl
      · split at h
        · exact runCode_k (walk_k D lp n) _ _ _ _ _ _ h
        · cases h
    · cases h

section Paths

variable {D : Definition} {dl : DataLayout} {sp : EWSpec} {bases : Nat → BitVec 64}
  {bufs : Nat → Fin 32 → BitVec 32} {w : Fin 32 → BitVec 32} {l : Fin 32}

/-- **The jumps with fuel `n`**, for every argument function. -/
theorem walk_ok (hphi : D.phisChoiceFree = true) (hnr : D.prototype.isNoReturn = false)
    (hret : D.retType? = some .void) (hdl : DlFacts dl) (hB : SrcBases sp bases)
    (hw : w l = bufs sp.out l) (lp : Bool) :
    ∀ n (args : Nat → BitVec 32), JumpOk D dl sp bases bufs args w l (walk D lp n)
  | 0, _ => by
    intro pred dest Γ Δ stored v h
    simp [walk] at h
  | n + 1, args => by
    intro pred dest Γ Δ stored v h st fr term hS hΓ hΔ
    simp only [walk] at h
    split at h
    · rename_i blk hfind
      split at h
      · rename_i r' hl
        cases h
        split at hl
        · exact loopSum_ok hphi hdl hB hw (walk_ok hphi hnr hret hdl hB hw lp n) (walk_k D lp n)
            hfind hl st fr term hS hΓ hΔ
        · cases hl
      · split at h
        · rename_i ups cs hups hcs
          obtain ⟨hphis, hfr⟩ := phiUps_sound (dl := st.dataLayout) (cfg := st.config)
            (mem := st.memory) hΓ _ ups hups
          refine ⟨blk, upsConc (laneEnv bufs args l) bases l.val ups, hfind, ?_, fun hwf => ?_⟩
          · rw [hS.cur]; exact hphis
          · obtain ⟨hS', hregs⟩ := hS.jump blk (decodeAllC_sound hcs)
              (commitPhiUpdates fr.registers (upsConc (laneEnv bufs args l) bases l.val ups))
            exact code_ok hphi hnr hret hdl hB hw (walk_ok hphi hnr hret hdl hB hw lp n args)
              (walk_k D lp n) cs _ Δ stored _ _ v h hS' (by rw [hregs]; exact pushUps_ok ups Γ _ hΓ)
              (by rw [hregs]; exact commit_DOk ups _ hΔ hfr) hwf
        · cases h
    · cases h

end Paths

end RjLLVM.Gen.CFG
