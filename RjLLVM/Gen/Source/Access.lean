-- SPDX-License-Identifier: MIT
import RjLLVM.Gen.Source.Analyze

/-!
# The accesses of an analysed kernel, and the permissions of the contract

`srcAccesses D sp` is the list of the memory accesses of the decoded block of `D`, in program
order: one `read` of pointer parameter `k` per `load` whose pointer register is the slot of `k`,
one `write` per `store`. Unlike the buffers of `sp.expr` (the ones the stored value depends on),
it also has the loads whose result is not used. It follows the same abstract registers as
`absRun` (`absStep`), so it exists whenever `srcAnalyze` accepts the definition
(`srcAccesses_of_analyze`).

`Perm` is the `access` field of a buffer in the contract (`read`, `write`, `read_write`,
`unused`) as a permission: the access kinds it allows. `canonPerm accs k` is the smallest
permission that allows every access of `accs` to `k`; the canonical contract
(`RjLLVMCli.EWContract`) writes it.

* `srcAccesses_ptr`: every access is to a pointer parameter;
* `srcAccesses_write`: every write is to `sp.out`, and there is one;
* `access_within_perm`: for a permission map that passes `permsOk` (the check that `rjtv` runs
  on the contract), every access of the kernel is within the permission of its buffer;
  `canonPerm_ok`: the canonical permissions pass it.

`RjLLVM.LLVM.Projection.access_sound` connects an access of the list to the run: the pointer
register of the `load` or `store` holds the slot of the buffer, so the run accesses exactly that
buffer (and `verify_slot` gives the bounds and the alignment).
-/

namespace RjLLVM.Gen.Source

open LeanNanoLlvm LeanNanoLlvm.AST

/-- The kind of a memory access. -/
inductive AccKind where
  | read
  | write
  deriving DecidableEq, Repr

/-- A memory access: its kind and the pointer parameter whose buffer it accesses. -/
structure Access where
  param : Nat
  kind : AccKind
  deriving DecidableEq, Repr

/-- The access of one instruction, in the abstract registers `Γ` before it. -/
def accOf (Γ : Ctx) : SInstr → List Access
  | .load _ q _ =>
    match look Γ q with
    | some (.slot k) => [⟨k, .read⟩]
    | _ => []
  | .store _ _ q =>
    match look Γ q with
    | some (.slot k) => [⟨k, .write⟩]
    | _ => []
  | .bload _ _ r _ _ _ _ =>
    match look Γ r with
    | some (.rsrc k) => [⟨k, .read⟩]
    | _ => []
  | .bstore _ _ _ r _ _ _ _ =>
    match look Γ r with
    | some (.rsrc k) => [⟨k, .write⟩]
    | _ => []
  | _ => []

/-- The accesses of the instructions, in order, along the abstract run. -/
def absAccs (Γ : Ctx) (st : Stored) : List SInstr → Option (List Access)
  | [] => some []
  | s :: ss =>
    match absStep Γ st s with
    | some (Γ', st') => (absAccs Γ' st' ss).map (accOf Γ s ++ ·)
    | none => none

/-- **The accesses of the kernel** (loads with an unused result included). -/
def srcAccesses (D : Definition) (sp : EWSpec) : Option (List Access) :=
  match D.blocks with
  | [⟨_, code, _⟩] =>
    match decodeAll code with
    | some ss => absAccs (initCtx 0 D.args sp.params []) none ss
    | none => none
  | _ => none

/-- The buffers the kernel reads. -/
def readSet (accs : List Access) : List Nat :=
  accs.filterMap fun a => if a.kind = .read then some a.param else none

/-! ## Permissions -/

/-- The `access` field of a buffer in the contract. -/
inductive Perm where
  | read
  | write
  | readWrite
  | unused
  deriving DecidableEq, Repr

def Perm.allows : Perm → AccKind → Bool
  | .read, .read => true
  | .write, .write => true
  | .readWrite, _ => true
  | _, _ => false

def Perm.name : Perm → String
  | .read => "read"
  | .write => "write"
  | .readWrite => "read_write"
  | .unused => "unused"

def Perm.ofString? : String → Option Perm
  | "read" => some .read
  | "write" => some .write
  | "read_write" => some .readWrite
  | "unused" => some .unused
  | _ => none

/-- The smallest permission that allows every access of `accs` to buffer `k`. -/
def canonPerm (accs : List Access) (k : Nat) : Perm :=
  match accs.contains ⟨k, .read⟩, accs.contains ⟨k, .write⟩ with
  | true, true => .readWrite
  | true, false => .read
  | false, true => .write
  | false, false => .unused

/-- Every access is allowed by the permission of its buffer. -/
def permsOk (perm : Nat → Perm) (accs : List Access) : Bool :=
  accs.all fun a => (perm a.param).allows a.kind

theorem access_within_perm {perm : Nat → Perm} {accs : List Access}
    (h : permsOk perm accs = true) : ∀ a ∈ accs, (perm a.param).allows a.kind = true := by
  simpa [permsOk] using h

theorem canonPerm_ok (accs : List Access) : permsOk (canonPerm accs) accs = true := by
  simp only [permsOk, List.all_eq_true]
  intro a ha
  have hc : accs.contains a = true := List.contains_iff_mem.2 ha
  rcases a with ⟨k, _ | _⟩
  · cases hw : accs.contains ⟨k, .write⟩ <;> simp only [canonPerm, hc, hw] <;> rfl
  · cases hr : accs.contains ⟨k, .read⟩ <;> simp only [canonPerm, hc, hr] <;> rfl

/-! ## The list exists whenever the analysis succeeds -/

theorem absAccs_of_absRun : ∀ (ss : List SInstr) (Γ : Ctx) (st : Stored) (r : Stored),
    absRun Γ st ss = some r → ∃ accs, absAccs Γ st ss = some accs
  | [], _, _, _, _ => ⟨[], rfl⟩
  | s :: ss, Γ, st, r, h => by
    simp only [absRun] at h
    simp only [absAccs]
    split at h
    · rename_i Γ' st' hs
      rw [hs]
      obtain ⟨accs, ha⟩ := absAccs_of_absRun ss Γ' st' r h
      exact ⟨accOf Γ s ++ accs, by simp [ha]⟩
    · cases h

theorem srcAccesses_of_analyze {D : Definition} {dl : DataLayout} {sp : EWSpec}
    (h : srcAnalyze D dl = some sp) : ∃ accs, srcAccesses D sp = some accs := by
  have h := srcAnalyze_X h
  unfold srcAnalyzeX at h
  split at h
  · split at h
    · rename_i argTys bid code tid hty hbl
      split at h
      · rename_i ps ss hps hss
        split at h
        · split at h
          · rename_i k e hrun
            split at h
            · simp only [Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, -⟩ := h
              simp only [srcAccesses, hbl, hss]
              exact absAccs_of_absRun ss _ none _ hrun
            · cases h
          · cases h
        · cases h
      · cases h
    · cases h
  · cases h

/-! ## Every access is to a pointer parameter -/

/-- The abstract registers name pointer parameters only. -/
def CtxWf (ps : List Param) (Γ : Ctx) : Prop :=
  ∀ r a, look Γ r = some a → match a with
    | .ptr k | .slot k | .rsrc k => isPtrAt ps k = true
    | _ => True

theorem CtxWf.cons {ps : List Param} {Γ : Ctx} (h : CtxWf ps Γ) (r : RawId) (a : AVal)
    (ha : match a with | .ptr k | .slot k | .rsrc k => isPtrAt ps k = true | _ => True) :
    CtxWf ps ((r, a) :: Γ) := by
  intro r' a' h'
  simp only [look, List.lookup] at h'
  by_cases hr : r' = r
  · subst hr; simp at h'; subst h'; exact ha
  · have : (r' == r) = false := by simpa using hr
    rw [this] at h'
    exact h r' a' h'

theorem initCtx_wf (ps : List Param) :
    ∀ (k : Nat) (nms : List RawId) (qs : List Param) (Γ : Ctx), qs = ps.drop k → CtxWf ps Γ →
      CtxWf ps (initCtx k nms qs Γ)
  | k, nm :: nms, q :: qs, Γ, hq, hΓ => by
    simp only [initCtx]
    have hk : ps[k]? = some q := by
      have := congrArg (·[0]?) hq
      simpa [List.getElem?_drop] using this.symm
    have hq' : qs = ps.drop (k + 1) := by
      rw [← List.drop_drop, ← hq]; rfl
    refine initCtx_wf ps (k + 1) nms qs _ hq' (hΓ.cons nm _ ?_)
    cases q <;> simp [Param.aval, isPtrAt, hk, Param.isPtr]
  | _, [], _, _, _, hΓ => by simpa [initCtx] using hΓ
  | _, _ :: _, [], _, _, hΓ => by simpa [initCtx] using hΓ

theorem absStep_wf {ps : List Param} {Γ : Ctx} {st : Stored} {s : SInstr} {Γ' : Ctx}
    {st' : Stored} (hΓ : CtxWf ps Γ) (h : absStep Γ st s = some (Γ', st')) : CtxWf ps Γ' := by
  cases s with
  | wid dst =>
    simp only [absStep, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, -⟩ := h
    exact hΓ.cons dst _ trivial
  | ext dst op src =>
    simp only [absStep] at h
    split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, -⟩ := h
      exact hΓ.cons dst _ trivial
    · cases h
  | gep dst _ bt p it i =>
    simp only [absStep] at h
    split at h
    · rename_i k hp
      split at h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, -⟩ := h
        exact hΓ.cons dst _ (hΓ p _ hp)
      · cases h
    · cases h
  | load dst q _ =>
    simp only [absStep] at h
    split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, -⟩ := h
      exact hΓ.cons dst _ trivial
    · cases h
  | bin dst op a b =>
    simp only [absStep] at h
    split at h
    · split at h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, -⟩ := h
        exact hΓ.cons dst _ trivial
      · cases h
    · cases h
  | store =>
    simp only [absStep] at h
    split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, -⟩ := h
      exact hΓ
    · cases h
  | mm dst _ _ _ _ _ _ | abs dst _ _ _ _ _ =>
    simp only [absStep] at h
    split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, -⟩ := h
      exact hΓ.cons dst _ trivial
    · cases h
  | gepc dst _ _ =>
    simp only [absStep] at h
    split at h <;> first
      | (simp only [Option.some.injEq, Prod.mk.injEq] at h
         obtain ⟨rfl, -⟩ := h
         exact hΓ.cons dst _ trivial)
      | cases h
  | pf =>
    simp only [absStep] at h
    split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, -⟩ := h
      exact hΓ
    · cases h
  | bload dst =>
    simp only [absStep] at h
    split at h
    · split at h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, -⟩ := h
        exact hΓ.cons dst _ trivial
      · cases h
    · cases h
  | bstore =>
    simp only [absStep] at h
    split at h
    · split at h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, -⟩ := h
        exact hΓ
      · cases h
    · cases h

theorem accOf_ptr {ps : List Param} {Γ : Ctx} (hΓ : CtxWf ps Γ) (s : SInstr) :
    ∀ a ∈ accOf Γ s, isPtrAt ps a.param = true := by
  intro a ha
  cases s with
  | load _ q _ =>
    simp only [accOf] at ha
    split at ha
    · rename_i k hq
      simp only [List.mem_singleton] at ha
      subst ha
      exact hΓ q _ hq
    · simp at ha
  | store _ _ q =>
    simp only [accOf] at ha
    split at ha
    · rename_i k hq
      simp only [List.mem_singleton] at ha
      subst ha
      exact hΓ q _ hq
    · simp at ha
  | bload _ _ q =>
    simp only [accOf] at ha
    split at ha
    · rename_i k hq
      simp only [List.mem_singleton] at ha
      subst ha
      exact hΓ q _ hq
    · simp at ha
  | bstore _ _ _ q =>
    simp only [accOf] at ha
    split at ha
    · rename_i k hq
      simp only [List.mem_singleton] at ha
      subst ha
      exact hΓ q _ hq
    · simp at ha
  | _ => simp [accOf] at ha

theorem absAccs_ptr {ps : List Param} : ∀ (ss : List SInstr) (Γ : Ctx) (st : Stored)
    (accs : List Access), CtxWf ps Γ → absAccs Γ st ss = some accs →
    ∀ a ∈ accs, isPtrAt ps a.param = true
  | [], _, _, accs, _, h => by
    simp only [absAccs, Option.some.injEq] at h; subst h; simp
  | s :: ss, Γ, st, accs, hΓ, h => by
    simp only [absAccs] at h
    split at h
    · rename_i Γ' st' hs
      cases ht : absAccs Γ' st' ss with
      | none => rw [ht] at h; cases h
      | some rest =>
        rw [ht] at h
        simp only [Option.map_some, Option.some.injEq] at h
        subst h
        intro a ha
        rcases List.mem_append.1 ha with ha | ha
        · exact accOf_ptr hΓ s a ha
        · exact absAccs_ptr ss Γ' st' rest (absStep_wf hΓ hs) ht a ha
    · cases h

/-- **Every access of an analysed kernel is to a pointer parameter.** -/
theorem srcAccesses_ptr {D : Definition} {sp : EWSpec} {accs : List Access}
    (h : srcAccesses D sp = some accs) : ∀ a ∈ accs, isPtrAt sp.params a.param = true := by
  unfold srcAccesses at h
  split at h
  · split at h
    · exact absAccs_ptr _ _ none accs
        (initCtx_wf sp.params 0 D.args sp.params [] (by simp) (fun _ _ h => by simp [look] at h)) h
    · cases h
  · cases h

/-! ## The write -/

theorem accOf_write_store {Γ : Ctx} {s : SInstr} {a : Access} (ha : a ∈ accOf Γ s)
    (hw : a.kind = .write) : (∃ iid v q, s = .store iid v q ∧ look Γ q = some (.slot a.param)) ∨
      ∃ iid fmf v q vo so nr site, s = .bstore iid fmf v q vo so nr site ∧
        look Γ q = some (.rsrc a.param) := by
  cases s with
  | load _ q _ =>
    simp only [accOf] at ha
    split at ha
    · simp only [List.mem_singleton] at ha; subst ha; cases hw
    · simp at ha
  | store iid v q =>
    simp only [accOf] at ha
    split at ha
    · rename_i k hq
      simp only [List.mem_singleton] at ha; subst ha
      exact .inl ⟨iid, v, q, rfl, hq⟩
    · simp at ha
  | bload _ _ q =>
    simp only [accOf] at ha
    split at ha
    · simp only [List.mem_singleton] at ha; subst ha; cases hw
    · simp at ha
  | bstore iid fmf v q vo so nr site =>
    simp only [accOf] at ha
    split at ha
    · rename_i k hq
      simp only [List.mem_singleton] at ha; subst ha
      exact .inr ⟨iid, fmf, v, q, vo, so, nr, site, rfl, hq⟩
    · simp at ha
  | _ => simp [accOf] at ha

theorem absAccs_write : ∀ (ss : List SInstr) (Γ : Ctx) (st : Stored) (accs : List Access)
    (r : Nat × LExpr), absAccs Γ st ss = some accs → absRun Γ st ss = some (some r) →
    ∀ a ∈ accs, a.kind = .write → a.param = r.1
  | [], _, _, accs, _, h, _ => by
    simp only [absAccs, Option.some.injEq] at h; subst h; simp
  | s :: ss, Γ, st, accs, r, h, hr => by
    simp only [absAccs] at h
    simp only [absRun] at hr
    split at h
    · rename_i Γ' st' hs
      rw [hs] at hr
      cases ht : absAccs Γ' st' ss with
      | none => rw [ht] at h; cases h
      | some rest =>
        rw [ht] at h
        simp only [Option.map_some, Option.some.injEq] at h
        subst h
        intro a ha hw
        rcases List.mem_append.1 ha with ha | ha
        · rcases accOf_write_store ha hw with ⟨iid, v, q, rfl, hq⟩ |
            ⟨iid, fmf, v, q, vo, so, nr, site, rfl, hq⟩
          · simp only [absStep, hq] at hs
            split at hs
            · rename_i k e hq' hv
              simp only [Option.some.injEq, Prod.mk.injEq] at hs
              obtain ⟨rfl, rfl⟩ := hs
              have := absRun_some' ss _ (k, e) _ hr
              simp only [Option.some.injEq] at this
              cases hq'
              rw [this]
            · cases hs
          · simp only [absStep, hq] at hs
            split at hs
            · rename_i k e ev es hq' hv hvo hso
              split at hs
              · simp only [Option.some.injEq, Prod.mk.injEq] at hs
                obtain ⟨rfl, rfl⟩ := hs
                have := absRun_some' ss _ (k, e) _ hr
                simp only [Option.some.injEq] at this
                cases hq'
                rw [this]
              · cases hs
            · cases hs
        · exact absAccs_write ss Γ' st' rest r ht hr a ha hw
    · cases h
where
  absRun_some' : ∀ (ss : List SInstr) (Γ : Ctx) (x : Nat × LExpr) (r : Stored),
      absRun Γ (some x) ss = some r → r = some x
    | [], _, _, _, h => by simp only [absRun, Option.some.injEq] at h; exact h.symm
    | s :: ss, Γ, x, r, h => by
      simp only [absRun] at h
      split at h
      · rename_i Γ' st' hs
        have hst : st' = some x := by
          cases s with
          | wid => simp only [absStep, Option.some.injEq, Prod.mk.injEq] at hs; exact hs.2.symm
          | ext dst op src =>
            simp only [absStep] at hs
            split at hs
            · simp only [Option.some.injEq, Prod.mk.injEq] at hs; exact hs.2.symm
            · cases hs
          | gep dst _ bt p it i =>
            simp only [absStep] at hs
            split at hs
            · split at hs
              · simp only [Option.some.injEq, Prod.mk.injEq] at hs; exact hs.2.symm
              · cases hs
            · cases hs
          | load => simp [absStep] at hs
          | bin dst op a b =>
            simp only [absStep] at hs
            split at hs
            · split at hs
              · simp only [Option.some.injEq, Prod.mk.injEq] at hs; exact hs.2.symm
              · cases hs
            · cases hs
          | store => simp [absStep] at hs
          | bload => simp [absStep] at hs
          | bstore => simp [absStep] at hs
          | mm _ _ _ _ _ _ _ | abs _ _ _ _ _ _ | gepc _ _ _ | pf _ _ _ _ _ _ _ =>
            simp only [absStep] at hs
            split at hs <;> first
              | (simp only [Option.some.injEq, Prod.mk.injEq] at hs; exact hs.2.symm)
              | cases hs
        rw [hst] at h
        exact absRun_some' ss Γ' x r h
      · cases h

/-- **Every write of an analysed kernel is to `out`.** -/
theorem srcAccesses_write {D : Definition} {dl : DataLayout} {sp : EWSpec} {accs : List Access}
    (h : srcAnalyze D dl = some sp) (ha : srcAccesses D sp = some accs) :
    ∀ a ∈ accs, a.kind = .write → a.param = sp.out := by
  have h := srcAnalyze_X h
  unfold srcAnalyzeX at h
  split at h
  · split at h
    · rename_i argTys bid code tid hty hbl
      split at h
      · rename_i ps ss hps hss
        split at h
        · split at h
          · rename_i k e hrun
            split at h
            · simp only [Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, -⟩ := h
              simp only [srcAccesses, hbl, hss] at ha
              exact absAccs_write ss _ none accs (k, e) ha hrun
            · cases h
          · cases h
        · cases h
      · cases h
    · cases h
  · cases h

end RjLLVM.Gen.Source
