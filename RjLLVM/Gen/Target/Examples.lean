-- SPDX-License-Identifier: MIT
import RjLLVM.Gen.Target
import RjLLVM.ISA.Add3Kernel
import RjLLVM.ISA.Add3O0Kernel

/-!
# Elementwise kernels, target side: the six fixtures

Each fixture is one instance of the same template: the parameters, the body words (printed by
`scripts/gen_body.py` from `fixtures/<name>/kernel.dis`), the result of `tgtAnalyze` written
out, and three proofs, each by one fixed tactic or term:

* `tgt : tgtAnalyze params body = some result` by `kernel_rfl`;
* `facts : ∀ b, BodyFacts b body 0 result.prog` by `tgt_facts`;
* `kernel : EWKernel params body result` by `ew_kernel tgt facts` (`ew_kernel_ids`).

The last section shows that the instances for `fill_i32`, `add3_i32` and `add3_i32` at `-O0`
give the conclusions of the hand proofs `RjLLVM.Fill.fill_kernel_ids`,
`RjLLVM.Add3Kernel.add3_kernel_ids` and `RjLLVM.Add3KernelO0.add3_kernel_ids`.
-/

namespace RjLLVM.Gen.Target.Examples

open RjLLVM.Gen RjLLVM.Gen.Target

/-! ## `fill_i32` -/

namespace FillI32

/-- The parameters. -/
def params : List Param := [.ptr, .i32]

/-- The body words (`scripts/gen_body.py fixtures/fill_i32/kernel.dis`). -/
def body : Array (BitVec 32) :=
  #[0xF410A000#32, 0xF8000000#32, 0xBFC70000#32, 0x7E020202#32,
    0xEE068000#32, 0x00810000#32, 0x00000000#32]

/-- The result of the analysis. -/
def result : TgtResult where
  out := 0
  expr := .arg 1
  kargRead := 12
  loads := []
  prog := [.sload 268 2 0 3 0 0, .wait 175 1 0, .vmov 1 1 (.sgpr 2), .lstore 3 0 0 1]

theorem tgt : tgtAnalyze params body = some result := by kernel_rfl

theorem facts : ∀ b, BodyFacts b body 0 result.prog := by tgt_facts

theorem kernel : EWKernel params body result := ew_kernel tgt facts

end FillI32

/-! ## `add3_i32` -/

namespace Add3I32

/-- The parameters. -/
def params : List Param := [.ptr, .ptr, .ptr, .ptr]

/-- The body words (`scripts/gen_body.py fixtures/add3_i32/kernel.dis`). -/
def body : Array (BitVec 32) :=
  #[0xF4106100#32, 0xF8000000#32, 0xBFC70000#32, 0xBF850002#32,
    0xEE050006#32, 0x00010001#32, 0x00000000#32, 0xEE050008#32,
    0x00010002#32, 0x00000000#32, 0xEE05000A#32, 0x00010003#32,
    0x00000000#32, 0xBFC00000#32, 0xD6550001#32, 0x040E0302#32,
    0xEE068004#32, 0x00810000#32, 0x00000000#32]

/-- The result of the analysis. -/
def result : TgtResult where
  out := 0
  expr := .ac .add (.ac .add (.buf 2) (.buf 1)) (.buf 3)
  kargRead := 32
  loads := [3, 2, 1]
  prog := [.sload 266 2 4 8 0 0, .wait 175 1 0, .nop 141 1, .lload 3 1 6 0, .lload 3 2 8 0,
      .lload 3 3 10 0, .wait 171 1 0, .vtern .add3 2 1 (.vgpr 2) (.vgpr 1) (.vgpr 3),
      .lstore 3 4 0 1]

theorem tgt : tgtAnalyze params body = some result := by kernel_rfl

theorem facts : ∀ b, BodyFacts b body 0 result.prog := by tgt_facts

theorem kernel : EWKernel params body result := ew_kernel tgt facts

end Add3I32

/-! ## `add3_i32_O0` -/

namespace Add3I32O0

/-- The parameters. -/
def params : List Param := [.ptr, .ptr, .ptr, .ptr]

/-- The body words (`scripts/gen_body.py fixtures/add3_i32_O0/kernel.dis`). -/
def body : Array (BitVec 32) :=
  #[0xBE820100#32, 0xF4102001#32, 0xF8000000#32, 0xBFC70000#32,
    0xF4102001#32, 0xF8000008#32, 0xBFC70000#32, 0xF4102001#32,
    0xF8000010#32, 0xBFC70000#32, 0xF4102001#32, 0xF8000018#32,
    0xBFC70000#32, 0xF4102001#32, 0xF8000000#32, 0xF4102181#32,
    0xF8000008#32, 0xF4102101#32, 0xF8000010#32, 0xBFC50000#32,
    0xF4102081#32, 0xF8000018#32, 0xBFC70000#32, 0xEE050006#32,
    0x00010002#32, 0x00000000#32, 0xEE050004#32, 0x00010001#32,
    0x00000000#32, 0xEE050002#32, 0x00010003#32, 0x00000000#32,
    0xBFC00000#32, 0xD6550001#32, 0x040E0501#32, 0xEE068000#32,
    0x00810000#32, 0x00000000#32]

/-- The result of the analysis. -/
def result : TgtResult where
  out := 0
  expr := .ac .add (.ac .add (.buf 2) (.buf 1)) (.buf 3)
  kargRead := 32
  loads := [3, 2, 1]
  prog := [.smov 2 0, .sload 264 2 0 2 2 0, .wait 175 1 0, .sload 264 2 0 2 2 8, .wait 175 1 0,
      .sload 264 2 0 2 2 16, .wait 175 1 0, .sload 264 2 0 2 2 24, .wait 175 1 0,
      .sload 264 2 0 2 2 0, .sload 264 2 6 2 2 8, .sload 264 2 4 2 2 16, .nop 173 1,
      .sload 264 2 2 2 2 24, .wait 175 1 0, .lload 3 2 6 0, .lload 3 1 4 0, .lload 3 3 2 0,
      .wait 171 1 0, .vtern .add3 2 1 (.vgpr 1) (.vgpr 2) (.vgpr 3), .lstore 3 0 0 1]

theorem tgt : tgtAnalyze params body = some result := by kernel_rfl

theorem facts : ∀ b, BodyFacts b body 0 result.prog := by tgt_facts

theorem kernel : EWKernel params body result := ew_kernel tgt facts

end Add3I32O0

/-! ## `xorsub_i32` -/

namespace XorsubI32

/-- The parameters. -/
def params : List Param := [.ptr, .ptr, .ptr, .i32]

/-- The body words (`scripts/gen_body.py fixtures/xorsub_i32/kernel.dis`). -/
def body : Array (BitVec 32) :=
  #[0xBF850001#32, 0xF4104100#32, 0xF8000000#32, 0xF410A200#32,
    0xF8000010#32, 0xBFC70000#32, 0xBF850001#32, 0xEE050006#32,
    0x00010001#32, 0x00000000#32, 0xEE050008#32, 0x00010002#32,
    0x00000000#32, 0xBFC00000#32, 0x3A020302#32, 0xBF870001#32,
    0x4E02020A#32, 0xEE068004#32, 0x00810000#32, 0x00000000#32]

/-- The result of the analysis. -/
def result : TgtResult where
  out := 0
  expr := .sub (.ac .xor (.buf 2) (.buf 1)) (.arg 3)
  kargRead := 28
  loads := [2, 1]
  prog := [.nop 141 1, .sload 265 2 4 4 0 0, .sload 268 2 8 3 0 16, .wait 175 1 0, .nop 141 1,
      .lload 3 1 6 0, .lload 3 2 8 0, .wait 171 1 0, .vbin .xor 1 1 (.vgpr 2) (.vgpr 1),
      .nop 143 1, .vbin .subrev 1 1 (.sgpr 10) (.vgpr 1), .lstore 3 4 0 1]

theorem tgt : tgtAnalyze params body = some result := by kernel_rfl

theorem facts : ∀ b, BodyFacts b body 0 result.prog := by tgt_facts

theorem kernel : EWKernel params body result := ew_kernel tgt facts

end XorsubI32

/-! ## `shlor_i32` -/

namespace ShlorI32

/-- The parameters. -/
def params : List Param := [.ptr, .ptr, .i32]

/-- The body words (`scripts/gen_body.py fixtures/shlor_i32/kernel.dis`). -/
def body : Array (BitVec 32) :=
  #[0xBF850001#32, 0xF4104100#32, 0xF8000000#32, 0xF4100080#32,
    0xF8000010#32, 0xBFC70000#32, 0xEE050006#32, 0x00010001#32,
    0x00000000#32, 0xBFC00000#32, 0xD6560001#32, 0x00090701#32,
    0xEE068004#32, 0x00810000#32, 0x00000000#32]

/-- The result of the analysis. -/
def result : TgtResult where
  out := 0
  expr := .ac .or (.shl (.buf 1) 3) (.arg 2)
  kargRead := 20
  loads := [1]
  prog := [.nop 141 1, .sload 265 2 4 4 0 0, .sload 263 2 2 1 0 16, .wait 175 1 0, .lload 3 1 6 0,
      .wait 171 1 0, .vtern .lshlOr 2 1 (.vgpr 1) (.const 3#32) (.sgpr 2), .lstore 3 4 0 1]

theorem tgt : tgtAnalyze params body = some result := by kernel_rfl

theorem facts : ∀ b, BodyFacts b body 0 result.prog := by tgt_facts

theorem kernel : EWKernel params body result := ew_kernel tgt facts

end ShlorI32

/-! ## `madd_i32` -/

namespace MaddI32

/-- The parameters. -/
def params : List Param := [.ptr, .ptr, .ptr]

/-- The body words (`scripts/gen_body.py fixtures/madd_i32/kernel.dis`). -/
def body : Array (BitVec 32) :=
  #[0xBF850001#32, 0xF4104100#32, 0xF8000000#32, 0xF4102080#32,
    0xF8000010#32, 0xBFC70000#32, 0xBF850001#32, 0xEE050006#32,
    0x00010001#32, 0x00000000#32, 0xEE050002#32, 0x00010002#32,
    0x00000000#32, 0xBFC00000#32, 0xD6350001#32, 0x04060501#32,
    0xEE068004#32, 0x00810000#32, 0x00000000#32]

/-- The result of the analysis. -/
def result : TgtResult where
  out := 0
  expr := .ac .add (.ac .mul (.buf 1) (.buf 2)) (.buf 1)
  kargRead := 24
  loads := [2, 1]
  prog := [.nop 141 1, .sload 265 2 4 4 0 0, .sload 264 2 2 2 0 16, .wait 175 1 0, .nop 141 1,
      .lload 3 1 6 0, .lload 3 2 2 0, .wait 171 1 0, .vtern .mad 2 1 (.vgpr 1) (.vgpr 2) (.vgpr 1),
      .lstore 3 4 0 1]

theorem tgt : tgtAnalyze params body = some result := by kernel_rfl

theorem facts : ∀ b, BodyFacts b body 0 result.prog := by tgt_facts

theorem kernel : EWKernel params body result := ew_kernel tgt facts

end MaddI32
/-! ## The hand-proved kernels -/

section Compare

open RjIsa RjIsa.Machine RjIsa.Exec RjIsa.Mem RjIsa.Logic RjIsa.Logic.Cdna5
open RjIsa.Logic.Examples.Cdna5 (Ready execOf)
open RjIsa.Logic.Cdna5.MemLift (MInv AccessOk Bytes wordOf)
open RjIsa.Verify.MachineMem (DataOk)
open RjLLVM.ISA
open RjIsa.Logic.Cdna5.Lift
open RjLLVM.Fill (dwordByte)

attribute [local instance high] RjLLVM.ISA.fillRegs
set_option hygiene false in
local notation "cfg" => @WaveConfig.gfx1250R RjLLVM.ISA.fillRegs

variable {inp : Inputs}

/-- The body words of the template are the words of the hand proofs' code modules. -/
theorem fill_body_eq : FillI32.body = RjLLVM.Fill.bodyCode := rfl
theorem add3_body_eq : Add3I32.body = RjLLVM.Add3Kernel.bodyCode := rfl
theorem add3O0_body_eq : Add3I32O0.body = RjLLVM.Add3KernelO0.bodyCode := rfl

theorem fill_argPtr (M : Bytes) (s : WaveState cfg) :
    argPtr FillI32.params M s 0 = RjLLVM.Fill.outPtr M s := rfl

theorem add3_argPtr (M : Bytes) (s : WaveState cfg) :
    ∀ k < 4, argPtr Add3I32.params M s k = RjLLVM.Add3Kernel.argPtr M s k
  | 0, _ => rfl
  | 1, _ => rfl
  | 2, _ => rfl
  | 3, _ => rfl

/-- **`fill_i32`**: the instance gives the conclusion of `RjLLVM.Fill.fill_kernel_ids` (same
hypotheses and the full wave32 EXEC `hx32`). -/
theorem fill_ids_of_ew (hrel : ∀ k, inp.releases k = []) {b : BitVec 64} {w0 : WaitCounters}
    {L : Layout} {st : Isa.cdna5.State cfg} {s : WaveState cfg} {M : Bytes}
    (Pr Pb Pe : Isa.cdna5.State cfg → Prop)
    (hJ : MInv inp b RjLLVM.Fill.prologueCode w0 L st s M) (hpc : s.pc = b)
    (hlb : Loaded (RjLLVM.Fill.bodyBase b) RjLLVM.Fill.bodyCode st)
    (hle : Loaded (RjLLVM.Fill.endBase b) RjLLVM.Fill.endCode st)
    (hw0 : w0.empty = true)
    (hv : ∀ l < 32, s.readCell (.vgpr 0 l) = BitVec.ofNat 32 l)
    (hex : ∀ l < 32, (execOf s).getLsbD l = true) (hx32 : execOf s = 0xFFFFFFFF#64)
    (hload : AccessOk L ⟨.read, RjLLVM.Fill.kernAddr s, 12⟩)
    (hA : (RjLLVM.Fill.outPtr M s).toNat + 128 ≤ 2 ^ 64)
    (hout : ∀ i < 128, DataOk L .write ((RjLLVM.Fill.outPtr M s).toNat + i)) :
    ∃ v, Reach (mstep cfg Table.forms5 inp) noExit st (.halt v) ∧
      (∀ o, Reach (mstep cfg Table.forms5 inp) noExit st o → o.Done → o = .halt v) ∧
      (∀ l < 32, ∀ j < 4,
        v.cu.mem.vm.mem.get ((RjLLVM.Fill.outPtr M s).toNat + 4 * l + j) =
          dwordByte (RjLLVM.Fill.fillValue M s) j ∧
        dwordByte (RjLLVM.Fill.fillValue M s) j = M ((RjLLVM.Fill.kernAddr s).toNat + 8 + j)) ∧
      (∀ x, x < (RjLLVM.Fill.outPtr M s).toNat ∨ (RjLLVM.Fill.outPtr M s).toNat + 128 ≤ x →
        v.cu.mem.vm.mem.get x = M x) := by
  have hlb' : Loaded (ewBodyBase b) FillI32.body st := hlb
  have hle' : Loaded (ewEndBase b FillI32.body) RjLLVM.Fill.endCode st := hle
  obtain ⟨v, hrun, huniq, hbytes, hframe⟩ := FillI32.kernel hrel Pr Pb Pe hJ hpc hlb' hle' hw0 hv
    hex hload (fun k hk => by simp [FillI32.result] at hk) ⟨hA, hout⟩ hx32
    (vsharpOk_of_noRsrc rfl M s)
  exact ⟨v, hrun, huniq, fun l hl j hj => ⟨hbytes l hl j hj, RjLLVM.Fill.dwordByte_fillValue M s hj⟩,
    hframe⟩

/-- **`add3_i32`**: the instance gives the conclusion of `RjLLVM.Add3Kernel.add3_kernel_ids`
(same hypotheses and the full wave32 EXEC `hx32`; the disjointness is not needed). -/
theorem add3_ids_of_ew (hrel : ∀ k, inp.releases k = []) {b : BitVec 64} {w0 : WaitCounters}
    {L : Layout} {st : Isa.cdna5.State cfg} {s : WaveState cfg} {M : Bytes}
    (Pr Pb Pe : Isa.cdna5.State cfg → Prop)
    (hJ : MInv inp b RjLLVM.Add3Kernel.prologueCode w0 L st s M) (hpc : s.pc = b)
    (hlb : Loaded (RjLLVM.Add3Kernel.bodyBase b) RjLLVM.Add3Kernel.bodyCode st)
    (hle : Loaded (RjLLVM.Add3Kernel.endBase b) RjLLVM.Add3Kernel.endCode st)
    (hw0 : w0.empty = true)
    (hv : ∀ l < 32, s.readCell (.vgpr 0 l) = BitVec.ofNat 32 l)
    (hex : ∀ l < 32, (execOf s).getLsbD l = true) (hx32 : execOf s = 0xFFFFFFFF#64)
    (hload : AccessOk L ⟨.read, RjLLVM.Fill.kernAddr s, 32⟩)
    (hout : AccessOk L ⟨.write, RjLLVM.Add3Kernel.argPtr M s 0, 128⟩)
    (hin : ∀ i, 1 ≤ i → i < 4 → AccessOk L ⟨.read, RjLLVM.Add3Kernel.argPtr M s i, 128⟩) :
    ∃ v, Reach (mstep cfg Table.forms5 inp) noExit st (.halt v) ∧
      (∀ o, Reach (mstep cfg Table.forms5 inp) noExit st o → o.Done → o = .halt v) ∧
      (∀ l < 32, ∀ j < 4,
        v.cu.mem.vm.mem.get ((RjLLVM.Add3Kernel.argPtr M s 0).toNat + 4 * l + j) =
          dwordByte (wordOf M ((RjLLVM.Add3Kernel.argPtr M s 1).toNat + 4 * l) +
            wordOf M ((RjLLVM.Add3Kernel.argPtr M s 2).toNat + 4 * l) +
            wordOf M ((RjLLVM.Add3Kernel.argPtr M s 3).toNat + 4 * l)) j) ∧
      (∀ x, x < (RjLLVM.Add3Kernel.argPtr M s 0).toNat ∨
          (RjLLVM.Add3Kernel.argPtr M s 0).toNat + 128 ≤ x →
        v.cu.mem.vm.mem.get x = M x) := by
  rw [RjLLVM.Add3Kernel.prologueCode_eq] at hJ
  have hlb' : Loaded (ewBodyBase b) Add3I32.body st := hlb
  have hle' : Loaded (ewEndBase b Add3I32.body) RjLLVM.Fill.endCode st := hle
  have hP := add3_argPtr M s
  obtain ⟨v, hrun, huniq, hbytes, hframe⟩ := Add3I32.kernel hrel Pr Pb Pe hJ hpc hlb' hle' hw0 hv
    hex hload
    (fun k hk => by
      have h3 : k = 3 ∨ k = 2 ∨ k = 1 := by simpa [Add3I32.result] using hk
      rw [hP k (by omega)]
      exact hin k (by omega) (by omega))
    (by rw [show Add3I32.result.out = 0 from rfl, hP 0 (by decide)]; exact hout) hx32
    (vsharpOk_of_noRsrc rfl M s)
  rw [show Add3I32.result.out = 0 from rfl, hP 0 (by decide)] at hbytes hframe
  refine ⟨v, hrun, huniq, fun l hl j hj => ?_, hframe⟩
  rw [hbytes l hl j hj]
  show dwordByte ((wordOf M ((argPtr Add3I32.params M s 2).toNat + 4 * l) +
    wordOf M ((argPtr Add3I32.params M s 1).toNat + 4 * l)) +
    wordOf M ((argPtr Add3I32.params M s 3).toNat + 4 * l)) j = _
  rw [hP 1 (by decide), hP 2 (by decide), hP 3 (by decide),
    BitVec.add_comm (wordOf M ((RjLLVM.Add3Kernel.argPtr M s 2).toNat + 4 * l))]

/-- **`add3_i32` at `-O0`**: the instance gives the conclusion of
`RjLLVM.Add3KernelO0.add3_kernel_ids` (same hypotheses and the full wave32 EXEC `hx32`; the
disjointness is not needed). -/
theorem add3O0_ids_of_ew (hrel : ∀ k, inp.releases k = []) {b : BitVec 64} {w0 : WaitCounters}
    {L : Layout} {st : Isa.cdna5.State cfg} {s : WaveState cfg} {M : Bytes}
    (Pr Pb Pe : Isa.cdna5.State cfg → Prop)
    (hJ : MInv inp b RjLLVM.Add3KernelO0.prologueCode w0 L st s M) (hpc : s.pc = b)
    (hlb : Loaded (RjLLVM.Add3KernelO0.bodyBase b) RjLLVM.Add3KernelO0.bodyCode st)
    (hle : Loaded (RjLLVM.Add3KernelO0.endBase b) RjLLVM.Add3KernelO0.endCode st)
    (hw0 : w0.empty = true)
    (hv : ∀ l < 32, s.readCell (.vgpr 0 l) = BitVec.ofNat 32 l)
    (hex : ∀ l < 32, (execOf s).getLsbD l = true) (hx32 : execOf s = 0xFFFFFFFF#64)
    (hload : AccessOk L ⟨.read, RjLLVM.Fill.kernAddr s, 32⟩)
    (hout : AccessOk L ⟨.write, RjLLVM.Add3Kernel.argPtr M s 0, 128⟩)
    (hin : ∀ i, 1 ≤ i → i < 4 → AccessOk L ⟨.read, RjLLVM.Add3Kernel.argPtr M s i, 128⟩) :
    ∃ v, Reach (mstep cfg Table.forms5 inp) noExit st (.halt v) ∧
      (∀ o, Reach (mstep cfg Table.forms5 inp) noExit st o → o.Done → o = .halt v) ∧
      (∀ l < 32, ∀ j < 4,
        v.cu.mem.vm.mem.get ((RjLLVM.Add3Kernel.argPtr M s 0).toNat + 4 * l + j) =
          dwordByte (wordOf M ((RjLLVM.Add3Kernel.argPtr M s 1).toNat + 4 * l) +
            wordOf M ((RjLLVM.Add3Kernel.argPtr M s 2).toNat + 4 * l) +
            wordOf M ((RjLLVM.Add3Kernel.argPtr M s 3).toNat + 4 * l)) j) ∧
      (∀ x, x < (RjLLVM.Add3Kernel.argPtr M s 0).toNat ∨
          (RjLLVM.Add3Kernel.argPtr M s 0).toNat + 128 ≤ x →
        v.cu.mem.vm.mem.get x = M x) := by
  rw [RjLLVM.Add3KernelO0.prologueCode_eq] at hJ
  have hlb' : Loaded (ewBodyBase b) Add3I32O0.body st := hlb
  have hle' : Loaded (ewEndBase b Add3I32O0.body) RjLLVM.Fill.endCode st := hle
  have hP : ∀ k < 4, argPtr Add3I32O0.params M s k = RjLLVM.Add3Kernel.argPtr M s k :=
    add3_argPtr M s
  obtain ⟨v, hrun, huniq, hbytes, hframe⟩ := Add3I32O0.kernel hrel Pr Pb Pe hJ hpc hlb' hle' hw0
    hv hex hload
    (fun k hk => by
      have h3 : k = 3 ∨ k = 2 ∨ k = 1 := by simpa [Add3I32O0.result] using hk
      rw [hP k (by omega)]
      exact hin k (by omega) (by omega))
    (by rw [show Add3I32O0.result.out = 0 from rfl, hP 0 (by decide)]; exact hout) hx32
    (vsharpOk_of_noRsrc rfl M s)
  rw [show Add3I32O0.result.out = 0 from rfl, hP 0 (by decide)] at hbytes hframe
  refine ⟨v, hrun, huniq, fun l hl j hj => ?_, hframe⟩
  rw [hbytes l hl j hj]
  show dwordByte ((wordOf M ((argPtr Add3I32O0.params M s 2).toNat + 4 * l) +
    wordOf M ((argPtr Add3I32O0.params M s 1).toNat + 4 * l)) +
    wordOf M ((argPtr Add3I32O0.params M s 3).toNat + 4 * l)) j = _
  rw [hP 1 (by decide), hP 2 (by decide), hP 3 (by decide),
    BitVec.add_comm (wordOf M ((RjLLVM.Add3Kernel.argPtr M s 2).toNat + 4 * l))]

end Compare

end RjLLVM.Gen.Target.Examples
