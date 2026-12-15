-- SPDX-License-Identifier: MIT
import RjLLVM.Gen.Vec.Target.Analyze
import RjLLVM.Gen.Vec.Examples

/-!
# The vector class, target side: the bodies of llvm/llvm-project#252830

The body words (between the common prologue and `s_endpgm`) of the `O3-sdag` code of the two
kernels at the PR's base and head, assembled with the pinned `llvm-mc`
(`scripts/asm_words.py --asm`):

* `maxBase`, `maxHead`: `t_max_i16_v_test_imax_sge_v3i16`;
* `cvtRacyBase`, `cvtRacyHead`: `t_cvt_f32_ubyte_load_v7i8_to_v7f32` as in the PR (the store
  has no lane index: every lane stores at `out`);
* `cvtBase`, `cvtHead`: the adapted kernel (the store at `out + 32 * tid`), compiled with the
  PR's base and head `llc` (`-mtriple=amdgcn-amd-amdhsa -mcpu=gfx1250 -mattr=+wavefrontsize32
  -O3`).

`accepts ps c src body`: `vTgtAnalyze` accepts the body, its accesses pass the contract `c`
(`VContractDesc.accsOk`), and on the sample contents of `RjLLVM.Gen.Vec.Examples` its stores give
the same bytes as the reference source stores `src` in every byte of every buffer of `c`. A
`false` for a body that `vTgtAnalyze` accepts is a counterexample: the target does not join the
source.

The four bodies of the adapted and the `max` kernels are accepted. The racy bodies are not:
their store's lane slots do not ascend (stride 0), outside the class (`racy_rejected`).

The target mutants (each one instruction changed in a head body): `v_pk_max_u16` for the first
`v_pk_max_i16` (`mutUmax`), the offset 2 for the offset 4 of a `global_load_u16` (`mutOff`),
`v_cvt_f32_ubyte2` for a `v_cvt_f32_ubyte1` (`mutByte`), `global_store_b96` at offset 12 for 16
(`mutB96Off`): none is accepted. The fifth mutant (`mutNoWait`: `s_wait_loadcnt 0x0` removed)
has the same synchronous semantics, so `vTgtAnalyze` accepts it and its stores join: the timing
checker rejects it (`scripts/test_timing.sh`).
-/

namespace RjLLVM.Gen.Vec.Target.Examples

open RjLLVM.Gen.Vec RjLLVM.Gen.Vec.Examples

/-- On the sample contents, the stores `src` and `tgt` give the same bytes in the buffers of
`c`. -/
def sampleEq (c : VContractDesc) (src tgt : List VStore) : Bool :=
  (List.range c.args.length).all fun k => (List.range (c.buf k).size).all fun n =>
    outByte src sample (fun _ => 0) k n == outByte tgt sample (fun _ => 0) k n

/-- The body is accepted (module docstring). -/
def accepts (ps : List Param) (c : VContractDesc) (src : VSpec) (body : Array (BitVec 32)) :
    Bool :=
  match vTgtAnalyze ps body with
  | some sp => c.accsOk sp.accs && sampleEq c src.stores sp.stores
  | none => false

/-! ## The bodies -/

def maxBase : Array (BitVec 32) :=
  #[0xBF850001#32, 0xF4104100#32, 0xF8000000#32, 0xF4102080#32, 0xF8000010#32,
    0x30000083#32, 0xBFC70000#32, 0xBF850003#32, 0xEE048006#32, 0x00000001#32,
    0x00000400#32, 0xEE048002#32, 0x00000002#32, 0x00000400#32, 0xEE050006#32,
    0x00000003#32, 0x00000000#32, 0xEE050002#32, 0x00000004#32, 0x00000000#32,
    0xBFC00003#32, 0x7E02D701#32, 0xBFC00002#32, 0x7E04D702#32, 0xBFC00000#32,
    0xCC074003#32, 0x1A020903#32, 0xBF870002#32, 0xCC074001#32, 0x1A020501#32,
    0xBF850001#32, 0xEE068004#32, 0x01800000#32, 0x00000000#32, 0xEE064004#32,
    0x00800000#32, 0x00000400#32]
def maxHead : Array (BitVec 32) :=
  #[0xBF850001#32, 0xF4104100#32, 0xF8000000#32, 0xF4102080#32, 0xF8000010#32,
    0x30000083#32, 0xBFC70000#32, 0xBF850003#32, 0xEE048006#32, 0x00000001#32,
    0x00000400#32, 0xEE048002#32, 0x00000002#32, 0x00000400#32, 0xEE050002#32,
    0x00000003#32, 0x00000000#32, 0xEE050006#32, 0x00000004#32, 0x00000000#32,
    0xBFC00002#32, 0xCC074001#32, 0x1A020501#32, 0xBFC00000#32, 0xCC074002#32,
    0x1A020704#32, 0xBF850001#32, 0xEE064004#32, 0x00800000#32, 0x00000400#32,
    0xEE068004#32, 0x01000000#32, 0x00000000#32]
def cvtRacyBase : Array (BitVec 32) :=
  #[0xF4104000#32, 0xF8000000#32, 0xCA220080#32, 0x08060083#32, 0xBFC70000#32,
    0xBF850002#32, 0xEE048002#32, 0x00000000#32, 0x00000407#32, 0xEE040002#32,
    0x00000001#32, 0x00000607#32, 0xEE050002#32, 0x00000004#32, 0x00000007#32,
    0xBFC00002#32, 0x7E12D700#32, 0xBFC00001#32, 0x7E0C2301#32, 0xBFC00000#32,
    0x7E062904#32, 0x7E042704#32, 0x7E022504#32, 0x7E002304#32, 0x7E0A2509#32,
    0x7E082309#32, 0xBF850001#32, 0xEE074000#32, 0x00000000#32, 0x00000008#32,
    0xEE070000#32, 0x02000000#32, 0x00001008#32]
def cvtRacyHead : Array (BitVec 32) :=
  #[0xF4104000#32, 0xF8000000#32, 0xCF448083#32, 0x00000080#32, 0x09000007#32,
    0xBFC70000#32, 0xBF850002#32, 0xEE040002#32, 0x00000000#32, 0x00000607#32,
    0xEE050002#32, 0x00000008#32, 0x00000007#32, 0xEE048002#32, 0x00000004#32,
    0x00000407#32, 0xBFC00002#32, 0x7E0C2300#32, 0xBFC00001#32, 0x7E062908#32,
    0xBFC00000#32, 0x7E0A2504#32, 0x7E082304#32, 0x7E042708#32, 0x7E022508#32,
    0x7E002308#32, 0xBF850001#32, 0xEE070000#32, 0x02000000#32, 0x00001009#32,
    0xEE074000#32, 0x00000000#32, 0x00000009#32]
def cvtBase : Array (BitVec 32) :=
  #[0xF4104000#32, 0xF8000000#32, 0xCF451083#32, 0x00000085#32, 0x08000007#32,
    0xBFC70000#32, 0xBF850002#32, 0xEE048002#32, 0x00000001#32, 0x00000407#32,
    0xEE040002#32, 0x00000002#32, 0x00000607#32, 0xEE050002#32, 0x00000004#32,
    0x00000007#32, 0xBFC00002#32, 0x7E12D701#32, 0xBFC00001#32, 0x7E0C2302#32,
    0xBFC00000#32, 0x7E062904#32, 0x7E042704#32, 0x7E022504#32, 0x7E002304#32,
    0x7E0A2509#32, 0x7E082309#32, 0xBF850001#32, 0xEE074000#32, 0x00000000#32,
    0x00000008#32, 0xEE070000#32, 0x02000000#32, 0x00001008#32]
def cvtHead : Array (BitVec 32) :=
  #[0xF4104000#32, 0xF8000000#32, 0xCF451083#32, 0x00000085#32, 0x0A000007#32,
    0xBFC70000#32, 0xBF850002#32, 0xEE040002#32, 0x00000004#32, 0x00000607#32,
    0xEE050002#32, 0x00000008#32, 0x00000007#32, 0xEE048002#32, 0x00000009#32,
    0x00000407#32, 0xBFC00002#32, 0x7E0C2304#32, 0xBFC00001#32, 0x7E062908#32,
    0xBFC00000#32, 0x7E0A2509#32, 0x7E082309#32, 0x7E042708#32, 0x7E022508#32,
    0x7E002308#32, 0xBF850001#32, 0xEE070000#32, 0x02000000#32, 0x0000100A#32,
    0xEE074000#32, 0x00000000#32, 0x0000000A#32]

/-! ## The target mutants -/

def mutUmax : Array (BitVec 32) :=
  #[0xBF850001#32, 0xF4104100#32, 0xF8000000#32, 0xF4102080#32, 0xF8000010#32,
    0x30000083#32, 0xBFC70000#32, 0xBF850003#32, 0xEE048006#32, 0x00000001#32,
    0x00000400#32, 0xEE048002#32, 0x00000002#32, 0x00000400#32, 0xEE050002#32,
    0x00000003#32, 0x00000000#32, 0xEE050006#32, 0x00000004#32, 0x00000000#32,
    0xBFC00002#32, 0xCC0C4001#32, 0x1A020501#32, 0xBFC00000#32, 0xCC074002#32,
    0x1A020704#32, 0xBF850001#32, 0xEE064004#32, 0x00800000#32, 0x00000400#32,
    0xEE068004#32, 0x01000000#32, 0x00000000#32]
def mutOff : Array (BitVec 32) :=
  #[0xBF850001#32, 0xF4104100#32, 0xF8000000#32, 0xF4102080#32, 0xF8000010#32,
    0x30000083#32, 0xBFC70000#32, 0xBF850003#32, 0xEE048006#32, 0x00000001#32,
    0x00000200#32, 0xEE048002#32, 0x00000002#32, 0x00000400#32, 0xEE050002#32,
    0x00000003#32, 0x00000000#32, 0xEE050006#32, 0x00000004#32, 0x00000000#32,
    0xBFC00002#32, 0xCC074001#32, 0x1A020501#32, 0xBFC00000#32, 0xCC074002#32,
    0x1A020704#32, 0xBF850001#32, 0xEE064004#32, 0x00800000#32, 0x00000400#32,
    0xEE068004#32, 0x01000000#32, 0x00000000#32]
def mutByte : Array (BitVec 32) :=
  #[0xF4104000#32, 0xF8000000#32, 0xCF451083#32, 0x00000085#32, 0x0A000007#32,
    0xBFC70000#32, 0xBF850002#32, 0xEE040002#32, 0x00000004#32, 0x00000607#32,
    0xEE050002#32, 0x00000008#32, 0x00000007#32, 0xEE048002#32, 0x00000009#32,
    0x00000407#32, 0xBFC00002#32, 0x7E0C2304#32, 0xBFC00001#32, 0x7E062908#32,
    0xBFC00000#32, 0x7E0A2709#32, 0x7E082309#32, 0x7E042708#32, 0x7E022508#32,
    0x7E002308#32, 0xBF850001#32, 0xEE070000#32, 0x02000000#32, 0x0000100A#32,
    0xEE074000#32, 0x00000000#32, 0x0000000A#32]
def mutB96Off : Array (BitVec 32) :=
  #[0xF4104000#32, 0xF8000000#32, 0xCF451083#32, 0x00000085#32, 0x0A000007#32,
    0xBFC70000#32, 0xBF850002#32, 0xEE040002#32, 0x00000004#32, 0x00000607#32,
    0xEE050002#32, 0x00000008#32, 0x00000007#32, 0xEE048002#32, 0x00000009#32,
    0x00000407#32, 0xBFC00002#32, 0x7E0C2304#32, 0xBFC00001#32, 0x7E062908#32,
    0xBFC00000#32, 0x7E0A2509#32, 0x7E082309#32, 0x7E042708#32, 0x7E022508#32,
    0x7E002308#32, 0xBF850001#32, 0xEE070000#32, 0x02000000#32, 0x00000C0A#32,
    0xEE074000#32, 0x00000000#32, 0x0000000A#32]
def mutNoWait : Array (BitVec 32) :=
  #[0xF4104000#32, 0xF8000000#32, 0xCF451083#32, 0x00000085#32, 0x0A000007#32,
    0xBFC70000#32, 0xBF850002#32, 0xEE040002#32, 0x00000004#32, 0x00000607#32,
    0xEE050002#32, 0x00000008#32, 0x00000007#32, 0xEE048002#32, 0x00000009#32,
    0x00000407#32, 0xBFC00002#32, 0x7E0C2304#32, 0xBFC00001#32, 0x7E062908#32,
    0x7E0A2509#32, 0x7E082309#32, 0x7E042708#32, 0x7E022508#32, 0x7E002308#32,
    0xBF850001#32, 0xEE070000#32, 0x02000000#32, 0x0000100A#32, 0xEE074000#32,
    0x00000000#32, 0x0000000A#32]

/-! ## The checks -/

def maxPs : List Param := [.ptr, .ptr, .ptr]
def cvtPs : List Param := [.ptr, .ptr]

example : accepts maxPs maxC maxSrc maxBase = true := by decide +kernel
example : accepts maxPs maxC maxSrc maxHead = true := by decide +kernel
example : accepts cvtPs cvtC cvtSrc cvtBase = true := by decide +kernel
example : accepts cvtPs cvtC cvtSrc cvtHead = true := by decide +kernel

/-- The head body of the adapted kernel gives the reference result `cvtTgt` exactly. -/
example : (vTgtAnalyze cvtPs cvtHead).map (·.accs) = some cvtTgt.accs := by decide +kernel
/-- The head body of `max` gives the accesses of the reference result `maxTgt`. -/
example : (vTgtAnalyze maxPs maxHead).map (·.accs) = some maxTgt.accs := by decide +kernel

/-- The racy bodies are outside the class. -/
example : vTgtAnalyze cvtPs cvtRacyBase = none := by decide +kernel
example : vTgtAnalyze cvtPs cvtRacyHead = none := by decide +kernel

example : accepts maxPs maxC maxSrc mutUmax = false := by decide +kernel
example : accepts maxPs maxC maxSrc mutOff = false := by decide +kernel
example : accepts cvtPs cvtC cvtSrc mutByte = false := by decide +kernel
example : accepts cvtPs cvtC cvtSrc mutB96Off = false := by decide +kernel
/-- The missing wait does not change the synchronous result (the timing checker rejects it). -/
example : accepts cvtPs cvtC cvtSrc mutNoWait = true := by decide +kernel

end RjLLVM.Gen.Vec.Target.Examples
