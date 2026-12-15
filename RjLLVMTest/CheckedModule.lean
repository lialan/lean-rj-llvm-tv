-- SPDX-License-Identifier: MIT
import RjLLVM.Gen.Source.Examples
import RjLLVM.LLVM.CheckedModule

/-!
# Source-side regressions of the checked module and the access analysis

Theorems (kernel-checked, `decide`):

* the actual accesses (`srcAccesses`) of the fixtures and their canonical permissions;
* a kernel with a load whose result is not used: `srcAnalyze` accepts it, its specification does
  not read the buffer, but the access list does, so the canonical contract gives `read`;
* the permission check rejects a store through a `read` buffer and a load from a `write`
  buffer;
* `widDeclOk` rejects a declaration of the work-item intrinsic with `range(i32 0, 16)` (fewer
  IDs than the launch) and accepts `range(i32 0, 1024)`.

Checks of `RjLLVM.CheckedModule.check` on mutations of `fixtures/fill_i32/input.ll` (`#guard`,
evaluated when this module is built): an ordinary function given as the kernel, an
attribute-group conflict, a duplicate attribute group, a wrong `target-cpu`, a wrong triple, a
wrong declaration of `llvm.amdgcn.workitem.id.x`, unsupported metadata on the store, a store
through a `readonly` parameter, a load through a `writeonly` parameter, a `range` attribute on a
parameter; and the positive case: an extra unused declaration is accepted. The vector class on
`fixtures/vmax_v3i16/input.ll` and mutations of its attributes (`align`, `dereferenceable`,
`initializes`, `readonly`, the declaration of `llvm.smax.v3i16`, `smin` for `smax`).
`scripts/test_rjtv.sh` runs the same cases through `rjtv contract`.
-/

namespace RjLLVMTest.CheckedModule

open LeanNanoLlvm.AST RjLLVM.Gen RjLLVM.Gen.Source RjLLVM.Gen.Source.Examples
open RjLLVM.CheckedModule

/-! ## Accesses and permissions -/

theorem fill_accesses : srcAccesses fill_i32_def fill_i32_spec = some [⟨0, .write⟩] := by decide

theorem add3_accesses : srcAccesses add3_i32_def add3_i32_spec =
    some [⟨1, .read⟩, ⟨2, .read⟩, ⟨3, .read⟩, ⟨0, .write⟩] := by decide

theorem add3_perms :
    (List.range 4).map (canonPerm [⟨1, .read⟩, ⟨2, .read⟩, ⟨3, .read⟩, ⟨0, .write⟩]) =
      [.write, .read, .read, .read] := by decide

/-- `fill_i32` with a load of `%a` whose result is not used. -/
def deadload_src : String := "target datalayout = \"e-p:64:64-p1:64:64-p2:32:32-p3:32:32-p4:64:64-p5:32:32-p6:32:32-p7:160:256:256:32-p8:128:128:128:48-p9:192:256:256:32-i64:64-v16:16-v24:32-v32:32-v48:64-v96:128-v192:256-v256:256-v512:512-v1024:1024-v2048:2048-n32:64-S32-A5-G1-ni:7:8:9\"
target triple = \"amdgcn-amd-amdhsa\"

declare noundef range(i32 0, 1024) i32 @llvm.amdgcn.workitem.id.x()

define amdgpu_kernel void @deadload(ptr addrspace(1) %out, ptr addrspace(1) %a, i32 %value) #0 {
entry:
  %i = tail call i32 @llvm.amdgcn.workitem.id.x()
  %0 = zext nneg i32 %i to i64
  %pa = getelementptr [4 x i8], ptr addrspace(1) %a, i64 %0
  %va = load i32, ptr addrspace(1) %pa, align 4
  %p = getelementptr [4 x i8], ptr addrspace(1) %out, i64 %0
  store i32 %value, ptr addrspace(1) %p, align 4
  ret void
}

attributes #0 = { \"target-cpu\"=\"gfx1250\" \"target-features\"=\"+wavefrontsize32\" }
"
def deadload_def : Definition := ll_def_of% deadload_src "deadload"
def deadload_dl : DataLayout := ll_dl_of% deadload_src
def deadload_spec : EWSpec := { params := [.ptr, .ptr, .i32], out := 0, expr := .arg 2 }

theorem deadload_analyze : srcAnalyze deadload_def deadload_dl = some deadload_spec := by decide

/-- The unused load is in the read set. -/
theorem deadload_accesses :
    srcAccesses deadload_def deadload_spec = some [⟨1, .read⟩, ⟨0, .write⟩] := by decide

/-- So the canonical permission of `%a` is `read`, not `unused`. -/
theorem deadload_perm_a : canonPerm [⟨1, .read⟩, ⟨0, .write⟩] 1 = .read := by decide

/-- A contract that gives `%a` the permission `unused` does not cover the kernel. -/
theorem deadload_unused_rejected :
    permsOk (fun k => if k = 0 then .write else .unused) [⟨1, .read⟩, ⟨0, .write⟩] = false := by
  decide

/-- A store through a buffer with the permission `read` is rejected. -/
theorem store_through_read_rejected :
    permsOk (fun _ => .read) [⟨0, .write⟩] = false := by decide

/-- A load from a buffer with the permission `write` is rejected. -/
theorem load_through_write_rejected :
    permsOk (fun _ => .write) [⟨1, .read⟩, ⟨0, .write⟩] = false := by decide

/-! ## The declaration of the work-item intrinsic -/

def widDecl (attrs : List LeanNanoLlvm.AST.ValueAttr) : Declaration :=
  { name := widName, type := .function (.ret (.int 32)) [] false, retAttrs := attrs }

theorem widDecl_range1024 : widDeclOk (widDecl [.noundef, .range 0 1024]) = true := by decide

theorem widDecl_range16 : widDeclOk (widDecl [.noundef, .range 0 16]) = false := by decide

theorem widDecl_i64 :
    widDeclOk { widDecl [] with type := .function (.ret (.int 64)) [] false } = false := by decide

/-! ## The checked module on mutations of `fill_i32` -/

/-- `"ok"`, or the kind of the rejection and its message. -/
def outcome (text kernel : String) : String :=
  match check text kernel with
  | .ok _ => "ok"
  | .error (.invalid m) => s!"invalid: {m}"
  | .error (.unsupported m) => s!"unsupported: {m}"
  | .error (.undefined m) => s!"undefined: {m}"

def kindIs (text kernel kind : String) : Bool :=
  (outcome text kernel).startsWith (kind ++ ":") || (outcome text kernel == kind)

def fill := fill_i32_src

def mutate (old new : String) : String := fill.replace old new

#guard kindIs fill "fill_i32" "ok"
#guard kindIs add3_i32_src "add3_i32" "ok"
#guard kindIs deadload_src "deadload" "ok"
-- Without the compile context (no "target-cpu"), the module is rejected.
#guard kindIs (deadload_src.replace " #0 {" " {") "deadload" "invalid"

-- An ordinary function given as the kernel.
#guard kindIs (mutate "define amdgpu_kernel void @fill_i32" "define void @fill_i32") "fill_i32"
  "unsupported"
-- An attribute-group conflict: two groups give two values of "target-cpu".
#guard kindIs (mutate "local_unnamed_addr #1 {" "local_unnamed_addr #1 #2 {" ++
  "attributes #2 = { \"target-cpu\"=\"gfx950\" }\n") "fill_i32" "invalid"
-- An attribute group defined twice.
#guard kindIs (fill ++ "attributes #1 = { nounwind }\n") "fill_i32" "invalid"
-- A wrong target-cpu on the kernel.
#guard kindIs (mutate "\"amdgpu-no-wwm\" \"target-cpu\"=\"gfx1250\""
  "\"amdgpu-no-wwm\" \"target-cpu\"=\"gfx1200\"") "fill_i32" "invalid"
-- Wave64.
#guard kindIs (mutate "\"amdgpu-no-wwm\" \"target-cpu\"=\"gfx1250\" \"target-features\"=\"+wavefrontsize32\""
  "\"amdgpu-no-wwm\" \"target-cpu\"=\"gfx1250\" \"target-features\"=\"+wavefrontsize64\"")
  "fill_i32" "invalid"
-- A wrong triple.
#guard kindIs (mutate "amdgcn-amd-amdhsa" "amdgcn-amd-amdpal") "fill_i32" "invalid"
-- A wrong declaration of the intrinsic: i64 result, or a range that excludes lanes.
#guard kindIs (mutate "range(i32 0, 1024) i32 @llvm.amdgcn.workitem.id.x()"
  "range(i32 0, 1024) i64 @llvm.amdgcn.workitem.id.x()") "fill_i32" "unsupported"
#guard kindIs (mutate "range(i32 0, 1024) i32 @llvm.amdgcn.workitem.id.x()"
  "range(i32 0, 16) i32 @llvm.amdgcn.workitem.id.x()") "fill_i32" "unsupported"
-- Whitespace before the argument list must preserve both the call and its attributes.
def spaced := mutate "call i32 @llvm.amdgcn.workitem.id.x()" "call i32 @llvm.amdgcn.workitem.id.x ()"
#guard kindIs spaced "fill_i32" "ok"
#guard kindIs (spaced.replace "\"amdgpu-no-wwm\"" "\"amdgpu-no-workitem-id-x\"") "fill_i32" "undefined"
#guard kindIs (spaced.replace "id.x ()" "id.x () #99") "fill_i32" "invalid"
#guard kindIs ((spaced.replace "%i = tail" "%i=tail").replace "id.x ()" "id.x () #99")
  "fill_i32" "invalid"
#guard kindIs (spaced.replace "id.x ()" "id.x\t( ) nounwind ; call comment") "fill_i32" "ok"
#guard kindIs (spaced.replace "id.x ()" "id.x () #99x") "fill_i32" "invalid"
#guard kindIs (spaced.replace "id.x ()" "id.x ()\n  #0") "fill_i32" "unsupported"
#guard kindIs (spaced.replace "id.x ()" "id.x ()\n  %j=call i32 @llvm.amdgcn.workitem.id.x () #99")
  "fill_i32" "invalid"
#guard kindIs (spaced.replace "%0 = zext nneg" "#99 %0 = zext") "fill_i32" "unsupported"
-- Unsupported metadata on the store.
#guard kindIs (mutate "store i32 %value, ptr addrspace(1) %p, align 4"
  "store i32 %value, ptr addrspace(1) %p, align 4, !nontemporal !2" ++ "!2 = !{i32 1}\n")
  "fill_i32" "unsupported"
-- A store through a readonly parameter.
#guard kindIs (mutate "nofree writeonly captures(none) %out" "nofree readonly captures(none) %out")
  "fill_i32" "undefined"
-- A load through a writeonly parameter (add3_i32: %a becomes writeonly).
#guard kindIs (add3_i32_src.replace "noalias readonly captures(none) %a"
  "noalias writeonly captures(none) %a") "add3_i32" "undefined"
-- A range attribute on a scalar parameter.
#guard kindIs (mutate "i32 %value)" "i32 range(i32 0, 10) %value)") "fill_i32" "unsupported"
-- A volatile store.
#guard kindIs (mutate "store i32 %value" "store volatile i32 %value") "fill_i32" "unsupported"
-- An arithmetic flag: a definedness obligation (`srcAnalyzeX`), so the class with obligations.
#guard kindIs (add3_i32_src.replace "%x = add i32" "%x = add nsw i32") "add3_i32" "ok"
#guard (match check (add3_i32_src.replace "%x = add i32" "%x = add nsw i32") "add3_i32" with
  | .ok cm => cm.cls == .obl && cm.obls.length == 1
  | .error _ => false)
-- A flag that no analysis of the classes handles on the instruction.
#guard kindIs (add3_i32_src.replace "%x = add i32" "%x = xor disjoint i32") "add3_i32" "unsupported"
-- `samesign` on an `icmp` outside the control-flow class is not accepted: the straight-line
-- class has no `icmp`; the kernel below is not of any class.
#guard kindIs (mutate "store i32 %value" "%c = icmp samesign ult i32 %value, 3\n  store i32 %value")
  "fill_i32" "unsupported"

-- The intrinsics of the source analysis: a call of `llvm.smax.i32` with its declaration is
-- accepted; a declaration with the wrong type or `nobuiltin` is not.
def smaxSrc (decl : String) : String :=
  (mutate "store i32 %value" "%m = tail call i32 @llvm.smax.i32(i32 %value, i32 0)\n  store i32 %m")
    ++ decl
#guard kindIs (smaxSrc "\ndeclare i32 @llvm.smax.i32(i32, i32)\n") "fill_i32" "ok"
#guard kindIs (smaxSrc "\ndeclare i64 @llvm.smax.i32(i32, i32)\n") "fill_i32" "unsupported"
#guard kindIs (smaxSrc "\ndeclare i32 @llvm.smax.i32(i32, i32) nobuiltin\n") "fill_i32" "unsupported"
#guard kindIs (smaxSrc "") "fill_i32" "invalid"
-- This argument attribute is discarded by the parser.
#guard kindIs ((smaxSrc "\ndeclare i32 @llvm.smax.i32(i32, i32)\n").replace
  "i32 %value, i32 0" "i32 returned %value, i32 0") "fill_i32" "unsupported"
-- A call of another function.
#guard kindIs ((mutate "store i32 %value" "%m = tail call i32 @helper(i32 %value)\n  store i32 %m")
    ++ "\ndeclare i32 @helper(i32)\n") "fill_i32" "unsupported"

-- A harmless change: an extra unused declaration is accepted.
#guard kindIs (fill ++ "\ndeclare i32 @helper(i32)\n") "fill_i32" "ok"

/-! ## The vector class (`vSrcAnalyze`): `fixtures/vmax_v3i16/input.ll` and mutations -/

/-- The source of `fixtures/vmax_v3i16/input.ll` (llvm/llvm-project#252830). -/
def vmax : String :=
  "; ModuleID = 'source.ll'\n" ++
  "source_filename = \"source.ll\"\n" ++
  "target datalayout = \"e-p:64:64-p1:64:64-p2:32:32-p3:32:32-p4:64:64-p5:32:32-p6:32:32-p7:160:256:256:32-p8:128:128:128:48-p9:192:256:256:32-i64:64-v16:16-v24:32-v32:32-v48:64-v96:128-v192:256-v256:256-v512:512-v1024:1024-v2048:2048-n32:64-S32-A5-G1-ni:7:8:9\"\n" ++
  "target triple = \"amdgcn-amd-amdhsa\"\n" ++
  "\n" ++
  "; Function Attrs: mustprogress nocallback nofree nosync nounwind speculatable willreturn memory(none)\n" ++
  "declare noundef range(i32 0, 1024) i32 @llvm.amdgcn.workitem.id.x() #0\n" ++
  "\n" ++
  "; Function Attrs: mustprogress nofree norecurse nosync nounwind willreturn memory(argmem: readwrite)\n" ++
  "define amdgpu_kernel void @t_max_i16_v_test_imax_sge_v3i16(ptr addrspace(1) nofree writeonly captures(none) %out, ptr addrspace(1) nofree readonly captures(none) %aptr, ptr addrspace(1) nofree readonly captures(none) %bptr) local_unnamed_addr #1 {\n" ++
  "  %tid = tail call i32 @llvm.amdgcn.workitem.id.x() #3\n" ++
  "  %1 = zext nneg i32 %tid to i64\n" ++
  "  %gep0 = getelementptr [8 x i8], ptr addrspace(1) %aptr, i64 %1\n" ++
  "  %gep1 = getelementptr [8 x i8], ptr addrspace(1) %bptr, i64 %1\n" ++
  "  %outgep = getelementptr [8 x i8], ptr addrspace(1) %out, i64 %1\n" ++
  "  %a = load <3 x i16>, ptr addrspace(1) %gep0, align 4\n" ++
  "  %b = load <3 x i16>, ptr addrspace(1) %gep1, align 4\n" ++
  "  %val = tail call <3 x i16> @llvm.smax.v3i16(<3 x i16> %a, <3 x i16> %b)\n" ++
  "  store <3 x i16> %val, ptr addrspace(1) %outgep, align 4\n" ++
  "  ret void\n" ++
  "}\n" ++
  "\n" ++
  "; Function Attrs: nocallback nocreateundeforpoison nofree nosync nounwind speculatable willreturn memory(none)\n" ++
  "declare <3 x i16> @llvm.smax.v3i16(<3 x i16>, <3 x i16>) #2\n" ++
  "\n" ++
  "attributes #0 = { mustprogress nocallback nofree nosync nounwind speculatable willreturn memory(none) \"target-cpu\"=\"gfx1250\" \"target-features\"=\"+wavefrontsize32\" }\n" ++
  "attributes #1 = { mustprogress nofree norecurse nosync nounwind willreturn memory(argmem: readwrite) \"amdgpu-no-cluster-id-x\" \"amdgpu-no-cluster-id-y\" \"amdgpu-no-cluster-id-z\" \"amdgpu-no-completion-action\" \"amdgpu-no-default-queue\" \"amdgpu-no-dispatch-id\" \"amdgpu-no-dispatch-ptr\" \"amdgpu-no-flat-scratch-init\" \"amdgpu-no-heap-ptr\" \"amdgpu-no-hostcall-ptr\" \"amdgpu-no-implicitarg-ptr\" \"amdgpu-no-lds-dma\" \"amdgpu-no-lds-kernel-id\" \"amdgpu-no-multigrid-sync-arg\" \"amdgpu-no-queue-ptr\" \"amdgpu-no-workgroup-id-x\" \"amdgpu-no-workgroup-id-y\" \"amdgpu-no-workgroup-id-z\" \"amdgpu-no-workitem-id-y\" \"amdgpu-no-workitem-id-z\" \"amdgpu-no-wwm\" \"target-cpu\"=\"gfx1250\" \"target-features\"=\"+wavefrontsize32\" }\n" ++
  "attributes #2 = { nocallback nocreateundeforpoison nofree nosync nounwind speculatable willreturn memory(none) }\n" ++
  "attributes #3 = { nounwind memory(none) }" ++ "\n"

def vmaxK : String := "t_max_i16_v_test_imax_sge_v3i16"

def isVec (text : String) : Bool :=
  match check text vmaxK with
  | .ok cm => cm.cls == .vec && cm.vSrc?.isSome && cm.accesses.contains ⟨0, .write⟩ &&
      cm.accesses.contains ⟨1, .read⟩
  | .error _ => false

#guard isVec vmax
-- `align` and `dereferenceable` on a parameter: the parser keeps them and `vSrcAnalyze` does not
-- accept them (`attrOk`), so the kernel is in no class (the obligations `alignDvd4` and
-- `derefLe128` of the class would compare them with `canonAlign` and `canonSize`).
#guard kindIs (vmax.replace "writeonly captures(none) %out" "writeonly captures(none) align 4 %out")
  vmaxK "unsupported"
#guard kindIs (vmax.replace "captures(none) %out" "captures(none) dereferenceable(256) %out")
  vmaxK "unsupported"
-- `initializes((0, 6))`: work-item l stores at 8 l, not at the argument pointer.
#guard kindIs (vmax.replace "captures(none) %out" "captures(none) initializes((0, 6)) %out")
  vmaxK "unsupported"
-- The store through a readonly parameter.
#guard kindIs (vmax.replace "nofree writeonly captures(none) %out" "nofree readonly captures(none) %out")
  vmaxK "undefined"
-- The declaration with the wrong vector type.
#guard kindIs (vmax.replace "declare <3 x i16> @llvm.smax.v3i16(<3 x i16>, <3 x i16>)"
  "declare <4 x i16> @llvm.smax.v3i16(<3 x i16>, <3 x i16>)") vmaxK "unsupported"
-- `smin` for `smax` (call and declaration): still the vector class.
#guard isVec (vmax.replace "@llvm.smax.v3i16" "@llvm.smin.v3i16")

end RjLLVMTest.CheckedModule
