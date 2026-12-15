-- SPDX-License-Identifier: MIT
import Lean.Data.Json
import RjLLVM.Gen.Spec
import RjLLVM.Gen.Source.Access
import RjLLVMCli.Obl

/-!
# The canonical contract of an elementwise kernel

`ewContract kernel names sp` is the contract (JSON) that the generated certificate of an
elementwise kernel (`RjLLVM.Gen.EWSpec`) proves its theorem for: gfx1250, Wave32, one workgroup of
32 work-items; every pointer parameter a 128-byte buffer, 4-byte aligned, non-null, not
overlapping the code object, the kernarg segment or another buffer; arbitrary initial contents;
arbitrary scalars; no other writer, no volatile, atomic, barrier or LDS access.

A buffer resource parameter (`ptr addrspace(8)`, `kind: buffer_resource`) is such a buffer seen
through its V#: the `descriptor` field gives the V# the launch writes in the kernarg segment
(`RjLLVM.Gen.rsrcVal`): the gfx1250 layout, base the buffer's address (below `2^57`),
`num_records = 128`, stride 0, no swizzle, `OOB_SELECT` 0, type 0. A raw buffer access out of
range reads 0 and drops the store.

A buffer's `access` says what the kernel does with it: `write` (the output, not read), `read`,
`read_write` (the output, also read) or `unused`. It is the permission
`RjLLVM.Gen.Source.canonPerm accs k` of the kernel's actual accesses `accs`
(`srcAccesses`: every `load` and `store`, a load whose result is not used included); the
canonical permissions allow every access (`canonPerm_ok`, `access_within_perm`).

A kernel of the class with definedness obligations (`srcAnalyzeX`) has the field `pre`: the
obligations, each with a text and its Lean form (`RjLLVMCli.Obl`, `preJson`). The contract is
then the inputs of the launch contract on which every obligation holds in every work-item
(`RjLLVM.Strict.ContractDesc.pre`). The other kernels have no field `pre`.

For `fill_i32` and `add3_i32` the generated text is JSON-equal to the registry's hand-written
contracts (`RjLLVMCli.Registry`; checked by `scripts/test_rjtv.sh` through `rjtv contract`).
-/

open Lean
open RjLLVM.Gen

namespace RjLLVMCli

/-- The `access` field of buffer `k`: the permission of the actual accesses `accs`. -/
def bufAccess (accs : List Source.Access) (k : Nat) : String :=
  (Source.canonPerm accs k).name

/-- The canonical contract of the elementwise kernel `sp` with parameter names `names`, the
actual accesses `accs` and the definedness obligations `pre`. -/
def ewContractJson (kernel : String) (names : List String) (sp : EWSpec)
    (accs : List Source.Access) (pre : List Source.Obl := []) : Json :=
  let args := (sp.params.zip names).zipIdx.map fun ((p, n), k) =>
    match p with
    | .ptr => Json.mkObj [("name", n), ("kind", "global_buffer"), ("access", bufAccess accs k),
        ("size_bytes", (128 : Nat)), ("align", (4 : Nat)), ("non_null", true),
        ("no_overlap", Json.arr #["code_object", "kernarg"]), ("initial_contents", "arbitrary")]
    | .i32 => Json.mkObj [("name", n), ("kind", "scalar"), ("type", "i32"), ("value", "arbitrary")]
    | .rsrc => Json.mkObj [("name", n), ("kind", "buffer_resource"), ("access", bufAccess accs k),
        ("size_bytes", (128 : Nat)), ("align", (4 : Nat)), ("non_null", true),
        ("no_overlap", Json.arr #["code_object", "kernarg"]), ("initial_contents", "arbitrary"),
        ("descriptor", Json.mkObj [("layout", "gfx1250"), ("base", "the buffer's address, below 2^57"),
          ("num_records", (128 : Nat)), ("stride", (0 : Nat)), ("swizzle", false),
          ("oob_select", (0 : Nat)), ("type", (0 : Nat)),
          ("out_of_range", "load returns 0, store is dropped")])]
  let ptrs := (sp.params.zip names).filterMap fun (p, n) => if p.isPtr then some (Json.str n) else none
  Json.mkObj (([
    ("kernel", kernel),
    ("device", Json.mkObj [("arch", "gfx1250"), ("model", "mi455x"), ("wave_size", (32 : Nat))]),
    ("grid", Json.arr #[(32 : Nat), (1 : Nat), (1 : Nat)]),
    ("workgroup", Json.arr #[(32 : Nat), (1 : Nat), (1 : Nat)]),
    ("args", Json.arr args.toArray),
    ("pairwise_disjoint", Json.arr ptrs.toArray),
    ("no_concurrent_writers", true),
    ("no_volatile_atomic_barrier_lds", true)] : List (String × Json)) ++
    (if pre.isEmpty then [] else [("pre", preJson names pre)]))

def ewContract (kernel : String) (names : List String) (sp : EWSpec)
    (accs : List Source.Access) (pre : List Source.Obl := []) : String :=
  (ewContractJson kernel names sp accs pre).pretty

end RjLLVMCli
