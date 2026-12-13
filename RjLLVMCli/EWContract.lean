-- SPDX-License-Identifier: MIT
import Lean.Data.Json
import RjLLVM.Gen.Spec

/-!
# The canonical contract of an elementwise kernel

`ewContract kernel names sp` is the contract (JSON) that the generated certificate of an
elementwise kernel (`RjLLVM.Gen.EWSpec`) proves its theorem for: gfx1250, Wave32, one workgroup of
32 work-items; every pointer parameter a 128-byte buffer, 4-byte aligned, non-null, not
overlapping the code object, the kernarg segment or another buffer; arbitrary initial contents;
arbitrary scalars; no other writer, no volatile, atomic, barrier or LDS access.

A buffer's `access` says what the kernel does with it: `write` (the output, not read), `read`,
`read_write` (the output, also read) or `unused`.

For `fill_i32` and `add3_i32` the generated text is JSON-equal to the registry's hand-written
contracts (`RjLLVMCli.Registry`; checked by `scripts/test_rjtv.sh` through `rjtv contract`).
-/

open Lean
open RjLLVM.Gen

namespace RjLLVMCli

/-- The buffer parameters an expression reads. -/
def readBufs : LExpr → List Nat
  | .buf b => [b]
  | .ac _ a b | .sub a b => readBufs a ++ readBufs b
  | .not a | .shl a _ | .lshr a _ | .ashr a _ => readBufs a
  | .arg _ | .lane | .const _ => []

def bufAccess (sp : EWSpec) (k : Nat) : String :=
  let rd := (readBufs sp.expr).contains k
  if k == sp.out then (if rd then "read_write" else "write") else if rd then "read" else "unused"

/-- The canonical contract of the elementwise kernel `sp` with parameter names `names`. -/
def ewContractJson (kernel : String) (names : List String) (sp : EWSpec) : Json :=
  let args := (sp.params.zip names).zipIdx.map fun ((p, n), k) =>
    match p with
    | .ptr => Json.mkObj [("name", n), ("kind", "global_buffer"), ("access", bufAccess sp k),
        ("size_bytes", (128 : Nat)), ("align", (4 : Nat)), ("non_null", true),
        ("no_overlap", Json.arr #["code_object", "kernarg"]), ("initial_contents", "arbitrary")]
    | .i32 => Json.mkObj [("name", n), ("kind", "scalar"), ("type", "i32"), ("value", "arbitrary")]
  let ptrs := (sp.params.zip names).filterMap fun (p, n) => if p.isPtr then some (Json.str n) else none
  Json.mkObj [
    ("kernel", kernel),
    ("device", Json.mkObj [("arch", "gfx1250"), ("model", "mi455x"), ("wave_size", (32 : Nat))]),
    ("grid", Json.arr #[(32 : Nat), (1 : Nat), (1 : Nat)]),
    ("workgroup", Json.arr #[(32 : Nat), (1 : Nat), (1 : Nat)]),
    ("args", Json.arr args.toArray),
    ("pairwise_disjoint", Json.arr ptrs.toArray),
    ("no_concurrent_writers", true),
    ("no_volatile_atomic_barrier_lds", true)]

def ewContract (kernel : String) (names : List String) (sp : EWSpec) : String :=
  (ewContractJson kernel names sp).pretty

end RjLLVMCli
