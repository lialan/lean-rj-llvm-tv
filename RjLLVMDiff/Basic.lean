-- SPDX-License-Identifier: MIT
import Lean.Data.Json
import RjLLVMCli.Verdict
import RjLLVMCli.Contract

/-!
# `rjdiff`: inputs, the contract arguments, the generator

A concrete input of a launch: for each `global_buffer` of the contract an address and its
initial bytes, for each `scalar` a value. `InputSpec.toJson`/`InputSpec.ofJson?` are the format
of `input.json` (`--input`).

`genInput` makes the input of a trial from the contract: buffers at fixed addresses that meet the
contract (aligned, pairwise disjoint, away from the code object at `0x10000` and the kernarg
segment at `0x400000`, with 64 KiB between buffers); trial 0 all bytes and scalars 0, trial 1 all
bytes and scalars all ones, every later trial random bytes and scalars from the seed.
-/

open Lean
open RjLLVMCli

namespace RjLLVMDiff

/-! ## Hex -/

def hexDigit (n : Nat) : Char := "0123456789abcdef".toList[n % 16]!

/-- `0x` and the lower-case hex digits of `n`. -/
def hexNat (n : Nat) : String :=
  let ds := Nat.toDigits 16 n
  "0x" ++ String.ofList ds

def hexByte (b : UInt8) : String :=
  String.ofList [hexDigit (b.toNat / 16), hexDigit (b.toNat % 16)]

/-- `0x` and two hex digits. -/
def hexByte0x (b : UInt8) : String := "0x" ++ hexByte b

def hexBytes (bs : ByteArray) : String := Id.run do
  let mut s := ""
  for b in bs.toList do s := s ++ hexByte b
  return s

def hexVal (c : Char) : Option Nat :=
  if '0' ≤ c && c ≤ '9' then some (c.toNat - '0'.toNat)
  else if 'a' ≤ c && c ≤ 'f' then some (c.toNat - 'a'.toNat + 10)
  else if 'A' ≤ c && c ≤ 'F' then some (c.toNat - 'A'.toNat + 10)
  else none

/-- A natural number written in decimal or with a `0x` prefix in hex. -/
def parseNat? (s : String) : Option Nat :=
  if s.startsWith "0x" || s.startsWith "0X" then
    let ds := (s.drop 2).toString.toList
    if ds.isEmpty then none
    else ds.foldlM (fun acc c => (hexVal c).map (acc * 16 + ·)) 0
  else s.toNat?

def parseHexBytes? (s : String) : Option ByteArray := do
  let cs := s.toList
  if cs.length % 2 != 0 then none
  let mut out : ByteArray := .empty
  let mut rest := cs
  while true do
    match rest with
    | a :: b :: r =>
      let hi ← hexVal a
      let lo ← hexVal b
      out := out.push (hi * 16 + lo).toUInt8
      rest := r
    | _ => break
  return out

/-! ## The contract arguments -/

inductive Access where
  | read | write | readWrite | unused
  deriving DecidableEq, Repr

def Access.writable : Access → Bool
  | .read | .unused => false
  | _ => true

def Access.name : Access → String
  | .read => "read"
  | .write => "write"
  | .readWrite => "readwrite"
  | .unused => "unused"

inductive ArgSpec where
  | buffer (name : String) (size align : Nat) (access : Access)
  | scalar (name : String) (bits : Nat)
  deriving Repr

def ArgSpec.name : ArgSpec → String
  | .buffer n .. => n
  | .scalar n _ => n

structure ContractInfo where
  kernel : String
  grid : List Nat
  workgroup : List Nat
  args : List ArgSpec
  pre : List RjLLVM.Gen.Source.Obl
  deriving Repr

private def getNat? (j : Json) (k : String) : Option Nat :=
  ((j.getObjVal? k).toOption).bind fun v => (natOf? v).toOption

private def getStr? (j : Json) (k : String) : Option String :=
  ((j.getObjVal? k).toOption).bind fun v => v.getStr?.toOption

private def dims? (j : Json) (k : String) : Option (List Nat) := do
  let v ← (j.getObjVal? k).toOption
  let xs ← v.getArr?.toOption
  xs.toList.mapM fun x => (natOf? x).toOption

/-- The arguments of a contract that `checkContract` accepted. A scalar's `type` is `iN`. -/
def contractInfo (j : Json) : Except InvalidReason ContractInfo := do
  let kernel ← checkContract j
  let some grid := dims? j "grid" | throw (.malformed "grid")
  let some wg := dims? j "workgroup" | throw (.malformed "workgroup")
  let args := match (j.getObjVal? "args").toOption.bind (·.getArr?.toOption) with
    | some xs => xs.toList
    | none => []
  let specs ← args.mapM fun a => do
    let some name := getStr? a "name" | throw (.malformed "an argument has no name")
    match getStr? a "kind" with
    | some "global_buffer" =>
      let some size := getNat? a "size_bytes" | throw (.malformed s!"{name}: size_bytes")
      let align := (getNat? a "align").getD 1
      let access ← match getStr? a "access" with
        | some "read" => pure Access.read
        | some "write" => pure Access.write
        | some "readwrite" | some "read_write" | none => pure Access.readWrite
        | some "unused" => pure Access.unused
        | some x => throw (.malformed s!"{name}: unknown access {x}")
      pure (ArgSpec.buffer name size align access)
    | some "scalar" =>
      let some ty := getStr? a "type" | throw (.malformed s!"{name}: a scalar has no type")
      let some bits := if ty.startsWith "i" then (ty.drop 1).toString.toNat? else none |
        throw (.malformed s!"{name}: scalar type {ty} is not iN")
      if bits == 0 then throw (.malformed s!"{name}: scalar type {ty} has width 0")
      pure (ArgSpec.scalar name bits)
    | some k => throw (.malformed s!"{name}: argument kind {k} is not supported by rjdiff")
    | none => throw (.malformed s!"{name}: no kind")
  let pre ← (preOf j).mapError InvalidReason.malformed
  return { kernel, grid, workgroup := wg, args := specs, pre }

/-! ## Inputs -/

structure BufInput where
  name : String
  address : Nat
  bytes : ByteArray

structure ScalarInput where
  name : String
  bits : Nat
  value : Nat

structure InputSpec where
  buffers : List BufInput
  scalars : List ScalarInput

def InputSpec.toJson (i : InputSpec) : Json :=
  Json.mkObj [
    ("buffers", Json.arr (i.buffers.toArray.map fun b => Json.mkObj [
      ("name", Json.str b.name), ("address", Json.str (hexNat b.address)),
      ("size", Lean.toJson b.bytes.size), ("bytes", Json.str (hexBytes b.bytes))])),
    ("scalars", Json.arr (i.scalars.toArray.map fun s => Json.mkObj [
      ("name", Json.str s.name), ("type", Json.str s!"i{s.bits}"),
      ("value", Json.str (hexNat s.value))]))]

def InputSpec.ofJson? (j : Json) : Except String InputSpec := do
  let bufs ← (j.getObjValAs? (Array Json) "buffers")
  let scs ← (j.getObjValAs? (Array Json) "scalars")
  let buffers ← bufs.toList.mapM fun b => do
    let name ← b.getObjValAs? String "name"
    let some address := parseNat? (← b.getObjValAs? String "address") |
      throw s!"buffer {name}: bad address"
    let some bytes := parseHexBytes? (← b.getObjValAs? String "bytes") |
      throw s!"buffer {name}: bad bytes"
    pure { name, address, bytes : BufInput }
  let scalars ← scs.toList.mapM fun s => do
    let name ← s.getObjValAs? String "name"
    let ty ← s.getObjValAs? String "type"
    let some bits := if ty.startsWith "i" then (ty.drop 1).toString.toNat? else none |
      throw s!"scalar {name}: bad type {ty}"
    let some value := parseNat? (← s.getObjValAs? String "value") |
      throw s!"scalar {name}: bad value"
    pure { name, bits, value : ScalarInput }
  return { buffers, scalars }

/-- The code object's load address and the kernarg segment's address (`LaunchInputs`
defaults). -/
def codeBase : Nat := 0x10000
def kernargBase : Nat := 0x400000
/-- The first buffer address; buffers follow with `bufGap` bytes between them. -/
def bufStart : Nat := 0x1000000
def bufGap : Nat := 0x10000

def alignUp (n a : Nat) : Nat := if a == 0 then n else (n + a - 1) / a * a

/-- The fixed buffer addresses: page-aligned (and aligned to the contract's `align`). -/
def bufAddresses (c : ContractInfo) : List (String × Nat) := Id.run do
  let mut cur := bufStart
  let mut out := []
  for a in c.args do
    if let .buffer name size align _ := a then
      let base := alignUp cur (max align 4096)
      out := out ++ [(name, base)]
      cur := base + size + bufGap
  return out

/-! ## The generator (splitmix64) -/

def splitmix (s : UInt64) : UInt64 × UInt64 :=
  let s := s + 0x9E3779B97F4A7C15
  let z := s
  let z := (z ^^^ (z >>> 30)) * 0xBF58476D1CE4E5B9
  let z := (z ^^^ (z >>> 27)) * 0x94D049BB133111EB
  (z ^^^ (z >>> 31), s)

abbrev Gen := StateM UInt64

def next64 : Gen UInt64 := modifyGet splitmix

def randBits (bits : Nat) : Gen Nat := do
  let mut v := 0
  let mut k := 0
  while k < bits do
    v := v ||| ((← next64).toNat <<< k)
    k := k + 64
  return v % 2 ^ bits

def randBytes (n : Nat) : Gen ByteArray := do
  let mut out : ByteArray := .empty
  for _ in [0:n] do out := out.push ((← next64) >>> 24).toUInt8
  return out

/-- The input of trial `t` (module docstring). -/
def genInput (c : ContractInfo) (seed t : Nat) : InputSpec := Id.run do
  let addrs := bufAddresses c
  let fill (n : Nat) (b : UInt8) : ByteArray := ⟨Array.replicate n b⟩
  let gen : Gen InputSpec := do
    let mut bufs := []
    let mut scs := []
    for a in c.args do
      match a with
      | .buffer name size _ _ =>
        let addr := ((addrs.find? (·.1 == name)).map (·.2)).getD bufStart
        let bytes ← if t == 0 then pure (fill size 0) else if t == 1 then pure (fill size 0xff)
          else randBytes size
        bufs := bufs ++ [{ name, address := addr, bytes : BufInput }]
      | .scalar name bits =>
        let v ← if t == 0 then pure 0 else if t == 1 then pure (2 ^ bits - 1) else randBits bits
        scs := scs ++ [{ name, bits, value := v : ScalarInput }]
    return { buffers := bufs, scalars := scs }
  let s0 : UInt64 := (seed * 0x100000001B3 + t * 0x9E3779B1 + 1).toUInt64
  return (gen.run s0).1

/-- Evaluate the source obligations on the initial little-endian words, indexed by
parameter position (including scalar parameters), just as in `OblsHold`. -/
def preHolds (c : ContractInfo) (inp : InputSpec) : Bool :=
  if c.pre.isEmpty then true else
  let bufs (k : Nat) (l : Fin 32) : BitVec 32 := Id.run do
    let some (.buffer name ..) := c.args[k]? | return 0
    let some b := inp.buffers.find? (·.name == name) | return 0
    let mut v := 0
    for j in [:4] do
      v := v ||| (b.bytes[4 * l.val + j]!.toNat <<< (8 * j))
    return BitVec.ofNat 32 v
  let args (k : Nat) : BitVec 32 := Id.run do
    let some (.scalar name _) := c.args[k]? | return 0
    let some s := inp.scalars.find? (·.name == name) | return 0
    return BitVec.ofNat 32 s.value
  (List.finRange 32).all fun l =>
    c.pre.all fun o => o.holds (RjLLVM.Gen.laneEnv bufs args l)

/-- Checks a recorded input against the contract: the same buffers and scalars, sizes, values
in range, non-null aligned addresses, pairwise disjoint, away from the code object and the
kernarg segment (the first 1 MiB after each base). -/
def checkInput (c : ContractInfo) (i : InputSpec) : Except String Unit := do
  -- Contract names are unique. With this count, finding every argument below
  -- also excludes duplicates and extra memory segments in the target launch.
  unless i.buffers.length + i.scalars.length == c.args.length do
    throw "expected exactly one input per contract argument"
  for a in c.args do
    match a with
    | .buffer name size align _ =>
      let some b := i.buffers.find? (·.name == name) | throw s!"the input has no buffer {name}"
      if b.bytes.size != size then throw s!"buffer {name} has {b.bytes.size} bytes, not {size}"
      if b.address == 0 then throw s!"buffer {name} is at address 0"
      if align > 0 && b.address % align != 0 then throw s!"buffer {name} is not {align}-aligned"
      if b.address + size > 2 ^ 64 then throw s!"buffer {name} does not fit in 64 bits"
      for (base, what) in [(codeBase, "the code object"), (kernargBase, "the kernarg segment")] do
        if b.address < base + 0x100000 && base < b.address + size then
          throw s!"buffer {name} overlaps {what}"
    | .scalar name bits =>
      let some s := i.scalars.find? (·.name == name) | throw s!"the input has no scalar {name}"
      if s.bits != bits then throw s!"scalar {name} is i{s.bits}, not i{bits}"
      if s.value ≥ 2 ^ bits then throw s!"scalar {name} does not fit in i{bits}"
  for b in i.buffers do
    for b' in i.buffers do
      if b.name != b'.name && b.address < b'.address + b'.bytes.size &&
          b'.address < b.address + b.bytes.size then
        throw s!"buffers {b.name} and {b'.name} overlap"

end RjLLVMDiff
