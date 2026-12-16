#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Prove local AMDGPU properties from LLVM FileCheck expectations."""

import argparse
import json
import re
import subprocess
import tempfile
import urllib.request
from collections import Counter
from pathlib import Path
from urllib.parse import quote

ROOT = "llvm/test/CodeGen/AMDGPU/"
MODEL = "a40ec2eb98d63343abb9b0f87eddc4f7e7619e4a"
REG = r"(?:s|v|ttmp)[0-9]+"
IMPORTS = """import RjArith.Int.Mul
import RjArith.Float.Narrow
import RjArith.Scalar.Integer
import RjArith.Scalar.Boolean
import RjArith.Scalar.Shift
import RjArith.Scalar.Field
import RjArith.Int.Bitfield
import RjArith.Int.Shift
import RjArith.Int.Bitop3
open RjArith.Int RjArith.Scalar RjArith.Float
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 2000000
"""

# Keep the verifier usable directly from stdin. Lean checks these supporting
# lemmas against the pinned model together with the extracted goals.
LEMMAS = """
private theorem addComm (x y : Exact) :
    Exact.add .nearestEven x y = Exact.add .nearestEven y x := by
  simp only [Exact.add, Exact.align, Int.min_comm y.exp x.exp, Nat.add_comm, beq_iff_eq]
  grind

-- Each bit of the SGPRs can be checked independently.
private theorem deadSave (old saved writes reads : BitVec 128)
    (h : writes &&& reads = 0) :
    ((old &&& ~~~writes) ||| (saved &&& writes)) &&& reads = old &&& reads := by
  ext i hi
  have hi' := congrArg (fun v : BitVec 128 => v[i]) h
  simp at hi' ⊢
  cases hw : writes[i] <;> cases hr : reads[i] <;> simp_all

-- Compare lane order without unfolding the shared floating-point conversion.
private opaque bf (x : BitVec 32) : BitVec 16 :=
  RjArith.Float.Narrow.narrowBf16 .nearestEven x false

private theorem packHalves (x y : BitVec 16) :
    y ++ x = (x.setWidth 32 ||| (y.setWidth 32 <<< 16)) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [BitVec.getLsbD_append, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, hi]
  all_goals grind

private theorem flipTop (x k : Nat) (h : x < 2^k * 2) :
    x ^^^ 2^k = if x < 2^k then x + 2^k else x - 2^k := by
  have d := Nat.xor_div_two_pow (a := x) (b := 2^k) (n := k)
  have m := Nat.xor_mod_two_pow (a := x) (b := 2^k) (n := k)
  simp at d m
  rw [Nat.div_self (Nat.two_pow_pos k)] at d
  have p := Nat.two_pow_pos k
  split
  · rw [Nat.div_eq_of_lt (by omega : x < 2^k)] at d
    simp at d
    have := Nat.mod_add_div (x ^^^ 2^k) (2^k)
    rw [d, Nat.mul_one] at this
    rw [Nat.mod_eq_of_lt (by omega : x < 2^k)] at m
    omega
  · have hx : x / 2^k = 1 := by
      apply Nat.div_eq_of_lt_le <;> omega
    rw [hx] at d
    simp at d
    have h1 := Nat.mod_add_div x (2^k)
    rw [hx,Nat.mul_one] at h1
    rw [Nat.mod_eq_of_lt d] at m
    omega

private theorem top16 (x : BitVec 32) :
    let v := ((x &&& 65535#32 ^^^ 32768#32) - 32768#32)
    let b := x >>> 15 &&& 1#32
    (v >>> 15 = if b = 0 then 0 else 131071) ∧ (v >>> 31 = b) ∧ (b = 0 ∨ b = 1) := by
  simp only [← BitVec.toNat_inj, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
    BitVec.toNat_sub, BitVec.toNat_xor, BitVec.toNat_and, BitVec.toNat_ofNat]
  simp
  rw [show 65535 = 2^16-1 by rfl, Nat.and_two_pow_sub_one_eq_mod, show 32768 = 2^15 by rfl,
    flipTop _ _ (by omega)]
  split <;> split <;> simp <;> omega

private theorem scalar15 (x : BitVec 32) :
    (ashr (sextI32I16 x) 15).1 = (bfeI x 0x1000f).1 := by
  simp only [ashr, sextI32I16, signExtendWord, shiftCount, bfeI, withScc, RjArith.Scalar.extract]
  simp [BitVec.xor_assoc, BitVec.and_assoc]
  have ⟨h,j,k⟩ := top16 x
  rw [j,h]
  rcases k with k|k <;> simp [k]

private theorem vector15 (x : BitVec 32) :
    shiftLane32 .arithmeticRight 15 (bitfieldLane .extractSigned x 0 16) =
      bitfieldLane .extractSigned x 15 1 := by
  simp only [shiftLane32, bitfieldLane]
  simp [BitVec.xor_assoc, BitVec.and_assoc]
  have ⟨h,j,k⟩ := top16 x
  have sign : x >>> 31 = 0#32 ∨ x >>> 31 = 1#32 := by
    simp [← BitVec.toNat_inj, Nat.shiftRight_eq_div_pow]; omega
  rw [j, BitVec.ushiftRight_xor_distrib, h]
  have clear (a : BitVec 32) : (a ^^^ 4294836224#32) &&& 1#32 = a &&& 1#32 := by
    simp [BitVec.and_one_eq_setWidth_ofBool_getLsbD]
  rcases k with k|k <;> rcases sign with r|r <;> simp [r,k,BitVec.ushiftRight_xor_distrib, BitVec.xor_assoc,clear]


private theorem width8 (x : BitVec 32) :
    ((x.setWidth 16).sshiftRight 8).signExtend 32 = (bfeI x 524296).1 := by
  simp [bfeI, withScc, RjArith.Scalar.extract, BitVec.and_assoc]
  rw [show 128#32 = BitVec.twoPow 32 7 by rfl, BitVec.and_twoPow]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have lo : (255#32).getLsbD i = decide (i < 8) := by
    exact (show ∀ j : Fin 32, (255#32).getLsbD j.val = decide (j.val < 8) by decide +kernel) ⟨i,hi⟩
  have upper : (4294967040#32).getLsbD i = decide (8 ≤ i) := by
    exact (show ∀ j : Fin 32, (4294967040#32).getLsbD j.val = decide (8 ≤ j.val) by decide +kernel) ⟨i,hi⟩
  simp [BitVec.getLsbD_signExtend, BitVec.getLsbD_sshiftRight,BitVec.getLsbD_setWidth,
    BitVec.msb_setWidth, hi, BitVec.twoPow, lo, upper, apply_ite BitVec.getLsbD]
  grind

private theorem width13 (x : BitVec 32) :
    ((x.setWidth 16).sshiftRight 3).signExtend 32 = (bfeI x 851971).1 := by
  simp [bfeI, withScc, RjArith.Scalar.extract, BitVec.and_assoc]
  rw [show 4096#32 = BitVec.twoPow 32 12 by rfl, BitVec.and_twoPow]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have lo : (8191#32).getLsbD i = decide (i < 13) := by
    exact (show ∀ j : Fin 32, (8191#32).getLsbD j.val = decide (j.val < 13) by decide +kernel) ⟨i,hi⟩
  have upper : (4294959104#32).getLsbD i = decide (13 ≤ i) := by
    exact (show ∀ j : Fin 32, (4294959104#32).getLsbD j.val = decide (13 ≤ j.val) by decide +kernel) ⟨i,hi⟩
  simp [BitVec.getLsbD_signExtend, BitVec.getLsbD_sshiftRight,BitVec.getLsbD_setWidth,
    BitVec.msb_setWidth, hi, BitVec.twoPow, lo, upper, apply_ite BitVec.getLsbD]
  grind

private theorem width4 (x : BitVec 32) :
    ((x.setWidth 8).sshiftRight 4).signExtend 32 = (bfeI x 262148).1 := by
  simp [bfeI, withScc, RjArith.Scalar.extract, BitVec.and_assoc]
  rw [show 8#32 = BitVec.twoPow 32 3 by rfl, BitVec.and_twoPow]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have lo : (15#32).getLsbD i = decide (i < 4) := by
    exact (show ∀ j : Fin 32, (15#32).getLsbD j.val = decide (j.val < 4) by decide +kernel) ⟨i,hi⟩
  have upper : (4294967280#32).getLsbD i = decide (4 ≤ i) := by
    exact (show ∀ j : Fin 32, (4294967280#32).getLsbD j.val = decide (4 ≤ j.val) by decide +kernel) ⟨i,hi⟩
  simp [BitVec.getLsbD_signExtend, BitVec.getLsbD_sshiftRight,BitVec.getLsbD_setWidth,
    BitVec.msb_setWidth, hi, BitVec.twoPow, lo, upper, apply_ite BitVec.getLsbD]
  grind


private theorem unsignedHigh (x y : BitVec 32) :
    integerMulLane 24 false true false x y &&& 65535 = integerMulLane 24 false true false x y := by
  have bound (a : BitVec 32) : (a &&& 0xffffff#32).toNat < 2^24 := by
    rw [BitVec.toNat_and]
    exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
  have h := Nat.mul_lt_mul_of_lt_of_lt (bound x) (bound y)
  apply BitVec.toNat_inj.mp
  rw [BitVec.toNat_and, show (65535 : BitVec 32).toNat = 2^16-1 by rfl, Nat.and_two_pow_sub_one_eq_mod]
  simp [integerMulLane, Nat.shiftRight_eq_div_pow, show x.toNat % 18446744073709551616 = x.toNat by omega,
    show y.toNat % 18446744073709551616 = y.toNat by omega] at *
  omega

private theorem signedHigh (x y : BitVec 32) :
    ((integerMulLane 24 true true false x y <<< 16).sshiftRight 16) =
    integerMulLane 24 true true false x y := by
  have bound (a : BitVec 32) : -8388608 ≤ (Wide.extendInteger 24 true a).toInt ∧
      (Wide.extendInteger 24 true a).toInt ≤ 8388608 := by
    let v := (a &&& 0xffffff#32).setWidth 64 ^^^ 0x800000#64
    have hv : v.toNat < 2^24 := by
      simp only [v, BitVec.toNat_xor, BitVec.toNat_setWidth, BitVec.toNat_and]
      exact Nat.xor_lt_two_pow (Nat.lt_of_le_of_lt (Nat.mod_le _ _)
        (Nat.lt_of_le_of_lt Nat.and_le_right (by decide))) (by decide)
    change -8388608 ≤ (v - 8388608#64).toInt ∧ (v - 8388608#64).toInt ≤ 8388608
    rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_sub]
    simp
    split <;> omega
  let a := (Wide.extendInteger 24 true x).toInt
  let b := (Wide.extendInteger 24 true y).toInt
  have ⟨ha,ha'⟩ := bound x
  have ⟨hb,hb'⟩ := bound y
  have prod : -2^46 ≤ a * b ∧ a * b ≤ 2^46 := by
    by_cases h : 0 ≤ a
    · have := Int.mul_le_mul_of_nonneg_left hb h
      have := Int.mul_le_mul_of_nonneg_left hb' h
      unfold a b at *
      omega
    · have := Int.mul_le_mul_of_nonpos_left (show a ≤ 0 by omega) hb
      have := Int.mul_le_mul_of_nonpos_left (show a ≤ 0 by omega) hb'
      unfold a b at *
      omega
  let p := Wide.extendInteger 24 true x * Wide.extendInteger 24 true y
  have hp : p.toInt = a * b := by
    rw [show p.toInt = (a*b).bmod (2^64) from BitVec.toInt_mul _ _]
    exact Int.bmod_eq_of_le (by omega) (by omega)
  rw [BitVec.toInt_eq_toNat_cond] at hp
  change ((p.extractLsb' 32 32 <<< 16).sshiftRight 16) = p.extractLsb' 32 32
  apply BitVec.toInt_inj.mp
  rw [BitVec.toInt_sshiftRight, Int.shiftRight_eq_div_pow, BitVec.toInt_eq_toNat_cond, BitVec.toInt_eq_toNat_cond]
  simp [Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
  split at hp <;> split <;> split <;> omega

private theorem smallProduct (a b : BitVec 64) (hp : a.toNat * b.toNat < 2^32) :
    ((a * b).extractLsb' 32 32 &&& 1#32) = 0 := by
  have bound : (a * b).toNat < 2^32 := by
    rw [BitVec.toNat_mul]
    exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) hp
  have high : (a * b).extractLsb' 32 32 = 0 := by
    apply BitVec.toNat_inj.mp
    generalize (a * _) = p at bound ⊢
    change (p.toNat >>> 32) % 2^32 = 0
    rw [Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt bound]
  simp [high]

private theorem unsignedSmall (v0 : BitVec 32) :
    (integerMulLane 24 false true false v0 255 &&& 1#32) = 0 := by
  apply smallProduct ((v0 &&& 0xffffff#32).setWidth 64) 255#64
  rw [BitVec.toNat_setWidth, BitVec.toNat_and, show (255#64).toNat = 255 by rfl]
  have h : v0.toNat &&& (0xffffff#32).toNat < 2^24 :=
    Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
  omega

private theorem signedSmall (v0 : BitVec 32) :
    (integerMulLane 24 true true false (v0 &&& 0x7fffff) 511 &&& 1#32) = 0 := by
  let a := Wide.extendInteger 24 true (v0 &&& 0x7fffff)
  have ha : a.toNat < 2^23 := by
    let x := ((v0 &&& 0x7fffff#32) &&& 0xffffff#32).setWidth 64
    have hx : x.toNat < 2^23 := by
      simp only [x, BitVec.toNat_setWidth, BitVec.toNat_and]
      exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) (Nat.lt_of_le_of_lt Nat.and_le_left
        (Nat.lt_of_le_of_lt Nat.and_le_right (by decide)))
    change ((x ^^^ 8388608#64) - 8388608#64).toNat < 2^23
    rw [BitVec.toNat_sub, BitVec.toNat_xor, show (8388608#64).toNat = 2^23 by rfl, flipTop _ _ (by omega), ite_eq_left hx]
    omega
  change ((a * 511#64).extractLsb' 32 32 &&& 1#32) = 0
  apply smallProduct
  rw [show (511#64).toNat = 511 by rfl]
  omega

private theorem sbfeMask (x : BitVec 32) :
    bitfieldLane .extractSigned (x &&& (128 ^^^ 0xffffffff)) 4 4 &&& 240 = 0 := by
  have field (y : BitVec 32) (s : Bool) :
      (y &&& 268435447#32 ^^^ (-(BitVec.ofBool s).setWidth 32) >>> 4 ^^^
        -(BitVec.ofBool s).setWidth 32) &&& 15#32 = y &&& 7#32 := by
    have bits : ∀ (i : Fin 32) (b s : Bool),
        ((b && (268435447#32)[i.val]) !=
          (((-(BitVec.ofBool s).setWidth 32) >>> 4)[i.val] !=
           (-(BitVec.ofBool s).setWidth 32)[i.val]) && (15#32)[i.val]) =
          (b && (7#32)[i.val]) := by decide +kernel
    ext i hi
    simp only [BitVec.getElem_and, BitVec.getElem_xor, Bool.xor_assoc]
    exact bits ⟨i, hi⟩ y[i] s
  have finish : ∀ a : BitVec 3, ((0#29 ++ a) ^^^ 8#32) - 8#32 &&& 240#32 = 0 := by decide +kernel
  simp [bitfieldLane,BitVec.ushiftRight_and_distrib,BitVec.ushiftRight_xor_distrib]
  rw [BitVec.and_one_eq_setWidth_ofBool_getLsbD, field]
  have mask : ((x >>> 4) &&& 7#32) = 0#29 ++ (x >>> 4).setWidth 3 :=
    BitVec.and_setWidth_allOnes 29 3 (x >>> 4)
  rw [mask]
  exact finish _

private theorem joinWords (x : BitVec 64) :
    x.extractLsb' 32 32 ++ x.setWidth 32 = x := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [BitVec.getLsbD_append, BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb']
  grind

private theorem arithmetic64 (n : BitVec 32) (x : BitVec 64) :
    shiftLane64 .arithmeticRight n x = x.sshiftRight (n &&& 63).toNat := by
  have small : (n &&& (63 : BitVec 32)).toNat < 2^64 := by omega
  have sign : (x >>> 63 != 0) = x.msb := by
    apply Bool.eq_iff_iff.mpr
    simp [bne_iff_ne, Ne, BitVec.msb_eq_decide, ← BitVec.toNat_inj, Nat.shiftRight_eq_div_pow]
  simp only [shiftLane64, sign]
  simp only [BitVec.ushiftRight_eq', BitVec.toNat_setWidth, Nat.mod_eq_of_lt small]
  cases h : x.msb
  · simp [BitVec.sshiftRight_eq_of_msb_false h]
  · simp only [ite_true, show (0xffffffffffffffff : BitVec 64) = BitVec.allOnes 64 by rfl, BitVec.xor_allOnes, BitVec.sshiftRight_eq_of_msb_true h]

private theorem arithmetic32 (x : BitVec 32) :
    shiftLane32 .arithmeticRight 31 x = x.sshiftRight 31 := by
  have sign : (x >>> 31 != 0) = x.msb := by
    apply Bool.eq_iff_iff.mpr
    simp [bne_iff_ne, Ne, BitVec.msb_eq_decide, ← BitVec.toNat_inj, Nat.shiftRight_eq_div_pow]
  simp only [shiftLane32, sign]
  cases h : x.msb
  · simp [BitVec.sshiftRight_eq_of_msb_false h]
  · simp only [ite_true, show (0xffffffff : BitVec 32) = BitVec.allOnes 32 by rfl, BitVec.xor_allOnes, BitVec.sshiftRight_eq_of_msb_true h]
    rfl

private theorem eightSigned (x : BitVec 32) :
    bitfieldLane .extractSigned x 0 8 = (x.setWidth 8).signExtend 32 := by
  have mask : x &&& 255#32 = 0#24 ++ x.setWidth 8 :=
    BitVec.and_setWidth_allOnes 24 8 x
  have ext : ∀ y : BitVec 8, ((0#24 ++ y) ^^^ 128#32) - 128#32 = y.signExtend 32 :=
    by decide +kernel
  simp [bitfieldLane, BitVec.xor_assoc, mask, ext]

private theorem eightUnsigned (x : BitVec 32) :
    bitfieldLane .extractUnsigned x 0 8 = (x.setWidth 8).setWidth 32 := by
  have mask : x &&& 255#32 = 0#24 ++ x.setWidth 8 :=
    BitVec.and_setWidth_allOnes 24 8 x
  simp [bitfieldLane, mask]
  ext i hi
  simp
  grind

private theorem oneSigned (x : BitVec 32) :
    bitfieldLane .extractSigned x 0 1 = (x.setWidth 1).signExtend 32 := by
  simp [bitfieldLane,BitVec.xor_assoc]
  rw [BitVec.and_one_eq_setWidth_ofBool_getLsbD]
  have h : x.setWidth 1 = BitVec.ofBool (x.getLsbD 0) := by
    ext i hi
    have : i = 0 := by omega
    subst i
    simp
  rw [h]
  cases x.getLsbD 0 <;> decide +kernel

private theorem mod64 (x : Nat) : x &&& 63 = x % 64 :=
  Nat.and_two_pow_sub_one_eq_mod x 6

private theorem leadingShift (w : BitVec 32) (x : BitVec 64) :
    shiftLane64 .left (0xffffffff + (64 - w)) (shiftLane64 .left 1 x) =
      x <<< (64 - (w &&& 63).toNat) := by
  have h : 1 + ((0xffffffff + (64 - w)) &&& (63 : BitVec 32)).toNat = 64 - (w &&& (63 : BitVec 32)).toNat := by
    simp [mod64]
    omega
  have small : ((0xffffffff + (64 - w)) &&& (63 : BitVec 32)).toNat < 2^64 := by omega
  simp only [shiftLane64, BitVec.shiftLeft_eq', BitVec.toNat_setWidth]
  rw [Nat.mod_eq_of_lt small, ← BitVec.shiftLeft_add, ← h]
  rfl

private theorem finalCount (w : BitVec 32) :
    ((64 - w) &&& (63 : BitVec 32)).toNat = if (w &&& (63 : BitVec 32)) = 0 then 0 else 64 - (w &&& (63 : BitVec 32)).toNat := by
  simp [← BitVec.toNat_inj, mod64]
  split <;> omega

private theorem logical64 (n : BitVec 32) (x : BitVec 64) :
    shiftLane64 .logicalRight n x = x >>> (n &&& 63).toNat := by
  have small : (n &&& (63 : BitVec 32)).toNat < 2^64 := by omega
  simp only [shiftLane64, BitVec.ushiftRight_eq', BitVec.toNat_setWidth, Nat.mod_eq_of_lt small]

private theorem oneUnsigned (x : BitVec 32) :
    bitfieldLane .extractUnsigned x 0 1 = (x.setWidth 1).setWidth 32 := by
  simp [bitfieldLane, BitVec.and_one_eq_setWidth_ofBool_getLsbD]
  ext i hi
  simp
  grind
"""


def require(ok, reason):
    if not ok:
        raise ValueError(reason)


def api(route):
    url = "https://api.github.com/repos/llvm/llvm-project/" + route
    with urllib.request.urlopen(url, timeout=60) as response:
        return json.load(response)


def inputs(args):
    base, head = args.base, args.head
    if args.pr:
        pr = api(f"pulls/{args.pr}")
        base, head = pr["base"]["sha"], pr["head"]["sha"]
    require(
        all(re.fullmatch("[a-f0-9]{40}", x or "") for x in (base, head)),
        "provide --pr NUMBER or --base SHA --head SHA (40 digits)",
    )
    comparison = api(f"compare/{base}...{head}")
    files = comparison["files"]
    require(len(files) < 300, "GitHub comparison may be truncated")
    base = comparison["merge_base_commit"]["sha"]
    print("Base", base, "Head", head, flush=True)
    return base, head, files


def fetch(sha, path):
    url = f"https://raw.githubusercontent.com/llvm/llvm-project/{sha}/{quote(path)}"
    with urllib.request.urlopen(url, timeout=60) as response:
        return response.read().decode()


def parse(text):
    runs, blocks = {}, {}
    for i, line in enumerate(text.splitlines(), 1):
        if not re.match(r"^\s*;\s*RUN:", line):
            continue
        cmd, sep, fc = line.partition("|")
        require(
            sep and fc.strip().startswith("FileCheck ") and "llc " in cmd,
            f"unsupported RUN line {i}",
        )
        prefixes = re.findall(r"--?check-prefix(?:es)?=([\w,-]+)", fc)
        require(prefixes or "prefix" not in fc, "unsupported FileCheck prefixes")
        runs[i] = (cmd, set(",".join(prefixes or ["CHECK"]).split(",")))
    for match in re.finditer(r"^define [^\n]*?@([\w.$-]+)\(.*?^}", text, re.M | re.S):
        # Some hand-written checks immediately precede the definition.
        start = text.rfind("\n\n", 0, match.start())
        pre = text[start + 2 if start >= 0 else 0 : match.start()]
        block = (pre if "-LABEL:" in pre and "}" not in pre else "") + match[0]
        for label in re.findall(r"^\s*;\s*[\w-]+-LABEL:[ \t]*(.*)$", block, re.M):
            require(
                label.strip().removeprefix("{{^}}").removesuffix("{{.*$}}")
                in (match[1] + ":", "@" + match[1]),
                "unmatched function label for " + match[1],
            )
        blocks[match[1]] = block
    require(runs and blocks, "no usable RUN lines or functions")
    require(
        len(blocks) == len(re.findall(r"^\s*define\s", text, re.M)), "unparsed function"
    )
    require(
        text.count("-LABEL:") == sum(b.count("-LABEL:") for b in blocks.values()),
        "unmatched FileCheck label",
    )
    for prefix in sorted(set().union(*(ps for _, ps in runs.values()))):
        # Ignore dummy checks generated solely to consume unused prefixes.
        dummy = re.escape("{{.*}}")
        pattern = rf"^\s*;\s*{re.escape(prefix)}(?:-[A-Z0-9-]+)?:(?![ \t]*{dummy}\s*$)"
        count = len(re.findall(pattern, text, re.M))
        require(
            count == sum(len(re.findall(pattern, b, re.M)) for b in blocks.values()),
            "checks outside recognized functions",
        )
        require(
            not re.search(
                rf"^\s*;\s*{re.escape(prefix)}-(?:DAG|SAME|EMPTY|COUNT-\d+):",
                text,
                re.M,
            ),
            "unsupported FileCheck directive",
        )
    return runs, blocks


def checks(block, prefixes):
    result = []
    for line in block.splitlines():
        m = re.fullmatch(r"\s*;\s*([\w-]+):\s*(.*)", line)
        if not m:
            continue
        key, value = m.groups()
        if key.endswith("-LABEL") or key.endswith("-NOT"):
            continue
        if key.removesuffix("-NEXT") not in prefixes:
            continue
        value = value.split(";")[0].strip()
        if value and not value.startswith("s_delay_alu "):
            result.append(value)
    return result


def value(token):
    if re.fullmatch(REG, token):
        return token
    require(
        re.fullmatch(r"-?(?:0x[\da-fA-F]+|[0-9]+)", token),
        "unsupported operand " + token,
    )
    n = int(token, 0)
    require(-(1 << 31) <= n < 1 << 32, "immediate outside i32")
    return hex(n % (1 << 32))


def expression(lines):
    # Reject disconnected edits even if the last output happens to agree.
    needed = {lines[-1].partition(" ")[2].split(",")[0]}
    for line in reversed(lines):
        operands = line.partition(" ")[2].partition(" bitop3:")[0]
        dst, *src = operands.split(", ")
        require(dst in needed, "multiple independent results")
        needed.discard(dst)
        needed.update(src)
    regs = execute(lines)
    dst = lines[-1].partition(" ")[2].split(",")[0]
    require(dst in regs, "expected single output word")
    return dst, regs[dst]


def execute(lines):
    regs = {}
    for line in lines:
        if " :: " in line:
            # VOPD halves both read the original register file.
            updates = {}
            for half in line.split(" :: "):
                match = re.fullmatch(r"v_dual_(mov|and)_b32 (v\d+), (.+)", half)
                require(match and match[2] not in updates, "unsupported dual operation")
                single = f"v_{match[1]}_b32_e32 {match[2]}, {match[3]}"
                updates.update(instruction(single, regs))
            require(len(updates) == 2, "expected two dual operations")
            regs.update(updates)
        else:
            regs.update(instruction(line, regs))
    return regs


def words(token):
    m = re.fullmatch(r"([sv])\[(\d+):(\d+)\]", token)
    require(m and int(m[3]) == int(m[2]) + 1, "expected register pair")
    return m[1] + m[2], m[1] + m[3]


def operand(src, regs):
    if "[" in src:
        lo, hi = words(src)
        return f"(({regs.get(hi, hi)} : BitVec 32) ++ ({regs.get(lo, lo)} : BitVec 32))"
    return regs.get(src, value(src))


def instruction(line, regs):
    op, _, rest = line.partition(" ")
    args, sep, table = rest.partition(" bitop3:")
    dst, *src = args.split(", ")
    wide = "[" in dst
    require(
        op.startswith(dst[:1] + "_") and (wide or re.fullmatch(r"[sv]\d+", dst)),
        "unsupported destination in " + line,
    )
    require(wide == bool(re.search(r"_[biu]64$", op)), "destination width mismatch")
    if op in ("s_bfe_i64", "s_bfe_u64"):
        require(len(src) == 2 and "[" in src[0], "expected i64 BFE register source")
    if op in ("v_add_i32_e32", "v_sub_i32_e32"):
        require(src.pop(0) == "vcc" if src else False, "expected VCC output")
    xs = [operand(s, regs) for s in src]
    require(bool(sep) == (op == "v_bitop3_b32"), "invalid BITOP3 operand")
    shift = re.fullmatch(r"([sv])_(lshl|lshr|ashr)(rev)?_[bi](32|64)(?:_e32|_e64)?", op)
    binary = re.fullmatch(r"(?:v_(and|or|xor)_b32_e(?:32|64)|s_(and|or|xor)_b32)", op)
    if shift:
        a, n = reversed(xs) if shift[3] else xs
        if shift[1] == "s":
            expr = f"({shift[2]} {a} {n}).1"
        else:
            kind = {"lshl": "left", "lshr": "logicalRight", "ashr": "arithmeticRight"}[
                shift[2]
            ]
            expr = f"shiftLane{shift[4]} .{kind} {n} {a}"
    elif op in ("s_and_b64", "s_or_b64"):
        a, b = xs
        require(
            all("[" in x or re.fullmatch(r"[0-9]+", x) for x in src),
            "unsupported wide operand",
        )
        symbol = "&&&" if op == "s_and_b64" else "|||"
        expr = f"({a} : BitVec 64) {symbol} ({b} : BitVec 64)"
    elif op == "s_bitset1_b32":
        (n,) = xs
        expr = f"bitset1 {regs.get(dst,dst)} {n}"
    elif op == "s_sext_i32_i16":
        (a,) = xs
        expr = f"sextI32I16 {a}"
    elif op in ("v_mul_hi_i32_i24_e32", "v_mul_hi_u32_u24_e32"):
        a, b = xs
        signed = "true" if "_i24_" in op else "false"
        expr = f"integerMulLane 24 {signed} true false {a} {b}"
    elif op == "s_movk_i32":
        (n,) = src
        require(re.fullmatch(r"0x[0-9a-f]{1,4}", n), "unsupported movk")
        expr = hex((int(n, 16) ^ 32768) - 32768 & 0xFFFFFFFF)
    elif re.fullmatch(r"v_(add|sub)_(?:nc_)?[iu]32_e(?:32|64)", op):
        a, b = xs
        expr = f"{a} {'+' if '_add_' in op else '-'} {b}"
    elif binary:
        a, b = xs
        token = {"and": "&&&", "or": "|||", "xor": "^^^"}[binary[1] or binary[2]]
        expr = f"{a} {token} {b}"
    elif op in ("v_mov_b32_e32", "s_mov_b32", "v_not_b32_e32"):
        (a,) = xs
        expr = "~~~" + a if "not" in op else a
    elif op in ("s_bfe_i32", "s_bfe_u32", "s_bfe_i64", "s_bfe_u64"):
        a, b = xs
        expr = f"({'bfeI' if '_i' in op else 'bfeU'} {a} {b}).1"
    elif op in (
        "v_bfe_i32",
        "v_bfe_u32",
        "v_bfi_b32",
        "v_alignbit_b32",
        "v_bitop3_b32",
        "v_and_or_b32",
        "v_or3_b32",
        "v_xor3_b32",
    ):
        a, b, c = xs
        if op == "v_bitop3_b32":
            t = int(table, 0)
            require(0 <= t < 256, "invalid truth table")
            expr = f"truthTable {a} {b} {c} {hex(t)}"
        elif op == "v_and_or_b32":
            expr = f"({a} &&& {b}) ||| {c}"
        elif op in ("v_or3_b32", "v_xor3_b32"):
            expr = (" ||| " if op == "v_or3_b32" else " ^^^ ").join(xs)
        else:
            field = {
                "v_bfe_i32": "extractSigned",
                "v_bfe_u32": "extractUnsigned",
                "v_bfi_b32": "insert",
                "v_alignbit_b32": "alignBit",
            }[op]
            expr = f"bitfieldLane .{field} {a} {b} {c}"
    else:
        raise ValueError("unsupported opcode " + op)
    require(len(expr) < 4096, "expression too large")
    if wide:
        lo, hi = words(dst)
        return {lo: f"(({expr}).setWidth 32)", hi: f"(({expr}).extractLsb' 32 32)"}
    return {dst: f"({expr})"}


def merge_word(a, b):
    # Handle a loop-invariant NOT folded into a CAS update inside the loop.
    original = a
    note = ""

    def load_dst(lines):
        (reg,) = [
            s.split()[1].rstrip(",") for s in lines if s.startswith("ds_load_b32 ")
        ]
        require(re.fullmatch(r"v\d+", reg), "unsupported load destination")
        return reg

    left, right = load_dst(a), load_dst(b)
    if left != right:
        swap = {left: right, right: left}
        a = [re.sub(r"\bv\d+\b", lambda m: swap.get(m[0], m[0]), s) for s in a]
        note = f" (base {left}/{right} swapped)"
    (merge,) = [s for s in b if s.startswith("v_bitop3_b32 ")]
    match = re.fullmatch(
        r"v_bitop3_b32 (v\d+), (v\d+), (v\d+), (v\d+) bitop3:(\w+)", merge
    )
    require(match, "unsupported merge")
    d, x, y, mask, _ = match.groups()
    neg = f"v_not_b32_e32 {mask}, {mask}"
    old = f"v_and_or_b32 {d}, {x}, {mask}, {y}"
    require(
        d == y
        and len({x, y, mask}) == 3
        and a.count(neg) == a.count(old) == 1
        and [s for s in a[a.index(neg) + 1 :] if re.search(rf"\b{mask}\b", s)] == [old]
        and [merge if s == old else s for s in a if s != neg] == b
        and any(
            re.fullmatch(rf"ds_cmpstore_rtn_b32 {d}, v\d+, {d}, {x}", s)
            for s in b[b.index(merge) + 1 :]
        ),
        "unmatched CAS update",
    )
    before = [original[a.index(neg)], "...", original[a.index(old)]]

    # Rename the three independent inputs consistently to share the lemma.
    def normalize(lines):
        return re.sub(
            REG, lambda m: {x: "v0", y: "v1", mask: "v2"}[m[0]], expression(lines)[1]
        )

    return before, [merge], d + note, (32, normalize([neg, old]), normalize([merge]))


def mode_change(prefix, a, b):
    # Only model the two FP16/64 rounding bits. Entry RNE is a premise,
    # not inferred from the caller. Other fields cannot supply these bits.
    def rounding(lines):
        value = "0#2"
        for line in lines:
            if line.startswith(
                (
                    "v_",
                    "s_wait",
                    "s_load_",
                    "s_mov",
                    "ds_load_",
                    "buffer_load_",
                    "global_prefetch_",
                    "s_or_",
                    "s_cselect_",
                    "s_lshr_",
                    "s_bcnt1_",
                )
            ):
                continue
            m = re.fullmatch(
                r"s_setreg_imm32_b32 hwreg\(HW_REG_(?:WAVE_)?MODE, (\d+), (\d+)\), (\d+)",
                line,
            )
            require(m, "untracked MODE state")
            start, width, bits = map(int, m.groups())
            require(
                0 < width <= 32 - start and bits < 1 << width, "unsupported MODE write"
            )
            mask = ((1 << width) - 1) << start
            if mask & 12:
                require(mask & ~12 == 0, "overlapping MODE fields")
                value = f"(({value} &&& {3 ^ (mask >> 2)}) ||| {bits << (start-2)})"
        return value

    require(
        len(a) == 1
        and len(b) <= 1
        and all(
            re.fullmatch(
                r"s_setreg_imm32_b32 hwreg\(HW_REG_(?:WAVE_)?MODE, 2, [12]\), [0-3]", x
            )
            for x in a + b
        ),
        "expected one rounding mode change",
    )
    return (
        prefix + a,
        prefix + b,
        "MODE[3:2] given entry RNE",
        (2, rounding(prefix + a), rounding(prefix + b)),
    )


def scalar_mask(text):
    require(
        not re.search(r"\bs\[(?!\d+:\d+\])|\{\{|\[\[", text), "unresolved SGPR operand"
    )
    mask = 0
    for reg in re.findall(r"\bs(?:\d+|\[\d+:\d+\])", text):
        indices = list(map(int, re.findall(r"\d+", reg)))
        lo, hi = indices[0], indices[-1]
        require(lo <= hi < 128, "unsupported scalar register")
        mask |= ((1 << (hi - lo + 1)) - 1) << lo
    return mask


def exec_save(save, tail):
    # Follow paths until the saved words are overwritten or the wave
    # terminates. Only explicit SGPR operands of the listed ops are modeled.
    saved = scalar_mask(save)
    require(
        bin(saved).count("1") == (2 if "b64" in save else 1), "invalid EXEC save width"
    )
    require(saved and tail and tail[-1] == "s_endpgm", "unterminated EXEC slice")
    reads = 0
    for line in tail:
        if line.startswith("s_cbranch_execz "):
            require(
                line.removeprefix("s_cbranch_execz ") + ":" == tail[-2],
                "untracked EXEC branch",
            )
            continue
        if line == "s_endpgm" or (line.endswith(":") and line == tail[-2]):
            continue
        op, _, args = line.partition(" ")
        if op in (
            "s_load_b32",
            "s_load_b64",
            "s_load_dwordx2",
            "s_movk_i32",
            "s_mov_b32",
            "s_mov_b64",
        ):
            dst, sep, src = args.partition(", ")
            require(sep, "unsupported SGPR write")
            require(
                re.fullmatch(r"s(?:\d+|\[\d+:\d+\])", dst), "untracked SGPR destination"
            )
            reads |= scalar_mask(src)
            if scalar_mask(dst) & saved == saved:
                break
        else:
            require(
                op.startswith(
                    (
                        "v_cmpx_",
                        "v_mbcnt_",
                        "v_cvt_",
                        "v_mul_",
                        "v_readfirstlane_",
                        "v_mov_",
                        "v_dual_mov_",
                        "s_wait",
                        "s_clause",
                        "s_setreg_",
                        "ds_read_",
                        "exp",
                    )
                ),
                "unsupported operation before EXEC overwrite",
            )
            reads |= scalar_mask(args)
    require(not (saved & reads), "saved EXEC may be live")
    lhs = f"((s0 &&& ~~~{hex(saved)}) ||| (s1 &&& {hex(saved)})) &&& {hex(reads)}"
    return (
        [save] + tail,
        tail,
        "explicit SGPR reads before overwrite",
        (128, lhs, f"s0 &&& {hex(reads)}"),
    )


def contracted_fma(ir, ops):
    # Check the exact sum before the common rounding step. Assume normal
    # inputs after modifiers so DX9 flushing and zero overrides do not fire.
    m = re.fullmatch(
        r"define float @\w+\(float (%\w+), float (%\w+), float (%\w+)\)(?: #\d+)? \{ "
        r"(%\w+) = call contract float @llvm\.amdgcn\.fmul\.legacy\(float \1, float \2\) "
        r"(?:(%\w+) = call float @llvm\.fabs\.f32\(float \4\) )?"
        r"(%\w+) = (fadd|fsub) contract( nsz)? float (%\w+), (%\w+) ret float \6 \}",
        " ".join(ir),
    )
    require(m, "expected contract on both legacy multiply and sum")
    product = "(v0.mul v1)" + (".abs" if m[5] else "")
    inputs = {m[5] or m[4]: product, m[3]: "v2"}
    require({m[9], m[10]} == inputs.keys(), "untracked FMA inputs")
    op = "add" if m[7] == "fadd" else "sub"
    ref = f"Exact.{op} .nearestEven {inputs[m[9]]} {inputs[m[10]]}"
    require(
        ops and ops[-1] in ("s_setpc_b64 s[30:31]", "s_set_pc_i64 s[30:31]"),
        "unsupported FMA exit",
    )
    (line,) = [s for s in ops[:-1] if not s.startswith("s_wait")]
    inst = re.fullmatch(r"v_fma_(?:legacy|dx9_zero)_f32 v0, (\S+), (\S+), (\S+)", line)
    require(inst, "expected legacy FMA")

    def source(token):
        arg = re.fullmatch(r"(-?)(\|?)(v[012])\2", token)
        require(arg, "unsupported FMA modifier")
        return arg[3] + (".abs" if arg[2] else "") + (".negate" if arg[1] else "")

    actual = "Exact.fma .nearestEven " + " ".join(map(source, inst.groups()))
    return ir, ops, "contracted sum for normal inputs", ("Exact", ref, actual)


def packed_bfloat(ir, ops):
    m = re.fullmatch(
        r"define <(4|8|16) x (bfloat|i16)> @\w+\(<\1 x float> (%\w+)\) \{ "
        r"(%\w+) = fptrunc <\1 x float> \3 to <\1 x bfloat> "
        r"(?:(%\w+) = bitcast <\1 x bfloat> \4 to <\1 x i16> )?"
        r"ret <\1 x \2> (%\w+) \}",
        " ".join(ir),
    )
    require(
        m and (m[2] == "i16") == bool(m[5]) and m[6] == (m[5] or m[4]),
        "unsupported BF16 return",
    )
    n = int(m[1])
    regs = {f"v{i}": f"v{i}" for i in range(n)}
    words = {}
    require(
        ops and ops[-1] in ("s_setpc_b64 s[30:31]", "s_set_pc_i64 s[30:31]"),
        "unsupported BF16 exit",
    )
    for line in ops[:-1]:
        if line.startswith("s_wait"):
            continue
        inst = re.fullmatch(r"v_cvt_pk_bf16_f32 (v\d+), (v\d+), (v\d+)", line)
        require(
            inst and inst[2] in regs and inst[3] in regs and inst[1] not in words,
            "unsupported packed BF16 data flow",
        )
        x, y = regs[inst[2]], regs[inst[3]]
        words[inst[1]] = f"((bf {x}).setWidth 32) ||| ((bf {y}).setWidth 32 <<< 16)"
        regs.pop(inst[1], None)
    outputs = [f"v{i}" for i in range(n // 2)]
    require(set(words) == set(outputs), "missing packed BF16 output")
    ref = tuple(f"(bf v{i+1}) ++ (bf v{i})" for i in range(0, n, 2))
    return ir, ops, "packed BF16 RNE", (32, ref, tuple(words[r] for r in outputs))


def pack_load(prefix, a, suffix):
    require(len(a) == 2 and len(suffix) >= 2, "expected masked pack")
    mask = re.fullmatch(r"v_and_b32_e32 (v\d+), 0xffff, \1", a[1])
    pack = re.fullmatch(r"v_lshl_or_b32 (v\d+), (v\d+), 16, (v\d+)", suffix[-2])
    require(
        mask
        and pack
        and pack[3] == mask[1]
        and pack[2] != pack[3]
        and suffix[-1] == "s_waitcnt vmcnt(0)",
        "unsupported pack operands",
    )
    # Follow the two completed loads, rejecting intervening clobbers.
    ops = prefix[-2:]
    if prefix and prefix[-1].startswith(("v_lshlrev_b32_e32 ", "v_pk_max_f16 ")):
        require(
            not re.search(rf"\b(?:{pack[2]}|{pack[3]})\b|::|v\[", prefix[-1]),
            "intervening load use",
        )
        ops = prefix[-3:]
    require(
        len(ops) >= 2
        and all(
            re.fullmatch(
                rf"buffer_load_u16 {reg}, v\d+, s\[\d+:\d+\], 0 offen(?: offset:\d+)?",
                line,
            )
            for reg, line in zip((pack[3], pack[2]), ops)
        ),
        "expected ordered U16 load pair",
    )
    tail = suffix[-2:][::-1]
    lo = "((v0.setWidth 16).setWidth 32)"
    return (
        ops + a + tail,
        ops + tail,
        pack[1],
        (32, f"(v1 <<< 16) ||| ({lo} &&& 65535#32)", f"(v1 <<< 16) ||| {lo}"),
    )


def d16_load(a, b, suffix):
    init = re.fullmatch(r"v_mov_b32_e32 (v\d+), 0", a[0])
    copy = re.fullmatch(r"v_mov_b32_e32 (v\d+), (v\d+)", a[3])
    require(
        init and copy and init[1] == copy[2] and copy[1] != copy[2],
        "expected zero initialization and copy",
    )
    dst, tmp = copy.groups()
    op, sep, args = a[1].partition(f" {tmp}, ")
    new = {
        "global_load_short_d16": "global_load_ushort",
        "global_load_d16_b16": "global_load_u16",
        "ds_read_u16_d16": "ds_read_u16",
    }.get(op)
    waits = (
        ("s_waitcnt lgkmcnt(0)",)
        if op.startswith("ds_")
        else ("s_waitcnt vmcnt(0)", "s_wait_loadcnt 0x0")
    )
    address = r"v\d+" if op.startswith("ds_") else r"v\d+, s\[\d+:\d+\]"
    require(
        new
        and sep
        and re.fullmatch(address + r"(?: offset:-?\d+)?", args)
        and not re.search(rf"\b{tmp}\b", args)
        and a[2] in waits
        and b == [f"{new} {dst}, {args}", a[2]]
        and not re.search(rf"\b{tmp}\b|v\[", " ".join(suffix)),
        "unmatched D16 load, wait or temporary",
    )
    # The common input is the low half of v0. D16 preserves the initialized high half.
    return a, b, dst, (32, "0#16 ++ (v0.setWidth 16)", "(v0.setWidth 16).setWidth 32")


def changed(a, b):
    return compare_slices(a, b)[1]


def compare_slices(a, b):
    if any(s.startswith("ds_cmpstore_") for s in b) and any(
        s.startswith("v_bitop3_b32 ") for s in b
    ):
        return "changed", merge_word(a, b)
    a, b = list(a), list(b)
    prefix = []
    while a and b and a[0] == b[0]:
        prefix.append(a[0])
        a, b = a[1:], b[1:]
    suffix = []
    while a and b and a[-1] == b[-1]:
        suffix.append(a.pop())
        b.pop()
    if len(a) == len(b) == 1:
        field = re.fullmatch(r"s_bfe_u32 (s\d+), (s\d+), 0x10000", a[0])
        if field and b[0] == f"s_and_b32 {field[1]}, {field[2]}, 1":
            x = field[2]
            return "field", (
                a,
                b,
                field[1] + " and SCC",
                (
                    32,
                    tuple(f"(bfeU {x} 0x10000).{i}" for i in (1, 2)),
                    tuple(f"(andB {x} 1).{i}" for i in (1, 2)),
                ),
            )
    if a and a[0] == "s_waitcnt vmcnt(1)" and not b:
        return "load", pack_load(prefix, a, suffix)
    if len(a) == 4 and len(b) == 2 and "_d16" in a[1]:
        return "load", d16_load(a, b, suffix)
    if a and a[0].startswith("s_setreg_imm32_b32 "):
        return "mode", mode_change(prefix, a, b)
    if (
        len(a) == 1
        and not b
        and re.fullmatch(r"s_mov_(?:b32 s\d+, exec_lo|b64 s\[\d+:\d+\], exec)", a[0])
    ):
        return "liveness", exec_save(a[0], suffix[::-1])
    require(a and b, "one-sided change")
    # Follow a shared combining instruction to the first comparable word.
    if suffix and suffix[-1].startswith(("v_or3_b32 ", "s_bfe_i32 ", "s_bfe_u32 ")):
        op, operands = suffix[-1].split(" ", 1)
        dst, *src = operands.split(", ")
        if (
            (op == "v_or3_b32" or a[-1].startswith("s_or_b32 "))
            and dst in src
            and all(line[-1].partition(" ")[2].split(",")[0] == dst for line in (a, b))
        ):
            a.append(suffix[-1])
            b.append(suffix.pop())
    out, lhs = expression(a)
    other, rhs = expression(b)
    require(out == other, "destination mismatch")
    scratch = {s.split()[1].rstrip(",") for s in a + b} - {out}
    require(
        not scratch or not re.search(r"[sv]\[\d+:\d+\]", " ".join(suffix)),
        "possible scratch register range use",
    )
    require(
        not scratch.intersection(re.findall(REG, " ".join(suffix))),
        "additional register use after slice",
    )
    return "changed", (a, b, out, (32, lhs, rhs))


def arithmetic(lines):
    return [s for s in lines if not s.startswith(("s_waitcnt ", "s_setpc_b64 "))]


def outputs(lines, bank, count):
    regs = execute(lines)
    dst = tuple(f"{bank}{i}" for i in range(count))
    require(all(r in regs for r in dst), "missing output register")
    return tuple(regs[r] for r in dst)


def bfe(sign, bits, data, offset, width, scalar):
    # The intrinsic masks both counts. Scalar BFE itself clips the field,
    # so the construction of the packed descriptor matters.
    if scalar:
        mask = bits - 1
        field = f"(({offset} &&& {mask}) ||| (({width} &&& {mask}) <<< 16))"
        return (f"((bfe{'I' if sign=='s' else 'U'} {data} {field}).1)",)
    if bits == 32:
        field = "extractSigned" if sign == "s" else "extractUnsigned"
        return (f"(bitfieldLane .{field} {data} {offset} {width})",)
    direction = "arithmeticRight" if sign == "s" else "logicalRight"
    shifted = f"(shiftLane64 .{direction} {offset} {data})"
    if width.startswith("0x"):
        n = int(width, 0) % 64
        if n == 0:
            return ("0", "0")
        ext = "signExtend" if sign == "s" else "setWidth"
        ref = f"(({shifted}.setWidth {n}).{ext} 64)"
    else:
        # Shift by 64, not 0, when the requested width wraps to zero.
        n = f"(64 - ({width} &&& 63).toNat)"
        ref = (
            f"(({shifted} <<< {n}).sshiftRight {n})"
            if sign == "s"
            else f"(({shifted} <<< {n}) >>> {n})"
        )
    return (f"({ref}.setWidth 32)", f"({ref}.extractLsb' 32 32)")


def ir_result(ir):
    # A small, straight-line SSA subset. A pair of i32 words is kept in
    # low-to-high order, including for bitwise operations on i64 inputs.
    header = re.fullmatch(r"define (amdgpu_ps )?(.+?) @[^ (]+\((.*)\)[^{]*\{", ir[0])
    require(header and ir[-1] == "}", "unsupported signature")
    values = {}
    counts = {"s": 0, "v": 0}
    for arg in header[3].split(", "):
        m = re.fullmatch(r"(i(?:16|32|64)) (inreg )?(%[\w.]+)", arg)
        require(m and m[3] not in values, "unsupported argument")
        bank = "s" if m[2] else "v"
        count = 2 if m[1] == "i64" else 1
        values[m[3]] = tuple(f"{bank}{counts[bank]+i}" for i in range(count))
        counts[bank] += count
    scalar = bool(header[1] and header[2] in ("i32", "i64") and not counts["v"])

    def read(token):
        if token in values:
            return values[token]
        return (value(token),)

    def word(token):
        (x,) = read(token)
        return x

    for line in ir[1:-2]:
        dst, sep, rhs = line.partition(" = ")
        require(
            sep and re.fullmatch(r"%[\w.]+", dst) and dst not in values,
            "unsupported IR statement",
        )
        binary = re.fullmatch(r"(and|or|xor|add) (i(?:16|32|64)) (\S+), (\S+)", rhs)
        shift = re.fullmatch(r"(shl|ashr) i(8|16|32) (\S+), (\d+)", rhs)
        cast = re.fullmatch(r"(trunc|sext) i(8|16|32) (\S+) to i(8|16|32)", rhs)
        field = re.fullmatch(
            r"call i(32|64) @llvm\.amdgcn\.([us])bfe\.i\1\(i\1 (\S+), i32 (\S+), i32 (\S+)\)",
            rhs,
        )
        mul = re.fullmatch(
            r"call i32 @llvm\.amdgcn\.mulhi\.([ui])24\(i32 (\S+), i32 (\S+)\)", rhs
        )
        if binary:
            op = {"and": "&&&", "or": "|||", "xor": "^^^", "add": "+"}[binary[1]]
            lhs, other = read(binary[3]), read(binary[4])
            require(
                len(lhs) == len(other) and (op != "+" or binary[2] in ("i16", "i32")),
                "unsupported arithmetic width",
            )
            result = tuple(f"({x} {op} {y})" for x, y in zip(lhs, other))
        elif shift:
            x, n = word(shift[3]), int(shift[4])
            require(n < int(shift[2]), "out-of-range IR shift")
            result = (
                f"({x} <<< {n})" if shift[1] == "shl" else f"({x}.sshiftRight {n})",
            )
        elif cast:
            op = "setWidth" if cast[1] == "trunc" else "signExtend"
            result = (f"({word(cast[3])}.{op} {cast[4]})",)
        elif field:
            xs = read(field[3])
            require(len(xs) == int(field[1]) // 32, "unsupported BFE input width")
            data = xs[0] if len(xs) == 1 else f"({xs[1]} ++ {xs[0]})"
            result = bfe(
                field[2], int(field[1]), data, word(field[4]), word(field[5]), scalar
            )
            if len(xs) == 2 and scalar:
                result = (
                    f"({result[0]}.setWidth 32)",
                    f"({result[0]}.extractLsb' 32 32)",
                )
        elif mul:
            signed = "true" if mul[1] == "i" else "false"
            result = (
                f"(integerMulLane 24 {signed} true false {word(mul[2])} {word(mul[3])})",
            )
        else:
            raise ValueError("unsupported IR operation " + rhs.split()[0])
        require(sum(map(len, result)) < 4096, "expression too large")
        values[dst] = result
    ret = re.fullmatch(r"ret " + re.escape(header[2]) + r" (%[\w.]+)", ir[-2])
    require(ret and ret[1] in values, "unsupported return")
    result = values[ret[1]]
    require(
        len(result) == (2 if header[2] == "i64" else 1),
        "unexpected return width",
    )
    return "s" if scalar else "v", result


def kernel_field64(ir, b):
    # A pointer and one i64 argument are loaded into s[0:3] in order.
    # Follow both words through the scalar result and the VGPR copies.
    arg = re.fullmatch(
        r"define amdgpu_kernel void @[^ (]+\(ptr addrspace\(1\) %\w+, i64 (%\w+)\).*",
        ir[0],
    )
    call = re.fullmatch(
        r"(%[\w.]+) = call i64 @llvm\.amdgcn\.([us])bfe\.i64\(i64 (%\w+), i32 (-?\d+), i32 (-?\d+)\)",
        ir[1],
    )
    require(
        arg
        and call
        and arg[1] == call[3]
        and ir[2].startswith(f"store i64 {call[1]}, ")
        and ir[3] == "ret void",
        "unsupported i64 kernel BFE",
    )
    ops = arithmetic(b)
    require(
        len(ops) >= 4
        and ops[0] == "s_load_dwordx4 s[0:3], s[4:5], 0x0"
        and ops[-1] == "s_endpgm",
        "unsupported i64 kernel load or exit",
    )
    store = re.fullmatch(r"buffer_store_dwordx2 (v\[\d+:\d+\]), .+", ops[-2])
    require(store, "expected i64 store")
    actual = execute(ops[1:-2])
    dst = words(store[1])
    require(all(r in actual for r in dst), "missing store data")
    (ref,) = bfe(call[2], 64, "(s3 ++ s2)", value(call[4]), value(call[5]), True)
    return (
        ir,
        b,
        store[1],
        (
            32,
            (f"({ref}.setWidth 32)", f"({ref}.extractLsb' 32 32)"),
            tuple(actual[r] for r in dst),
        ),
    )


def kernel_field(ir, b):
    # Compare the value fed to the store. The load address and store itself
    # are outside the arithmetic model.
    require(len(ir) == 5, "unsupported kernel IR sequence")
    if "call i64 " in ir[1]:
        return kernel_field64(ir, b)
    call, store, ret = ir[1:-1]
    m = re.fullmatch(
        r"(%[\w.]+) = call i32 @llvm\.amdgcn\.([us])bfe\.i32\(i32 (\S+), i32 (\S+), i32 (\S+)\)",
        call,
    )
    require(
        m and store.startswith(f"store i32 {m[1]}, ") and ret == "ret void",
        "unsupported kernel BFE",
    )
    args = re.fullmatch(
        r"define amdgpu_kernel void @[^ (]+\(ptr addrspace\(1\) %\w+((?:, i32 %\w+)*)\).*",
        ir[0],
    )
    require(args, "unsupported kernel arguments")
    regs = {arg: f"s{i}" for i, arg in enumerate(re.findall(r"%\w+", args[1]), 2)}
    ops = []
    for line in arithmetic(b):
        if line.startswith("s_load_"):
            require(
                not ops or all(x.startswith("v_mov_b32_e32 ") for x in ops),
                "interleaved loads",
            )
            if re.fullmatch(r"s_load_(?:dword|b32) s\d+, s\[4:5\], 0x[28]", line):
                regs[next(iter(regs), "")] = line.split()[1][:-1]
            else:
                require(
                    re.fullmatch(
                        r"s_load_(?:dwordx[24]|b64|b128) s\[0:[13]\], s\[4:5\], 0x0",
                        line,
                    ),
                    "unsupported kernel load",
                )
        elif line.startswith("s_clause "):
            continue
        elif line.startswith("buffer_store_dword "):
            dst = line.split(", ")[0].split()[1]
            break
        elif line.startswith("global_store_b32 "):
            dst = line.split(", ")[1]
            break
        else:
            ops.append(line)
    else:
        raise ValueError("missing store")
    x, off, width = (regs[t] if t in regs else value(t) for t in m.groups()[2:])
    ref = bfe(m[2], 32, x, off, width, True)
    actual = execute(ops)
    require(dst in actual, "missing store data")
    # The scalar descriptor accepts more width bits than the intrinsic.
    # A direct shift can disagree at width 32 even when the offset is correct.
    if width in regs.values() and f"(lshl {width} 0x10)" in actual[dst]:
        raise ValueError("unmasked dynamic scalar BFE width may differ at 32")
    return ir, b, dst, (32, ref, (actual[dst],))


def ballot(ir, ops):
    # Abstract the vector comparison and uniform predicate after matching
    # the actual operands. VCC is already masked on the compare path.
    m = re.fullmatch(
        r"define amdgpu_cs i32 @\w+\(i32 (%\w+), i32 inreg (%\w+)\) \{ "
        r"(%\w+) = icmp ult i32 \1, (\d+) (%\w+) = icmp ult i32 \2, (\d+) "
        r"(%\w+) = xor i1 \3, \5 (%\w+) = call i32 @llvm\.amdgcn\.ballot\.i32\(i1 \7\) "
        r"(%\w+) = icmp ne i32 \8, 0 br i1 \9, label %(\w+), label %(\w+) "
        r"\10: ret i32 (\d+) \11: ret i32 (\d+) \}",
        " ".join(ir),
    )
    require(m and len(ops) == 12, "unsupported ballot branch")
    branch = re.fullmatch(r"s_cbranch_vccz (\.LBB\d+_\d+)", ops[5])
    end = re.fullmatch(r"s_branch (\.LBB\d+_\d+)", ops[7])
    require(
        branch
        and end
        and branch[1] != end[1]
        and ops
        == [
            f"v_cmp_gt_u32_e32 vcc_lo, {m[4]}, v0",
            f"s_cmp_lt_u32 s0, {m[6]}",
            "s_cselect_b32 s0, -1, 0",
            "s_xor_b32 s0, vcc_lo, s0",
            "s_and_b32 vcc_lo, exec_lo, s0",
            ops[5],
            f"s_mov_b32 s0, {m[12]}",
            ops[7],
            branch[1] + ":",
            f"s_mov_b32 s0, {m[13]}",
            ops[7],
            end[1] + ":",
        ],
        "unmatched ballot mask or branch targets",
    )
    ref = "v0 &&& (v1 ^^^ s0)"
    actual = "(andB v0 (xorB (v0 &&& v1) s0).1).1"
    return ir, ops, "VCC_LO, zero branch", (32, ref, actual)


def low_bfloat(ir, ops):
    m = re.fullmatch(
        r"define <2 x bfloat> @\w+\((ptr(?: addrspace\([13]\))?) (%\w+)\)(?: #\d+)? \{ entry: "
        r"(%\w+) = load bfloat, \1 \2 (%\w+) = insertelement <2 x bfloat> zeroinitializer, bfloat \3, i32 0 "
        r"ret <2 x bfloat> \4 \}",
        " ".join(ir),
    )
    require(
        m
        and ops
        and ops[0] == "s_waitcnt vmcnt(0) expcnt(0) lgkmcnt(0)"
        and ops[-1] == "s_setpc_b64 s[30:31]",
        "unsupported low BF16 load",
    )
    address = {
        "ptr addrspace(3)": r"(?:s_mov_b32 m0, -1 )?ds_read_u16 v0, v0 s_waitcnt lgkmcnt\(0\)",
        "ptr addrspace(1)": r"(?:global_load_ushort v0, v\[0:1\], off|flat_load_ushort v0, v\[0:1\]) s_waitcnt vmcnt\(0\)",
        "ptr": r"flat_load_ushort v0, v\[0:1\] s_waitcnt vmcnt\(0\)(?: lgkmcnt\(0\))?",
    }
    require(re.fullmatch(address[m[1]], " ".join(ops[1:-1])), "unmatched BF16 load")
    return (
        ir,
        ops,
        "v0",
        (32, "0#16 ++ (v0.setWidth 16)", "(v0.setWidth 16).setWidth 32"),
    )


def buffer_offsets(ir, ops):
    # Track a shifted input plus a wrapping constant. The input for
    # readfirstlane is the value of the selected lane on both sides.
    header = re.fullmatch(
        r"define amdgpu_ps [^@]+@[^ (]+\((?:<4 x i32>|ptr addrspace\(8\)) inreg (%\w+), "
        r"(?:ptr addrspace\(1\) nocapture %\w+, )?i32 (inreg )?(%\w+)(?:, i1 inreg %\w+)?\) \{",
        ir[0],
    )
    require(header, "unsupported buffer descriptor or index")
    require(header[2] or "ptr addrspace(1)" not in ir[0], "ambiguous vector index")

    def wrapped(pair):
        shift, bias = pair
        require(shift <= 32, "unbounded shift")
        return f"((s4.toNat * {2**shift} + {bias % 2**32}) % 4294967296)"

    index = header[3]
    values = {index: (0, 0)}
    loads = []
    premises = {}
    for line in ir[1:]:
        dst, _, rhs = line.partition(" = ")
        calc = re.fullmatch(r"(shl|add|or)(?: nuw)? i32 (%\w+), (-?\d+)", rhs)
        lane = re.fullmatch(
            r"call i32 @llvm\.amdgcn\.readfirstlane\.i32\(i32 (%\w+)\)", rhs
        )
        if calc and calc[2] in values:
            shift, bias = values[calc[2]]
            premises[dst] = premises.get(calc[2], ())
            n = int(calc[3])
            if calc[1] == "shl":
                require(0 <= n < 32 and bias == 0, "unsupported index shift")
                values[dst] = shift + n, 0
            else:
                if calc[1] == "or":
                    require(
                        0 <= n < 2**shift and not bias & n, "overlapping offset bits"
                    )
                if rhs.startswith("add nuw "):
                    require(shift <= 32 and 0 <= n < 2**32, "unsupported nuw constant")
                    premises[dst] += (f"{wrapped((shift,bias))} + {n} < 4294967296",)
                values[dst] = shift, bias + n
        elif lane and lane[1] in values and not header[2]:
            values[dst] = values[lane[1]]
            premises[dst] = premises.get(lane[1], ())
        elif ".s.buffer.load." in rhs:
            load = re.fullmatch(
                r"call i(8|16|32) @llvm\.amdgcn\.(?:ptr\.)?s\.buffer\.load\.[iu]\1"
                r"\((?:ptr addrspace\(8\)|<4 x i32>) (%\w+), i32 (%\w+), i32 0\)(?:, !invariant.load !\d+)?",
                rhs,
            )
            require(
                load and load[2] == header[1] and load[3] in values,
                "untracked IR offset",
            )
            loads.append((int(load[1]), values[load[3]], premises.get(load[3], ())))

    regs = {"s4" if header[2] else "v0": (0, 0)}
    actual = []
    count = 0
    for line in ops:
        if len(actual) == len(loads):
            break
        if line.startswith(
            ("s_clause ", "s_nop ", "s_wait", "v_nop", "global_prefetch_b8 ")
        ):
            continue
        if line.startswith(
            (
                "global_store_",
                "flat_store_",
                "buffer_store_",
                "s_bitcmp",
                "s_cmp_",
                "s_cbranch_scc",
            )
        ):
            continue
        op, _, args = line.partition(" ")
        dst, *src = args.split(", ")
        span = re.fullmatch(r"s\[(\d+):(\d+)\]", dst)
        if span:
            first, last = map(int, span.groups())
            require(first <= last <= 127, "invalid load register range")
            writes = [f"s{i}" for i in range(first, last + 1)]
        else:
            require(re.fullmatch(r"[sv]\d+", dst), "unsupported offset instruction")
            writes = [dst]
        result = None
        if op.startswith("s_buffer_load_"):
            load = re.fullmatch(
                r"s_buffer_load_([iu]8|[iu]16|dword(?:x[24])?|b(?:32|64|96|128)) \S+, s\[0:3\], "
                r"(s\d+)(?: offset:(0x[0-9a-f]+|\d+))?(?: nv)?",
                line,
            )
            require(load and load[2] in regs, "untracked scalar offset")
            count += 1
            fmt = load[1]
            size = {"dword": 32, "dwordx2": 64, "dwordx4": 128}.get(fmt)
            size = size or int(fmt[1:])
            require(len(writes) == max(1, size // 32), "mismatched load width")
            for i in range(len(writes)):
                actual.append(
                    (min(size, 32), regs[load[2]], int(load[3] or "0", 0) + 4 * i)
                )
        elif op == "v_readfirstlane_b32" and len(src) == 1:
            require(
                dst.startswith("s") and src[0].startswith("v"), "expected lane read"
            )
            result = regs.get(src[0])
        elif op in (
            "s_lshl_b32",
            "v_lshlrev_b32_e32",
            "s_add_i32",
            "s_add_co_i32",
            "s_add_co_u32",
            "s_lshl2_add_u32",
            "s_lshl4_add_u32",
        ):
            require(len(writes) == 1 and dst.startswith(op[0]), "offset register bank")
            if op == "s_add_co_u32" and len(src) == 2 and "@gotpcrel32@lo+" in src[1]:
                require(dst not in ("s0", "s1", "s2", "s3"), "descriptor overwritten")
                regs.pop(dst, None)
                continue
            x, imm = reversed(src) if op.startswith("v_") else src
            require(x in regs, "missing scalar index")
            shift, bias = regs[x]
            n = int(imm, 0)
            require(-(1 << 31) <= n < 1 << 32, "offset constant outside i32")
            if op in ("s_lshl_b32", "v_lshlrev_b32_e32"):
                require(not bias and 0 <= n < 32, "unsupported scalar shift")
                result = shift + n, 0
            else:
                k = int(op[6]) if op.startswith("s_lshl") else 0
                result = shift + k, (bias << k) + n
        else:
            require(
                op
                in (
                    "s_mov_b64",
                    "s_mov_b32",
                    "v_mov_b32_e32",
                    "s_xor_b32",
                    "s_and_b32",
                    "s_getpc_b64",
                    "s_get_pc_i64",
                    "s_add_u32",
                    "s_addc_u32",
                    "s_add_nc_u64",
                    "s_sext_i32_i16",
                    "s_add_co_ci_u32",
                    "s_load_dwordx2",
                    "s_load_b64",
                ),
                "unsupported offset calculation",
            )
        for reg in writes:
            require(
                reg not in ("s0", "s1", "s2", "s3") or len(actual) == len(loads),
                "descriptor overwritten",
            )
            regs.pop(reg, None)
        if result:
            regs[dst] = result
    require(
        loads
        and len(actual) == len(loads)
        and count == sum(s.startswith("s_buffer_load_") for s in ops),
        "unmatched buffer accesses",
    )
    lhs, rhs = [], []
    conditions = []
    for (width, ref, premise), (bits, base, extra) in zip(loads, actual):
        conditions.extend(premise)
        require(width == bits, "buffer access size mismatch")
        lhs.append(wrapped(ref))
        rhs.append(f"{wrapped(base)} + {extra}")
    return (
        ir,
        ops,
        "byte offsets",
        ("Nat", tuple(lhs), tuple(rhs), tuple(dict.fromkeys(conditions))),
    )


def added(body, b):
    body = "\n".join(line.partition(";")[0] for line in body.splitlines())
    if re.search(r"call i(?:32|64) @llvm\.amdgcn\.(?:[su]bfe\.|mulhi\.)", body):
        ir = [line.strip() for line in body.splitlines() if line.strip()]
        if ir[0].startswith("define amdgpu_kernel "):
            return kernel_field(ir, b)
        bank, ref = ir_result(ir)
        ops = arithmetic(b)
        actual = outputs(ops, bank, len(ref))
        dst = bank + "0" if len(ref) == 1 else bank + "[0:1]"
        return ir, ops, dst, (32, ref, actual)
    ir = [s.strip() for s in body.splitlines() if " = xor i16 " in s]
    require(len(ir) == 2, "unsupported added test")
    xor = r"(%[\w.]+) = xor i16 (%[\w.]+), (%[\w.]+)"
    first, second = [re.fullmatch(xor, s) for s in ir]
    require(
        first
        and second
        and first[1] == second[2]
        and len({first[2], first[3], second[3]}) == 3,
        "expected XOR of three distinct inputs",
    )
    (op,) = [s for s in b if s.startswith("v_bitop3_b16 ")]
    match = re.fullmatch(r"v_bitop3_b16 (v\d+(?:\.[lh])?), (.+) bitop3:(\w+)", op)
    require(match, "unsupported B16 layout")
    dst, sources, table = match.groups()
    regs = [
        s.split()[1].rstrip(",") for s in b[: b.index(op)] if s.startswith("v_add_f16_")
    ]
    inputs = sources.split(", ")
    require(
        len(regs) == 3
        and len(set(regs)) == 3
        and sorted(inputs) == sorted(regs)
        and all(re.fullmatch(r"v\d+(?:\.[lh])?", r) for r in regs),
        "cannot pair three half-word inputs",
    )
    t = int(table, 0)
    require(0 <= t < 256, "invalid truth table")
    args = " ".join(f"(v{regs.index(r)}.setWidth 32)" for r in inputs)
    return (
        ir,
        [op],
        dst,
        (16, "v0 ^^^ v1 ^^^ v2", f"(truthTable {args} {hex(t)}).setWidth 16"),
    )


def theorem(name, pair):
    width, lhs, rhs, *assumptions = pair
    if isinstance(lhs, str):
        lhs, rhs = (lhs,), (rhs,)
    require(len(lhs) == len(rhs) and lhs, "mismatched result words")
    vs = sorted(set(re.findall(rf"\b{REG}\b", " ".join(lhs + rhs))))
    binder = f"({' '.join(vs)} : BitVec {width})" if vs else ""
    if width == "Exact":
        binder = "(v0 v1 v2 : Exact)"
    elif width == "Nat":
        binder = "(s4 : BitVec 32)" + "".join(
            f" (nuw{i} : {h})" for i, h in enumerate(assumptions[0])
        )
    ty = width if isinstance(width, str) else f"BitVec {width}"
    goals = [f"({a} : {ty}) = {b}" for a, b in zip(lhs, rhs)]
    proofs = [word_proof(width, a, b) for a, b in zip(lhs, rhs)]
    statement = " ∧\n    ".join(goals)
    proof = (
        proofs[0]
        if len(proofs) == 1
        else "  refine ⟨"
        + ", ".join(["?_"] * len(proofs))
        + "⟩\n"
        + "\n".join("  · " + p.strip().replace("\n", "\n  ") for p in proofs)
    )
    return f"\ntheorem {name} {binder} :\n    {statement} := by\n{proof}\n#print axioms {name}\n"


def word_proof(width, lhs, rhs):
    if width == "Nat":
        return "  omega"
    if "(bf " in lhs:
        return "  exact packHalves _ _"
    if "(andB " in rhs and "bfeU " in lhs:
        return "  simp [bfeU, RjArith.Scalar.extract, andB]"
    if width == 128:
        return "  apply deadSave; decide +kernel"
    if width == "Exact":
        return """  first
  | rfl
  | exact addComm _ _
  | simp only [Exact.sub, Exact.fma, Exact.mul, Exact.abs, Exact.negate]
    try rw [addComm]
    cases h : v0.neg <;> cases k : v1.neg <;> rfl"""
    if "xorB " in rhs:
        return """  simp only [andB, xorB, withScc]
  have h : (v0 &&& (v1 ^^^ s0)) = (v0 &&& ((v0 &&& v1) ^^^ s0)) := by
    ext i hi
    simp
    cases v0[i] <;> simp
  rw [h]"""
    vs = sorted(set(re.findall(rf"\b{REG}\b", lhs + " " + rhs)))
    if not vs:
        return "  decide +kernel"
    if "v0.setWidth 16" in lhs and "&&& 65535" in lhs:
        return """  have mask (x : BitVec 16) : x.setWidth 32 &&& 65535#32 = x.setWidth 32 := by
    apply BitVec.toNat_inj.mp
    rw [BitVec.toNat_and, show (65535#32).toNat = 2^16-1 by rfl,
      Nat.and_two_pow_sub_one_eq_mod, BitVec.toNat_setWidth]
    have := x.isLt
    omega
  rw [mask]"""
    if "0#16 ++ (v0.setWidth 16)" in lhs:
        return """  apply BitVec.toNat_inj.mp
  simp
  all_goals omega"""
    if "integerMulLane" in lhs:
        if lhs == rhs:
            return "  rfl"
        signed = "integerMulLane 24 true" in lhs
        if len(vs) == 1 and "&&& 0x1)" in lhs:
            lemma = "signedSmall" if signed else "unsignedSmall"
        else:
            lemma = "signedHigh" if signed else "unsignedHigh"
        return f"  exact {lemma} {' '.join(vs)}"
    if "shiftLane64" in lhs and "64 - " in lhs:
        return """  simp only [joinWords, leadingShift, arithmetic64, logical64, finalCount]
  all_goals split <;> simp_all"""
    if "shiftLane64" in lhs and ".setWidth " in lhs and ".left " not in lhs:
        return """  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  try simp only [oneSigned, oneUnsigned, eightSigned, eightUnsigned,
    arithmetic32, arithmetic64, logical64]
  simp [BitVec.getLsbD_signExtend, BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb',
    BitVec.msb_setWidth, BitVec.getLsbD_sshiftRight, BitVec.msb_eq_getLsbD_last, hi]
  all_goals grind"""
    if (
        ".alignBit " in rhs
        or "lshl " in lhs
        and "++" in lhs
        or "shiftLane64 .left " in lhs
    ):
        return """  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [shiftLane64, shiftLane32, bitfieldLane, lshl, lshr, shiftCount, withScc,
    BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append,
    BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight, hi]
  all_goals grind"""
    proof = """  try simp only [bitfieldLane, shiftLane32, shiftLane64, ashr, lshr, lshl, shiftCount, bitset1, sextI32I16, signExtendWord, bfeI, bfeU, withScc, RjArith.Scalar.extract,
    truthTable, truthTableWords, tableWords, Vector.getElem_ofFn]
  all_goals try simp [BitVec.and_or_distrib_right, BitVec.ushiftRight_or_distrib]
  all_goals first | ac_rfl | bv_decide"""
    proof = """  first
  | rfl
  | solve | simp only [width8, width13, width4, scalar15, vector15,
      sbfeMask]
  | solve | simp [bitfieldLane,BitVec.and_assoc]
  | """ + proof.strip().replace("\n", "\n  ")
    if "truthTable " in lhs + rhs and 0 < len(vs) <= 4:
        fallback = proof.strip().replace("\n", "\n  ")
        # Generalize data constants only. The BITOP3 table is an 8-bit operand.
        constants = sorted(
            set(re.findall(r"0x[0-9a-f]+", lhs + rhs)) - {"0x0", "0xffffffff"}
        )
        generalize = ""
        if width == 32:
            for c in constants:
                if re.search(rf"{c}(?![0-9a-f)])", lhs + " " + rhs) and len(vs) < 4:
                    k = f"k{len(vs)}"
                    generalize += f"generalize ({c} : BitVec 32) = {k}\n    "
                    vs.append(k)
        cases = " <;> ".join(f"cases {v}[i]" for v in vs)
        proof = f"""  first
  | {generalize}ext i hi
    have mask : ({2**width-1}#{width})[i] = true := BitVec.getElem_allOnes i hi
    simp [bitfieldLane, truthTable, truthTableWords, tableWords, mask]
    all_goals {cases} <;> decide
  | {fallback}"""
    return proof


def verify(out, proofs):
    source = out / "Check.lean"
    source.write_text(
        IMPORTS + LEMMAS + "".join(theorem(n, p) for p, n in proofs.items())
    )
    if not proofs:
        return {}
    model = prepare_model(out)
    # Isolate failures so one unproved goal cannot hide the others.
    passed = check(model, source, out / "proofs.log")
    if passed is None:
        print("Lean errors, see", out / "proofs.log")
        passed = {}
        for pair, name in proofs.items():
            single = out / f"{name}.lean"
            single.write_text(IMPORTS + LEMMAS + theorem(name, pair))
            passed.update(check(model, single, out / f"{name}.log") or {})
    return passed


def prepare_model(out):
    modules = re.findall(r"^import (.+)$", IMPORTS, re.M)
    model = out / "model"
    subprocess.run(["git", "init", "-q", model], check=True)
    subprocess.run(
        [
            "git",
            "fetch",
            "-q",
            "--depth=1",
            "https://github.com/lialan/lean-rj-arith.git",
            MODEL,
        ],
        cwd=model,
        check=True,
    )
    subprocess.run(["git", "checkout", "-q", "--detach", MODEL], cwd=model, check=True)
    subprocess.run(["lake", "build", *modules], cwd=model, check=True)
    return model


def check(model, source, log_path):
    with log_path.open("w") as log:
        run = subprocess.run(
            ["lake", "env", "lean", source],
            cwd=model,
            stdout=log,
            stderr=subprocess.STDOUT,
        )
    if run.returncode:
        return None
    text = log_path.read_text()
    passed = {}
    for name, deps in re.findall(r"'(case\d+)' depends on axioms: \[([^\]]*)\]", text):
        extra = set(re.split(r",\s*", deps)) - {
            "propext",
            "Classical.choice",
            "Quot.sound",
        }
        if not extra:
            passed[name] = "PROVED"
        elif all(
            re.fullmatch(rf"{name}\._native\.bv_decide\.ax_[0-9_]+", d) for d in extra
        ):
            passed[name] = "NATIVE"
    for name in re.findall(r"'(case\d+)' does not depend on any axioms", text):
        passed[name] = "PROVED"
    return passed


def cases(before, after):
    runs, blocks = parse(after)
    prev, old = parse(before) if before else (runs, {})
    # Preserve every original llc invocation. Match added RUN lines to
    # the IR instead of pairing unrelated architectures by line number.
    remaining = list(prev.values())
    configs = []
    for line, (cmd, new) in runs.items():
        base = None
        for i, (old_cmd, prefixes) in enumerate(remaining):
            if cmd == old_cmd:
                base = remaining.pop(i)[1]
                break
        configs.append((line, new, base))
    require(not remaining, "RUN configurations changed")
    for fn in sorted(old.keys() - blocks.keys()):
        yield fn, 0, "removed", None, "removed test"
    for fn, body in blocks.items():
        if old.get(fn) == body and runs == prev:
            continue
        kind = "changed" if fn in old else "added"
        if fn not in old and not any(checks(body, p) for _, p in runs.values()):
            yield fn, 0, kind, None, "no assembly checks"
        for line, new, base in configs:
            kind = "changed" if fn in old and base else "added"
            a, b = checks(old.get(fn, ""), base or set()), checks(body, new)
            if a == b:
                continue
            try:
                if kind == "changed" and re.search(
                    r"call i(?:32|64) @llvm\.amdgcn\.[su]bfe\.", body
                ):
                    kind = "lowering"
                ir = [
                    s
                    for inst in body.splitlines()
                    if (s := inst.partition(";")[0].strip())
                ]
                if kind == "changed" and "@llvm.amdgcn.ballot.i32" in body:
                    kind = "ballot"
                    require(
                        "+wavefrontsize32" in runs[line][0]
                        and "+wavefrontsize64" not in runs[line][0],
                        "expected Wave32",
                    )
                    result = ballot(ir, b)
                elif (
                    kind == "changed"
                    and "@llvm.amdgcn.fmul.legacy" in body
                    and any(
                        x.startswith(("v_fma_legacy_", "v_fma_dx9_zero_")) for x in b
                    )
                ):
                    kind = "contract"
                    result = contracted_fma(ir, b)
                elif (
                    kind == "added"
                    and ".s.buffer.load." in body
                    and any(x.startswith("s_buffer_load_") for x in b)
                ):
                    kind = "offset"
                    result = buffer_offsets(ir, b)
                elif (
                    kind == "added"
                    and " = fptrunc " in body
                    and any(x.startswith("v_cvt_pk_bf16_f32 ") for x in b)
                ):
                    kind = "bf16"
                    result = packed_bfloat(ir, b)
                elif kind == "added" and "insertelement <2 x bfloat>" in body:
                    kind = "load"
                    result = low_bfloat(ir, b)
                elif (
                    kind == "lowering"
                    and any(
                        x.startswith("s_bfe_u32 ") and x.endswith(", 0x10000")
                        for x in a
                    )
                    and " = lshr i32 " in body
                ):
                    kind, result = compare_slices(a, b)
                    require(kind == "field", "expected single BFE replacement")
                elif kind != "changed":
                    result = added(body, b)
                else:
                    kind, result = compare_slices(a, b)
            except ValueError as e:
                yield fn, line, kind, None, str(e)
            else:
                yield fn, line, kind, result, ""


def mir_range_errors(before, after):
    # Diagnose constant G_SBFX/G_UBFX inputs only. GenericOpcodes.td requires
    # a nonempty field entirely inside the source, even on AMDGPU.
    def blocks(text):
        return dict(
            re.findall(r"^name:\s*([\w.]+)\s*\n(.*?)^\.\.\.", text, re.M | re.S)
        )

    old = blocks(before)
    for name, body in blocks(after).items():
        if old.get(name) == body:
            continue
        constants = dict(
            re.findall(r"^ +(%\d+):_\(s32\) = G_CONSTANT i32 (-?\d+)$", body, re.M)
        )
        for bits, op, off, width in re.findall(
            r"^ +%\d+:_\(s(32|64)\) = (G_[SU]BFX) %\d+, (%\d+)\(s32\), (%\d+)$",
            body,
            re.M,
        ):
            if off in constants and width in constants:
                x, n = int(constants[off]), int(constants[width])
                if not 0 <= x < x + n <= int(bits):
                    yield f"{name}: {op} offset={x} width={n} out of range for s{bits}"


def result_summary(totals):
    output = "\n".join(
        f"{kind} {status} {n}" for (kind, status), n in sorted(totals.items())
    )
    complete = bool(totals) and all(status == "PROVED" for _, status in totals)
    return output, 0 if complete else 1


def render_comment(template, base, head, totals, revision):
    lines = []
    scopes = {
        "field": ("bitfield substitutions", "We checked the extracted word and SCC."),
        "load": (
            "load results",
            "Load results assume the same completed 16-bit reads. We did not check addresses, waits or ordering.",
        ),
        "offset": (
            "offset calculations",
            "We checked byte offsets on the listed path, assuming the same descriptor and selected lane, with IR no-wrap premises where used. This excludes access validity and load merging.",
        ),
        "ballot": (
            "ballot masks",
            "We compared Wave32 masks at the zero branch given the same comparison predicates.",
        ),
        "liveness": (
            "EXEC saves",
            "We checked only explicit SGPR reads in the listed instructions before overwrite or exit. The extractor supplies the register sets.",
        ),
        "mode": (
            "rounding fields",
            "We compared MODE bits 3:2 assuming round-to-nearest-even at entry.",
        ),
        "bf16": (
            "BF16 packs",
            "We checked lane packing assuming the same nearest-even BF16 conversion on each side.",
        ),
        "contract": (
            "contracted sums",
            "We compared exact sums before rounding for contracted legacy FMA with normal inputs. We did not compare fused and unfused results or check exceptional values, flushing or rounding.",
        ),
    }
    for kind, description in [
        ("changed", "changed sequences"),
        ("added", "added cases"),
        ("lowering", "revised lowerings"),
        *((k, v[0]) for k, v in scopes.items()),
    ]:
        count = sum(n for (k, _), n in totals.items() if k == kind)
        if count:
            lines.append(f"**{totals[kind,'PROVED']}/{count} {description}**")
    summary = " and ".join(lines)
    gaps = []
    for (kind, status), n in sorted(totals.items()):
        if status == "NATIVE":
            gaps.append(
                f"{n} {kind} case{'s' if n != 1 else ''} using native evaluation"
            )
        elif status == "UNKNOWN":
            label = {
                "file": "unsupported file" + ("s" if n != 1 else ""),
                "removed": "removed tests",
            }.get(kind, kind + " cases")
            gaps.append(f"{n} {label}" if kind == "file" else f"{n} unchecked {label}")
    excluded = "\nCoverage gaps include " + " and ".join(gaps) + "." if gaps else ""
    scope = ""
    if totals["changed", "PROVED"]:
        scope = "We compared old and new result bits for all matching inputs."
    if totals["lowering", "PROVED"]:
        scope += "\nFor revised bitfield lowerings, we compared the new instructions with the IR."
    if totals["added", "PROVED"] or totals["added", "NATIVE"]:
        scope += (
            "\nFor added tests, we compared IR operations with expected instructions."
        )
    for kind, (_, description) in scopes.items():
        if totals[kind, "PROVED"]:
            scope += "\n" + description
    output, exit_status = result_summary(totals)
    return template.read_text().format(
        output=output,
        exit_status=exit_status,
        summary=summary,
        model=MODEL,
        base=base,
        head=head,
        gaps=excluded,
        scope=scope.strip(),
        revision=revision,
    )


def comment(out, base, head, totals):
    if __file__ == "<stdin>" or not any(status == "PROVED" for _, status in totals):
        return
    script = Path(__file__).resolve()
    root = script.parents[1]
    template = root / "docs/PR-comment-template.md"
    if not template.is_file() or not (root / ".git").exists():
        print("Run from a lean-rj-llvm-tv checkout to generate a PR comment.")
        return
    # Pin the exact script that produced these results, even as main advances.
    revision = subprocess.check_output(
        ["git", "rev-parse", "HEAD"], cwd=root, text=True
    ).strip()
    committed = subprocess.run(
        ["git", "show", f"{revision}:scripts/verify_amdgpu.py"],
        cwd=root,
        capture_output=True,
    )
    if committed.returncode or committed.stdout != script.read_bytes():
        print("Skipping PR comment because the verifier differs from HEAD.")
        return
    draft = render_comment(template, base, head, totals, revision)
    (out / "PR-comment.md").write_text(draft)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--pr", type=int, help="llvm-project PR number")
    parser.add_argument("--base", help="full base commit hash")
    parser.add_argument("--head", help="full head commit hash")
    args = parser.parse_args()
    if bool(args.pr) == bool(args.base or args.head) or bool(args.base) != bool(
        args.head
    ):
        parser.error("use --pr NUMBER or --base SHA --head SHA")
    base, head, files = inputs(args)
    out = Path(tempfile.mkdtemp(prefix="amdgpu-check-"))
    print("Results", out, flush=True)
    (out / "revisions.txt").write_text(f"base {base}\nhead {head}\nmodel {MODEL}\n")
    rows, proofs, slices = [], {}, []
    for item in files:
        path = item["filename"]
        if not path.startswith(ROOT):
            if item.get("previous_filename", "").startswith(ROOT):
                rows.append(
                    (
                        "file",
                        item["previous_filename"],
                        "-",
                        0,
                        "",
                        "renamed out of scope",
                    )
                )
            continue
        label = path[len(ROOT) :]
        try:
            if path.endswith(".mir") and item["status"] in ("added", "modified"):
                before = fetch(base, path) if item["status"] == "modified" else ""
                errors = list(mir_range_errors(before, fetch(head, path)))
                raise ValueError("; ".join(["MIR outside proof", *errors]))
            require(
                path.endswith(".ll") and item["status"] in ("added", "modified"),
                "unsupported file or change type",
            )
            before = fetch(base, path) if item["status"] == "modified" else ""
            after = fetch(head, path)
            for fn, line, kind, result, reason in cases(before, after):
                if result:
                    a, b, dst, pair = result
                    lemma = proofs.setdefault(pair, f"case{len(proofs)+1}")
                    slices.append(f"@@ {label}:{line} @{fn} {kind} -> {dst} {lemma} @@")
                    slices.extend("- " + s for s in a)
                    slices.extend("+ " + s for s in b)
                    slices.append("")
                else:
                    lemma = ""
                rows.append((kind, label, fn, line, lemma, reason))
        except ValueError as e:
            rows.append(("file", label, "-", 0, "", str(e)))
    (out / "slices.diff").write_text("\n".join(slices))
    passed = verify(out, proofs)
    totals = Counter()
    with (out / "results.tsv").open("w") as log:
        print(
            "status",
            "kind",
            "file",
            "function",
            "run",
            "theorem",
            "reason",
            sep="\t",
            file=log,
        )
        for kind, label, fn, line, lemma, reason in rows:
            status = passed.get(lemma, "UNKNOWN")
            if status == "NATIVE":
                reason = "bv_decide uses native evaluation"
            if lemma and lemma not in passed:
                reason = "Lean did not prove equality, see proofs.log"
            totals[kind, status] += 1
            print(status, kind, label, fn, line, lemma, reason, sep="\t", file=log)
    output, exit_status = result_summary(totals)
    print(output or "No comparable AMDGPU test sequences")
    comment(out, base, head, totals)
    return exit_status


if __name__ == "__main__":
    raise SystemExit(main())
