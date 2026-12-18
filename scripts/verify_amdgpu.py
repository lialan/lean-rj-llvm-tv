#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Prove local AMDGPU properties from LLVM FileCheck expectations."""

import argparse
import json
import os
import re
import subprocess
import tempfile
import urllib.request
from collections import Counter
from pathlib import Path
from urllib.parse import quote

ROOT = "llvm/test/CodeGen/AMDGPU/"
ISA = "df48e50f28ea5918a2f0ab9ca2ba85c1d7ee62c5"
MODEL = "30ccaa4bfec9b91752ea7ec1a473c90ba8d68914"
TOOLCHAIN = "leanprover/lean4:v4.37.0"
LEAN_COMMIT = "8ace68f13a4e75a6379035dc8cb6366221ca8c1d"
REG = r"(?:s|v|ttmp)[0-9]+"
IMPORTS = """import RjIsa.Machine.Compare
import RjIsa.Machine.Dependencies
import RjIsa.Machine.Mode
import RjIsa.Machine.Routing
import RjIsa.State.Types
import RjIsa.Encoding
import RjArith.Amdgpu.Dot.Fp
import RjArith.Amdgpu.Fp.Binary
import RjArith.Core.Dpp
import RjArith.Lane.Cndmask
import RjArith.Lane.LaneTransfer
import RjArith.Int.Carry
import RjArith.Int.Compare
import RjArith.Int.Mul
import RjArith.Int.Mad
import RjArith.Int.Mad64
import RjArith.Int.MinMax
import RjArith.Float.Convert
import RjArith.Float.Half
import RjArith.Float.Narrow
import RjArith.Float.Round
import RjArith.Scalar.Integer
import RjArith.Scalar.Pack
import RjArith.Scalar.Boolean
import RjArith.Scalar.Shift
import RjArith.Scalar.Field
import RjArith.Int.Bitfield
import RjArith.Int.Shift
import RjArith.Int.Ternary
import RjArith.Int.Bitop3
open RjIsa.Machine.Compare
open RjIsa.Machine.Mode RjIsa.Machine.Routing RjIsa.Glue.Vfp
open RjArith.Int RjArith.Scalar RjArith.Float RjIsa.Machine.Dependencies
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 2000000
"""

# Keep the verifier usable directly from stdin. Lean checks these supporting
# lemmas against the pinned model together with the extracted goals.
LEMMAS = """
private def convert8 (bf8 saturate : Bool) (x : BitVec 32) : BitVec 8 :=
  (Narrow.narrowFp8 bf8 .nearestEven x saturate .ocp).setWidth 8

private theorem setOverflow (m : BitVec 32) :
    modeFp16Ovfl (write m (field 23 1) 1) = true := by
  simp [modeFp16Ovfl, write, field, RjIsa.Hwreg.insertField, RjIsa.Hwreg.decode]

private theorem maskFp8Pair (hi : BitVec 16) (b a : BitVec 8) :
    (hi ++ b ++ a) &&& 0xffff = (b ++ a).setWidth 32 := by
  change (hi ++ b ++ a) &&& ((BitVec.allOnes 16).setWidth 32) = _
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_and, BitVec.getLsbD_allOnes, BitVec.getLsbD_append]
  all_goals grind

private def uintToF32 (x : BitVec 32) : BitVec 32 :=
  Convert.fromInteger .f32 {} false x.toNat

-- A step observes inputs and then copies words in parallel from the old state.
-- Fresh instruction results occupy immutable slots beyond the register bank.
-- Compare source slots first, then instantiate them with arbitrary words.
private def wordOrigins (steps : List (List Nat × List (Nat × Nat))) : List Nat :=
  let step := fun (state : (Nat → Nat) × List Nat) (op : List Nat × List (Nat × Nat)) =>
    let (regs, seen) := state
    let (reads, copies) := op
    let next := copies.foldl (fun f (dst, src) r => if r = dst then regs src else f r) regs
    (next, reads.map regs ++ seen)
  (steps.foldl step (id, [])).2

private theorem madLow (a b lo hi other : BitVec 32) :
    (mad64Lane false false a b (hi ++ lo)).1.setWidth 32 =
    (mad64Lane false false a b (other ++ lo)).1.setWidth 32 := by
  simp [mad64Lane, BitVec.setWidth_add]
  apply BitVec.eq_of_getLsbD_eq
  intro i
  simp only [BitVec.getLsbD_setWidth]
  rw [BitVec.getLsbD_append, BitVec.getLsbD_append]
  by_cases h : i < 32 <;> simp [h]

private theorem bfeI64LowBit (lo hi other : BitVec 32) :
    bfeI (hi ++ lo) 0x10000 = bfeI (other ++ lo) 0x10000 := by
  simp [bfeI, withScc, RjArith.Scalar.extract]
  have h : (hi ++ lo) &&& 1#64 = (other ++ lo) &&& 1#64 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_append]
    by_cases h : i = 0 <;> simp [h]
  simp only [h, and_self]

private def toIntRtz (x : Exact) : Int :=
  let mag := (roundMag .towardZero x.neg x.sig x.exp 0).1
  if x.neg then -(mag : Int) else mag

private def toHalf (x : Int) : BitVec 16 :=
  (round .f16 {} ⟨x < 0, x.natAbs, 0⟩).bits

private theorem table36 (a b c : BitVec 32) :
    truthTable a b c 0x36 = (a ||| c) ^^^ b := by
  ext i hi
  have mask : (4294967295#32)[i] = true := BitVec.getElem_allOnes i hi
  simp [truthTable, truthTableWords, tableWords, mask]
  cases a[i] <;> cases b[i] <;> cases c[i] <;> decide

private theorem table6c (a b c : BitVec 32) :
    truthTable a b c 0x6c = (a &&& c) ^^^ b := by
  ext i hi
  have mask : (4294967295#32)[i] = true := BitVec.getElem_allOnes i hi
  simp [truthTable, truthTableWords, tableWords, mask]
  cases a[i] <;> cases b[i] <;> cases c[i] <;> decide

private theorem addComm (x y : Exact) :
    Exact.add .nearestEven x y = Exact.add .nearestEven y x := by
  simp only [Exact.add, Exact.align, Int.min_comm y.exp x.exp, Nat.add_comm, beq_iff_eq]
  grind

-- A wave update is modeled in active lane order. The same theorem
-- applies to the exclusive prefix for each returned old value.
private def waveAdd {w : Nat} (x : BitVec w) : List Bool → BitVec w
  | [] => x
  | active :: lanes => waveAdd (if active then x + (-1) else x) lanes

private theorem waveSub {w : Nat} (x : BitVec w) (lanes : List Bool) :
    waveAdd x lanes = x - BitVec.ofNat w (lanes.count true) := by
  induction lanes generalizing x with
  | nil => simp [waveAdd]
  | cons a lanes ih =>
    cases a <;> simp [waveAdd, ih, BitVec.ofNat_add, BitVec.sub_eq_add_neg, BitVec.neg_add]
    all_goals ac_rfl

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

private theorem minExt (a b : BitVec 16) :
    (if a.slt b then a else b).signExtend 32 =
    (minI32 (a.signExtend 32) (b.signExtend 32)).1 := by
  have bias (x : BitVec 16) :
      ((x.signExtend 32 ^^^ 2147483648).toNat : Int) = x.toInt + 2147483648 := by
    rw [BitVec.toNat_xor, show (2147483648 : BitVec 32).toNat = 2^31 by rfl, flipTop _ _ (by omega)]
    have h := BitVec.toInt_signExtend_of_le (x := x) (show 16 ≤ 32 by decide)
    rw [BitVec.toInt_eq_toNat_cond] at h
    split at h <;> split <;> omega
  simp only [minI32, BitVec.ult, BitVec.slt, decide_eq_true_eq]
  have := bias a
  have := bias b
  split <;> split <;> first | rfl | omega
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
    (a * b).extractLsb' 32 32 = 0 := by
  have bound : (a * b).toNat < 2^32 := by
    rw [BitVec.toNat_mul]
    exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) hp
  apply BitVec.toNat_inj.mp
  generalize (a * _) = p at bound ⊢
  change (p.toNat >>> 32) % 2^32 = 0
  rw [Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt bound]

private theorem unsignedSmall (v0 : BitVec 32) :
    integerMulLane 24 false true false v0 255 = 0 := by
  apply smallProduct ((v0 &&& 0xffffff#32).setWidth 64) 255#64
  rw [BitVec.toNat_setWidth, BitVec.toNat_and, show (255#64).toNat = 255 by rfl]
  have h : v0.toNat &&& (0xffffff#32).toNat < 2^24 :=
    Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
  omega

private theorem signedSmall (v0 : BitVec 32) :
    integerMulLane 24 true true false (v0 &&& 0x7fffff) 511 = 0 := by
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
  change (a * 511#64).extractLsb' 32 32 = 0
  apply smallProduct
  rw [show (511#64).toNat = 511 by rfl]
  omega

private theorem select3 (op : MinMax.Op) (s : Bool) (a b c : BitVec 32)
    (h : op = .min3 ∨ op = .max3) :
    MinMax.lane op s false a b c = a ∨ MinMax.lane op s false a b c = b ∨
    MinMax.lane op s false a b c = c := by
  rcases h with rfl | rfl <;> cases s <;>
    simp [MinMax.lane, MinMax.Op.readsC, MinMax.select, ArithBits.uminimum, ArithBits.umaximum] <;>
    grind [BitVec.xor_assoc]

private def factor24 (signed : Bool) (x : BitVec 32) : BitVec 64 :=
  if signed then (x.setWidth 24).signExtend 64 else (x.setWidth 24).setWidth 64

private theorem factorSigned (x : BitVec 32) :
    factor24 true x = Wide.extendInteger 24 true x := by
  change (x.setWidth 24).signExtend 64 =
    (((x &&& 0xffffff#32).setWidth 64 ^^^ 8388608#64) - 8388608#64)
  apply BitVec.toNat_inj.mp
  rw [BitVec.toNat_signExtend, BitVec.msb_eq_decide, BitVec.toNat_sub, BitVec.toNat_xor]
  simp only [BitVec.toNat_setWidth, BitVec.toNat_and, show (0xffffff#32).toNat = 2^24-1 by rfl,
    Nat.and_two_pow_sub_one_eq_mod, show (8388608#64).toNat = 2^23 by rfl]
  rw [flipTop _ _ (by omega)]
  split <;> split <;> simp_all <;> omega

private theorem factorUnsigned (x : BitVec 32) :
    factor24 false x = (x &&& 0xffffff#32).setWidth 64 := by
  apply BitVec.toNat_inj.mp
  simp only [factor24, Bool.false_eq_true, ite_false, BitVec.toNat_setWidth, BitVec.toNat_and,
    show (0xffffff#32).toNat = 2^24-1 by rfl, Nat.and_two_pow_sub_one_eq_mod]

private theorem mulhiSpec (signed : Bool) (x y : BitVec 32) :
    (factor24 signed x * factor24 signed y).extractLsb' 32 32 =
      integerMulLane 24 signed true false x y := by
  cases signed
  · rw [factorUnsigned, factorUnsigned]; rfl
  · rw [factorSigned, factorSigned]; rfl

private theorem squareHigh (x : BitVec 32) :
    integerMulLane 24 false true false (x <<< 16) (x <<< 16) &&& 2#32 = 0 := by
  rw [← mulhiSpec]
  let a := x.toNat % 256
  have ha : (factor24 false (x <<< 16)).toNat = a * 65536 := by
    simp [factor24, Nat.shiftLeft_eq, a]
    omega
  have h : a * a < 256 * 256 := Nat.mul_lt_mul_of_lt_of_lt (by unfold a; omega) (by unfold a; omega)
  have m : (a * a) % 4 < 2 := by
    rw [Nat.mul_mod]
    have : a % 4 < 4 := by omega
    generalize a % 4 = k at *
    exact (by decide : ∀ i : Fin 4, i.val * i.val % 4 < 2) ⟨k, this⟩
  apply BitVec.toNat_inj.mp
  simp [ha, Nat.shiftRight_eq_div_pow, show a * 65536 * (a * 65536) = a * a * 4294967296 by
    rw [Nat.mul_mul_mul_comm]]
  rw [show 2 = (2^2-1) &&& (2 : Nat) by decide, ← Nat.and_assoc, Nat.and_two_pow_sub_one_eq_mod]
  generalize (a * a) = p at *
  have two : ∀ i : Fin 2, i.val &&& 2 = 0 := by decide
  exact two ⟨_, by omega⟩

private theorem ldsBase (signed : Bool) (x y : BitVec 32)
    (hx : signed → x.toNat < 2^23) (hy : signed → y.toNat < 2^23) :
    integerMulLane 24 signed true false x y &&& 65535#32 =
      integerMulLane 24 signed true false x y := by
  have same (a : BitVec 32) (ha : signed → a.toNat < 2^23) :
      factor24 signed a = factor24 false a := by
    cases signed
    · rfl
    · apply BitVec.toNat_inj.mp
      have := ha rfl
      simp [factor24, BitVec.toNat_signExtend, BitVec.msb_eq_decide]
      omega
  rw [← mulhiSpec, same x hx, same y hy, mulhiSpec]
  exact unsignedHigh _ _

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

private theorem highNot (x : BitVec (32 + 32)) :
    (~~~x).extractLsb' 32 32 = ~~~(x.extractLsb' 32 32) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [BitVec.getLsbD_extractLsb', BitVec.getLsbD_not, hi, show 32 + i < 64 by omega]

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


def parse(text, *, dag_checks=None):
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
    prefixes = set().union(*(ps for _, ps in runs.values()))
    labels = re.compile(r"^\s*;\s*([\w-]+)-LABEL:[ \t]*(.*)$", re.M)
    for match in re.finditer(r"^define [^\n]*?@([\w.$-]+)\(.*?^}", text, re.M | re.S):
        # Some hand-written checks immediately precede the definition.
        start = text.rfind("\n\n", 0, match.start())
        pre = text[start + 2 if start >= 0 else 0 : match.start()]
        block = (
            pre
            if "-LABEL:" in pre
            and all(
                not line.strip() or line.lstrip().startswith(";")
                for line in pre.splitlines()
            )
            else ""
        ) + match[0]
        for prefix, label in labels.findall(block):
            if prefix not in prefixes:
                continue
            require(
                label.strip().removeprefix("{{^}}").removesuffix("{{.*$}}")
                in (match[1] + ":", "@" + match[1])
                or label.strip() == "name: " + match[1]
                and all("-stop-after=" in cmd for cmd, ps in runs.values() if prefix in ps),
                "unmatched function label for " + match[1],
            )
        blocks[match[1]] = block
    require(runs and blocks, "no usable RUN lines or functions")
    require(
        len(blocks) == len(re.findall(r"^\s*define\s", text, re.M)), "unparsed function"
    )

    # Inactive prefixes can label disabled tests outside any definition.
    # Active labels must still belong to a parsed function.
    def active_labels(body):
        return sum(key in prefixes for key, _ in labels.findall(body))

    require(
        text.count("-LABEL:") == len(labels.findall(text))
        and active_labels(text) == sum(map(active_labels, blocks.values())),
        "unmatched FileCheck label",
    )
    for prefix in sorted(prefixes):
        # Ignore dummy checks generated solely to consume unused prefixes.
        dummy = re.escape("{{.*}}")
        pattern = rf"^\s*;\s*{re.escape(prefix)}(?:-[A-Z0-9-]+)?:(?![ \t]*{dummy}\s*$)"
        count = len(re.findall(pattern, text, re.M))
        require(
            count == sum(len(re.findall(pattern, b, re.M)) for b in blocks.values()),
            "checks outside recognized functions",
        )
        dag = re.compile(rf"^\s*;\s*{re.escape(prefix)}-DAG:", re.M)
        if dag.search(text):
            require(dag_checks is not None, "unsupported FileCheck directive")
            dag_checks.update((fn, prefix) for fn, b in blocks.items() if dag.search(b))
        require(
            not re.search(
                rf"^\s*;\s*{re.escape(prefix)}-(?:SAME|EMPTY|COUNT-\d+):",
                text,
                re.M,
            ),
            "unsupported FileCheck directive",
        )
    return runs, blocks


def assembly_item(line, full):
    # Standalone comments can encode operands, stage transitions or spill
    # markers. Ignore the function header and the initial block description.
    line = line.strip()
    if full and line.startswith(";") and not line.startswith(("; @", "; %bb.0:")):
        return " ".join(line.split())
    op, _, comment = line.partition(";")
    if full and comment.lstrip().startswith("encoding:"):
        return f"{op.rstrip()} ; {comment.strip()}"
    return op.strip()


def checks(block, prefixes, *, full=False):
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
        value = assembly_item(value, full)
        if value and (full or not value.startswith("s_delay_alu ")):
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
    wide_logic = re.fullmatch(r"s_(and|or|xor|nand|xnor)_b64", op)
    if wide_logic:
        require(len(src) == 2, "expected two wide operands")
        xs = []
        for token in src:
            if token.startswith("s["):
                xs.append(operand(token, regs))
            else:
                require(re.fullmatch(r"0x[0-9a-f]+|[0-9]+", token), "unsupported wide operand")
                require(int(token, 0) < 1 << 64, "immediate outside i64")
                xs.append(token)
    else:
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
    elif wide_logic:
        a, b = xs
        expr = f"({wide_logic[1]}B ({a} : BitVec 64) ({b} : BitVec 64)).1"
    elif op == "s_bitset1_b32":
        (n,) = xs
        expr = f"bitset1 {regs.get(dst,dst)} {n}"
    elif op == "s_sext_i32_i16":
        (a,) = xs
        expr = f"sextI32I16 {a}"
    elif op == "s_min_i32":
        a, b = xs
        expr = f"(minI32 {a} {b}).1"
    elif op in (
        "v_mul_i32_i24_e32",
        "v_mul_u32_u24_e32",
        "v_mul_hi_i32_i24_e32",
        "v_mul_hi_u32_u24_e32",
    ):
        a, b = xs
        signed = "true" if "_i24_" in op else "false"
        high = "true" if "_hi_" in op else "false"
        expr = f"integerMulLane 24 {signed} {high} false {a} {b}"
    elif op == "s_movk_i32":
        (n,) = src
        require(re.fullmatch(r"0x[0-9a-f]{1,4}", n), "unsupported movk")
        expr = hex((int(n, 16) ^ 32768) - 32768 & 0xFFFFFFFF)
    elif op in ("s_xnor_b32", "s_nand_b32", "s_nor_b32", "s_not_b32"):
        require(
            len(xs) == (1 if op == "s_not_b32" else 2)
            and all(re.fullmatch(r"s\d+", x) for x in src),
            "expected scalar word operands",
        )
        expr = f"({op.split('_')[1]}B {' '.join(xs)}).1"
    elif op in ("v_xnor_b32_e32", "v_xnor_b32_e64"):
        a, b = xs
        expr = f"~~~({a} ^^^ {b})"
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
        "v_lshl_or_b32",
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
        elif op == "v_lshl_or_b32":
            expr = f"(shiftLane32 .left {b} {a}) ||| {c}"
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
        state = "(write v0 2177 0)"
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
            state = f"(write {state} (field {start} {width}) {bits})"
        return f"modeRoundF16F64 {state}"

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
        (64, rounding(prefix + a), rounding(prefix + b), "round"),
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


def exec_copy(a, b, tail):
    # The copy either moves across the branch or is folded into its VGPR users.
    copy = re.fullmatch(r"s_mov_b(32|64) (s\S+), (s\S+)", a[0])
    require(copy and len(a) >= 4 and len(b) >= 2, "unrecognized saved copy")
    dst, src = map(register_words, copy.group(2, 3))
    require(
        len(src) == len(dst) == int(copy[1]) // 32 and set(src).isdisjoint(dst),
        "invalid save copy",
    )
    require(
        a[2:4] == b[:2]
        and re.fullmatch(r"v_cmpx_eq_u32_e32 0, v\d+", b[0])
        and re.fullmatch(r"s_cbranch_execz \.LBB[0-9_]+", b[1])
        and tail[-2:] == [b[1].split()[1] + ":", "s_endpgm"],
        "unmatched EXEC paths",
    )
    mask = scalar_mask(a[1])
    require(
        mask & scalar_mask(copy[2]) == 0
        and mask & scalar_mask(copy[3]) == scalar_mask(copy[3]),
        "unexpected save overlap",
    )
    if b[2:] == [a[0]] and len(a) == 4:
        # Taken edge exits immediately. Fallthrough makes the same copy.
        rest = tail
    else:
        rest = []
        require(len(a) == len(b) + 2, "unmatched vector copies")
        for x, y in zip(a[4:], b[2:]):
            if x == y and x.startswith("s_load_b64 "):
                require(
                    not scalar_mask(x) & (mask | scalar_mask(copy[2])),
                    "overlapping load",
                )
                rest.append(x)
                continue
            m = re.fullmatch(
                r"v_(?:dual_mov_b32|mov_b32_e32) v\d+, (s\d+)(?: :: v_dual_mov_b32 v\d+, 0)?",
                x,
            )
            require(
                m and m[1] in dst and x.replace(m[1], src[dst.index(m[1])]) == y,
                "mismatched copy input",
            )
        require(
            not scalar_mask(" ".join(tail)) & scalar_mask(copy[2]),
            "live copy destination",
        )
        rest += tail
    _, _, _, pair = exec_save(a[1], a[2:4] + rest)
    return a + tail, b + tail, "forwarded copies and explicit SGPR reads", pair


def exec_save(save, tail):
    # Check both edges until a full overwrite or program exit. Reaching the
    # same PC again with the save still live adds no new explicit reads.
    saved = scalar_mask(save)
    require(
        re.fullmatch(r"s_mov_(?:b32 s\d+, exec_lo|b64 s\[\d+:\d+\], exec)", save)
        and bin(saved).count("1") == (2 if "b64" in save else 1),
        "invalid EXEC save",
    )
    require(tail and tail[-1] == "s_endpgm", "unterminated EXEC slice")
    labels = {line[:-1]: i for i, line in enumerate(tail) if line.endswith(":")}
    require(len(labels) == sum(x.endswith(":") for x in tail), "ambiguous branch")
    reads = 0
    work = [0]
    seen = set()
    while work:
        i = work.pop()
        if i in seen:
            continue
        seen.add(i)
        line = tail[i]
        if line == "s_endpgm":
            continue
        op, _, args = line.partition(" ")
        if op in ("s_cbranch_execz", "s_cbranch_scc1", "s_branch"):
            require(args in labels, "untracked EXEC branch")
            work.append(labels[args])
            if op == "s_branch":
                continue
        elif line.endswith(":"):
            pass
        elif op in (
            "s_load_b32",
            "s_load_b64",
            "s_load_dword",
            "s_load_dwordx2",
            "s_movk_i32",
            "s_mov_b32",
            "s_mov_b64",
            "v_add_co_u32",
        ):
            if op == "v_add_co_u32":
                vd, _, args = args.partition(", ")
                require(re.fullmatch(r"v\d+", vd), "invalid carry destination")
            dst, sep, src = args.partition(", ")
            require(
                sep and re.fullmatch(r"s(?:\d+|\[\d+:\d+\])", dst),
                "untracked SGPR destination",
            )
            size = 2 if op.endswith(("b64", "x2")) else 1
            require(bin(scalar_mask(dst)).count("1") == size, "incorrect write width")
            reads |= scalar_mask(src)
            if scalar_mask(dst) & saved == saved:
                continue
        else:
            require(
                op.startswith(
                    (
                        "v_cmpx_",
                        "v_permlanex16_b32",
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
                        "global_atomic_",
                        "global_store_",
                        "ds_add_",
                        "ds_sub_",
                        "v_lshlrev_",
                        "v_lshrrev_",
                        "v_bfe_",
                        "v_and_",
                    )
                )
                or op in ("s_setprio", "s_nop", "global_inv", "buffer_gl0_inv"),
                "unsupported operation before EXEC overwrite " + op,
            )
            reads |= scalar_mask(args)
        work.append(i + 1)
    require(not saved & reads, "saved EXEC may be live")
    lhs = f"((s0 &&& ~~~{hex(saved)}) ||| (s1 &&& {hex(saved)})) &&& {hex(reads)}"
    return (
        [save] + tail,
        tail,
        "explicit SGPR reads before overwrite",
        (128, lhs, f"s0 &&& {hex(reads)}"),
    )


def absolute_product(a, b):
    m = re.fullmatch(r"v_mul_(legacy|dx9_zero)_f32_e32 v0, v0, v1", a[0])
    require(m and len(a) == 2, "unrecognized legacy multiply")
    ref = "(v0.mul v1).abs"
    new = "(v0.abs.mul v1.abs)"
    mul = f"v_mul_{m[1]}_f32_e64 v0, |v0|, |v1|"
    if a[1] == "v_and_b32_e32 v0, 0x7fffffff, v0":
        require(b == [mul], "invalid abs multiply")
    elif a[1] == "v_sub_f32_e64 v0, |v0|, v2":
        require(b == [mul, "v_sub_f32_e32 v0, v0, v2"], "invalid legacy subtract")
        ref, new = [f"Exact.sub .nearestEven {x} v2" for x in (ref, new)]
    else:
        raise ValueError("unsupported legacy product use")
    return a, b, "absolute product before rounding", ("Exact", ref, new)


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
    inst = re.fullmatch(
        r"v_(?:fma_(?:legacy|dx9_zero)|mad_legacy)_f32 v0, (\S+), (\S+), (\S+)", line
    )
    require(inst, "expected legacy FMA")

    def source(token):
        arg = re.fullmatch(r"(-?)(\|?)(v[012])\2", token)
        require(arg, "unsupported FMA modifier")
        return arg[3] + (".abs" if arg[2] else "") + (".negate" if arg[1] else "")

    actual = "Exact.fma .nearestEven " + " ".join(map(source, inst.groups()))
    return ir, ops, "contracted sum for normal inputs", ("Exact", ref, actual)


def packed_fma_inputs(a, b):
    def operands(lines):
        regs = {f"v{i}": f"v{i}" for i in range(6)}
        out = {}
        for line in lines:
            if line == "s_mov_b32 s0, 0xffff0000":
                continue
            m = re.fullmatch(
                r"v_dual_lshlrev_b32 (v\d+), 16, (v\d+) :: v_dual_bitop2_b32 (v\d+), s0, (v\d+) bitop3:0x40",
                line,
            )
            if m:
                require(
                    m[1] != m[3] and m[2] in regs and m[4] in regs,
                    "invalid BF16 expansion",
                )
                require(not {m[1], m[3]} & out.keys(), "overwritten FMA result")
                regs[m[1]], regs[m[3]] = (
                    f"({regs[m[2]]} <<< 16)",
                    f"({regs[m[4]]} &&& 0xffff0000)",
                )
                continue
            require(line.startswith("v_pk_fma_f32 "), "unexpected packed operation")
            dst, x, y, z = map(words, line.split(" ", 1)[1].split(", "))
            require(all(w in regs for w in x + y + z), "untracked FMA word")
            for w, i, j, k in zip(dst, x, y, z):
                require(w not in out, "duplicate FMA word")
                out[w] = regs[i], regs[j], regs[k]
            for w in dst:
                regs.pop(w, None)
        require(set(out) == {"v0", "v1", "v2", "v3"}, "missing FMA lane")
        return tuple(x for w in sorted(out) for x in out[w])

    return a, b, "four FMA operand triples", (32, operands(a), operands(b))


def clean_return(ops):
    require(
        ops and ops[-1] in ("s_setpc_b64 s[30:31]", "s_set_pc_i64 s[30:31]"),
        "missing return",
    )
    return [x for x in ops[:-1] if not x.startswith(("s_wait", "s_nop "))]


def fdot2(ir, fn, cmd, ops):
    target = re.fullmatch(
        r"; RUN: llc -mtriple=amdgpu(9\.06|9\.50|11\.00) -denormal-fp-math=ieee < %s",
        cmd.strip(),
    )
    require(target, "unsupported DOT2 configuration")
    arch = target[1]
    require(arch != "9.06", "no exact GFX906 DOT2 model")
    minimum = any("@llvm.minnum.f32" in x for x in ir)
    extra = ", float %y" if minimum else ""
    use = (
        "%r = call float @llvm.minnum.f32(float %s0, float %y)\nret float %r"
        if minimum
        else "%c = call float @llvm.canonicalize.f32(float %s0)\nret float %c"
    )
    require(
        ir == f"""define float @{fn}(<2 x half> %a, <2 x half> %b, float %acc{extra}) {{
%a0 = extractelement <2 x half> %a, i64 0
%a1 = extractelement <2 x half> %a, i64 1
%b0 = extractelement <2 x half> %b, i64 0
%b1 = extractelement <2 x half> %b, i64 1
%ea0 = fpext half %a0 to float
%ea1 = fpext half %a1 to float
%eb0 = fpext half %b0 to float
%eb1 = fpext half %b1 to float
%m1 = fmul contract float %ea1, %eb1
%m0 = fmul contract float %ea0, %eb0
%s1 = fadd contract float %m1, %acc
%s0 = fadd contract float %m0, %s1
{use}
}}""".splitlines(),
        "unexpected contracted DOT2 inputs or use",
    )
    dot, delay = (
        ("v_dot2c_f32_f16_e32", "s_nop 1" if minimum else "s_nop 2")
        if arch == "9.50"
        else ("v_dot2acc_f32_f16", "s_delay_alu instid0(VALU_DEP_1)")
    )
    require(
        ops == [
            "s_waitcnt vmcnt(0) expcnt(0) lgkmcnt(0)",
            f"{dot} v2, v0, v1",
            *(["v_max_f32_e32 v0, v3, v3"] if minimum else []),
            delay,
            "v_min_f32_e32 v0, v2, v0" if minimum else "v_mov_b32_e32 v0, v2",
            "s_setpc_b64 s[30:31]",
        ],
        "unexpected DOT2 accumulator or consumer",
    )
    return arch


def clamp_select(ir, lines):
    # Treat each recognized clamp as the same unary function. Keep the IR
    # operand order independent of the reversed cndmask sources.
    args = re.fullmatch(
        r"define float @\w+\(float (%\w+), float (%\w+), i1 (%\w+)\) \{", ir[0]
    )
    require(
        args and len(set(args.groups())) == 3 and ir[-1] == "}",
        "unsupported clamp inputs",
    )
    values = dict(zip(args.groups()[:2], ("v0", "v1")))
    for line in ir[1:-2]:
        dst, sep, op = line.partition(" = ")
        require(
            sep and re.fullmatch(r"%\w+", dst) and dst not in values and dst != args[3],
            "invalid clamp definition",
        )
        mx = re.fullmatch(
            r"call float @llvm\.maxnum\.f32\(float (%\w+), float 0\.0\)", op
        )
        mn = re.fullmatch(
            r"call float @llvm\.minnum\.f32\(float (%\w+), float 1\.0\)", op
        )
        med = re.fullmatch(
            r"call float @llvm\.amdgcn\.fmed3\.f32\(float (%\w+), float 0\.0, float 1\.0\)",
            op,
        )
        sel = re.fullmatch(r"select i1 (%\w+), float (%\w+), float (%\w+)", op)
        add = re.fullmatch(r"fadd float (%\w+), (%\w+)", op)
        if mx or mn or med:
            x = values.get((mx or mn or med)[1], "")
            if mn:
                require(x.startswith("max "), "unmatched minnum")
                x = x[4:]
            require(x in ("v0", "v1"), "unknown clamp input")
            values[dst] = f"max {x}" if mx else f"(clampF {x})"
        else:
            require(add or (sel and sel[1] == args[3]), "unsupported clamp operation")
            x, y = (sel or add).groups()[-2:]
            require(x in values and y in values, "unknown select operand")
            values[dst] = (
                f"(if v2.getLsbD 0 then {values[x]} else {values[y]})"
                if sel
                else f"(addF {values[x]} {values[y]})"
            )
    ret = re.fullmatch(r"ret float (%\w+)", ir[-2])
    require(ret and ret[1] in values, "missing clamp return")
    ref = values[ret[1]]
    require(
        "max " not in ref and "if " in ref and "clampF " in ref,
        "incomplete clamp select",
    )
    ops = clean_return(lines)
    cond = ["v_and_b32_e32 v2, 1, v2", "v_cmp_eq_u32_e32 vcc_lo, 1, v2"]

    def clamp(i):
        return f"v_max_num_f32_e64 v{i}, v{i}, v{i} clamp"

    if ops == cond + ["v_cndmask_b32_e32 v0, v1, v0, vcc_lo", clamp(0)]:
        actual = "clampF (if v2 &&& 1#32 = 1#32 then v0 else v1)"
    else:
        require(
            ops
            == [clamp(0), clamp(1)]
            + cond
            + ["v_cndmask_b32_e32 v1, v1, v0, vcc_lo", "v_add_f32_e32 v0, v1, v0"],
            "unsupported clamp sequence",
        )
        actual = (
            "addF (if v2 &&& 1#32 = 1#32 then clampF v0 else clampF v1) (clampF v0)"
        )
    return ir, lines, "select with a shared clamp", (32, ref, actual)


def overflow_mode(ir, lines):
    # Check the mode at the conversion, intervening FP instructions or
    # call, and return. A call may leave the bit in either state.
    required, events = [], []
    require(ir[-2].startswith("ret ") and ir[-1] == "}", "missing FP8 return")
    for line in ir[1:-1]:
        if "@llvm.convert.to.arbitrary.fp." in line:
            require(
                re.fullmatch(
                    r'%[\w.]+ = call (?:i8|<2 x i8>) @llvm\.convert\.to\.arbitrary\.fp\.(?:i8\.f32|v2i8\.v2f32)\((?:float|<2 x float>) %[\w.]+, metadata !"Float8E4M3FN", metadata !"round.tonearest", i1 true\)',
                    line,
                ),
                "unexpected saturation request",
            )
            required.append("v_cvt_pk_fp8_f32")
        elif " = uitofp i16 " in line:
            required.append("v_cvt_f32_u32_e32")
        elif " = fmul float " in line:
            required.append("v_mul_f32_e32")
        elif line.startswith("call void @"):
            required.append("s_swap_pc_i64")
        elif line.startswith("ret "):
            required.append("return")
        else:
            require(
                re.fullmatch(r"%[\w.]+ = (?:bitcast|insertelement|zext) .+", line),
                "untracked FP operation",
            )
    require(required.count("s_swap_pc_i64") <= 1, "multiple calls")
    ops = clean_return(lines)
    seen = []
    for line in ops:
        write = re.fullmatch(
            r"s_setreg_imm32_b32 hwreg\(HW_REG_WAVE_MODE, 23, 1\), ([01])", line
        )
        op = line.split()[0]
        if write:
            events.append(f"some (field 23 1, {write[1]})")
        elif op in required:
            seen.append(op)
            events.append("none")
            if op == "s_swap_pc_i64":
                events.append("some (field 23 1, s0)")
        else:
            require(
                op
                in (
                    "v_and_b32_e32",
                    "s_mov_b32",
                    "s_or_saveexec_b32",
                    "scratch_store_b32",
                    "scratch_load_b32",
                    "v_writelane_b32",
                    "v_readlane_b32",
                    "s_add_co_i32",
                    "s_get_pc_i64",
                    "s_add_nc_u64",
                    "s_load_b64",
                )
                and "mode" not in line.lower(),
                "untracked mode instruction",
            )
    require(
        seen + ["return"] == required and "v_cvt_pk_fp8_f32" in seen,
        "changed FP operations",
    )
    ref, actual = mode_trace(
        ["1" if op == "v_cvt_pk_fp8_f32" else "0" for op in required], events + ["none"]
    )
    return (
        ir,
        lines,
        "MODE[23] at FP operations and call boundaries",
        ("List (BitVec 1)", ref, actual),
    )


def fp8_conversion(ir):
    m = re.fullmatch(
        r'define (i8|<[24] x i8>) @\w+\((half|float|<[24] x (?:half|float)>) (%\w+)\) \{ (%\w+) = call \1 @llvm\.convert\.to\.arbitrary\.fp\.([\w.]+)\(\2 \3, metadata !"(Float8E4M3FN|Float8E5M2)", metadata !"round\.tonearest", i1 true\) ret \1 \4 \}',
        " ".join(ir),
    )
    require(m, "unsupported FP8 use")
    n = int(m[1][1]) if m[1] != "i8" else 1
    half = "half" in m[2]
    vec = f"v{n}" if n > 1 else ""
    ty = "f16" if half else "f32"
    require(
        m[5] == f"{vec}i8.{vec}{ty}"
        and m[2]
        == (
            ("half" if half else "float")
            if n == 1
            else f"<{n} x {'half' if half else 'float'}>"
        ),
        "FP8 type mismatch",
    )
    fmt = "fp8" if m[6] == "Float8E4M3FN" else "bf8"
    return n, half, fmt


def bf8_constant(ir, b):
    scalar = re.fullmatch(
        r"define i8 @\w+\(\) \{ (%\w+) = call i8 @llvm\.convert\.to\.arbitrary\.fp\.i8\.f32\("
        r'float \+inf, metadata !"Float8E5M2", metadata !"round\.tonearest", i1 (true|false)\) ret i8 \1 \}',
        " ".join(ir),
    )
    vector = re.fullmatch(
        r"define i16 @\w+\(\) \{ (%\w+) = call <2 x i8> @llvm\.convert\.to\.arbitrary\.fp\.v2i8\.v2f16\( "
        r'<2 x half> <half \+inf, half -inf>, metadata !"Float8E5M2", metadata !"round\.tonearest", i1 (true|false)\) '
        r"(%\w+) = bitcast <2 x i8> \1 to i16 ret i16 \3 \}",
        " ".join(ir),
    )
    require(scalar or vector, "unsupported BF8 constant")
    sat = (scalar or vector)[2]
    width = 8 if scalar else 16
    ops = clean_return(b)
    mov = len(ops) == 1 and re.fullmatch(r"v_mov_b32_e32 v0, (0x[0-9a-f]{1,8})", ops[0])
    require(mov, "expected a single BF8 immediate")
    actual = int(mov[1], 16) & ((1 << width) - 1)
    expected = 0x7B if sat == "true" else 0x7C
    if vector:
        expected |= (expected | 128) << 8
    return ir, b, f"low {width} bits", ("bf8_constant", width, sat, actual, expected)


FP8_MODE = "s_setreg_imm32_b32 hwreg(HW_REG_WAVE_MODE, 23, 1), "


def fp8_call(ir, b, *, gfx13=False, check_zero=False):
    # Follow the zero-extended byte up to the call. Check the GOT load and
    # its wait separately from arithmetic on the original v0.
    m = re.fullmatch(
        r'define void @\w+\(float (%\w+)\) \{ (%\w+) = call i8 @llvm\.convert\.to\.arbitrary\.fp\.i8\.f32\('
        r'float \1, metadata !"Float8E4M3FN", metadata !"round\.tonearest", i1 true\) '
        r'(%\w+) = zext i8 \2 to i32 call void @(\w+)\(i32 \3\) ret void \}',
        " ".join(ir),
    )
    require(m, "unsupported FP8 call argument")
    call = "s_swap_pc_i64 s[30:31], s[0:1]"
    require(b.count(call) == 1, "missing or ambiguous FP8 call")
    ops = b[:b.index(call)]
    setup = [
        "s_wait_loadcnt_dscnt 0x0",
        *(["s_wait_expcnt 0x0", "s_wait_samplecnt 0x0"] if gfx13 else []),
        "s_wait_kmcnt 0x0",
        "s_mov_b32 s0, s33",
        "s_mov_b32 s33, s32",
        "s_or_saveexec_b32 s1, -1",
        "scratch_store_b32 off, v40, s33 nv",
        *([] if gfx13 else ["s_wait_xcnt 0x0"]),
        "s_mov_b32 exec_lo, s1",
        "v_writelane_b32 v40, s0, 2",
        "v_writelane_b32 v40, s30, 0",
        "s_add_co_i32 s32, s32, 16",
        "v_writelane_b32 v40, s31, 1",
    ]
    require(ops[:len(setup)] == setup, "unexpected FP8 call setup")
    ops = ops[len(setup):]
    address = [
        "s_get_pc_i64 s[0:1]",
        f"s_add_nc_u64 s[0:1], s[0:1], {m[4]}@gotpcrel+4",
    ]
    load = "s_load_b64 s[0:1], s[0:1], 0x0 nv"
    extend = ["v_and_b32_e32 v0, 0xff, v0", "s_wait_kmcnt 0x0"]
    if gfx13:
        require(
            ops == [
                *address,
                FP8_MODE + "1",
                "v_cvt_pk_fp8_f32 v0, v0, v0",
                load,
                *extend,
                FP8_MODE + "0",
            ],
            "unexpected FP8 hardware call argument or callee",
        )
        ref = "((convert8 false true v0).setWidth 32)"
        byte = "convert8 false (modeFp16Ovfl (write mode (field 23 1) 1)) v0"
        packed = f"((s0.setWidth 16) ++ {byte} ++ {byte})"
        actual = f"({packed} &&& ((BitVec.allOnes 8).setWidth 32))"
        return ir, b, "zero-extended FP8 argument", (32, ref, actual, "fp8")
    require(ops[-2:] == extend, "unexpected FP8 call extension")
    require(address[0] in ops, "missing FP8 call address")
    i = ops.index(address[0])
    require(
        ops[i:i + 3] == [*address, load]
        and all(op.startswith("v_") and not re.search(r"\bs[01]\b", op) for op in ops[i + 3:-2]),
        "unsupported FP8 callee",
    )
    code, nan = fp8_selection(ops[:i] + ops[i + 3:-2], ["v0"], False, check_zero=check_zero)
    return ir, b, "FP8 +/-Inf call argument", ("infinity", 32, "fp8", code, nan, 0x7E)


def check_fp8_multiply_ir(ir):
    options = r', metadata !"Float8E4M3FN", metadata !"round\.tonearest", i1 true\)'
    require(
        re.fullmatch(
            r'define <2 x i8> @\w+\(<2 x float> (%\w+), float (%\w+)\) \{ '
            r'(%[\w.]+) = call <2 x i8> @llvm\.convert\.to\.arbitrary\.fp\.v2i8\.v2f32\(<2 x float> \1'
            + options
            + r' (%\w+) = bitcast <2 x i8> \3 to i16 (%\w+) = uitofp i16 \4 to float '
            r'(%\w+) = fmul float \2, \5 '
            r'(%[\w.]+) = call i8 @llvm\.convert\.to\.arbitrary\.fp\.i8\.f32\(float \6'
            + options
            + r' (%\w+) = insertelement <2 x i8> \3, i8 \7, i64 1 ret <2 x i8> \8 \}',
            " ".join(ir),
        ),
        "unsupported FP8 multiply chain",
    )


def fp8_multiply(ir, b, *, check_zero=False):
    # The software check treats the product as a fresh input.
    check_fp8_multiply_ir(ir)
    ops = clean_return(b)
    pack = "v_bitop3_b16 v0.l, v0.l, v1.l, 0xff bitop3:0xec"
    require(ops.count(pack) == 1, "missing FP8 pair")
    i = ops.index(pack)
    require(
        ops[i + 1:i + 4] == [
            "v_cvt_u32_u16_e32 v1, v0.l",
            "v_cvt_f32_u32_e32 v1, v1",
            "v_mul_f32_e32 v1, v2, v1",
        ]
        and not any(re.search(r"\bv2\b", x) for x in ops[:i])
        and not any(re.search(r"\bv0\b", x) for x in ops[i + 4:]),
        "changed FP8 multiply inputs or live low byte",
    )
    first = fp8_selection(ops[:i], ["v0", "v1"], False, check_zero=check_zero)
    last = fp8_selection(ops[i + 4:], ["v1"], False, check_zero=check_zero)
    require(first == last, "different FP8 selections around multiply")
    return ir, b, "FP8 +/-Inf at each conversion", ("infinity", 32, "fp8", *first, 0x7E)


def fp8_infinity(ir, b, *, check_zero=False):
    # Trace special values only. An opaque result kills the old
    # destination. It can feed the unselected arm of the class test.
    # The selected bytes are independent of exception behavior. Keep the
    # strict attribute on the reported IR and out of hardware pack checks.
    signature = re.sub(r" strictfp \{$", " {", ir[0])
    n, half, fmt = fp8_conversion([signature, *ir[1:]])
    require(n == 1 or n == (2 if half else 4), "unsupported infinity lanes")
    width = 16 if half else 32
    inputs = ["v0.l", "v0.h"][:n] if half else [f"v{i}" for i in range(n)]
    code, nan = fp8_selection(clean_return(b), inputs, half, check_zero=check_zero)
    limit = 0x7B if fmt == "bf8" else 0x7E
    return ir, b, f"{fmt} +/-Inf only", ("infinity", width, fmt, code, nan, limit)


def fp8_nan_cases(result):
    # The ordered comparison selects the same immediate for every NaN.
    # E4M3FN has no signaling encoding.
    ir, b, _, (_, width, fmt, _, nan, _) = result
    classes = [("quiet", (0x7E, 0x7F) if fmt == "bf8" else (0x7F,))]
    if fmt == "bf8":
        classes.append(("signaling", (0x7D,)))
    for category, codes in classes:
        matches = (nan & 0x7F) in codes
        pair = ("fp8_nan", width, fmt, nan, category, matches)
        yield ir, b, f"{fmt} {category} NaN", pair


def fp8_selection(ops, inputs, half, *, check_zero):
    n = len(inputs)
    width = 16 if half else 32
    regs = {reg: ("input", i) for i, reg in enumerate(inputs)}
    if n == 2 and half:
        require(
            ops[-2:]
            == [
                "v_bitop3_b16 v0.l, v0.l, v1.l, 0xff bitop3:0xec",
                "v_and_b16 v1.l, v0.h, 0xff",
            ],
            "unsupported result packing",
        )
        ops = ops[:-2]

    # The packed high half uses bit 31 of the full input word. Every other
    # vector write must use the same register width as the source format.
    def step(inst):
        op, _, args = inst.partition(" ")
        dst, *src = args.split(", ")
        require(
            re.fullmatch(r"(?:[vs]\d+|vcc_lo|v\d+\.[lh])", dst),
            "invalid FP8 destination",
        )
        if n == 2 and not half and inst == "v_lshlrev_b16 v1.l, 8, v1.l":
            return {"v1": ("shifted", regs.get("v1"))}
        if n == 4:
            # Follow the low byte of each returned VGPR. The middle two
            # bytes are routed through the low and high halves of v1.
            if op == "v_lshlrev_b16" and src == ["8", dst] and dst in ("v1.l", "v3.l"):
                return {dst[:2]: ("shifted", regs.get(dst[:2]))}
            if inst == "v_bitop3_b16 v2.l, v2.l, v3.l, 0xff bitop3:0xec":
                return {"v2": ("pack", regs.get("v2"), regs.get("v3"))}
            if inst == "v_mov_b16_e32 v1.h, v2.l":
                return {"v1": ("concat", regs.get("v1"), regs.get("v2"))}
            if inst == "v_lshrrev_b32_e32 v1, 8, v1":
                return {"v1": ("middle", regs.get("v1"))}
            if inst == "v_dual_lshlrev_b32 v3, 16, v2":
                return {"v3": ("upper", regs.get("v2"))}
            if inst == "v_dual_lshrrev_b32 v3, 24, v3":
                return {"v3": ("last", regs.get("v3"))}
            if inst == "v_bitop3_b16 v0.l, v0.l, v1.l, 0xff bitop3:0xec":
                return {"v0": ("first", regs.get("v0"), regs.get("v1"))}
            if op == "v_dual_cndmask_b32" and len(src) == 2:
                src.append("vcc_lo")
        if op == "v_lshrrev_b32_e32" and half:
            require(
                n == 2
                and src == ["31", "v0"]
                and regs.get("v0.h") == ("input", 1)
                and re.fullmatch(r"v\d+", dst),
                "invalid packed sign",
            )
            return {dst + ".l": ("top", 1), dst + ".h": None}
        require(
            not dst.startswith("v") or dst == "vcc_lo" or ("." in dst) == half,
            "overlapping FP8 write",
        )
        if op.startswith("v_"):
            require(
                re.search(rf"(?:[iufb]{width})(?:_e(?:32|64))?$", op),
                "unexpected FP8 instruction width",
            )
        value = None
        if op == "s_mov_b32" and src == ["0x80"] and dst.startswith("s"):
            value = ("mask",)
        elif op == "s_mov_b32" and src == ["0x7e"] and dst.startswith("s"):
            value = ("limit",)
        elif (
            op in ("v_dual_lshrrev_b32", "v_lshrrev_b32_e32", "v_lshrrev_b16")
            and len(src) == 2
        ):
            x = regs.get(src[1])
            if src[0] == str(width - 8) and x and x[0] == "input":
                value = ("shift", x[1])
        elif op == "v_dual_bitop2_b32" and len(src) == 2:
            x = regs.get(src[1].removesuffix(" bitop3:0x40"))
            if (
                src[1].endswith(" bitop3:0x40")
                and regs.get(src[0]) == ("mask",)
                and x
                and x[0] == "shift"
            ):
                value = ("sign", x[1])
            if src[1].endswith(" bitop3:0x54") and regs.get(src[0]) == ("limit",):
                x = regs.get(src[1].removesuffix(" bitop3:0x54"))
                if x and x[0] == "sign":
                    value = ("candidate", x[1], 0x7E)
        elif op == "v_and_b32_e32" and len(src) == 2:
            x = regs.get(src[1])
            if src[0] == "0x80" and x and x[0] == "shift":
                value = ("sign", x[1])
        elif op == "v_and_b16" and len(src) == 2:
            x = regs.get(src[0])
            if src[1] == "0x80" and x and x[0] == "shift":
                value = ("sign", x[1])
        elif op == "v_lshlrev_b16" and len(src) == 2:
            if src[0] == "7" and regs.get(src[1]) == ("top", 1):
                value = ("sign", 1)
            if src == ["8", "v0.h"] and dst == "v1.l":
                value = ("shifted", regs.get("v0.h"))
        elif op in ("v_or_b32_e32", "v_or_b16") and len(src) == 2:
            reg, code = src if half else reversed(src)
            x = regs.get(reg)
            if x and x[0] == "sign" and re.fullmatch("0x[0-7][0-9a-f]", code):
                value = ("candidate", x[1], int(code, 16))
        elif op in (f"v_cmp_eq_f{width}_e32", f"v_cmp_eq_f{width}_e64") and len(src) == 2:
            x = regs.get(src[1])
            if src[0] == "0" and x and x[0] == "input":
                value = ("zero", x[1])
        elif op == f"v_cmp_class_f{width}_e64" and len(src) == 2:
            x = regs.get(src[0])
            if x and x[0] == "input" and src[1] == "0x204":
                value = ("inf", x[1])
        elif op == f"v_cmp_o_f{width}_e32" and len(src) == 2:
            x = regs.get(src[0])
            if x and x[0] == "input" and src[0] == src[1]:
                value = ("ordered", x[1])
        elif (
            op
            in (
                "v_cndmask_b32_e32",
                "v_cndmask_b32_e64",
                "v_cndmask_b16",
                "v_dual_cndmask_b32",
            )
            and len(src) == 3
        ):
            x, pred = regs.get(src[1]), regs.get(src[2])
            if x and x[0] == "sign" and pred == ("zero", x[1]):
                value = ("signed_zero", x[1])
            if x and x[0] == "candidate" and pred == ("inf", x[1]):
                # Only the zero proof depends on the false arm of the infinity test.
                if not check_zero or regs.get(src[0]) == ("signed_zero", x[1]):
                    value = ("selected", x[1], x[2])
            if (
                x
                and x[0] == "selected"
                and pred == ("ordered", x[1])
                and re.fullmatch("0x[0-9a-f]{2}", src[0])
            ):
                value = ("result", x[1], x[2], int(src[0], 16))
        else:
            require(
                re.fullmatch(
                    r"s_(?:and|or|mov)_b32|v_(?:dual_)?(?:frexp_(?:exp_i\d+|mant)_f\d+|"
                    r"(?:add_nc|sub_nc|min|bfe)_u\d+|cmp_(?:lt|eq|gt|ne)_[iuf]\d+|"
                    r"(?:lshlrev|bitop3|and|or3|cndmask)_b\d+)(?:_e32|_e64)?",
                    op,
                )
                or (op == "v_add_co_ci_u32_e64" and src[:1] == ["null"]),
                "unsupported FP8 operation " + op,
            )
        return {dst: value}

    for line in ops:
        writes = {}
        parts = line.split(" :: ")
        require(
            len(parts) == 1
            or (len(parts) == 2 and all(part.startswith("v_dual_") for part in parts)),
            "unsupported FP8 bundle",
        )
        for inst in parts:
            out = step(inst)
            require(not writes.keys() & out.keys(), "overlapping FP8 destinations")
            writes.update(out)
        regs.update(writes)
    lo = regs.get(inputs[0])
    if n == 4:
        require(lo and lo[0] == "first", "missing first pair")
        lo = lo[1]
    require(
        lo and lo[:2] == ("result", 0),
        "unresolved signed zero selection" if check_zero else "unresolved infinity selection",
    )
    if n == 2 and not half:
        require(
            regs.get("v1") == ("shifted", ("result", 1, *lo[2:])),
            "unresolved packed FP8 high byte",
        )
    if n == 2 and half:
        hi = regs.get("v0.h")
        require(
            hi == ("result", 1, *lo[2:]) and regs.get("v1.l") == ("shifted", hi),
            "unresolved second FP8 selection",
        )
    if n == 4:
        one, two, three = [("result", i, *lo[2:]) for i in range(1, 4)]
        upper = ("pack", two, ("shifted", three))
        middle = ("concat", ("shifted", one), upper)
        require(
            regs["v0"] == ("first", lo, middle)
            and regs["v1"] == ("middle", middle)
            and regs["v2"] == upper
            and regs["v3"] == ("last", ("upper", upper)),
            "unresolved four-lane FP8 selections",
        )
    return lo[2:]


def fp8_product(ir, b):
    check_fp8_multiply_ir(ir)
    require(
        clean_return(b) == [
            FP8_MODE + "1",
            "v_cvt_pk_fp8_f32 v0, v0, v1",
            "v_and_b32_e32 v1, 0xffff, v0",
            FP8_MODE + "0",
            "v_cvt_f32_u32_e32 v1, v1",
            "v_mul_f32_e32 v1, v2, v1",
            FP8_MODE + "1",
            "v_cvt_pk_fp8_f32 v1, v1, v1",
            FP8_MODE + "0",
        ],
        "unsupported FP8 multiply dataflow",
    )
    # The upper bits of each packed result are unconstrained. Use
    # the same multiply function on both sides.
    conv = "convert8 false (modeFp16Ovfl (write mode (field 23 1) 1))"
    lo = "(convert8 false true v0)"
    bits = f"((convert8 false true v1 ++ {lo}).setWidth 32)"
    src = f"(mulF v2 (uintToF32 {bits}))"
    packed = f"((s0.setWidth 16) ++ {conv} v1 ++ {conv} v0)"
    product = f"(mulF v2 (uintToF32 ({packed} &&& 0xffff)))"
    high = f"((s1.setWidth 16) ++ {conv} {product} ++ {conv} {product})"
    ref = (f"({lo}.setWidth 32)", f"((convert8 false true {src}).setWidth 32)")
    result = tuple(f"(({x}.setWidth 8).setWidth 32)" for x in (packed, high))
    return ir, b, "FP8 multiply result bytes", (32, ref, result, "fp8")


def saturated_pack(ir, b):
    ops = clean_return(b)
    mode = FP8_MODE
    require(mode + "1" in ops, "software FP8 rounding not modeled")
    n, half, fmt = fp8_conversion(ir)
    ty = "f16" if half else "f32"
    op = f"v_cvt_pk_{fmt}_{ty}"
    require(ops[0] == mode + "1" and ops[-1] == mode + "0", "missing FP8 mode bracket")
    if half:
        require(
            n in (1, 2)
            and ops[1:-1]
            == [op + "_e64 v0, v0"] + ["v_lshrrev_b16 v1, 8, v0"] * (n - 1),
            "unexpected half conversion",
        )
        inputs = [
            "(Half.f16ToF32 (v0.setWidth 16))",
            "(Half.f16ToF32 ((v0 >>> 16).setWidth 16))",
        ]
    elif n == 1:
        require(ops[1:-1] == [op + " v0, v0, v0"], "unexpected scalar conversion")
        inputs = ["v0", "v0"]
    else:
        require(
            n == 4
            and ops[1:-1]
            == [
                op + " v3, v2, v3",
                op + " v0, v0, v1",
                "s_mov_b32 s0, 0xffff",
                "v_dual_lshlrev_b32 v1, 16, v3 :: v_dual_bitop2_b32 v2, s0, v3 bitop3:0x40",
                "v_bfe_u32 v3, v3, 8, 8",
                "v_and_or_b32 v0, v0, 0xffff, v1",
                "v_lshrrev_b32_e32 v1, 8, v0",
            ],
            "unexpected packed conversion",
        )
        inputs = ["v0", "v1", "v2", "v3"]
    # The unused upper half of each packed result is arbitrary.
    bf8 = str(fmt == "bf8").lower()
    ref = tuple(f"((convert8 {bf8} true {x}).setWidth 32)" for x in inputs)
    convert = f"convert8 {bf8} (modeFp16Ovfl (write mode (field 23 1) 1))"

    def pack(i):
        return f"((s{i}.setWidth 16) ++ {convert} {inputs[i+1]} ++ {convert} {inputs[i]})"

    lo = pack(0)
    actual = [lo, f"({lo} >>> 8)"]
    if n == 4:
        hi = pack(2)
        mask = "((BitVec.allOnes 16).setWidth 32)"
        word = f"(({lo} &&& {mask}) ||| ({hi} <<< 16))"
        actual = [word, f"({word} >>> 8)", f"({hi} &&& {mask})", f"({hi} >>> 8)"]
    result = tuple(f"(({x}.setWidth 8).setWidth 32)" for x in actual[:n])
    return ir, b, f"{fmt} saturated result bytes", (32, ref[:n], result, "fp8")


def packed_bfloat(ir, ops):
    # Track each lane through the optional F64 round-to-odd correction and
    # software RNE idiom. The theorem covers packing given converted lanes.
    store = ir[0].startswith("define void ")
    if store:
        require(
            re.fullmatch(
                r"define void @\w+\(<4 x float> (%\w+), ptr addrspace\(1\) (%\w+)\) \{ (%\w+) = fptrunc <4 x float> \1 to <4 x bfloat> store <4 x bfloat> \3, ptr addrspace\(1\) \2 ret void \}",
                " ".join(ir),
            ),
            "unsupported BF16 store",
        )
        n, double = 4, False
    else:
        m = re.fullmatch(
            r"define <(3|4|8|16) x (i16|bfloat)> @\w+\(<\1 x (float|double)> (%\w+)\) \{ (%\w+) = fptrunc <\1 x \3> \4 to <\1 x bfloat> (?:(%\w+) = bitcast <\1 x bfloat> \5 to <\1 x i16> )?ret <\1 x \2> (%\w+) \}",
            " ".join(ir),
        )
        require(
            m and bool(m[6]) == (m[2] == "i16") and m[7] == (m[6] or m[5]),
            "unsupported BF16 return",
        )
        n, double = int(m[1]), m[3] == "double"
    lines = clean_return(ops)
    first = 0
    if store:
        require(
            lines
            and re.fullmatch(
                r"global_store_(b64|dwordx2) v\[4:5\], v\[2:3\], off", lines.pop()
            ),
            "unsupported BF16 store operands",
        )
        first = 2
    regs = {}
    for i in range(n):
        if double:
            regs[f"v{2*i}"], regs[f"v{2*i+1}"] = ("lo", i), ("hi", i)
        else:
            regs[f"v{i}"] = ("raw", i)

    def read(r, kind):
        tag, lane = regs.get(r, ("", None))
        require(tag == kind, f"expected {kind} in {r}")
        return lane

    def pair(r, kind):
        lo, hi = words(r)
        i = read(lo, kind + "lo")
        require(i == read(hi, kind + "hi"), "split F64 input")
        return i

    def step(line):
        op, rest = line.split(" ", 1)
        dst, *src = rest.split(", ")
        require(
            re.fullmatch(r"[sv](?:\d+|\[\d+:\d+\])|vcc(?:_lo)?|v\d+\.h", dst),
            "invalid BF16 destination",
        )
        if op == "v_cvt_f32_f64_e32":
            (x,) = src
            tag, i = "rounded", pair(x, "")
        elif op == "v_cvt_f64_f32_e32":
            (x,) = src
            i = read(x, "rounded")
            lo, hi = words(dst)
            return {lo: ("extlo", i), hi: ("exthi", i)}
        elif op == "v_cmp_gt_f64_e64":
            x, y = src
            require(
                all(t.startswith("|") and t.endswith("|") for t in src),
                "expected absolute comparison",
            )
            tag, i = "gt", pair(x[1:-1], "")
            require(pair(y[1:-1], "ext") == i, "wrong comparison")
        elif op in ("v_cmp_nlg_f64_e32", "v_cmp_nlg_f64_e64"):
            x, y = src
            tag, i = "equal", pair(x, "")
            require(pair(y, "ext") == i, "wrong comparison")
        elif op in ("v_and_b32_e32", "v_dual_bitop2_b32"):
            k, x = src
            if op.startswith("v_dual"):
                require(x.endswith(" bitop3:0x40"), "expected bitwise AND")
                x = x.split()[0]
            require(k == "1", "expected parity mask")
            tag, i = "parity", read(x, "rounded")
        elif op in ("v_cmp_ne_u32_e32", "v_cmp_ne_u32_e64", "v_cmp_eq_u32_e64"):
            k, x = src
            require(k == ("1" if "_eq_" in op else "0"), "unexpected parity comparison")
            tag, i = "odd", read(x, "parity")
        elif op in ("s_or_b32", "s_or_b64"):
            x, y = src
            if regs.get(x, ("",))[0] == "equal":
                x, y = y, x
            tag, i = "keep", read(x, "odd")
            require(read(y, "equal") == i, "mismatched correction")
        elif op in ("v_add_u32_e32", "v_dual_add_nc_u32"):
            x, y = src
            tag, i = "adjust", read(x, "rounded")
            require(read(y, "delta") == i, "mismatched adjustment")
        elif op in ("s_movk_i32", "s_mov_b32"):
            (x,) = src
            require(
                (op == "s_movk_i32" and x == "0x7fff")
                or (op == "s_mov_b32" and x in ("0x7060302", "0x5040100")),
                "unexpected BF16 constant",
            )
            tag, i = "constant", x
        elif op == "v_bfe_u32":
            x, off, width = src
            require((off, width) == ("16", "1"), "unexpected rounding bit")
            tag, i = "bit", read(x, "raw")
        elif op == "v_add3_u32":
            x, y, z = src
            tag, i = "biased", read(y, "raw")
            require(
                read(x, "bit") == i and read(z, "constant") == "0x7fff",
                "wrong rounding bias",
            )
        elif op == "v_or_b32_e32":
            k, x = src
            require(k == "0x400000", "wrong quiet bit")
            tag, i = "quiet", read(x, "raw")
        elif op in ("v_cmp_u_f32_e32", "v_cmp_u_f64_e32"):
            x, y = src
            require(x == y and ("f64" in op) == double, "wrong NaN test")
            tag, i = "nan", pair(x, "") if double else read(x, "raw")
        elif op in ("v_cndmask_b32_e32", "v_cndmask_b32_e64", "v_dual_cndmask_b32"):
            if op.startswith("v_dual") and len(src) == 2:
                src.append("vcc_lo")
            x, y, c = src
            if (x, y) == ("-1", "1"):
                tag, i = "delta", read(c, "gt")
            elif regs.get(c, ("",))[0] == "keep":
                tag, i = "raw", read(c, "keep")
                require(
                    read(x, "adjust") == read(y, "rounded") == i,
                    "wrong round-to-odd inputs",
                )
            else:
                tag, i = "soft", read(c, "nan")
                require(read(x, "biased") == read(y, "quiet") == i, "wrong NaN select")
        elif op == "v_cvt_pk_bf16_f32":
            x, y = src
            tag, i = "packed", (read(x, "raw"), None if y == "s0" else read(y, "raw"))
        elif op == "v_perm_b32":
            x, y, k = src
            if k.startswith("s"):
                k = read(k, "constant")
            require(k in ("0x7060302", "0x5040100"), "unsupported permute")

            def lane(r):
                return read(r, "soft") if k == "0x7060302" else read(r, "packed")[0]

            tag, i = "packed", (lane(y), lane(x))
        elif op == "v_alignbit_b32":
            _, x, k = src
            require(k == "16", "unexpected alignment")
            tag, i = "packed", (read(x, "soft"), None)
        elif op == "v_mov_b32_e32":
            (x,) = src
            tag, i = "packed", read(x, "packed")
        elif op == "v_mov_b16_e32":
            (x,) = src
            require(dst.endswith(".h") and x.endswith(".l"), "unexpected half move")
            dst = dst[:-2]
            tag, i = "packed", (read(dst, "packed")[0], read(x[:-2], "packed")[0])
        else:
            raise ValueError("unsupported BF16 operation " + op)
        return {dst: (tag, i)}

    for line in lines:
        writes = {}
        for inst in line.split(" :: "):
            out = step(inst)
            require(not out.keys() & writes.keys(), "overlapping dual writes")
            writes.update(out)
        require(
            not store or not {"v4", "v5"} & writes.keys(), "overwritten store address"
        )

        # A write to either half invalidates the previous pair and vice versa.
        def aliases(r):
            if r == "vcc":
                return {"vcc_lo", "vcc_hi"}
            return set(words(r)) if "[" in r else {r}

        changed = set()
        for r in writes:
            require(not changed & aliases(r), "overlapping dual destinations")
            changed.update(aliases(r))
        for r in list(regs):
            if aliases(r) & changed:
                del regs[r]
        regs.update(writes)
    lanes = [x for j in range((n + 1) // 2) for x in read(f"v{first+j}", "packed")][:n]
    require(None not in lanes, "missing BF16 lane")
    ref = tuple(f"(bf v{i+1}) ++ (bf v{i})" for i in range(0, n - 1, 2))
    actual = tuple(
        f"(bf v{x}).setWidth 32 ||| ((bf v{y}).setWidth 32 <<< 16)"
        for x, y in zip(lanes[::2], lanes[1::2])
    )
    if n % 2:
        ref += (f"(bf v{n-1}).setWidth 32",)
        actual += (f"(bf v{lanes[-1]}).setWidth 32",)
    return (
        ir,
        ops,
        "BF16 lane routing given shared conversion results",
        (32, ref, actual),
    )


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


def register_words(token):
    if re.fullmatch(REG, token):
        return [token]
    m = re.fullmatch(r"([sv])\[(\d+):(\d+)\]", token)
    require(m and int(m[2]) <= int(m[3]) < 256, "unresolved register range")
    return [m[1] + str(i) for i in range(int(m[2]), int(m[3]) + 1)]


def explicit_inputs(lines):
    # Read before write, including both lanes of a simultaneous register use.
    inputs, defined = set(), set()
    for line in lines:
        require(not re.search(r"\{\{|\[\[|::", line), "unresolved suffix")
        op, _, args = line.partition(" ")
        dst, _, src = args.partition(", ")
        writes = set()
        if op.startswith("v_") and not op.startswith("v_cmp"):
            writes.update(register_words(dst))
        else:
            src = args
        for token in re.findall(r"\b[vs](?:\d+|\[\d+:\d+\])", src):
            inputs.update(set(register_words(token)) - defined)
        defined.update(writes)
    return inputs


def load_results(prefix, a, b, tail):
    # Match completed reads by the entire address expression and width. Each
    # one supplies an independent word, even when the schedule changes.
    reads = {}
    while prefix and prefix[-1].startswith(
        ("s_clause ", "s_mov_b32 ", "v_mov_b32_e32 ")
    ):
        line = prefix.pop()
        a, b = [line] + a, [line] + b

    require(not re.search(r"\bttmp", " ".join(a + b)), "reserved load variable")

    def evaluate(lines):
        regs, stores, seen = {}, {}, set()

        def get(x):
            return regs.get(x, value(x))

        for line in lines:
            if line.startswith(
                ("s_waitcnt ", "s_wait_loadcnt ", "s_clause ", "s_nop ")
            ):
                continue
            if " :: " in line:
                require(
                    re.fullmatch(
                        r"v_dual_mov_b32 v\d+, 0 :: v_dual_and_b32 v\d+, 0x3ff, v\d+",
                        line,
                    ),
                    "unsupported load pair",
                )
                left, right = line.split(" :: ")
                dst = left.split()[1][:-1]
                _, out, _, src = right.split()
                require(dst != out[:-1], "overlapping dual writes")
                regs.update({dst: "0x0", out[:-1]: f"({get(src)} &&& 0x3ff)"})
                continue
            op, _, args = line.partition(" ")
            dst, sep, src = args.partition(", ")
            require(
                sep and re.fullmatch(r"[vs](?:\d+|\[\d+:\d+\])", dst),
                "expected register",
            )
            load = re.fullmatch(
                r"(buffer_load|global_load|ds_read)_(u16|ushort|short_d16|d16_b16|u8|ubyte|dword|b32)",
                op,
            )
            if load:
                addr, _, rest = src.partition(" ")
                addr = addr.rstrip(",")
                require(
                    re.fullmatch(r"v\d+", addr) and re.fullmatch(r"v\d+", dst),
                    "untracked address",
                )
                require(
                    re.fullmatch(
                        r"(?:s\[\d+:\d+\](?:, 0 offen)?(?: offset:\d+)?|offset:\d+|)",
                        rest,
                    )
                    and not any(
                        s in regs
                        for s in re.findall(r"s\[\d+:\d+\]", rest)
                        for s in register_words(s)
                    ),
                    "untracked descriptor",
                )
                width = (
                    8
                    if load[2] in ("u8", "ubyte")
                    else 32 if load[2] in ("dword", "b32") else 16
                )
                key = load[1], width, get(addr), rest
                require(key not in seen, "duplicate read")
                seen.add(key)
                x = reads.setdefault(key, f"ttmp{len(reads)}")
                if "d16" in op:
                    require(get(dst) == "0x0", "D16 high bits not zero")
                    result = f"(0#16 ++ ({x}.setWidth 16))"
                else:
                    result = f"(({x}.setWidth {width}).setWidth 32)"
            elif op.startswith("global_store_"):
                data, sep, rest = src.partition(", ")
                data_words = register_words(data)
                count = {
                    "global_store_b96": 3,
                    "global_store_b128": 4,
                    "global_store_dwordx3": 3,
                    "global_store_dwordx4": 4,
                    "global_store_dword": 1,
                    "global_store_short": 1,
                }
                require(
                    re.fullmatch(r"s\[\d+:\d+\](?: offset:\d+)?", rest)
                    and not set(words(rest.split()[0])) & regs.keys(),
                    "untracked store base",
                )
                key = op, get(dst), rest
                require(
                    sep and count.get(op) == len(data_words) and key not in stores,
                    "invalid store",
                )
                stores[key] = tuple(get(w) for w in data_words)
                continue
            elif op in ("s_mov_b32", "s_movk_i32", "s_mov_b64", "v_mov_b32_e32"):
                if op == "s_mov_b64":
                    require(src == "0", "unsupported pair copy")
                    regs.update(dict.fromkeys(words(dst), "0x0"))
                    continue
                if op == "s_movk_i32":
                    require(src == "0x7fff", "unsupported movk constant")
                result = get(src)
            elif op == "v_or_b32_sdwa":
                m = re.fullmatch(
                    r"(v\d+), (v\d+) dst_sel:DWORD dst_unused:UNUSED_PAD src0_sel:DWORD src1_sel:WORD_0",
                    src,
                )
                require(m, "unsupported low half selection")
                result = f"({get(m[1])} ||| ({get(m[2])} &&& 65535#32))"
            elif op == "v_xor_b32_sdwa":
                m = re.fullmatch(
                    r"(v\d+), (s\d+) dst_sel:WORD_1 dst_unused:UNUSED_PAD src0_sel:DWORD src1_sel:DWORD",
                    src,
                )
                require(m, "unsupported high half selection")
                result = f"(({get(m[1])} ^^^ {get(m[2])}) <<< 16)"
            elif op == "v_lshl_or_b32":
                x, k, y = src.split(", ")
                require(k == "16", "expected half-word shift")
                result = f"(({get(x)} <<< 16) ||| {get(y)})"
            elif op in ("v_lshlrev_b32_e32", "v_and_b32_e32", "v_xor_b32_e32"):
                x, y = src.split(", ")
                if op == "v_lshlrev_b32_e32":
                    require(x in ("16", "3"), "unexpected shift")
                    result = f"({get(y)} <<< {x})"
                else:
                    operator = "&&&" if "and" in op else "^^^"
                    result = f"({get(y)} {operator} {get(x)})"
            elif op in ("v_pk_max_f16", "v_pk_max_i16"):
                x, y = src.split(", ")
                result = f"(pkMax{op[-3]} {get(x)} {get(y)})"
            elif op.startswith("v_cvt_f32_ubyte"):
                m = re.fullmatch(r"v_cvt_f32_ubyte([01])_(e32|sdwa)", op)
                reg, _, mod = src.partition(" ")
                require(
                    m
                    and mod
                    == (
                        ""
                        if m[2] == "e32"
                        else "dst_sel:DWORD dst_unused:UNUSED_PAD src0_sel:WORD_0"
                    ),
                    "unsupported byte selection",
                )
                result = f"(cvtByte (({get(reg)} >>> {8*int(m[1])}).setWidth 8))"
            else:
                raise ValueError("unsupported load data flow " + op)
            require(re.fullmatch(REG, dst), "invalid load result")
            regs[dst] = result
        return regs, stores, seen

    x, sa, ra = evaluate(a)
    y, sb, rb = evaluate(b)
    require(
        ra and ra == rb and sa.keys() == sb.keys(), "different load or store addresses"
    )
    live = sorted(explicit_inputs(tail) & (x.keys() | y.keys()))

    def results(regs, stores):
        return tuple(regs.get(w, w) for w in live) + tuple(
            w for key in sorted(stores) for w in stores[key]
        )

    left, right = results(x, sa), results(y, sb)
    require(left, "no explicit consumer of load")
    return a, b, ", ".join(live + list(map(str, sorted(sa)))), (32, left, right)


def flat_half(a, b):
    if a[0].startswith("v_mov_b32_e32 "):
        m = re.fullmatch(r"v_mov_b32_e32 (v\d+), 0", a[0])
        require(
            m
            and a[1:-1] == b[:-1]
            and not re.search(rf"\b{m[1]}\b|v\[", " ".join(b[:-1])),
            "untracked D16 temporary",
        )
        old = re.fullmatch(
            r"flat_load_(short_d16|d16_b16) (v\d+), (v\[\d+:\d+\](?: offset:-?\d+)?)",
            a[-1],
        )
        require(
            old and old[2] == m[1] and m[1] not in words(old[3].split()[0]),
            "unmatched flat D16",
        )
        op = "ushort" if old[1] == "short_d16" else "u16"
        require(b[-1] == f"flat_load_{op} {m[1]}, {old[3]}", "different flat load")
        return (
            a,
            b,
            m[1],
            (32, "0#16 ++ (v0.setWidth 16)", "(v0.setWidth 16).setWidth 32"),
        )
    require(
        len(a) == 4 and len(b) == 3 and a[2] == b[2] == "s_wait_loadcnt_dscnt 0x0",
        "unmatched flat wait",
    )

    def address(ops):
        m = re.fullmatch(
            r"v_add_nc_u64_e32 (v\[\d+:\d+\]), (s\[\d+:\d+\], v\[\d+:\d+\])", ops[0]
        )
        require(
            m
            and re.fullmatch(
                r"flat_load_u16 v0, " + re.escape(m[1]) + r"(?: offset:-?\d+)?", ops[1]
            ),
            "unmatched flat address",
        )
        words(m[1])
        return m[2], ops[1].split(m[1])[1]

    require(
        address(a) == address(b)
        and a[-1] in ("v_and_b32_e32 v0, 0xffff, v0", "v_cvt_u32_u16_e32 v0, v0.l"),
        "different flat operands",
    )
    lo = "((v0.setWidth 16).setWidth 32)"
    return a, b, "v0", (32, lo + " &&& 65535#32", lo)


def changed(a, b):
    return compare_slices(a, b)[1]


def lds_reduction(ops, regs):
    require(
        len(ops) >= 4 and ops[0] == "s_load_dwordx2 s[0:1], s[4:5], 0x24"
        and ops[-1] == "s_endpgm",
        "unexpected LDS reduction setup",
    )
    ready = False
    for op in ops[1:-2]:
        if op == "s_waitcnt lgkmcnt(0)":
            ready = True
            continue
        if op == "s_mov_b32 s2, 0xffff":
            regs["s2"] = "0xffff"
            continue
        if zero := re.fullmatch(r"v_mov_b32_e32 (v\d+), 0", op):
            require(ready or zero[1] not in regs, "pending LDS result overwritten")
            regs[zero[1]] = "0"
            continue
        require(
            ready and re.fullmatch(
                r"v_(?:xor_b32_e32 v\d+, v\d+, v\d+|bfi_b32 v\d+, s2, v\d+, v\d+"
                r"|bitop3_b32 v\d+, v\d+, v\d+, v\d+ bitop3:0x[0-9a-f]{1,2})", op
            )
            and all(reg in regs for reg in re.findall(REG, op)[1:]),
            "untracked LDS reduction input or missing wait",
        )
        regs.update(instruction(op, regs))
    store = re.fullmatch(r"global_store_dwordx2 (v\d+), v\[0:1\], s\[0:1\]", ops[-2])
    require(
        store and ready and regs.get(store[1]) == "0" and {"v0", "v1"} <= regs.keys(),
        "unexpected LDS reduction store",
    )
    return regs["v0"], regs["v1"]


def lds_output(text, fn, expected, slots):
    # Recover the unfiltered address computations. Start with a single
    # shared live-in and reject unknown writes through the final LDS read.
    ops = function_output(text, fn, "amdgpu9.50-unknown-unknown-unknown-gfx950")
    require(
        [x for x in ops if x.startswith(("ds_", "v_add_u32", "v_lshl_add"))]
        == expected,
        "LDS output disagrees with checks",
    )
    last = max((i for i, x in enumerate(ops) if x.startswith("ds_")), default=-1)
    require(last >= 0, "missing LDS reads")
    regs = {"v0": "v0"}
    reads, results = [], {}
    for op in ops[: last + 1]:
        read = re.fullmatch(
            r"ds_read_b64_tr_b16 (v\[\d+:\d+\]), (v\d+)(?: offset:(\d+))?", op
        )
        if read:
            require(read[2] in regs, "unresolved LDS read address")
            extra = int(read[3] or 0)
            require(extra < 65536, "invalid LDS read offset")
            reads.append(f"({regs[read[2]]} + {extra})")
            for i, reg in enumerate(words(read[1])):
                regs.pop(reg, None)
                if slots is not None:
                    require(reg not in results, "pending LDS result overwritten")
                    # Use one symbolic word per address and half across both schedules.
                    results[reg] = slots.setdefault((reads[-1], i), f"v{len(slots) + 1}")
        else:
            alu = re.fullmatch(
                r"v_(?:lshlrev_b32|and_b32|or_b32|add_u32)_e32 v\d+, (?:0x[\da-f]+|\d+), (v\d+)",
                op,
            )
            require(alu and alu[1] in regs, "untracked LDS address dependency")
            update = instruction(op, regs)
            require(results.keys().isdisjoint(update), "pending LDS result overwritten")
            regs.update(update)
    if slots is not None:
        return ops, tuple(reads), lds_reduction(ops[last + 1 :], results)
    return ops[: last + 1], tuple(reads), ()


def branch_index(a, b):
    # Both schedules save EXEC before CMPX. The early save must not
    # overwrite the address used by either the load or the 64-bit add.
    prefix = [
        "s_setreg_imm32_b32 hwreg(HW_REG_WAVE_MODE, 25, 1), 1",
        "s_mov_b64 s[64:65], 0",
        "v_nop",
        "global_prefetch_b8 v0, s[64:65] scope:SCOPE_SE",
    ]

    def address(pair):
        return [
            "s_wait_kmcnt 0x0",
            f"global_load_b32 v2, v3, {pair} scale_offset scope:SCOPE_SYS",
            "s_wait_loadcnt 0x0",
            f"v_add_nc_u64_e32 v[0:1], {pair}, v[0:1]",
        ]

    require(len(a) > 14 and len(b) > 15, "incomplete vector branch")
    old = re.fullmatch(r"v_and_b32_e32 v3, (0x[\da-f]{1,8}), v0", a[5])
    new = re.fullmatch(r"s_mov_b32 s0, (0x[\da-f]{1,8})", b[5])
    save = "s_mov_b32 s0, exec_lo"
    require(
        old and new
        and a[:12] == [
            *prefix,
            "s_load_b64 s[0:1], s[4:5], 0x24 nv",
            a[5],
            "v_dual_mov_b32 v1, 0 :: v_dual_lshlrev_b32 v0, 2, v3",
            *address("s[0:1]"),
            save,
        ]
        and b[:13] == [
            *prefix,
            "s_load_b64 s[2:3], s[4:5], 0x24 nv",
            b[5],
            "v_dual_mov_b32 v1, 0 :: v_dual_bitop2_b32 v3, s0, v0 bitop3:0x40",
            save,
            "v_lshlrev_b32_e32 v0, 2, v3",
            *address("s[2:3]"),
        ]
        and a[12:] == b[13:]
        and a[12] == "v_cmpx_ne_u32_e32 0, v2"
        and a[13].startswith("s_cbranch_execnz ")
        and a[-4:] == [
            "s_or_b32 exec_lo, exec_lo, s0",
            "global_store_b32 v[0:1], v2, off scope:SCOPE_SYS",
            "s_wait_storecnt 0x0",
            "s_endpgm",
        ],
        "changed branch address or EXEC sequence",
    )
    return a, b, "load and store index", (
        32, f"{old[1]} &&& v0", f"truthTable {new[1]} v0 0 0x40"
    )


def lds_pointer_pair(a, b):
    # The two halves of the LDS pointer load feed v3 and v4 in order.
    # Match the global load bases, store data and waits before comparing
    # the only arithmetic that changed, the common scaled index.
    prefix = [
        "s_setreg_imm32_b32 hwreg(HW_REG_WAVE_MODE, 25, 1), 1",
        "s_mov_b64 s[64:65], 0",
        "v_nop",
        "global_prefetch_b8 v0, s[64:65] scope:SCOPE_SE",
    ]
    first = "s_load_b128 s[0:3], s[4:5], 0x8 nv"
    loads = [
        "s_clause 0x1",
        "global_load_b32 v1, v0, s[0:1] scale_offset",
        "global_load_b32 v2, v0, s[2:3] scale_offset",
    ]
    tail = [
        "s_wait_loadcnt 0x1",
        "ds_store_b32 v3, v1 offset:32",
        "s_wait_loadcnt 0x0",
        "ds_store_b32 v4, v2 offset:32",
        "s_endpgm",
    ]
    require(len(a) == 18 and len(b) == 20, "incomplete LDS pointer pair")
    old = re.fullmatch(r"v_and_b32_e32 v0, (0x[\da-f]{1,8}), v0", a[5])
    new = re.fullmatch(r"s_mov_b32 s4, (0x[\da-f]{1,8})", b[8])
    require(
        old
        and new
        and a
        == [
            *prefix,
            first,
            a[5],
            "s_wait_xcnt 0x0",
            "s_load_b64 s[4:5], s[4:5], 0x18 nv",
            "s_wait_kmcnt 0x0",
            *loads,
            "v_dual_mov_b32 v3, s4 :: v_dual_mov_b32 v4, s5",
            *tail,
        ]
        and b
        == [
            *prefix,
            "s_clause 0x1",
            first,
            "s_load_b64 s[6:7], s[4:5], 0x18 nv",
            "s_wait_xcnt 0x0",
            b[8],
            "s_wait_kmcnt 0x0",
            "v_dual_mov_b32 v3, s6 :: v_dual_bitop2_b32 v0, s4, v0 bitop3:0x40",
            *loads,
            "v_mov_b32_e32 v4, s7",
            *tail,
        ],
        "changed LDS pointer or data routing",
    )
    return (
        a,
        b,
        "scaled global index",
        (32, f"{old[1]} &&& v0", f"truthTable {new[1]} v0 0 0x40"),
    )


def lds_addresses(lines):
    # Compare a multiset of read addresses relative to one shared live-in.
    # Loads overwrite the destination pair even if it held a base register.
    bases, written, reads = set(), set(), []
    offsets = {}
    for line in lines:
        add = re.fullmatch(r"v_add_u32_e32 (v\d+), (0x[\da-f]+), (v\d+)", line)
        if add:
            dst, imm, src = add.groups()
            require(
                src not in written and dst not in offsets and int(imm, 0) < 2**32,
                "invalid LDS base",
            )
            bases.add(src)
            written.add(dst)
            offsets[dst] = int(imm, 0)
            continue
        read = re.fullmatch(
            r"ds_read_b64_tr_b16 (v\[\d+:\d+\]), (v\d+)(?: offset:(\d+))?", line
        )
        require(read and read[2] in offsets, "unresolved LDS read address")
        pair = register_words(read[1])
        extra = int(read[3] or 0)
        require(len(pair) == 2 and extra < 65536, "invalid LDS read")
        reads.append((offsets[read[2]], extra))
        written.update(pair)
        for reg in pair:
            offsets.pop(reg, None)
    require(len(bases) == 1 and reads, "expected one LDS base")
    return tuple(f"(v0 + {base}) + {extra}" for base, extra in sorted(reads, key=sum))


def contiguous_checks(
    block, prefixes, fn, end="s_endpgm", *, loop=False, atomic=False, comments=()
):
    directives = [
        (m[2] or "", m[3])
        for line in block.splitlines()
        if (m := re.fullmatch(r"\s*;\s*([\w-]+?)(-LABEL|-NEXT|-NOT)?:\s*(.*)", line))
        and m[1] in prefixes
    ]
    require(
        len(directives) >= 3
        and directives[0] == ("-LABEL", fn + ":")
        and directives[1][0] == ""
        and re.fullmatch(r"; %bb\.0:(?: ; %[\w.]+)?", directives[1][1])
        and all(
            k == "-NEXT"
            and v
            and (
                not v.startswith(";")
                or v in comments
                or atomic
                and re.fullmatch(
                    r"; (?:%bb\.1:|%bb\.2: ; %atomicrmw\.end|=>This Inner Loop Header: Depth=1"
                    r"|implicit-def: \$vgpr\d+(?:_vgpr\d+)?)",
                    v,
                )
                or loop
                and v in ("; =>This Inner Loop Header: Depth=1", "; %bb.2: ; %bb2")
            )
            for k, v in directives[2:-1]
        )
        and directives[-1] == ("-NEXT", end),
        "incomplete contiguous checks",
    )
    return [v for _, v in directives[2:]]


def mqsad_trace(block, prefixes, fn, slots):
    # Inline asm comments emit no instructions. Observe the constrained
    # registers there as well as the actual inputs to MQSAD and the store.
    mq = "v_mqsad_u32_u8 v[2:5], v[0:1], v6, v[7:10]"
    source = "; def v[2:3], use v[0:1]"
    result = ";; force constraint"
    ops = contiguous_checks(
        block, prefixes, fn, comments=(";;#ASMSTART", ";;#ASMEND", source, result)
    )
    shape, steps, pending = [], [], set()

    def word(token):
        if token[0] in "sv":
            n = int(token[1:])
            require(n < 106, "unsupported MQSAD register")
            return n + (128 if token[0] == "v" else 0)
        return slots.setdefault(token, 256 + len(slots))

    def words(token):
        return list(map(word, register_words(token)))

    def step(reads, copies=()):
        require(
            pending.isdisjoint(reads)
            and all(d not in pending and s not in pending for d, s in copies),
            "pending MQSAD load",
        )
        steps.append((tuple(reads), tuple(copies)))

    for line in ops[:-1]:
        if line in (";;#ASMSTART", ";;#ASMEND") or line.startswith("s_delay_alu "):
            continue
        if line == "s_wait_kmcnt 0x0":
            pending.clear()
            continue
        if re.fullmatch(r"s_clause 0x[12]", line):
            continue
        if load := re.fullmatch(
            r"s_load_b(32|64|128) (s\d+|s\[\d+:\d+\]), (s\[\d+:\d+\]), (0x[\da-f]+(?: nv)?)",
            line,
        ):
            dst, addr = map(words, load.group(2, 3))
            require(
                32 * len(dst) == int(load[1]) and len(addr) == 2,
                "wrong MQSAD load width",
            )
            shape.append((load[1], load[4]))
            step(addr, [(d, word(f"load{len(shape)}.{j}")) for j, d in enumerate(dst)])
            pending.update(dst)
            continue
        if line.startswith(("v_mov_", "s_mov_", "v_dual_")):
            parts = line.split(" :: ")
            require(len(parts) in (1, 2), "invalid MQSAD move")
            copies = []
            for part in parts:
                pattern = (
                    r"v_dual_mov_b32 (v\d+), ([sv]\d+|\d+|1\.0)"
                    if len(parts) == 2
                    else r"(?:s_mov_b32 (s\d+), (s\d+|\d+|1\.0)|v_mov_b32_e32 (v\d+), ([sv]\d+|\d+))"
                )
                move = re.fullmatch(pattern, part)
                require(move, "unsupported MQSAD move")
                copies.append(tuple(word(x) for x in move.groups() if x))
            require(len(dict(copies)) == len(copies), "overlapping dual writes")
            step([], copies)
            continue
        if line == source:
            step(words("v[0:1]"))
        elif line == mq:
            step(
                words("v[0:1]") + words("v[6:10]"),
                [(d, word(f"mq{j}")) for j, d in enumerate(words("v[2:5]"))],
            )
        elif line == result:
            step(words("v[2:5]"))
        elif store := re.fullmatch(
            r"global_store_b128 (v\d+), v\[0:3\], s\[0:1\]", line
        ):
            step(words(store[1]) + words("v[0:3]") + words("s[0:1]"))
            line = "store"
        else:
            raise ValueError("unsupported MQSAD instruction")
        shape.append(line)
    require(
        [x for x in shape if isinstance(x, str)] == [source, mq, result, "store"],
        "unexpected MQSAD sequence",
    )
    return shape, tuple(steps)


def xcnt_proof(pair, *paths):
    # Paths start independently. Only emit the extra goal for traces with
    # X-counted issues. Register numbers come from the checked operands.
    events = tuple(tuple(path) for path in paths if any(e.startswith(".issue ") for e in path))
    return ("capture", pair, events) if events else pair


def prefetch_trace(ops, shader, xcnt):
    # The pointer load or scalar prefetch reads s[0:1]. Only XCNT releases
    # these address words for reuse in the GFX1250 sequences below.
    events = []
    steps = [((0, 1), ())]

    def write(dst, origin):
        events.append(f".write [{dst}]")
        steps.append(((), ((dst, origin),)))

    if shader:
        prefix = (
            [
                "s_setreg_imm32_b32 hwreg(HW_REG_WAVE_MODE, 25, 1), 1",
                "s_mov_b64 s[64:65], 0",
                "v_nop",
                "global_prefetch_b8 v0, s[64:65] scope:SCOPE_SE",
            ]
            if xcnt
            else []
        )
        prefix.append("s_prefetch_data s[0:1], 0x0, null, 0")
        require(ops[: len(prefix)] == prefix, "unexpected shader prefetch")
        tail = ops[len(prefix) :]
        if xcnt:
            events.append(".issue .km [0, 1]")
        if xcnt and tail[:1] == ["s_wait_xcnt 0x0"]:
            events.append(".wait 0")
            tail = tail[1:]
        require(len(tail) == 3 and tail[1] == "s_wait_kmcnt 0x0", "missing scalar wait")
        load = re.fullmatch(r"s_load_b32 s([0-3]), s\[0:1\], 0x0 nv", tail[0])
        move = re.fullmatch(r"v_mov_b32_e32 v0, s([0-3])", tail[2])
        require(load and move, "unexpected shader load")
        steps.append(((0, 1), ()))
        write(int(load[1]), 256)
        steps.append(((int(move[1]),), ()))
        return "shader", tuple(steps), events

    require(
        ops[:2] == ["s_wait_loadcnt_dscnt 0x0", "s_wait_kmcnt 0x0"]
        and ops[-1:] == ["s_set_pc_i64 s[30:31]"]
        and len(ops) >= 8,
        "unexpected prefetch function",
    )
    zero = re.fullmatch(r"v_mov_b32_e32 (v[02]), 0", ops[2])
    require(zero, "missing zero vector offset")
    tail = ops[3:-1]
    # A zero high word can move before the load if it leaves s[0:1] intact.
    clear = re.fullmatch(r"s_mov_b32 s([23]), 0", tail[0])
    if clear:
        write(int(clear[1]), 258)
        tail = tail[1:]
    load = re.fullmatch(
        rf"global_load_(b32 v[01]|b64 v\[0:1\]), {zero[1]}, s\[0:1\]", tail[0]
    )
    require(load, "unexpected pointer load")
    if xcnt:
        events.append(".issue .load [0, 1]")
    # Slots 256 and 257 name the shared pointer words, 258 the zero extension.
    words = register_words(load[1].split()[1])
    if tail[-1] == "s_wait_kmcnt 0x0":
        tail = tail[:-1]
        pattern = r"(s_prefetch_(?:data|inst)) (s\[0:1\]|s\[2:3\]), 0x0, null, 0"
    else:
        require(zero[1] not in words, "clobbered vector offset")
        pattern = (
            rf"(global_prefetch_b8) {zero[1]}, (s\[0:1\]|s\[2:3\]) scope:SCOPE_SYS"
        )
    target = re.fullmatch(pattern, tail[-1])
    require(target, "missing prefetch")
    ready = False
    for line in tail[1:-1]:
        if line == "s_wait_xcnt 0x0":
            events.append(".wait 0")
        elif line == "s_wait_loadcnt 0x0":
            ready = True
        elif m := re.fullmatch(r"s_mov_b32 s([0-3]), 0", line):
            write(int(m[1]), 258)
        elif m := re.fullmatch(r"v_readfirstlane_b32 s([0-3]), (v[01])", line):
            require(ready and m[2] in words, "unavailable pointer word")
            write(int(m[1]), 256 + words.index(m[2]))
        else:
            raise ValueError("unexpected prefetch operand setup")
    require(ready, "missing pointer wait")
    steps.append((tuple(int(r[1:]) for r in register_words(target[2])), ()))
    return (zero[1], load[1], target[1]), tuple(steps), events


def av_load_trace(ops, xcnt):
    loads = [i for i, op in enumerate(ops) if op.startswith("global_load_b128 ")]
    require(len(loads) == 1, "expected one global load")
    i = loads[0]
    load = re.fullmatch(
        r"global_load_b128 v\[0:3\], v0, (s\[0:1\]|s\[4:5\])"
        r"((?: offset:-?\d+)?(?: scope:SCOPE_(?:SYS|DEV|SE))?)",
        ops[i],
    )
    require(load and ops[i + 1 : i + 2] == ["s_wait_loadcnt 0x0"], "unexpected AV load")
    addr = tuple(int(r[1:]) for r in register_words(load[1]))
    prefix = ops[:i]
    steps = []
    # The same carry chain can move to a different pair. Slots 256 and 257
    # denote its shared low and high results for equal inputs.
    if len(prefix) >= 2 and prefix[-2:] == [
        f"s_add_co_u32 s{addr[0]}, s0, s2",
        f"s_add_co_ci_u32 s{addr[1]}, s1, s3",
    ]:
        prefix = prefix[:-2]
        steps.extend([((0, 2), ((addr[0], 256),)), ((1, 3), ((addr[1], 257),))])
    steps.append((addr, ()))
    tail = ops[i + 2 :]
    require(tail.count("s_wait_xcnt 0x0") == int(xcnt), "unexpected XCNT count")
    events = [f".issue .load {list(addr)}"] if xcnt else []
    # Slots 260..263 are the four words of the first active lane.
    for op in tail[:-3]:
        if op == "s_wait_xcnt 0x0":
            events.append(".wait 0")
            continue
        read = re.fullmatch(r"v_readfirstlane_b32 s([0-5]), v([0-3])", op)
        require(read, "unexpected AV lane read")
        events.append(f".write [{int(read[1])}]")
        steps.append(((), ((int(read[1]), 260 + int(read[2])),)))
    require(
        len(tail) == 7 + int(xcnt) and tail[-1] == "s_set_pc_i64 s[30:31]",
        "incomplete AV return",
    )
    for j, op in zip((0, 2), tail[-3:-1]):
        move = re.fullmatch(
            rf"v_dual_mov_b32 v{j}, s([0-5]) :: v_dual_mov_b32 v{j + 1}, s([0-5])", op
        )
        require(move, "unexpected AV return move")
        steps.append((tuple(map(int, move.groups())), ()))
    return (prefix, load[2]), tuple(steps), events


def av_load(a, b, xcnt):
    left, src, before = av_load_trace(a, xcnt)
    right, dst, after = av_load_trace(b, xcnt)
    require(left == right, "changed AV load prefix or modifiers")
    return a, b, "load address and broadcast words", xcnt_proof(("trace", src, dst), before, after)


def buffer_loop_inputs(ops):
    # Reserve s100..s103 and s104 for the two fixed-address kernarg loads.
    require(
        ops[:4]
        == [
            "s_setreg_imm32_b32 hwreg(HW_REG_WAVE_MODE, 25, 1), 1",
            "s_mov_b64 s[64:65], 0",
            "v_nop",
            "global_prefetch_b8 v0, s[64:65] scope:SCOPE_SE",
        ]
        and ops[-1:] == ["s_endpgm"],
        "unexpected buffer kernel",
    )
    regs = {"v0": "v0"}
    setup = ops[4:-4]
    require(len(setup) >= 3, "missing buffer setup")
    indexed = setup[0] == "s_clause 0x1"
    if indexed:
        index = re.fullmatch(r"s_load_b32 (s[06]), s\[4:5\], 0x34 nv", setup[1])
        require(index, "unexpected index load")
        regs[index[1]] = "s104"
        setup = setup[2:]
    descriptor = re.fullmatch(
        r"s_load_b128 (s\[0:3\]|s\[8:11\]), s\[4:5\], 0x24 nv", setup[0]
    )
    require(descriptor, "unexpected descriptor load")
    for i, r in enumerate(register_words(descriptor[1])):
        require(r not in regs, "overlapping buffer argument loads")
        regs[r] = f"s{100 + i}"
    events = [".issue .km [4, 5]"] * (1 + int(indexed))
    shape, inputs = [indexed], []
    load = label = None
    pending = set(regs) - {"v0"}

    def read(r):
        if r in ("0", "15", "null", "off"):
            return r if r.isdigit() else "0"
        require(r not in pending, "pending buffer argument")
        require(r in regs, "undefined buffer operand")
        return regs[r]

    for i, op in enumerate(setup[1:], 1):
        if label:
            require(
                op.startswith(("s_wait_", "buffer_load_")),
                "buffer setup repeated on backedge",
            )
        if op == "s_wait_xcnt 0x0":
            events.append(".wait 0")
        elif op == "s_wait_loadcnt 0x0" and load:
            events.append(".complete .load")
            break
        elif m := re.fullmatch(r"s_mov_b32 (s[014567]), (0|4|0x3ff)", op):
            require(m[1] not in pending, "pending buffer argument")
            events.append(f".write [{m[1][1:]}]")
            regs[m[1]] = m[2]
        elif load:
            raise ValueError("unexpected instruction before buffer wait")
        elif re.fullmatch(r"\.LBB\d+_1:", op):
            require(not label, "multiple loop labels")
            label = op[:-1]
            shape.append("loop")
        elif op == "s_wait_kmcnt 0x0":
            events.append(".complete .km")
            pending.clear()
        elif op == "v_and_b32_e32 v0, 0x3ff, v0":
            regs["v0"] = f"({regs['v0']} &&& 0x3ff)"
        elif m := re.fullmatch(r"v_mov_b32_e32 (v[12]), s6", op):
            regs[m[1]] = read("s6")
        elif op == "v_dual_mov_b32 v1, 0 :: v_dual_mov_b32 v2, s6":
            regs["v1"], regs["v2"] = "0", read("s6")
        elif m := re.fullmatch(
            r"v_dual_mov_b32 v1, (s[06]|0|15) :: v_dual_bitop2_b32 v0, (s[14]), v0 bitop3:0x40",
            op,
        ):
            regs["v1"], regs["v0"] = read(m[1]), f"({regs['v0']} &&& {read(m[2])})"
        elif m := re.fullmatch(
            r"(buffer_load_b(?:32 v[12]|64 v\[(?:2:3|4:5)\]|128 v\[2:5\]), (off|v[12])), "
            r"(s\[0:3\]|s\[8:11\]), (null|s[57])((?: idxen)?(?: offset:4)? th:TH_LOAD_NT(?:_RT)?)",
            op,
        ):
            require(not pending, "missing descriptor wait")
            load = m[1].split()[1].rstrip(",")
            shape.append((m[1], m[5]))
            addr = [int(r[1:]) for r in register_words(m[3])]
            if m[4] != "null":
                addr.append(int(m[4][1:]))
            events.append(f".issue .load {addr}")
            address = [*register_words(m[3]), m[2], m[4]]
            inputs.extend(read(r) for r in address)
        else:
            raise ValueError("unsupported buffer setup")
    else:
        raise ValueError("missing buffer result wait")

    # Equal load inputs give shared vector results. Match the comparison and
    # any packing exactly, modulo a fresh pair of scalar temporaries.
    tail = setup[i + 1 :]
    # v100 and v101 denote the incoming EXEC and the shared comparison mask.
    if not label:
        require(
            len(tail) == 3
            and re.fullmatch(r"\.LBB\d+_1:", tail[1])
            and tail[2] == "s_and_b32 s1, exec_lo, vcc_lo",
            "unexpected hoisted buffer comparison",
        )
        label = tail[1][:-1]
        tail = tail[:1]
        source, vcc = "s1", "(andB v100 v101).1"
    else:
        source, vcc = "vcc_lo", "v101"
    update = re.fullmatch(rf"s_or_b32 (s[046]), {source}, \1", ops[-4])
    require(
        update
        and ops[-3:]
        == [
            f"s_and_not1_b32 exec_lo, exec_lo, {update[1]}",
            f"s_cbranch_execnz {label}",
            "s_endpgm",
        ],
        "invalid buffer loop exit",
    )
    mask = update[1]
    written = {mask, *register_words(load)}
    require(tail, "missing buffer comparison")
    if tail[0].startswith("v_readfirstlane"):
        pack = re.fullmatch(
            r"v_readfirstlane_b32 (s[45]), v2\nv_readfirstlane_b32 (s[56]), v3\n"
            r"s_pack_ll_b32_b16 \1, \1, \2\nv_cmp_ne_u32_e32 vcc_lo, \1, v0",
            "\n".join(tail),
        )
        require(
            load == "v[2:3]"
            and pack
            and pack[1] != pack[2]
            and mask not in pack.groups(),
            "clobbered buffer temporary",
        )
        events.append(f".write {[int(r[1:]) for r in pack.groups()]}")
        written.update(pack.groups())
        shape.append("scalar pack")
    else:
        # The compared word must come from this load, not stale vector state.
        if load in ("v1", "v2", "v[2:5]"):
            result = register_words(load)[-1]
        elif len(tail) == 1:
            result = None
            inputs.append(read("v1"))
        else:
            require(load == "v[2:3]", "unexpected packed result")
            result = "v2"
            if tail[:-1] != ["v_mov_b16_e32 v2.h, v3.l"]:
                result = "v1" if " v1," in tail[0] else "v2"
                # Compare the dependent load independently of wait placement.
                # Lean checks both counters on the original physical accesses.
                if tail[0].startswith("flat_load_b32 "):
                    tail = [
                        op for op in tail
                        if op not in ("s_wait_loadcnt_dscnt 0x0", "s_wait_loadcnt 0x0", "s_wait_dscnt 0x0")
                    ]
                require(
                    tail[:-1]
                    in (
                        [f"flat_load_b32 {result}, v[2:3]"],
                        [
                            f"v_and_b32_e32 {result}, 0xffff, v2",
                            f"v_lshl_or_b32 {result}, v3, 16, {result}",
                        ],
                    ),
                    "unexpected buffer result",
                )
        compare = (
            f"v_cmp_ne_u32_e32 vcc_lo, {result}, v0"
            if result
            else f"v_cmp_ne_u64_e32 vcc_lo, {load}, v[0:1]"
        )
        require(
            tail[-1] == compare and (load == "v[2:3]" or len(tail) == 1),
            "unsupported buffer comparison",
        )
        if result:
            written.add(result)
        shape.extend(tail)
    if source == "s1":
        events.append(".write [1]")
    else:
        # The next visit reuses the same descriptor, offset and index.
        # A wait permits overwriting a captured address, but does not save it.
        require(written.isdisjoint(address), "clobbered buffer loop address")
    events.append(f".write [{mask[1:]}]")
    inputs.extend([read("v0"), read(mask)])
    # Check the entry step and a step with an arbitrary shared prior mask.
    for prior in (read(mask), "v102"):
        updated = f"(orB {vcc} {prior}).1"
        inputs.extend([updated, f"(andNot1B v100 {updated}).1"])
    return shape, tuple(inputs), events


def order_minima(ops):
    # Adjacent unsigned minima can swap when neither writes a register
    # accessed by the other and the final SCC is dead.
    if any(op.startswith("s_cselect_") for op in ops):
        return
    pattern = re.compile(r"s_min_u32 (s\d+), (s\d+), (s\d+)")
    for i in range(1, len(ops)):
        while i:
            a, b = [pattern.fullmatch(x) for x in ops[i - 1 : i + 1]]
            if not a or not b or int(a[2][1:]) <= int(b[2][1:]):
                break
            if a[1] in b.groups() or b[1] in a.groups():
                break
            ops[i - 1], ops[i] = ops[i], ops[i - 1]
            i -= 1


def order_partial_products(ops):
    # Move independent in-place multiplies ahead of carry-free adds.
    # Neither instruction consumes or produces a carry. Check both words
    # of each destination against all operands of the other instruction.
    pair = r"s\[\d+:\d+\]"
    mul = re.compile(rf"s_mul_u64 ({pair}), \1, {pair}")
    add = re.compile(rf"s_add_nc_u64 ({pair}), {pair}, {pair}")

    def independent(a, b):
        return not (
            scalar_mask(a[1]) & scalar_mask(b[0])
            or scalar_mask(b[1]) & scalar_mask(a[0])
        )

    i = 0
    while i + 2 < len(ops):
        a = mul.fullmatch(ops[i])
        b = add.fullmatch(ops[i + 1])
        c = mul.fullmatch(ops[i + 2])
        if not (a and b and c and independent(b, c)):
            i += 1
            continue
        ops[i + 1], ops[i + 2] = c[0], b[0]
        if scalar_mask(a[1]) > scalar_mask(c[1]) and independent(a, c):
            ops[i], ops[i + 1] = c[0], a[0]
        i += 3


def barrier_call(a, b):
    # The first call and all preceding barriers must match. Start with a
    # shared return state and follow the second call's PC-relative GOT load.
    def target(ops):
        calls = [i for i, line in enumerate(ops) if line.startswith("s_swap_pc_i64 ")]
        require(len(calls) == 2, "expected two barrier calls")
        prefix, tail = ops[: calls[0] + 1], ops[calls[0] + 1 :]
        require(len(tail) in (7, 9), "unexpected barrier call suffix")
        carry = len(tail) == 9
        if carry:
            require(
                tail[2] == "s_add_co_u32 s8, s12, 48"
                and tail[4] == "s_add_co_ci_u32 s9, s13, 0",
                "changed implicit argument address",
            )
            del tail[4], tail[2]
        pc, add, load, wait, call, state, end = tail
        require(
            wait == "s_wait_kmcnt 0x0"
            and re.fullmatch(r"s_get_barrier_state s[04], -1", state)
            and end == "s_endpgm",
            "missing GOT wait or final barrier read",
        )

        def pair(operand):
            allowed = ("s[0:1]", "s[2:3]") if carry else ("s[2:3]", "s[12:13]")
            require(operand in allowed, "unexpected call scratch pair")
            return tuple(int(r[1:]) for r in register_words(operand))

        steps = []
        for i, (line, pattern) in enumerate([
            (pc, r"s_get_pc_i64 (\S+)"),
            (add, r"s_add_nc_u64 (\S+), (\S+), func2@gotpcrel\+4"),
            (load, r"s_load_b64 (\S+), (\S+), 0x0 nv"),
        ]):
            match = re.fullmatch(pattern, line)
            require(match, "unexpected GOT sequence")
            reads = pair(match[2]) if i else ()
            writes = tuple((r, 256 + 2 * i + j) for j, r in enumerate(pair(match[1])))
            steps.append((reads, writes))
        swap = re.fullmatch(r"s_swap_pc_i64 s\[30:31\], (\S+)", call)
        require(swap, "unexpected call link")
        steps.append((pair(swap[1]), ()))
        return (prefix, carry), tuple(steps)

    left, src = target(a)
    right, dst = target(b)
    require(left == right, "changed barrier prefix or call arguments")
    return a, b, "GOT address and second call target", ("trace", src, dst)


def async_events(block, prefixes, fn, *, loop=False):
    marks = set(
        re.findall(r"; (?:wait_asyncmark\([012], |asyncmark\()stages=[\w|]+\)", block)
    )
    if loop:
        marks.update({"; %bb.2: ; %exit", "; %bb.2: ; %epilog"})
    lines = contiguous_checks(block, prefixes, fn, loop=loop, comments=marks)
    return [
        line.split()[0] if line not in marks else line
        for line in lines
        if line in marks
        or loop and line.startswith((".LBB", "s_cbranch_"))
        or line.startswith(
            ("tensor_", "global_", "cluster_", "ds_", "s_wait_tensor", "s_wait_async")
        )
    ]


def lds_shift(module, fn, ir, ops):
    require(
        re.findall(r"^@lds\b.*", module, re.M)
        == ["@lds = external addrspace(3) global [0 x i32], align 4"]
        and ir == [
            f"define amdgpu_kernel void @{fn}(i32 %value) {{",
            "%id = call i32 @llvm.amdgcn.workitem.id.x()",
            "%p = getelementptr [0 x i32], ptr addrspace(3) @lds, i32 0, i32 %id",
            "store volatile i32 %value, ptr addrspace(3) %p, align 4",
            "ret void", "}",
        ],
        "unsupported LDS workitem store",
    )
    match = re.fullmatch(
        r"s_load_dword s0, s\[4:5\], 0x0\n"
        r"v_and_b32_e32 v0, (0x[0-9a-f]{1,8}), v0\n"
        r"v_lshlrev_b32_e32 v0, (\d{1,2}), v0\n"
        r"(?:v_add_u32_e32 v0, (\d{1,2}), v0\n)?"
        r"s_waitcnt lgkmcnt\(0\)\nv_mov_b32_e32 v1, s0\nds_write_b32 v0, v1\ns_endpgm",
        "\n".join(ops),
    )
    require(match, "unsupported LDS shift and store sequence")
    return "lds_shift", int(match[1], 16), int(match[2]), int(match[3] or 0)


def scalar_bit_result(ops, arch):
    # HSA kernargs: pointer at 0, scalar test word at 8, vector at 16.
    if arch == "9.42":
        loads = [
            "s_load_dword s6, s[4:5], 0x8",
            "s_load_dwordx2 s[0:1], s[4:5], 0x10",
            "s_load_dwordx2 s[2:3], s[4:5], 0x0",
            "v_mov_b32_e32 v0, 0",
        ]
        store = ["v_mov_b32_e32 v1, s0", "global_store_dword v0, v1, s[2:3]"]
    else:
        loads = [
            "s_clause 0x2",
            "s_load_b32 s6, s[4:5], 0x8",
            "s_load_b64 s[0:1], s[4:5], 0x10",
            "s_load_b64 s[2:3], s[4:5], 0x0",
        ]
        store = [
            "v_dual_mov_b32 v0, 0 :: v_dual_mov_b32 v1, s0",
            "global_store_b32 v0, v1, s[2:3]",
        ]
    require(
        ops[:5] == loads + ["s_waitcnt lgkmcnt(0)"]
        and ops[-3:] == store + ["s_endpgm"],
        "unsupported kernel argument loads or result store",
    )
    # Preserve the address in s[2:3] and the zero offset in v0.
    body = ops[5:-3]
    require(
        all(re.match(r"s_(?:bfe_i32|and_b32|xor_b32) s[01456], ", op) for op in body),
        "unsupported scalar bit test operations",
    )
    return execute(body).get("s0", "s0")


def bit_select(ir, fn, ops, arch):
    vector = ir[0] == f"define <2 x i32> @{fn}(<2 x i32> %g, <2 x i32> %v) {{"
    kernel = ir[0].startswith("define amdgpu_kernel ")
    start = 1 if vector else 3
    if not vector:
        header = (
            f"define amdgpu_kernel void @{fn}(ptr addrspace(1) %out, i32 %g, <2 x i32> %v) {{"
            if kernel else f"define i32 @{fn}(i32 %g, <2 x i32> %v) {{"
        )
        require(
            ir[:3] == [
                header,
                "%ins = insertelement <2 x i32> poison, i32 %g, i64 0",
                "%splat = shufflevector <2 x i32> %ins, <2 x i32> poison, <2 x i32> zeroinitializer",
            ],
            "unsupported bit test splat",
        )
    source = "%g" if vector else "%splat"
    masks = re.fullmatch(
        rf"%and = and <2 x i32> {source}, <i32 (-?\d+), i32 (-?\d+)>", ir[start]
    )
    require(
        masks and ir[start + 1 : start + 3] in (
            ["%cmp = icmp eq <2 x i32> %and, zeroinitializer",
             "%sel = select <2 x i1> %cmp, <2 x i32> zeroinitializer, <2 x i32> %v"],
            ["%cmp = icmp ne <2 x i32> %and, zeroinitializer",
             "%sel = select <2 x i1> %cmp, <2 x i32> %v, <2 x i32> zeroinitializer"],
        ),
        "unsupported masked select",
    )
    tail = ["ret <2 x i32> %sel", "}"] if vector else [
        "%e0 = extractelement <2 x i32> %sel, i64 0",
        "%e1 = extractelement <2 x i32> %sel, i64 1",
        "%xor = xor i32 %e0, %e1",
        "ret i32 %xor", "}",
    ]
    if kernel:
        tail[-2:] = ["store i32 %xor, ptr addrspace(1) %out", "ret void", "}"]
    require(ir[start + 3 :] == tail, "unsupported bit test result")
    lanes = []
    for i, token in enumerate(masks.groups()):
        mask = int(value(token), 0)
        require(mask.bit_count() == 1, "expected single-bit mask")
        bit = mask.bit_length() - 1
        x, y = (f"v{i}", f"v{i+2}") if vector else ("v0", f"v{i+1}")
        if kernel:
            x, y = "s6", f"s{i}"
        lanes.append(f"(if {x} &&& BitVec.twoPow 32 {bit} = 0 then 0 else {y})")
    if kernel:
        return 32, " ^^^ ".join(lanes), scalar_bit_result(ops, arch), "scalar_bit_select"
    require(
        ops[:1] == ["s_waitcnt vmcnt(0) expcnt(0) lgkmcnt(0)"]
        and all(op.startswith(("v_bfe_i32 ", "v_and_b32_e32 ", "v_xor_b32_e32 ")) for op in ops[1:-1]),
        "unsupported bit test operations",
    )
    regs = execute(ops[1:-1])
    lhs = tuple(lanes) if vector else (" ^^^ ".join(lanes),)
    rhs = tuple(regs.get(f"v{i}", f"v{i}") for i in range(len(lhs)))
    return 32, lhs, rhs, "bit_select"


def select_vector_ir(body, fn):
    # Preserve the semicolon inside the inline assembly string.
    ir = [x.strip() for x in body.splitlines() if x.strip() and not x.lstrip().startswith(";")]
    expected = [f"define amdgpu_kernel void @{fn}(i32 %a, i32 %b, i32 %c0, i32 %n) {{", "entry:"]
    for i, arg in enumerate(("a", "b")):
        expected.extend([
            f"%t{i} = insertelement <4 x i32> <i32 poison, i32 16, i32 0, i32 poison>, i32 %{arg}, i64 0",
            f"%b{i} = insertelement <4 x i32> %t{i}, i32 %c0, i64 3",
        ])
    require(
        ir == expected + [
            "br label %loop", "loop:",
            "%i = phi i32 [ 0, %entry ], [ %i.next, %loop ]",
            "%w0 = insertelement <4 x i32> %b0, i32 %i, i64 2",
            "%w1 = insertelement <4 x i32> %b1, i32 %i, i64 2",
            "%c = icmp eq i32 %i, 7",
            "%s = select i1 %c, <4 x i32> %w0, <4 x i32> %w1",
            'call void asm sideeffect "; use $0", "s"(<4 x i32> %s)',
            "%i.next = add i32 %i, 1",
            "%cmp = icmp ult i32 %i.next, %n",
            "br i1 %cmp, label %loop, label %exit",
            "exit:", "ret void", "}",
        ],
        "unsupported vector select loop",
    )
    return ir


def select_loop(block, prefixes, fn):
    # The inline asm is a comment in the assembly. Keep its tuple and
    # delimiters, which the normal instruction-only extractor drops.
    comments = {";;#ASMSTART", ";;#ASMEND", "; %bb.2: ; %exit"}
    comments.update(re.findall(r"; use s\[\d+:\d+\]", block))
    raw = contiguous_checks(block, prefixes, fn, loop=True, comments=comments)
    uses = [x for x in raw if x.startswith("; use ")]
    require(len(uses) == 1, "missing inline asm tuple")
    words = register_words(uses[0].split()[-1])
    require(len(words) == 4 and 4 <= int(words[0][1:]) <= 102, "bad select tuple")
    dst, fixed, index, copy = words
    lines = [
        x if x.startswith(";") else x.split(" ;")[0]
        for x in raw
        if x != "s_delay_alu instid0(SALU_CYCLE_1)"
    ]
    prefix = [
        "s_setreg_imm32_b32 hwreg(HW_REG_WAVE_MODE, 25, 1), 1",
        "s_mov_b64 s[64:65], 0",
        "v_nop",
        "global_prefetch_b8 v0, s[64:65] scope:SCOPE_SE",
        "s_load_b128 s[0:3], s[4:5], 0x24 nv",
        f"s_mov_b32 {index}, 0",
    ]
    if fixed == "s5":
        prefix.append("s_wait_xcnt 0x0")
    require(len(lines) == len(prefix) + 15, "incomplete select loop")
    tail = lines[len(prefix) :]
    const = re.fullmatch(rf"s_mov_b32 {fixed}, (\d{{1,9}})", tail[0])
    select = re.fullmatch(rf"s_cselect_b32 {dst}, (s[01]), (s[01])", tail[6])
    label = re.fullmatch(r"(\.LBB\d+_1):", tail[3])
    require(
        const
        and select
        and label
        and lines[: len(prefix)] == prefix
        and tail
        == [
            tail[0],
            "s_wait_kmcnt 0x0",
            f"s_mov_b32 {copy}, s2",
            tail[3],
            "; =>This Inner Loop Header: Depth=1",
            f"s_cmp_eq_u32 {index}, 7",
            tail[6],
            ";;#ASMSTART",
            uses[0],
            ";;#ASMEND",
            f"s_add_co_i32 {index}, {index}, 1",
            f"s_cmp_lt_u32 {index}, s3",
            f"s_cbranch_scc1 {label[1]}",
            "; %bb.2: ; %exit",
            "s_endpgm",
        ],
        "inconsistent select loop",
    )
    # v0 represents an arbitrary current iteration, including wraparound.
    return (f"(if v0 = 7 then {select[1]} else {select[2]})", const[1], "v0", "s2")


def scheduled_words(ops, xcnt):
    # Each definition is a fresh Lean let. Use opaque operations so equality
    # requires the same opcode, modifiers, source words and result index.
    state = {r: r for r in ("s4", "s5", "v0")}
    pending, events = set(), []
    bindings, effects, observed = [], [], []
    require(ops[-1:] == ["s_endpgm"], "missing kernel exit")
    if xcnt:
        require(
            ops[:4]
            == [
                "s_setreg_imm32_b32 hwreg(HW_REG_WAVE_MODE, 25, 1), 1",
                "s_mov_b64 s[64:65], 0",
                "v_nop",
                "global_prefetch_b8 v0, s[64:65] scope:SCOPE_SE",
            ],
            "unexpected prefetch",
        )
        events.append(".issue .xcntOnly [64, 65]")
        ops = ops[4:]
    for i, line in enumerate(ops[:-1]):
        if line == "s_wait_kmcnt 0x0":
            pending.clear()
            events.append(".complete .km")
            continue
        if line == "s_wait_xcnt 0x0" and xcnt:
            events.append(".wait 0")
            continue
        if line == "s_clause 0x1":
            require(
                i + 2 < len(ops)
                and any(
                    all(x.startswith(prefix) for x in ops[i + 1 : i + 3])
                    for prefix in ("s_load_", "global_store_")
                ),
                "invalid memory clause",
            )
            continue
        # Both halves of VOPD read the state at issue.
        writes = {}
        parts = line.split(" :: ")
        require(
            len(parts) == 1
            and not line.startswith("v_dual_")
            or len(parts) == 2
            and all(x.startswith("v_dual_") for x in parts),
            "unexpected bundle",
        )
        for op in parts:
            regs = []

            def record(m):
                if m[0] == "vcc_lo":
                    regs.append("vcc_lo")
                    return "vcc_lo"
                words = register_words(m[0])
                regs.extend(words)
                return f"{m[0][0]}<{len(words)}>"

            require("<" not in op and ">" not in op, "unresolved operand")
            form = re.sub(r"\b[vs](?:\d+\b|\[\d+:\d+\])|\bvcc_lo\b", record, op)
            require(
                all(
                    r == "vcc_lo" or int(r[1:]) < (106 if r[0] == "s" else 256)
                    for r in regs
                ),
                "special register",
            )
            load = re.fullmatch(
                r"s_load_b(32|64|96|128|256) s<(\d+)>, s<2>, 0x[\da-f]+(?: nv)?", form
            )
            store = re.fullmatch(
                r"global_store_b32 v<2>, v<1>, off|global_store_b128 v<2>, v<4>, off"
                r"|ds_store_b64 v<1>, v<2>(?: offset:\d+)?"
                r"|ds_store_2addr_b32 v<1>, v<1>, v<1>(?: offset0:\d+)? offset1:\d+",
                form,
            )
            count = 1
            if load:
                count = int(load[2])
                require(32 * count == int(load[1]), "bad load width")
            elif store:
                count = 0
            elif form == "s_cmp_eq_u32 s<1>, 0":
                regs.insert(0, "scc")
            elif form == "s_cselect_b32 s<1>, ttmp9, s<1>":
                require(
                    i and ops[i - 1].startswith("s_cmp_eq_u32 "), "missing comparison"
                )
                regs.append("scc")
            elif form == "v_mov_b16_e32 v<1>.h, v<1>.l":
                # The lower half survives the partial write.
                regs.append(regs[0])
            elif form == "s_addk_co_i32 s<1>, 0xc60":
                regs.append(regs[0])
            elif re.fullmatch(
                r"v_add_co_u32 v<1>, (?:s<1>|vcc_lo), s<1>, v<1>"
                r"|v_(?:mad_co_u64_u32 v<2>, null, [sv]<1>, [sv]<1>, v<2>"
                r"|add_nc_u64_e32 v<2>, s<2>, v<2>|lshl_add_u64 v<2>, v<2>, 2, s<2>"
                r"|lshlrev_b64_e32 v<2>, 2, v<2>|mov_b64_e32 v<2>, (?:s<2>|0|16))",
                form,
            ):
                count = 2
            else:
                require(
                    re.fullmatch(
                        r"s_getreg_b32 s<1>, hwreg\(HW_REG_IB_STS2, 6, 4\)"
                        r"|s_(?:bfe_u32|and_b32|add_co_i32|mul_i32|lshl_b32) s<1>, (?:ttmp[69]|s<1>), (?:s<1>|0x[\da-f]+|\d+)"
                        r"|s_mov_b32 s<1>, (?:s<1>|0xffc)|s_lshr_b32 s<1>, s<1>, (?:16|24)"
                    r"|v_perm_b32 v<1>, s<1>, s<1>, v<1>|v_mov_b32_e32 v<1>, 0x6050400"
                        r"|v_(?:dual_mov_b32 v<1>, s<1>|dual_lshrrev_b32 v<1>, 8, v<1>"
                        r"|dual_bitop2_b32 v<1>, s<1>, v<1> bitop3:0x40|mov_b32_e32 v<1>, 0"
                        r"|(?:mul_lo_u32|dual_add_nc_u32|add_nc_u32_e32|and_b32_e32) v<1>, (?:[sv]<1>|1|0x[\da-f]+), v<1>"
                        r"|mad_u32 v<1>, [sv]<1>, [sv]<1>, v<1>|add_co_ci_u32_e64 v<1>, null, s<1>, (?:0|v<1>), (?:s<1>|vcc_lo))",
                        form,
                    ),
                    "unsupported scheduled instruction",
                )
            dst, src = regs[:count], regs[count:]
            require(pending.isdisjoint(regs), "pending scalar load")
            scalar = [int(r[1:]) for r in dst if re.fullmatch(r"s\d+", r)]
            if scalar:
                events.append(f".write {scalar}")
            require(all(r in state for r in src), "undefined scheduled input")
            inputs = [state[r] for r in src]
            if load or store:
                require(load or not pending, "store with pending loads")
                effects.append(form)
                observed.extend(inputs)
                if load:
                    # Equal addresses need not return equal words at different loads.
                    form = f"{form} at {len(effects)}"
                    pending.update(dst)
                    if xcnt:
                        events.append(f".issue .km {[int(r[1:]) for r in src]}")
            for j, r in enumerate(dst):
                require(r not in writes, "overlapping destinations")
                writes[r] = f"w{len(bindings)}"
                bindings.append(
                    f'let {writes[r]} := op "{form}" [{", ".join(inputs)}] {j}'
                )
        state.update(writes)
    require(effects and "store" in effects[-1], "missing store")
    return effects, "\n     ".join([*bindings, f"[{', '.join(observed)}]"]), events


def scheduled_kernel(a, b, xcnt):
    left, src, before = scheduled_words(a, xcnt)
    right, dst, after = scheduled_words(b, xcnt)
    require(left == right, "different memory operations")
    return a, b, "load and store inputs", xcnt_proof(("scheduled", src, dst), before, after)


def vector_result(line, width):
    dst = register_words(line.split()[1].rstrip(","))
    require(
        len(dst) == width and all(r.startswith("v") and int(r[1:]) < 256 for r in dst),
        "invalid vector load result",
    )
    return [int(r[1:]) for r in dst]


def load_events(ops, *, partial):
    # Preserve physical accesses before normalization, including both halves
    # of dual instructions and address words that alias a new destination.
    events, touched = [], set()

    def flush():
        if touched:
            events.append(f".access {sorted(touched)}")
            touched.clear()

    for line in ops:
        op = line.split()[0]
        if wait := re.fullmatch(r"s_wait_(loadcnt_dscnt|loadcnt|dscnt|samplecnt) 0x([0-9a-f]+)", line):
            if events and (partial or wait[2] == "0"):
                flush()
                for counter in wait[1].split("_"):
                    events.append(f".{counter[:-3]}Wait {int(wait[2], 16)}")
            continue
        if events:
            for token in re.findall(r"\bv(?:\d+|\[\d+:\d+\])", line):
                touched.update(int(r[1:]) for r in register_words(token))
        if op in ("image_load", "image_gather4"):
            require(
                re.search(r" dmask:0x1 dim:SQ_RSRC_IMG_[12]D cfs:CFS_(?:32|64|128)B$", line),
                "unsupported image result",
            )
            kind, width = ("image", 1) if op == "image_load" else ("gather", 4)
        elif op in ("flat_load_b32", "flat_load_b128"):
            kind, width = "flat", 1 if op == "flat_load_b32" else 4
        elif op.startswith(("global_load_b", "global_load_u", "buffer_load_", "tbuffer_load_")):
            width = {"b64": 2, "b128": 4, "xyz": 3}.get(op.split("_")[-1], 1)
            if op.startswith("buffer_load_format_"):
                kind = "formatted"
            else:
                kind = {"global": "globalLoad", "buffer": "buffer", "tbuffer": "typed"}[op.split("_")[0]]
        elif op.startswith(("buffer_atomic_", "global_atomic_")) and re.search(
            r"\bth:TH_ATOMIC_(?:NT_)?RETURN\b", line
        ):
            kind = "cmpswap" if op == "buffer_atomic_cmpswap_b32" else "atomic"
            width = 2 if kind == "cmpswap" or op.endswith("64") else 1
        else:
            continue
        flush()
        events.append(f".issue .{kind} {vector_result(line, width)}")
    flush()
    return tuple(events)


def load_proof(proof, paths, *, partial):
    traces = (load_events(ops, partial=partial) for ops in paths)
    traces = tuple(dict.fromkeys(trace for trace in traces if trace))
    return ("load_wait", proof, traces) if traces else proof


def kernel_trace(ops, slots, *, kernarg_xcnt=False, loop=None):
    # Compare the fallthrough path, including one visit to any retry loop.
    # Preserve the order of vector operations, EXEC updates and memory effects.
    # Only copies, fixed lane reads and invariant kernarg loads can move.
    shape, steps, loads = [], [], []
    written, pending, events = set(), set(), []

    def fresh(key, count):
        return [slots.setdefault((key, j), 256 + len(slots)) for j in range(count)]

    def step(reads, dst=(), src=()):
        require(len(dst) == len(src), "wrong scalar destination width")
        require(pending.isdisjoint((*reads, *dst, *src)), "pending scalar load")
        if dst:
            events.append(f".write {list(dst)}")
        written.update(dst)
        if reads or dst:
            steps.append((tuple(reads), tuple(zip(dst, src))))

    require(ops[-1:] == ["s_endpgm"], "missing kernel exit")
    # Two adjacent broadcasts under the same EXEC commute at distinct VGPRs.
    ops = list(ops)
    order_minima(ops)
    order_partial_products(ops)
    setup = "s_mov_b32 exec_lo, 63" in ops and any(
        x.startswith(("global_load_async_to_lds_", "tensor_load_to_lds ")) for x in ops
    )
    pipeline = loop is not None and not any(x.startswith("tensor_load_to_lds ") for x in ops)
    if pipeline:
        setup = False
    barrier = setup and "s_barrier_wait -1" in ops
    exec_version = 0
    for i in range(len(ops) - 1):
        # In async setup a second AND kills both SCC results.
        if setup and i + 2 < len(ops) and ops[i + 2].startswith("s_and_b32 "):
            mask = re.fullmatch(r"s_and_b32 (s\d+), (s\d+), 0xffff", ops[i])
            add = re.fullmatch(r"s_add_co_[iu]32 (s\d+), (s\d+), 4", ops[i + 1])
            if mask and add and mask[1] not in add.groups() and add[1] != mask[2]:
                ops[i], ops[i + 1] = ops[i + 1], ops[i]
        # S_MUL_I32 leaves SCC unchanged. Move it across an independent
        # workgroup field extract only if it cannot read or clobber the field.
        field = re.fullmatch(r"s_bfe_u32 (s\d+), ttmp6, 0x400[\da-f]{2}", ops[i])
        mul = re.fullmatch(r"s_mul_i32 (s\d+), (s\d+), (s\d+)", ops[i + 1])
        if field and mul and field[1] not in mul.groups():
            ops[i], ops[i + 1] = ops[i + 1], ops[i]
        x, y = [re.fullmatch(r"v_mov_b32_e32 (v\d+), s\d+", s) for s in ops[i : i + 2]]
        if x and y and x[1] > y[1]:
            ops[i], ops[i + 1] = ops[i + 1], ops[i]
        if ops[i].startswith("v_mov_b64_e32 "):
            x, y = [
                re.fullmatch(r"v_mov_b64_e32 v\[(\d+):(\d+)\], s\[\d+:\d+\]", s)
                for s in ops[i : i + 2]
            ]
            if x and y and int(x[1]) > int(y[2]):
                ops[i], ops[i + 1] = ops[i + 1], ops[i]

    for i, line in enumerate(ops[:-1]):
        op = line.split()[0]
        regs = []
        groups = []

        def record(m):
            group = [int(r[1:]) for r in register_words(m[0])]
            groups.append(group)
            regs.extend(group)
            return f"s<{len(group)}>"

        require(not re.search(r"[<>{]|\[\[", line), "unresolved kernel operand")
        form = re.sub(r"\bs(?:\d+\b|\[\d+:\d+\])", record, line)
        require(all(r < 106 for r in regs), "special scalar register")
        if setup:
            # Before the first EXEC write only broadcasts can set v1:v3.
            # Capture each source at issue, including both halves of VOPD.
            if line == "s_mov_b32 exec_lo, 63":
                step([129, 130, 131])
                setup = False
            elif form == "s_mov_b32 s<1>, exec_lo":
                step([], regs, fresh("initial EXEC", 1))
                continue
            elif form == "v_dual_mov_b32 v1, 0 :: v_dual_mov_b32 v2, s<1>":
                step([], [129, 130], fresh("0", 1) + regs)
                continue
            elif m := re.fullmatch(r"v_mov_b32_e32 v([123]), (?:0|s<1>)", form):
                step([], [128 + int(m[1])], regs or fresh("0", 1))
                continue
            else:
                require(
                    (
                        line.startswith("s_")
                        and "exec" not in line
                        and not re.search(r"\bv(?:\d|\[)", line)
                    )
                    or form in ("v_nop", "global_prefetch_b8 v0, s<2> scope:SCOPE_SE"),
                    "unsupported async setup",
                )
        if op.startswith(("global_load_async_", "cluster_load_async_", "global_store_async_")):
            events.append(f".issue .asyncDma {regs}")
        elif (
            op.startswith("global_load_")
            or (op.startswith("buffer_atomic_") and op.endswith("_f64"))
            or (kernarg_xcnt and op.startswith(("buffer_load_", "tbuffer_load_")))
        ):
            events.append(f".issue .load {regs}")
        elif kernarg_xcnt and op.startswith(("global_store_", "buffer_store_")):
            events.append(f".issue .store {regs}")
        elif kernarg_xcnt and op == "global_prefetch_b8":
            events.append(f".issue .xcntOnly {regs}")
        if loop is not None:
            if re.fullmatch(r"\.LBB\d+_\d+:", line):
                require(not loop, "multiple loop headers")
                loop.append((len(steps), len(events), i))
            if op.startswith("s_cbranch_"):
                require(op == "s_cbranch_scc1", "unsupported conditional branch")
                require(len(loop) == 1 and line.split()[-1] + ":" in ops, "bad backedge")
                loop.append((len(steps), len(events), i))
            if form == "s_wait_xcnt 0x1":
                require(len(loop) == 1, "expected loop wait")
                events.append(".wait 1")
                shape.append(form)
                continue
            # In the pipeline prologue the low add can straddle the two
            # first-lane reads. Record each write at issue (one read can
            # overwrite the low input), aligning only the shape and slots.
            if pipeline and not loop and form == "s_add_co_u32 s<1>, s<1>, 8":
                reads = [
                    "s_wait_loadcnt 0x1", "v_readfirstlane_b32 s<1>, v2",
                    "s_wait_loadcnt 0x0", "v_readfirstlane_b32 s<1>, v3",
                ]
                pos = len(shape) - 4 if shape[-4:] == reads else len(shape)
                step(regs[1:], regs[:1], fresh(("low", pos), 1))
                shape.insert(pos, form)
                continue
            if pipeline and not loop and op == "v_readfirstlane_b32":
                require(re.fullmatch(r"v_readfirstlane_b32 s<1>, v[23]", form), "bad lane read")
                epoch = sum(x.startswith("v_readfirstlane_b32 ") for x in shape)
                step([], regs, fresh(("lane", epoch), 1))
                shape.append(form)
                continue
            if form == "s_add_co_ci_u32 s<1>, s<1>, 0":
                # Waits, moves and first-lane reads preserve SCC.
                skip = ("v_mov_b32_e32 ", "s_wait_loadcnt ", "v_readfirstlane_b32 ")
                prev = next((x for x in reversed(shape) if not x.startswith(skip)), "")
                require(
                    re.fullmatch(r"s_add_co_u32 s<1>, s<1>, [48]", prev),
                    "missing low address carry",
                )
                shape.append(form)
                step(regs[1:], regs[:1], fresh(len(shape), 1))
                continue
            if re.fullmatch(
                r"s_cbranch_scc1 \.LBB\d+_\d+|s_cmp_lt_[iu]32 s<1>, s<1>"
                r"|global_load_async_to_lds_b32 v\d+, v\d+, s<2> offset:(?:4 nv|8|12)"
                r"|global_load_b32 v\d+, v\d+, s<2> offset:4|s_wait_asynccnt 0x2",
                form,
            ):
                shape.append(form)
                step(regs)
                continue
            if re.fullmatch(
                r"s_add_nc_u64 s<2>, s<2>, [48]|s_lshl2_add_u32 s<1>, s<1>, s<1>", form
            ):
                count = len(groups[0])
                shape.append(form)
                step(regs[count:], regs[:count], fresh(len(shape), count))
                continue
            # Keep all loop reads explicit, even copies. Each corresponding
            # instruction supplies a shared result after its inputs agree.
            if loop and re.fullmatch(r"s_mov_b32 s<1>, (?:s<1>|exec_lo|-?\d+)", form):
                shape.append(form)
                step(regs[1:], regs[:1], fresh(len(shape), 1))
                continue
        if barrier or loop == []:
            # A barrier does not change EXEC. Keep each save at its actual
            # issue point but share its value until the next EXEC write.
            if form == "s_mov_b32 s<1>, exec_lo":
                step([], regs, fresh(("EXEC", exec_version), 1))
                continue
            if "exec" in line or op.startswith("v_cmpx"):
                require(
                    form in ("s_mov_b32 exec_lo, 63", "s_mov_b32 exec_lo, s<1>"),
                    "unsupported barrier EXEC update",
                )
                exec_version += 1
        if barrier:
            if line == "s_barrier_wait -1":
                # Ignore the wait position within a run of pure VGPR adds.
                # Preserve its order relative to all memory operations.
                j = len(shape)
                while j and re.fullmatch(
                    r"v_dual_add_nc_u32 v\d+, v\d+, v\d+ :: v_dual_add_nc_u32 v\d+, v\d+, v\d+",
                    shape[j - 1],
                ):
                    j -= 1
                shape.insert(j, line)
                continue
            if re.fullmatch(
                r"s_barrier_signal -1|s_wait_dscnt 0x[67]"
                r"|ds_load_b128 v\[\d+:\d+\], v\d+(?: offset:\d+)?",
                line,
            ):
                shape.append(line)
                continue
        if re.fullmatch(r"s_clause 0x[1236]", line):
            continue
        if loop and op in ("s_wait_kmcnt", "s_wait_xcnt"):
            shape.append(form)
        if line == "s_wait_kmcnt 0x0":
            pending.clear()
            events.append(".complete .km")
            continue
        if line == "s_wait_xcnt 0x0":
            events.append(".wait 0")
            continue
        if line in ("s_wait_loadcnt 0x0", "s_wait_loadcnt_dscnt 0x0"):
            events.append(".complete .load")
        if line == "s_wait_storecnt 0x0":
            events.append(".complete .store")
        if line == "s_wait_asynccnt 0x0":
            events.append(".complete .asyncDma")
        if (
            line == "s_load_b64 s[2:3], s[0:1], 0x24 nv"
            or form == "s_load_b64 s<2>, s<2>, 0x0"
        ):
            # The unknown OS kernarg pair and indirect scalar loads need
            # the actual address at issue. Keep these reads in order.
            shape.append(form)
            step(groups[1], groups[0], fresh(len(shape), 2))
            pending.update(groups[0])
            if kernarg_xcnt:
                events.append(f".issue .km {groups[1]}")
            continue
        if (
            m := re.fullmatch(
                r"s_load_b(32|64|96|128|256|512) s<(\d+)>, s<2>, (0x[\da-f]+) nv", form
            )
        ) and groups[1] == [4, 5]:
            require(
                written.isdisjoint(groups[1])
                and int(m[1]) == 32 * int(m[2]),
                "changed kernarg address or width",
            )
            require(not loop, "loop kernarg load")
            loads.append(form)
            step([], groups[0], fresh(form, len(groups[0])))
            if kernarg_xcnt:
                events.append(f".issue .km {groups[1]}")
            pending.update(groups[0])
            continue
        if m := re.fullmatch(
            r"s_mov_b(32|64) s<(\d+)>, (s<\2>|-?\d+|[124]\.0|0x[\da-f]+)", form
        ):
            require(not loop and int(m[1]) == 32 * int(m[2]), "wrong move width")
            if "." in m[3]:
                require(m[1] == "64", "expected FP64 literal")
            src = groups[1] if len(groups) == 2 else fresh(m[3], len(regs))
            step([], groups[0], src)
            continue
        if m := re.fullmatch(r"v_readlane_b32 s<1>, (v\d+), (15|31|47|63)", form):
            # Cross only lane writes and DPP moves to other VGPRs.
            epoch = len(shape)
            while epoch:
                move = re.match(
                    r"v_(?:writelane_b32|mov_b32_dpp) (v\d+),", shape[epoch - 1]
                )
                if not move or move[1] == m[1]:
                    break
                epoch -= 1
            step([], regs, fresh((epoch, form), 1))
            continue

        # Keep reads of saved masks explicit. Equal prior mask inputs and
        # identical EXEC operations supply the same saved words on both sides.
        count = 0
        if re.fullmatch(
            r"s_(?:mov|or_saveexec|and_saveexec)_b32 s<1>, (?:exec_lo|-1|vcc_lo)"
            r"|s_(?:mov|or_saveexec|and_saveexec)_b64 s<2>, (?:exec|-1|vcc)",
            form,
        ):
            count = len(regs)
        elif re.fullmatch(
            r"s_(?:bcnt1_i32_b(?:32|64)|mul_i32|mul_hi_u32|add_co_u32|and_b32|lshl_b32|not_b32) s<1>, .+"
            r"|s_(?:and|or)_b64 s<2>, .+|s_or_b32 s<1>, .+"
            r"|s_xor_b64 s<2>, s<2>, s<2>|s_lshr_b64 s<2>, s<2>, 31"
            r"|s_(?:mul_u64|add_nc_u64|sub_nc_u64) s<2>, s<2>, (?:s<2>|0x[\da-f]+)"
            r"|s_lshl_b64 s<2>, s<2>, s<1>|s_add_co_i32 s<1>, s<1>, s<1>"
            r"|s_bfe_u32 s<1>, (?:s<1>|ttmp[67]), 0x[\da-f]+"
            r"|s_getreg_b32 s<1>, hwreg\(HW_REG_IB_STS2, (?:6|21), 4\)"
            r"|s_load_(?:b32|[iu]8|[iu]16) s<1>, s<2>, 0x[024](?: nv)?"
            r"|s_load_b128 s<4>, s<2>, 0x0|s_load_b64 s<2>, s<2>, 0x0 nv"
            r"|s_load_b96 s<3>, s<2>, 0x8 nv"
            r"|s_(?:cls_i32|clz_i32_u32|sext_i32_i16|cvt_f32_[iu]32) s<1>, s<1>"
            r"|s_xor_b32 s<1>, s<1>, s<1>|s_sub_co_i32 s<1>, 32, s<1>"
            r"|s_add_co_i32 s<1>, s<1>, -?\d+"
            r"|s_(?:lshr_b32|pack_ll_b32_b16) s<1>, .+|s_lshl_b64 s<2>, 0xffff, s<1>"
            r"|s_(?:m(?:in|ax)_[iu]32|ashr_i32|bfe_i32|sext_i32_i8|cselect_b32) s<1>, .+"
            r"|v_cmp_[gl][te]_[iu]64_e64 s<1>, s<2>, s<2>|v_readfirstlane_b32 s<1>, v\d+",
            form,
        ):
            count = len(groups[0])
        elif re.fullmatch(r"s_sub_co_u32 s<1>, s<1>, s<1>", form):
            count = 1
        elif re.fullmatch(r"v_(?:add|sub)_co_u32 v0, s<1>, s<1>, (?:s<1>|v0)", form):
            # The first SGPR receives the carry, possibly aliasing a source.
            count = 1
        elif re.fullmatch(r"v_(?:add|sub)_co_ci_u32_e64 v1, s<1>, s<1>, 0, s<1>", form):
            count = 1
        elif re.fullmatch(r"s_(?:add|sub)_co_ci_u32 s<1>, s<1>, s<1>", form):
            require(
                shape and shape[-1] == form.replace("_co_ci_", "_co_"),
                "missing low carry or borrow",
            )
            count = 1
        elif form == "s_add_co_ci_u32 s<1>, s<1>, 0":
            require(
                shape and shape[-1] == "s_add_co_u32 s<1>, s<1>, s<1>",
                "missing low address carry",
            )
            count = 1
        elif re.fullmatch(
            r"v_mad_co_u64_u32 v\[0:1\], null, s<1>, v0, s<2>", form
        ) and ops[i + 1 :] == [
            "v_mov_b32_e32 v1, 0",
            "global_store_b32 v1, v0, s[2:3]",
            "s_endpgm",
        ]:
            # madLow proves the discarded high word cannot affect the store.
            regs.pop()
        else:
            require(
                re.fullmatch(
                    r"s_(?:mov|or|and_not1)_b(?:32 exec_lo|64 exec), .+"
                    r"|s_setreg_imm32_b32 hwreg\(HW_REG_WAVE_MODE, 25, 1\), 1"
                    r"|s_cmp_lg_u32 s<1>, 0|v_nop|global_prefetch_b8 v0, s<2> scope:SCOPE_SE"
                    r"|global_load_b(?:32|64|128) v.+, v\d+, s<2>(?: scale_offset| offset:16)?"
                    r"|s_wait_loadcnt 0x[1-3]|s_cmp_eq_u32 s<1>, (?:[0-3]|15|0xffff)"
                    r"|s_cselect_b32 m0, s<1>, s<1>|ds_or_b32 v\d+, v\d+"
                    r"|ds_load_b32 v\d+, v\d+(?: offset:4)?"
                    r"|tensor_load_to_lds s<4>, s<8>|s_wait_(?:tensor|async)cnt 0x[01a]"
                    r"|(?:(?:global|cluster)_load_async_to|global_store_async_from)_lds_b32 v\d+, v\d+, s<2> offset:4"
                    r"|ds_load_b64 v\[\d+:\d+\], v\d+"
                    r"|global_store_d16_hi_b16 (?:v\d+, v\d+, s<2>|v\[\d+:\d+\], v\d+, off)"
                    r"|v_bfi_b32 v\d+, (?:0xffff|s<1>), s<1>, v\d+|v_ldexp_f32 v\d+, s<1>, s<1>"
                    r"|v_(?:msad_u8|ashr_pk_u8_i32|med3_i32|max_num_f32_e64|perm_pk16_b4_u4) v.+"
                    r"|flat_(?:load_b128|store_b(?:64|128)) v.+|s_wait_loadcnt_dscnt 0x0"
                    r"|v_(?:m(?:in|ax)3?_num_f(?:16|32|64)(?:_e32)?|max_[iu]32_e32|perm_b32|lshl_or_b32) v.+"
                    r"|s_cbranch_exec(?:n)?z \.LBB\d+_\d+|\.LBB\d+_\d+:"
                    r"|s_wait_(?:load|store|ds|sample)cnt 0x0|global_(?:wb|inv) scope:SCOPE_(?:DEV|SE)"
                    r"|ds_store_(?:b32 v\d+, v\d+|b64 v\d+, v\[\d+:\d+\])"
                    r"|buffer_atomic_(?:min|max)_num_f32 v0, v1, s<4>, s<1> offen th:TH_ATOMIC_NT_RETURN"
                    r"|buffer_atomic_(?:add|min_num|max_num)_f64 v\[0:1\], v2, s<4>, "
                    r"(?:s<1> offen|null idxen offset:4) th:TH_ATOMIC_NT_RETURN"
                    r"|(?:buffer_atomic_(?:add_u(?:32|64)|sub_u(?:32|64)|cmpswap_b32)"
                    r"|buffer_load_(?:b32|b64|b128|u8|u16|d16_(?:hi_)?b16|format_x)|tbuffer_load_format_xyz|global_atomic_add_u32"
                    r"|image_(?:gather4|load|store)"
                    r"|ds_(?:add|sub|and|or|xor|min|max)_rtn_[biu](?:32|64)"
                    r"|(?:buffer|global)_store_b(?:8|16|32|64|96|128)) v.+"
                    r"|v_(?:add|sub)_co(?:_ci)?_u32(?:_e64(?:_dpp)?)? v\d+, (?:vcc(?:_lo)?|null), .+"
                    r"|v_mad_co_u64_u32 v\[\d+:\d+\], null, .+"
                    r"|v_max_num_f64_e64 v\[\d+:\d+\], -s<2>, -s<2>"
                    r"|v_(?:add_nc|sub_nc|add_f16|mul|mov|dual|mbcnt|and|or|xor|bfrev|cndmask|cvt|lshlrev"
                    r"|lshrrev|mad_u32|permlanex16|pk|writelane)_\w+ v.+"
                    r"|v_cmp_\w+ vcc(?:_lo)?, .+|v_cmpx_eq_u32_e32 0, v\d+",
                    form,
                ),
                "unsupported kernel instruction " + op,
            )
        shape.append(form)
        step(regs[count:], regs[:count], fresh(len(shape), count))
        if op.startswith("s_load_"):
            pending.update(regs[:count])
            if kernarg_xcnt:
                events.append(f".issue .km {groups[1]}")
    return (shape, sorted(loads)), tuple(steps), events


def async_loop(a, b):
    slots = {}
    paths = []

    def split(ops):
        bounds = []
        shape, steps, events = kernel_trace(ops, slots, kernarg_xcnt=True, loop=bounds)
        require(len(bounds) == 2, "expected one backedge")
        (start, first, header), (end, last, branch) = bounds
        # Check both immediate exit and one taken backedge. The latter
        # carries pending addresses into writes before the next issue.
        repeated = events[:last] + events[first:]
        second = ops[:branch] + ops[header:]
        paths.extend((ops, second))
        written, live = set(), []
        for reads, copies in steps[start:]:
            live.extend(r for r in reads if r not in written)
            require(all(src >= 256 for _, src in copies), "untracked loop copy")
            written.update(dst for dst, _ in copies)
        return shape, steps[:start], steps[start:end], steps[end:], live, (events, repeated)

    left, entry, body, tail, src, before = split(a)
    right, other, iteration, exit_ops, dst, after = split(b)
    require(left == right and len(src) == len(dst), "different loop operations")
    # Include values used only on exit. Pair all reads before the first
    # definition and check the relation at entry and again on the backedge.
    pairs = sorted(set(zip(src, dst)))
    require(len(pairs) == len(set(src)) == len(set(dst)), "inconsistent live inputs")

    def trace(prefix, loop, suffix, index):
        live = tuple(pair[index] for pair in pairs)
        observe = (live, ())
        reset = ((), tuple((r, 256 + len(slots) + i) for i, r in enumerate(live)))
        return prefix + (observe, reset) + loop + (observe,) + suffix

    pair = "trace", trace(entry, body, tail, 0), trace(other, iteration, exit_ops, 1)
    proof = xcnt_proof(pair, *before, *after)
    return a, b, "loop entry and backedge inputs", kernel_result_proof(proof, paths)


def kernel_dataflow(a, b, *, kernarg_xcnt=False):
    slots = {}
    left, src, before = kernel_trace(a, slots, kernarg_xcnt=kernarg_xcnt)
    right, dst, after = kernel_trace(b, slots, kernarg_xcnt=kernarg_xcnt)
    require(left == right, "different kernel operations")
    proof = xcnt_proof(("trace", src, dst), before, after)
    return a, b, "fallthrough scalar inputs", kernel_result_proof(proof, (a, b))


PACKED_SCALAR = re.compile(r"v_pk_(?:add_nc_u64|(?:add|mul|fma)_f64) .*\bs\[")


def packed_inputs(ops):
    # GFX1251 isPackedSingleSGPR64BitInst reads the low 64 bits of
    # each scalar tuple and broadcasts them to both packed channels.
    def low_pair(m):
        lo, hi = map(int, m.groups())
        require(lo % 4 == 0 and hi == lo + 3 and hi < 106, "bad packed scalar tuple")
        return f"s[{lo}:{lo + 1}]"

    return [
        re.sub(r"\bs\[(\d+):(\d+)\]", low_pair, op) if PACKED_SCALAR.match(op) else op
        for op in ops
    ]


def fp64_signs(ops):
    # Model one work item. Each word carries its source index and XOR mask.
    require(
        ops[:9] == [
            "s_setreg_imm32_b32 hwreg(HW_REG_WAVE_MODE, 25, 1), 1",
            "s_mov_b64 s[64:65], 0",
            "v_nop",
            "global_prefetch_b8 v0, s[64:65] scope:SCOPE_SE",
            "s_load_b64 s[0:1], s[4:5], 0x24 nv",
            "v_and_b32_e32 v0, 0x3ff, v0",
            "s_delay_alu instid0(VALU_DEP_1)",
            "v_lshlrev_b32_e32 v56, 8, v0",
            "s_wait_kmcnt 0x0",
        ] and ops[-1:] == ["s_endpgm"],
        "unexpected vector address setup",
    )
    regs, stores, loaded = {}, {}, set()
    for line in ops[9:-1]:
        if re.fullmatch(r"s_clause 0x[1d]", line):
            continue
        if re.fullmatch(r"s_wait_loadcnt 0x[\da-f]+", line):
            continue
        if m := re.fullmatch(r"v_xor_b32_e32 v(\d+), 0x80000000, v\1", line):
            v = int(m[1])
            require(v in regs, "undefined sign word")
            index, mask = regs[v]
            regs[v] = index, mask ^ 0x80000000
            continue
        m = re.fullmatch(
            r"global_(load_b128 v\[(\d+):(\d+)\], v56|store_b128 v56, v\[(\d+):(\d+)\]), "
            r"s\[0:1\](?: offset:(\d+))?", line
        )
        require(m, "unexpected vector memory operation")
        v, high, offset = int(m[2] or m[4]), int(m[3] or m[5]), int(m[6] or 0)
        require(
            v % 4 == 0 and high == v + 3 < 56
            and offset % 16 == 0 and offset < 256,
            "invalid vector tuple",
        )
        if m[2]:
            require(offset not in loaded, "duplicate vector load")
            loaded.add(offset)
            for j in range(4):
                regs[v + j] = offset // 4 + j, 0
        else:
            require(offset in loaded and offset not in stores and v in regs, "invalid vector store")
            stores[offset] = tuple(regs[v + j] for j in range(4))
    require(len(stores) == 16, "incomplete vector stores")
    return tuple(word for offset in sorted(stores) for word in stores[offset])


def fp64_sign_output(text, fn):
    ops = kernel_output(text, fn, "amdgpu12.51-unknown-unknown-unknown-gfx1251")
    return ops, fp64_signs(ops)


DS_RESULT = re.compile(r"ds_(?:load_b|\w+_rtn_[biu])(32|64|128) ")


def kernel_result_proof(proof, paths):
    proof = load_proof(proof, paths, partial=True)
    traces = tuple(ds_events(ops) for ops in paths if any(DS_RESULT.match(x) for x in ops))
    return ("ds_wait", proof, traces) if traces else proof


def ds_events(ops):
    # Between DS issues and waits only the set of VGPR accesses matters.
    # Record both sides of dual instructions, including overwrites.
    events, touched = [], set()

    def flush():
        if touched:
            events.append(f".access {sorted(touched)}")
            touched.clear()

    for line in ops:
        if wait := re.fullmatch(r"s_wait_(?:loadcnt_)?dscnt 0x([0-9a-f]+)", line):
            flush()
            events.append(f".wait {int(wait[1], 16)}")
            continue
        issue = line.startswith(("ds_load_tr8_b64 ", "ds_swizzle_b32 ", "ds_load_2addr_b32 "))
        for lo, hi in re.findall(r"\bv(?:\[)?(\d+)(?::(\d+)\])?", line):
            require(int(lo) <= int(hi or lo) < 512, "invalid DS trace VGPR")
            touched.update(range(int(lo), int(hi or lo) + 1))
        if result := DS_RESULT.match(line):
            flush()
            regs = vector_result(line, int(result[1]) // 32)
            events.append(f".issue {regs}")
        elif issue:
            flush()
            dst = re.match(r"\w+ v(?:\[(\d+):(\d+)\]|(\d+)), ", line)
            require(dst, "invalid DS result")
            regs = [int(dst[3])] if dst[3] else list(range(int(dst[1]), int(dst[2]) + 1))
            events.append(f".issue {regs}")
    flush()
    return tuple(events)


def lds_fma_trace(ops):
    # Six ordered LDS reads fill v0:v11. The last two overwrite the address
    # registers only after their final uses. EXEC stays fixed throughout.
    loads = [4, 6, 8, 10, 0, 2]
    require(
        ops[:7] == [
            "s_setreg_imm32_b32 hwreg(HW_REG_WAVE_MODE, 25, 1), 1",
            "s_mov_b64 s[64:65], 0",
            "v_nop",
            "global_prefetch_b8 v0, s[64:65] scope:SCOPE_SE",
            "s_load_b128 s[0:3], s[4:5], 0x24 nv",
            "s_wait_kmcnt 0x0",
            "v_dual_mov_b32 v0, s2 :: v_dual_mov_b32 v2, s3",
        ]
        and ops[-2:] == ["global_store_b128 v4, v[0:3], s[0:1]", "s_endpgm"],
        "unexpected LDS FMA setup or store",
    )
    for i, v in enumerate(loads):
        addr = 0 if i < 4 else 2
        require(re.fullmatch(
            rf"ds_load_2addr_b32 v\[{v}:{v+1}\], v{addr} (?:offset0:\d+ )?offset1:\d+",
            ops[7 + i],
        ), "unexpected paired LDS load")

    # Track the first active lane of each VGPR and use slots 128+ for SGPRs.
    steps, events = [], []
    broadcast = set()
    for line in ops[13:-2]:
        if re.fullmatch(r"s_wait_dscnt 0x[0-6]", line):
            continue
        if m := re.fullmatch(r"v_readfirstlane_b32 s(\d+), v(\d+)", line):
            s, v = map(int, m.groups())
            require(2 <= s < 106 and v < 12, "invalid lane read")
            steps.append(((), ((128 + s, v),)))
            continue
        if m := re.fullmatch(r"v_mov_b64_e32 v\[(\d+):(\d+)\], s\[(\d+):(\d+)\]", line):
            v, end, s, high = map(int, m.groups())
            require(end == v + 1 < 12 and high == s + 1 < 106, "bad broadcast pair")
            broadcast.update((v, end))
            steps.append(((), ((v, 128 + s), (end, 128 + high))))
            continue
        if line == "v_pk_max_num_f64 v[0:3], v[0:3], v[0:3]":
            reads, writes = range(4), range(4)
        elif line == "v_pk_fma_f64 v[0:3], v[0:3], v[4:7], v[8:11]":
            reads, writes = range(12), range(4)
        elif m := re.fullmatch(r"v_xor_b32_e32 v([13]), 0x80000000, v\1", line):
            reads = writes = [int(m[1])]
        elif line == "v_mov_b32_e32 v4, 0":
            reads, writes = [], [4]
        else:
            raise ValueError("unsupported LDS FMA instruction")
        events.append(line)
        broadcast.difference_update(writes)
        slot = 256 + 4 * len(events)
        steps.append((tuple(reads), tuple((v, slot + j) for j, v in enumerate(writes))))
    require(
        len(events) >= 2 and events[-2].startswith("v_pk_fma_f64 ")
        and events[-1] == "v_mov_b32_e32 v4, 0"
        and {0, 1, 2, 3} <= broadcast and 4 not in broadcast,
        "missing FMA result broadcast or store offset",
    )
    steps.append(((4, 0, 1, 2, 3), ()))
    return events, tuple(steps)


def lds_fma(a, b):
    require(a[:13] == b[:13] and len(a) >= 15, "different LDS setup")
    left, src = lds_fma_trace(a)
    right, dst = lds_fma_trace(b)
    require(left == right, "different packed operations")
    check_origins(src, dst)
    proof = "ds_wait", ("trace", src, dst), (ds_events(a), ds_events(b))
    return a, b, "first active lane and store inputs", proof


def division_paths(ops):
    # Split the SCC diamond at the actual targets. Each path gets a
    # separate register bank so that neither can inherit the other's writes.
    jumps = [(i, x) for i, x in enumerate(ops) if x.startswith(("s_branch", "s_cbranch", "."))]
    require(len(jumps) == 4, "expected one division diamond")
    (start, cond), (end, jump), (alt, label), (join, merge) = jumps
    require(
        re.fullmatch(r"\.LBB\d+_2:", label)
        and merge == label[:-2] + "3:"
        and cond == "s_cbranch_scc0 " + label[:-1]
        and jump == "s_branch " + merge[:-1]
        and alt == end + 1,
        "unexpected division branch target",
    )
    entry, wide, narrow = ops[:start], ops[start + 1:end], ops[alt + 1:join]
    tail = ops[join + 1:]
    if tail[:1] == ["v_nop"]:
        tail = tail[1:]
    require(
        len(entry) >= 7
        and entry[-4] == "s_wait_kmcnt 0x0"
        and entry[-3].startswith("s_or_b64 ")
        and entry[-2].startswith("s_cmp_lg_u32 ")
        and entry[-1].startswith("s_mov_b32 ")
        and tail[-2:] == ["global_store_b64 v2, v[0:1], s[0:1]", "s_endpgm"],
        "unexpected division entry or store",
    )
    # Normalize the independent conversion after the accumulating FMAC.
    for i in range(len(wide) - 1):
        cvt = re.fullmatch(r"s_cvt_u32_f32 (s\d+), (s\d+)", wide[i])
        mac = re.fullmatch(r"s_fmac_f32 (s\d+), (s\d+), 0xcf800000", wide[i + 1])
        if cvt and mac and cvt[1] not in mac.groups() and mac[1] != cvt[2]:
            wide[i], wide[i + 1] = wide[i + 1], wide[i]
    return entry[:-3], entry[-3:], wide, narrow, tail


def division_dataflow(a, b):
    slots = {}

    def trace(ops):
        prefix, test, wide, narrow, tail = division_paths(ops)
        entry, loads, events = kernel_trace(prefix + ["s_endpgm"], slots)
        require(
            not any(e.startswith(".issue ") for e in events)
            and not load_events(prefix, partial=True)
            and not any(DS_RESULT.match(x) for x in prefix),
            "unexpected division request",
        )
        shape, steps = [entry], []
        for bank, path in [(0, wide), (128, narrow)]:
            require(path, "empty division path")
            for reads, copies in loads:
                require(
                    all(r < 106 for r in reads) and all(r < 106 and s >= 256 for r, s in copies),
                    "unexpected argument setup",
                )
                steps.append((tuple(bank + r for r in reads), tuple((bank + r, s) for r, s in copies)))
            for line in test + path + tail[:-1]:
                regs = []

                def record(m):
                    group = register_words(m[0])
                    require(all(int(r[1:]) < 106 for r in group), "special scalar register")
                    regs.extend(bank + int(r[1:]) for r in group)
                    return f"s<{len(group)}>"

                require(not re.search(r"[<>{]|\[\[", line), "unresolved division operand")
                form = re.sub(r"\bs(?:\d+\b|\[\d+:\d+\])", record, line)
                shape.append(form)
                if re.fullmatch(r"s_(?:or_b64|and_b64|mul_u64|(?:add|sub)_nc_u64) s<2>, .+", form):
                    count = 2
                elif re.fullmatch(
                    r"(?:s_(?:mov_b32|cvt_f32_u32|cvt_u32_f32|fmac_f32|mul_f32|trunc_f32|mul_hi_u32"
                    r"|mul_i32|(?:add|sub)_co(?:_ci)?_[iu]32|or_b32|cselect_b32)|v_s_rcp_f32"
                    r"|v_readfirstlane_b32) s<1>, .+", form
                ):
                    count = 1
                else:
                    require(re.fullmatch(
                        r"s_cmp_(?:lg|eq|ge)_u32 s<1>, (?:0|s<1>)"
                        r"|v_(?:cvt_f32_u32|cvt_u32_f32|mul_f32|rcp_iflag_f32|mov_b64|mov_b32)_e32 v.+"
                        r"|v_dual_mov_b32 v2, 0 :: v_dual_mov_b32 v0, s<1>|v_nop"
                        r"|global_store_b64 v2, v\[0:1\], s<2>", form
                    ), "unsupported division instruction")
                    count = 0
                # FMAC also reads its destination. SCC producers and
                # consumers stay in order on each path.
                reads = regs if line.startswith("s_fmac_f32 ") else regs[count:]
                copies = tuple(
                    (r, slots.setdefault(("division", len(steps), j), 256 + len(slots)))
                    for j, r in enumerate(regs[:count])
                )
                steps.append((tuple(reads), copies))
            shape.append("end path")
        return shape, tuple(steps)

    left, src = trace(a)
    right, dst = trace(b)
    require(left == right, "different division paths")
    check_origins(src, dst)
    return a, b, "scalar inputs on both division paths", ("trace", src, dst)


def check_origins(src, dst):
    # A reordered pair of identical opcodes can have different input origins.
    # Reject these before invoking Lean, which retries a failed batch one by one.
    def origins(steps):
        state = {}
        for reads, copies in steps:
            yield from (state.get(r, r) for r in reads)
            state.update({dst: state.get(src, src) for dst, src in copies})

    require(list(origins(src)) == list(origins(dst)), "different arithmetic inputs")


def arithmetic_dataflow(a, b, xcnt):
    result = kernel_dataflow(a, b, kernarg_xcnt=xcnt)
    pair = result[-1]
    while pair[0] in WAIT_CHECKS:
        pair = pair[1]
    _, src, dst = pair
    check_origins(src, dst)
    return result


def monitor_scope(before, after, ir, a, b):
    # On GFX1250, finalizeLoad raises workgroup monitor loads to SCOPE_SE.
    # Resolve the metadata reference instead of inferring scope from the name.
    call = re.fullmatch(
        r"(%\w+) = call <([24]) x i32> @llvm\.amdgcn\.global\.load\.monitor\.b(64|128)\.v\2i32"
        r"\(ptr addrspace\(1\) %\w+, i32 [25], metadata (!\d+)\)",
        ir[-4] if len(ir) >= 4 else "",
    )
    require(
        call and int(call[2]) * 32 == int(call[3])
        and sum("@llvm.amdgcn.global.load.monitor." in x for x in ir) == 1
        and re.fullmatch(rf"store <{call[2]} x i32> {call[1]}, ptr addrspace\(1\) %\w+", ir[-3])
        and ir[-2:] == ["ret void", "}"]
        and all(
            re.findall(rf"^[ \t]*{call[4]}\s*=\s*(.*)$", text, re.M) == ['!{ !"workgroup" }']
            for text in (before, after)
        ),
        "expected a workgroup acquire or seq_cst monitor load",
    )
    bits = call[3]
    require(
        len(a) == len(b) >= 4 and a[:-4] == b[:-4] and a[-3:] == b[-3:]
        and sum("load_monitor" in op for op in b) == 1,
        "changed monitor sequence",
    )
    load = re.fullmatch(
        rf"global_load_monitor_b{bits} (v\[\d+:\d+\]), "
        r"(?:v\[\d+:\d+\], off offset:32|v\d+, s\[\d+:\d+\] (?:offset:32|scale_offset))",
        a[-4],
    )
    scope = re.fullmatch(re.escape(a[-4]) + r" scope:SCOPE_(CU|SE|DEV|SYS)", b[-4])
    wait = re.fullmatch(r"s_wait_loadcnt 0x([0-9a-f]+)", b[-3])
    require(
        load and scope and wait
        and re.fullmatch(rf"global_store_b{bits} v\[\d+:\d+\], {re.escape(load[1])}, off", b[-2]),
        "unexpected monitor operands or waits",
    )
    dest = vector_result(b[-4], int(call[2]))
    actual = ("CU", "SE", "DEV", "SYS").index(scope[1])
    return "monitor_scope", actual, tuple(dest), int(wait[1], 16)


def zero_wait(ir, ops, fn):
    require(
        ir[0] == f"define amdgpu_ps void @{fn}() {{"
        and ir[-2:] == ["ret void", "}"] and len(ir) in (4, 5),
        "unsupported wait shader",
    )
    counters = []
    for inst in ir[1:-2]:
        m = re.fullmatch(r"call void @llvm\.amdgcn\.s\.wait\.(\w+)\(i16 0\)", inst)
        require(m, "expected a zero wait intrinsic")
        counters.append(m[1])
    require(
        counters in (["loadcnt", "dscnt"], ["storecnt", "dscnt"])
        or len(counters) == 1
        and counters[0] in {"loadcnt", "storecnt", "dscnt", "kmcnt", "samplecnt", "bvhcnt", "expcnt"},
        "unsupported wait counters",
    )
    require(
        ops == ["s_wait_" + "_".join(counters) + " 0x0", "s_endpgm"],
        "wrong wait opcode or threshold",
    )
    fields = {"loadcnt": "vmcnt", "storecnt": "vscnt"}
    return "zero_wait", tuple(fields.get(c, c) for c in counters)


def bvh_size_cases(before, after, output):
    # These checks follow the closing brace of the corresponding function.
    suffix = r"^}\n\n; GFX1250: codeLenInByte = (\d+)\n; GFX13: codeLenInByte = (\d+)$"

    def extract(text):
        sizes = re.findall(suffix, text, re.M)
        runs, blocks = parse(re.sub(suffix, "}\n\n", text, flags=re.M))
        require(len(sizes) == len(blocks), "missing function sizes")
        return runs, blocks, dict(zip(blocks, sizes))

    prev, old, sizes = extract(before)
    runs, blocks, current = extract(after)
    require(
        prev == runs and old.keys() == blocks.keys()
        and any("GFX13" in prefixes for _, prefixes in runs.values())
        and not re.search(r'"target-(cpu|features)"', before + after)
        and all(sizes[fn][0] == current[fn][0] for fn in blocks),
        "changed encoding runs, targets or GFX1250 sizes",
    )
    for line, (cmd, prefixes) in runs.items():
        if "GFX13" not in prefixes:
            require(
                all(
                    checks(old[fn], prefixes, full=True) == checks(blocks[fn], prefixes, full=True)
                    for fn in blocks
                ),
                "changed unrelated encoding checks",
            )
            continue
        require(
            re.fullmatch(
                r"; RUN: llc -mtriple=amdgpu13\.10 -show-mc-encoding -mattr=[+-]real-true16 < %s",
                cmd.strip(),
            ),
            "unsupported encoding target",
        )
        for fn, body in blocks.items():
            try:
                result = bvh_removal(cmd, fn, old[fn], prefixes, body, prefixes, encoded=True)
                lengths = [sizes[fn][1], current[fn][1]]
                for ops, length in zip(result[:2], lengths):
                    size = 0
                    for op in ops:
                        encoding = re.fullmatch(
                            r"[^;]+ ; encoding: \[(0x[0-9a-f]{2}(?:,0x[0-9a-f]{2})*)\]", op
                        )
                        require(encoding, "missing literal instruction bytes")
                        width = encoding[1].count(",") + 1
                        require(width in (4, 8, 12), "unexpected instruction width")
                        size += width
                    require(str(size) == length, "instruction bytes disagree with code length")
                if output:
                    pair = output(line)
                    match_assembly(pair, cmd, fn, old[fn], prefixes, body, prefixes)
                    for text, length in zip(pair, lengths):
                        info = re.split(r"^[ \t]*\.size\s+" + re.escape(fn) + ",", text, flags=re.M)
                        require(len(info) == 2, "missing or ambiguous function size")
                        suffix_info = info[1].split(".globl")[0]
                        require(
                            re.findall(r"^; codeLenInByte = (\d+)$", suffix_info, re.M) == [length],
                            "emitted code length disagrees with checks",
                        )
            except ValueError as e:
                yield fn, line, "bvh_wait", None, str(e)
            else:
                yield fn, line, "bvh_wait", result, ""


def bvh_removal(cmd, fn, old, base, body, new, *, encoded=False):
    # Do not infer BVH availability from image support. Accept only the
    # default GFX1310 subtarget and known unrelated selector options.
    flags = {
        "<", "%s", "-o", "-", "-O0", "-global-isel", "-global-isel=0", "-global-isel=1",
        "-amdgpu-load-store-vectorizer=0", "-amdgpu-enable-delay-alu=0",
        "-mattr=+real-true16", "-mattr=-real-true16", "-mattr=+cumode", "-mattr=-flat-for-global",
    }
    if encoded:
        flags.add("-show-mc-encoding")
    args = cmd.split()
    targets = [arg for arg in args if arg.startswith("-mtriple=")]
    require(
        re.match(r";\s*RUN:\s+llc ", cmd)
        and len(targets) == 1
        and re.fullmatch(r"-mtriple=amdgpu13\.10(?:-amd-(?:amdpal|amdhsa))?", targets[0])
        and set(args[args.index("llc") + 1 :]) <= flags | set(targets),
        "unsupported BVH target or options",
    )
    require(
        [x for x in old.splitlines() if not x.lstrip().startswith(";")]
        == [x for x in body.splitlines() if not x.lstrip().startswith(";")],
        "changed BVH input",
    )
    a, b = checks(old, base, full=True), checks(body, new, full=True)
    wait = "s_wait_bvhcnt 0x0"
    if encoded:
        wait += " ; encoding: [0x00,0x00,0xc3,0xbf]"
    require(
        b and b[-1].partition(" ; encoding:")[0] in ("s_endpgm", "s_set_pc_i64 s[30:31]")
        and a.count(wait) == 1 and [op for op in a if op != wait] == b
        and not any(re.search(r"bvh|\{\{|\[\[", op, re.I) for op in b),
        "expected only a zero BVH wait removal",
    )
    for block, prefixes in ((old, base), (body, new)):
        contiguous_checks(block, prefixes, fn, b[-1], loop=True, atomic=True)
    return a, b, "BVH wait readiness", ("bvh_wait",)


def cfs_metadata(line):
    inst, sep, metadata = line.partition(", !amdgpu.cfs ")
    field = re.fullmatch(r"!\{i32 ([123])\}", metadata)
    require(sep and field, "missing CFS metadata")
    return inst, int(field[1])


def cfs_pair(ir, ops):
    # Associate each field with its own opcode, even if the sizes coincide.
    require(
        len(ir) >= 5 and ir[-2:] == ["ret void", "}"]
        and all(
            x == "entry:" or re.fullmatch(
                r"%[\w.]+ = (?:call i32 @llvm\.amdgcn\.workitem\.id\.x\(\)"
                r"|getelementptr(?: inbounds)? i32, ptr(?: addrspace\(1\))? %[\w.]+, i32 %[\w.]+)", x
            ) for x in ir[1:-4]
        )
        and sum(x.count("cfs:") for x in ops) == 2,
        "unexpected CFS pair",
    )
    read_ir, load_field = cfs_metadata(ir[-4])
    write_ir, store_field = cfs_metadata(ir[-3])
    if "@llvm.amdgcn.image.load." in read_ir:
        image = re.fullmatch(
            r"(%[\w.]+) = call float @llvm\.amdgcn\.image\.load\.1d\.f32\.i32"
            r"\(i32 1, i32 %[\w.]+, <8 x i32> (%[\w.]+), i32 0, i32 0\)", read_ir,
        )
        require(
            image and write_ir == (
                f"call void @llvm.amdgcn.image.store.1d.f32.i32(float {image[1]}, "
                f"i32 1, i32 0, <8 x i32> {image[2]}, i32 0, i32 0)"
            ),
            "unsupported CFS image pair",
        )
        require(
            len(ops) >= 4 and sum(x.startswith("image_") for x in ops) == 2
            and ops[-3] == "s_wait_loadcnt 0x0",
            "unexpected CFS image accesses or wait",
        )
        flags = r" dmask:0x1 dim:SQ_RSRC_IMG_1D cfs:CFS_(32|64|128)B"
        src = re.fullmatch(r"image_load (v\d+), v\d+, (s\[\d+:\d+\])" + flags, ops[-4])
        require(src, "unexpected CFS image load")
        dst = re.fullmatch(rf"image_store {src[1]}, v\d+, {re.escape(src[2])}" + flags, ops[-2])
        require(dst, "unexpected CFS image store")
        return "cfs_pair", load_field, store_field, int(src[3]), int(dst[1])

    load = re.fullmatch(
        r"(%[\w.]+) = load( atomic)? i32, ptr( addrspace\([157]\))? %[\w.]+"
        r"( +monotonic)?(, align 4)?", read_ir,
    )
    require(load and bool(load[2]) == bool(load[4]), "unsupported CFS load")
    space = load[3] or ""
    family = {
        "": "flat", " addrspace(1)": "global", " addrspace(5)": "scratch", " addrspace(7)": "buffer",
    }[space]
    atomic = bool(load[2])
    require(
        (not atomic or load[5] and family != "scratch")
        and re.fullmatch(
            rf"store{load[2] or ''} i32 {re.escape(load[1])}, ptr{re.escape(space)} %[\w.]+"
            + (r" +monotonic, align 4" if atomic else ""), write_ir,
        ),
        "unsupported CFS store or ordering",
    )
    scope = " scope:SCOPE_SYS" if atomic and family != "buffer" else ""
    policy = scope + r" cfs:CFS_(32|64|128)B"
    if family == "scratch":
        read, write = r"off, s\d+", r"off, {val}, s\d+"
    elif family == "buffer":
        read = r"v\d+, s\[\d+:\d+\], null offen"
        write = "{val}, " + read
    else:
        read = r"v\d+, s\[\d+:\d+\](?: scale_offset)?"
        write = r"v\d+, {val}, s\[\d+:\d+\]"
    indices = [
        i for i, x in enumerate(ops)
        if x.startswith(("flat_", "global_", "scratch_", "buffer_", "image_"))
    ]
    require(len(indices) == 2 and indices[1] == len(ops) - 2, "unexpected CFS accesses")
    i, j = indices
    src = re.fullmatch(rf"{family}_load_b32 (v\d+), " + read + policy, ops[i])
    require(src, "unexpected CFS load policy")
    dst = re.fullmatch(f"{family}_store_b32 " + write.format(val=src[1]) + policy, ops[j])
    wait = "s_wait_loadcnt_dscnt 0x0" if family == "flat" else "s_wait_loadcnt 0x0"
    require(dst and ops[j - 1] == wait, "unexpected CFS store policy or wait")
    for op in ops[i + 1 : j - 1]:
        move = re.fullmatch(r"v_mov_b32_e32 (v\d+), s\d+", op)
        require(
            family == "buffer" and (
                op == "s_wait_kmcnt 0x0" or re.fullmatch(r"s_mov_b32 s\d+, s\d+", op)
                or move and move[1] != src[1]
            ),
            "unexpected instruction before CFS wait",
        )
    return "cfs_pair", load_field, store_field, int(src[2]), int(dst[1])


def cfs_bits(size):
    return {"32": 384, "64": 256, "128": 128}[size]


def cfs_intrinsic(ir, ops):
    # The last intrinsic operand contains the shifted field. The async
    # load can instead take unshifted metadata with a zero policy operand.
    body = ir[2:] if ir[1] == "entry:" else ir[1:]
    require(len(body) in (3, 4) and body[-2:] == ["ret void", "}"], "unexpected CFS intrinsic body")
    call = body[0]
    metadata = "!amdgpu.cfs " in call
    if metadata:
        call, field = cfs_metadata(call)
    policy = re.search(r", i32 (0|128|256|384)\)$", call)
    require(policy and (policy[1] == "0") == metadata, "unsupported CFS intrinsic policy")
    if not metadata:
        field = int(policy[1]) >> 7
    call = call[:policy.start()]
    buffer = r"<4 x i32> %\w+, i32 %\w+, i32 %\w+"
    image = r"<8 x i32> %\w+"
    forms = {
        "raw.tbuffer.load.v3f32": ("<3 x float>", buffer + ", i32 78", "tbuffer_load_format_xyz"),
        "raw.buffer.load.i32": ("i32", buffer, "buffer_load_b32"),
        "raw.buffer.load.format.f32": ("float", buffer, "buffer_load_format_x"),
        "raw.buffer.atomic.add.i32": ("i32", "i32 1, " + buffer, "buffer_atomic_add_u32"),
        "image.load.1d.f32.i32": ("float", r"i32 1, i32 %\w+, " + image + ", i32 0", "image_load"),
        "image.gather4.2d.v4f32.f32": (
            "<4 x float>", r"i32 1, float %\w+, float %\w+, " + image + r", <4 x i32> %\w+, i1 0, i32 0",
            "image_gather4",
        ),
        "global.load.async.to.lds.b32": (
            "void", r"ptr addrspace\(1\) %\w+, ptr addrspace\(3\) @\w+, i32 0", "global_load_async_to_lds_b32",
        ),
    }
    prefix, _, callee = call.partition(" @llvm.amdgcn.")
    name, _, args = callee.partition("(")
    require(name in forms, "unsupported CFS intrinsic")
    ty, signature, opcode = forms[name]
    require(re.fullmatch(signature, args), "unexpected CFS intrinsic operands")
    if ty == "void":
        require(prefix == "call void" and len(body) == 3, "unexpected async load")
    else:
        result = re.fullmatch(r"(%\w+) = call " + re.escape(ty), prefix)
        require(
            not metadata and result and len(body) == 4
            and re.fullmatch(rf"store(?: volatile)? {re.escape(ty)} {result[1]}, ptr addrspace\(1\) %\w+", body[1]),
            "unexpected CFS intrinsic result",
        )
    accesses = [x for x in ops if x.startswith(("tbuffer_", "buffer_", "image_", "global_"))]
    expected = [opcode]
    if ty != "void":
        bits = {"<3 x float>": 96, "<4 x float>": 128}.get(ty, 32)
        expected.append(f"global_store_b{bits}")
    require(
        [x.split()[0] for x in accesses] == expected and sum(x.count("cfs:") for x in ops) == 1,
        "unexpected CFS intrinsic access",
    )
    operands = {
        "tbuffer_load_format_xyz": r"v\[\d+:\d+\], v\d+, s\[\d+:\d+\], s\d+ format:78 offen",
        "global_load_async_to_lds_b32": r"v\d+, v\d+, s\[\d+:\d+\]",
        "image_load": r"v\d+, v\d+, s\[\d+:\d+\] dmask:0x1 dim:SQ_RSRC_IMG_1D",
        "image_gather4": (
            r"v\[\d+:\d+\], \[v\d+, v\d+\], s\[\d+:\d+\], s\[\d+:\d+\] dmask:0x1 dim:SQ_RSRC_IMG_2D"
        ),
    }.get(opcode, r"v\d+, v\d+, s\[\d+:\d+\], s\d+ offen")
    instr = re.fullmatch(
        rf"{opcode} {operands}( th:TH_ATOMIC_RETURN)? cfs:CFS_(32|64|128)B", accesses[0],
    )
    require(instr, "unexpected CFS intrinsic modifiers")
    hint = int(opcode == "buffer_atomic_add_u32")
    return "cfs_policy", field, 0, hint, cfs_bits(instr[2]) | int(bool(instr[1]))


def cfs_policy_bits(policy):
    hint, scope, size = policy.groups()
    return cfs_bits(size) | {None: 0, "SYS": 24, "DEV": 16}[scope] | int(bool(hint))


def cfs_rmw(ir, ops):
    # Atomic expansion leaves the initial load unannotated. Only the
    # returning atomic instruction may carry the metadata's fill size.
    buffer = ir[0].startswith("define float ")
    require(len(ir) == (5 if buffer else 6), "unexpected CFS atomic body")
    inst, field = cfs_metadata(ir[2])
    if buffer:
        gep = re.fullmatch(r"(%\w+) = getelementptr float, ptr addrspace\(7\) %\w+, i32 256", ir[1])
        require(gep, "unexpected CFS buffer offset")
        rmw = re.fullmatch(
            rf'(%\w+) = atomicrmw fadd ptr addrspace\(7\) {gep[1]}, float %\w+ syncscope\("agent"\) seq_cst',
            inst,
        )
        require(rmw and ir[3] == f"ret float {rmw[1]}", "unexpected CFS buffer atomic")
        expected = ["buffer_load_b32", "global_wb", "buffer_atomic_cmpswap_b32", "global_inv"]
        operands = r"v\[\d+:\d+\], v\d+, s\[\d+:\d+\], null offen"
        index = 2
    else:
        require(ir[1] == "entry:" and ir[-2:] == ["ret void", "}"], "unexpected CFS atomic kernel")
        rmw = re.fullmatch(r"(%\w+) = atomicrmw add ptr addrspace\(1\) %\w+, i32 %\w+ monotonic", inst)
        if rmw:
            store = rf"store i32 {rmw[1]}, ptr addrspace\(1\) %\w+"
            expected = ["global_atomic_add_u32", "global_store_b32"]
            operands = r"v\d+, v\d+, v\d+, s\[\d+:\d+\]"
            index = 0
        else:
            rmw = re.fullmatch(r"(%\w+) = atomicrmw fadd ptr %\w+, float %\w+ monotonic", inst)
            require(rmw, "unsupported CFS atomic operation")
            store = rf"store float {rmw[1]}, ptr %\w+"
            expected = ["flat_load_b32", "flat_atomic_cmpswap_b32", "flat_store_b32"]
            operands = r"v\d+, v\d+, v\[\d+:\d+\], s\[\d+:\d+\]"
            index = 1
        require(re.fullmatch(store, ir[3]), "unexpected CFS atomic result store")
    accesses = [i for i, op in enumerate(ops) if op.startswith(("flat_", "global_", "buffer_"))]
    require(
        [ops[i].split()[0] for i in accesses] == expected and sum(x.count("cfs:") for x in ops) == 1,
        "unexpected CFS atomic accesses",
    )
    i = accesses[index]
    policy = re.fullmatch(
        rf"{expected[index]} {operands}( th:TH_ATOMIC_RETURN)?(?: scope:SCOPE_(SYS|DEV))? cfs:CFS_(32|64|128)B",
        ops[i],
    )
    require(policy, "unexpected CFS atomic policy")
    if buffer:
        require(
            ops[accesses[1]] == "global_wb scope:SCOPE_DEV"
            and ops[i + 1 : i + 4] == ["s_wait_loadcnt 0x0", "global_inv scope:SCOPE_DEV", "s_wait_loadcnt 0x0"],
            "unexpected CFS buffer invalidation",
        )
    elif index == 1:
        require(ops[i + 1] == "s_wait_loadcnt_dscnt 0x0", "missing CFS flat wait")
    else:
        require(
            i + 3 < accesses[-1]
            and re.fullmatch(r"\.LBB\d+_\d+:", ops[i + 1])
            and re.fullmatch(r"s_or_b32 exec_lo, exec_lo, s\d+", ops[i + 2])
            and ops[i + 3] == "s_wait_loadcnt 0x0",
            "missing CFS global wait",
        )
    return "cfs_policy", field, 0 if buffer else 3, 1, cfs_policy_bits(policy)


def global_cfs(ir, ops):
    # Associate the IR metadata with the memory operation itself, even
    # when legalization inserts a wait or invalidation immediately after it.
    require(
        len(ir) in (5, 6) and ir[1] == "entry:" and ir[-2:] == ["ret void", "}"],
        "unexpected CFS kernel",
    )
    inst, field = cfs_metadata(ir[2])
    if re.fullmatch(r"store volatile i32 %\w+, ptr addrspace\(1\) %\w+, align 4", inst):
        opcode, scope, hint = "global_store_b32", 3, 0
        waits = ["s_wait_storecnt 0x0"]
        require(len(ir) == 5, "unexpected volatile store kernel")
    else:
        val, _, op = inst.partition(" = ")
        require(
            re.fullmatch(r"%\w+", val) and len(ir) == 6
            and re.fullmatch(rf"store i32 {val}, ptr addrspace\(1\) %\w+, align 4", ir[3]),
            "unexpected CFS result store",
        )
        if re.fullmatch(r"load volatile i32, ptr addrspace\(1\) %\w+, align 4", op):
            opcode, scope, hint = "global_load_b32", 3, 0
            waits = ["s_wait_loadcnt 0x0"]
        else:
            if re.fullmatch(
                r'load atomic i32, ptr addrspace\(1\) %\w+ syncscope\("agent"\) '
                r'(?:acquire|seq_cst), align 4',
                op,
            ):
                opcode, scope, hint = "global_load_b32", 2, 0
            elif re.fullmatch(
                r'atomicrmw add ptr addrspace\(1\) %\w+, i32 %\w+ syncscope\("agent"\) acquire',
                op,
            ):
                opcode, scope, hint = "global_atomic_add_u32", 2, 1
            else:
                raise ValueError("unsupported CFS operation")
            waits = ["s_wait_loadcnt 0x0", "global_inv scope:SCOPE_DEV", "s_wait_loadcnt 0x0"]

    indices = [i for i, line in enumerate(ops) if line.startswith("global_")]
    expected = [opcode] + (["global_inv"] if scope == 2 else [])
    if len(ir) == 6:
        expected.append("global_store_b32")
    require(
        [ops[i].split()[0] for i in indices] == expected
        and sum(line.count("cfs:") for line in ops) == 1,
        "unexpected CFS memory operations",
    )
    i = indices[0]
    policy = re.fullmatch(
        rf"{opcode} v\d+, v\d+, " + (r"v\d+, " if hint else "")
        + r"s\[\d+:\d+\]( th:TH_ATOMIC_RETURN)? scope:SCOPE_(SYS|DEV) cfs:CFS_(32|64|128)B",
        ops[i],
    )
    require(policy and ops[i + 1 : i + 1 + len(waits)] == waits, "unexpected CFS policy or waits")
    return "cfs_policy", field, scope, hint, cfs_policy_bits(policy)


def cfs_dataflow(ir, a, b):
    # SIDefines.h encodes CFS in cache policy bits 8:7. The metadata
    # consumed by SIMemoryLegalizer supplies the unshifted field.
    expected = []
    for line in ir:
        if m := re.search(r", !amdgpu\.cfs !\{i32 ([123])\}$", line):
            if " = atomicrmw add ptr addrspace(1)" in line:
                op = "global_atomic_add_u32"
            elif "ptr addrspace(7)" in line and " = load " in line:
                op = "buffer_load_b32"
            elif "ptr addrspace(7)" in line and line.startswith("store "):
                op = "buffer_store_b32"
            elif "@llvm.amdgcn.image.load." in line:
                op = "image_load"
            elif "@llvm.amdgcn.image.store." in line:
                op = "image_store"
            else:
                raise ValueError("unsupported CFS metadata")
            field = int(m[1])
        elif m := re.search(
            r"@llvm\.amdgcn\.(raw\.tbuffer\.load|raw\.buffer\.load(?:\.format)?|image\.gather4)"
            r"\..*, i32 (128|256|384)\)$",
            line,
        ):
            op = {
                "raw.tbuffer.load": "tbuffer_load_format_xyz",
                "raw.buffer.load": "buffer_load_b32",
                "raw.buffer.load.format": "buffer_load_format_x",
                "image.gather4": "image_gather4",
            }[m[1]]
            field = int(m[2]) >> 7
        else:
            continue
        expected.append((op, f"cfs:CFS_{256 >> field}B"))
    actual = [
        (line.split()[0], line.split()[-1])
        for line in b
        if line.startswith(("buffer_", "tbuffer_", "image_", "global_atomic_"))
    ]
    require(expected and actual == expected, "CFS policy disagrees with IR")
    return kernel_dataflow(a, b)


def expanded_bit_stores(ops):
    # After the two loads s[0:1] is the output pointer and s[2:3] holds
    # the packed bits. Preserve the vector schedule and compare store words.
    prefix = [
        "s_setreg_imm32_b32 hwreg(HW_REG_WAVE_MODE, 25, 1), 1",
        "s_mov_b64 s[64:65], 0",
        "v_nop",
        "global_prefetch_b8 v0, s[64:65] scope:SCOPE_SE",
        "s_load_b128 s[0:3], s[4:5], 0x24 nv",
    ]
    loads = [
        "s_wait_kmcnt 0x0",
        "s_load_b64 s[2:3], s[2:3], 0x0 nv",
        "s_wait_kmcnt 0x0",
    ]
    require(
        ops[: len(prefix)] == prefix and ops[-1:] == ["s_endpgm"], "changed bit load"
    )
    # Before KMCNT only zero copies are independent of the pending load.
    # Its address pair becomes writable after XCNT reaches zero.
    tail = ops[len(prefix) : -1]
    waited = tail[:1] == ["s_wait_xcnt 0x0"]
    start = int(waited)
    events = [".issue .km [4, 5]"]
    if waited:
        events.append(".wait 0")
    regs = {"0": "0"}
    while start < len(tail) and (
        m := re.fullmatch(r"s_mov_b32 (s\d+), (0|s\d+)", tail[start])
    ):
        require(
            4 <= int(m[1][1:]) < 106 and m[2] in regs,
            "pending bit load",
        )
        events.append(f".write [{int(m[1][1:])}]")
        regs[m[1]] = "0"
        start += 1
    require(tail[start : start + len(loads)] == loads, "missing bit load wait")
    regs.update(s2="s2", s3="s3")
    lanes = {}
    shape, stores = [], []

    def read(r):
        require(regs.get(r) is not None, "undefined bit expansion input")
        return regs[r]

    def valid_dst(r):
        require(2 <= int(r[1:]) < 106, "invalid bit destination")

    for line in tail[start + len(loads) :]:
        if m := re.fullmatch(r"v_writelane_b32 v1, (s\d+), ([0-3])", line):
            require("v1" not in regs, "overlapping lane scratch")
            # An undefined high half may be spilled and restored. It can
            # only feed the ignored high input of a one-bit signed BFE.
            lanes[m[2]] = regs.get(m[1])
        elif m := re.fullmatch(r"v_readlane_b32 (s\d+), v1, ([0-3])", line):
            valid_dst(m[1])
            require(m[2] in lanes, "unwritten scratch lane")
            regs[m[1]] = lanes[m[2]]
        elif m := re.fullmatch(
            r"s_bfe_i64 (s\[\d+:\d+\]), (s\[\d+:\d+\]|vcc), 0x10000", line
        ):
            lo, hi = words(m[1])
            valid_dst(lo)
            valid_dst(hi)
            # bfeI64LowBit permits zeroing the unused high input word.
            src = read("vcc_lo" if m[2] == "vcc" else words(m[2])[0])
            expr = f"(bfeI (0#32 ++ ({src} : BitVec 32)) 0x10000).1"
            regs[lo], regs[hi] = f"({expr}.setWidth 32)", f"({expr}.extractLsb' 32 32)"
        elif m := re.fullmatch(r"s_lshr_b32 vcc_lo, (s\d+), (\d+)", line):
            regs["vcc_lo"] = f"((lshr {read(m[1])} {value(m[2])}).1)"
        elif re.fullmatch(
            r"s_(?:mov_b32 s\d+, (?:s\d+|0)|bfe_u32 s\d+, s\d+, 0x100[01][\da-f]"
            r"|lshr_b32 s\d+, s\d+, \d+|and_b32 s\d+, s\d+, 1"
            r"|and_b64 s\[\d+:\d+\], s\[\d+:\d+\], 1)",
            line,
        ):
            dst, src, *_ = line.split(" ", 1)[1].split(", ")
            for r in register_words(src) if src != "0" else []:
                read(r)
            for r in register_words(dst):
                valid_dst(r)
            regs.update(instruction(line, regs))
        elif line.startswith(("v_mov_", "v_dual_")):
            halves = line.split(" :: ")
            require(len(halves) in (1, 2), "invalid bit copies")
            op = "v_dual_mov_b32" if len(halves) == 2 else "v_mov_b32_e32"
            updates = {}
            for half in halves:
                m = re.fullmatch(rf"{op} (v\d+), ([sv]\d+|0)", half)
                require(m and m[1] not in updates, "invalid bit copy")
                updates[m[1]] = read(m[2])
            require(not lanes or "v1" not in updates, "overlapping lane scratch")
            shape.append(tuple(updates))
            regs.update(updates)
        elif m := re.fullmatch(
            r"global_store_b128 (v\d+), (v\[\d+:\d+\]), s\[0:1\](?: offset:\d+)?", line
        ):
            data = register_words(m[2])
            require(len(data) == 4 and read(m[1]) == "0", "invalid bit store")
            shape.append(line)
            stores.extend(read(r) for r in data)
        else:
            require(
                re.fullmatch(r"s_wait_xcnt 0x[0-5]|s_clause 0x[15b]", line),
                "unsupported bit expansion",
            )
            shape.append(line)
    require(stores, "missing bit stores")
    return shape, tuple(stores), events


def scalar_trace(ops, *, shader=False):
    # Keep vector destinations, operands and instruction order fixed. Record
    # each scalar read before installing the new words of a load or lane read.
    shape, steps, events = [], [], []
    pending = set()
    if not shader:
        require(ops[-1:] == ["s_endpgm"], "missing kernel exit")
        ops = ops[:-1]
    for i, line in enumerate(ops):
        op = line.split()[0]
        load = re.fullmatch(r"s_load_(?:b(32|64|96|128|256|512)|u8|u16)", op)
        require("<" not in line, "invalid scalar operand")
        words = []

        def record(m):
            group = register_words(m[0])
            words.extend(int(r[1:]) for r in group)
            return f"s<{len(group)}>"

        shape.append(re.sub(r"\bs(?:\d+\b|\[\d+:\d+\])", record, line))
        require(all(r < 106 for r in words), "special scalar register")
        count = 0
        if load:
            count = int(load[1] or 32) // 32
            pattern = rf"{op} s<{count}>, s<2>, 0x[0-9a-f]+ nv"
            if shader and op in ("s_load_b32", "s_load_u16", "s_load_u8"):
                pattern += rf"|{op} s<1>, s<2>, s<1> offset:0x[0-9a-f]+(?: scale_offset)? nv"
        elif shader and op == "v_add_nc_u32_e32":
            pattern = r"v_add_nc_u32_e32 v\d+, (?:4|6), v\d+"
        elif shader and op in ("global_store_b8", "global_store_b16", "global_store_b32") and ", off" in line:
            pattern = rf"{op} v\[\d+:\d+\], v\d+, off(?: offset:[46])?"
        elif shader and op == "s_buffer_load_b64":
            count = 2
            pattern = r"s_buffer_load_b64 s<2>, s<4>, s<1> offset:0x0 nv"
        elif shader and op in ("s_add_f32", "s_cvt_f32_f16"):
            count = 1
            pattern = r"s_add_f32 s<1>, s<1>, s<1>|s_cvt_f32_f16 s<1>, s<1>"
        elif shader and op in ("s_add_co_u32", "s_add_co_ci_u32"):
            count = 1
            pattern = rf"{op} s<1>, s<1>, s<1>"
        elif shader and op in ("s_add_nc_u64", "s_lshl_b64"):
            count = 2
            pattern = r"s_add_nc_u64 s<2>, s<2>, s<2>|s_lshl_b64 s<2>, s<2>, 4"
        elif op in (
            "s_min_u32",
            "s_max_u32",
            "s_add_co_i32",
            "s_sub_co_i32",
            "s_sub_co_u32",
            "s_cselect_b32",
            "v_sub_co_u32",
        ):
            # The vector subtract's scalar output is its carry mask. Read
            # both sources before replacing it, even if one aliases the mask.
            count = 1
            pattern = (
                r"s_(?:m(?:in|ax)_u32|add_co_i32|sub_co_[iu]32) s<1>, s<1>, s<1>"
                r"|s_cselect_b32 s<1>, (?:s<1>, s<1>|1, 0)"
                r"|v_sub_co_u32 v\d+, s<1>, s<1>, s<1>"
            )
        elif op in ("s_mov_b64", "s_bfe_i64"):
            count = 2
            pattern = r"s_mov_b64 s<2>, 0|s_bfe_i64 s<2>, s<2>, 0x10000"
        elif op in (
            "v_readfirstlane_b32",
            "s_mov_b32",
            "s_bfe_i32",
            "s_bfe_u32",
            "s_and_b32",
            "s_ashr_i32",
            "s_lshr_b32",
        ):
            count = 1
            pattern = (
                r"v_readfirstlane_b32 s<1>, v\d+|s_mov_b32 s<1>, (?:0x[0-9a-f]+|\d+|-1)"
                r"|s_(?:bfe_[iu]32|ashr_i32|lshr_b32|and_b32) s<1>, s<1>, (?:0x[0-9a-f]+|\d+)"
                r"|s_and_b32 s<1>, (?:0x[0-9a-f]+|\d+), s<1>"
            )
        else:
            pattern = (
                r"s_(?:clause|wait_kmcnt|wait_xcnt|wait_loadcnt|wait_storecnt) 0x[0-9a-f]+"
                r"|s_wait_loadcnt_dscnt 0x0|s_set_pc_i64 s<2>"
                r"|s_cmp_(?:gt|le)_u32 s<1>, s<1>|s_cmp_lg_u32 s<1>, 0"
                r"|v_cndmask_b32_e64 v\d+, v\d+, s<1>, s<1>"
                r"|global_load_b(?:32 v\d+|64 v\[\d+:\d+\]), v\d+, s<2>(?: scale_offset)?"
                r"|v_lshlrev_b32_e32 v\d+, 3, v\d+|v_mul_lo_u32 v\d+, v\d+, v\d+"
                r"|v_mad_co_u64_u32 v\[\d+:\d+\], null, v\d+, v\d+, 0"
                r"|v_add3_u32 v\d+, v\d+, v\d+, v\d+"
                r"|buffer_store_b(?:32 v\d+|64 v\[\d+:\d+\]), off, s<4>, null"
                r"|v_mov_b16_e32 v\d+\.l, s<1>"
                r"|global_load_u(?:8|16) v\d+, v\[\d+:\d+\], off scope:SCOPE_SYS"
                r"|scratch_store_b32 off, v\d+, s<1> scope:SCOPE_SYS"
                r"|s_setreg_imm32_b32 hwreg\(HW_REG_WAVE_MODE, 25, 1\), 1|v_nop"
                r"|global_prefetch_b8 v0, s<2> scope:SCOPE_SE|global_load_u8 v\d+, v\d+, s<2> nv"
                r"|v_mov_b32_e32 v\d+, (?:s<1>|v\d+|0)|v_mov_b64_e32 v\[\d+:\d+\], s<2>"
                r"|v_and_b32_e32 v\d+, 0x[0-9a-f]+, v\d+|v_bfe_[iu]32 v\d+, v\d+, \d+, \d+"
                r"|v_lshrrev_b32_e32 v\d+, \d+, v\d+"
                r"|v_dual_ashrrev_i32 v\d+, \d+, v\d+ :: v_dual_mov_b32 v\d+, s<1>"
                r"|v_dual_mov_b32 v\d+, (?:0|s<1>|v\d+) :: v_dual_(?:mov_b32 v\d+, (?:s<1>|v\d+)"
                r"|add_nc_u32 v\d+, s<1>, v\d+|bitop2_b32 v\d+, s<1>, v\d+ bitop3:0x[0-9a-f]+)"
                r"|v_permlanex?16_b32 v\d+, v\d+, s<1>, s<1>(?: op_sel:\[[01],[01]\])?"
                r"|global_store_b(?:(?:8|16|32) v\d+, v\d+|(?:64|96|128) v\d+, v\[\d+:\d+\]), s<2>(?: offset:\d+)?"
            )
        require(re.fullmatch(pattern, shape[-1]), "unsupported scalar dataflow")
        # Check physical hazards before dropping semantically unused words.
        require(pending.isdisjoint(words), "pending scalar load")
        if line == "s_wait_kmcnt 0x0":
            pending.clear()
        elif load or op == "s_buffer_load_b64":
            pending.update(words[:count])
        # XCNT protects address inputs from immediate scalar definitions.
        # Load writeback is asynchronous and is not an immediate definition.
        if load or op == "s_buffer_load_b64":
            events.append(f".issue .km {words[count:]}")
        elif count:
            events.append(f".write {words[:count]}")
        elif op.startswith("global_load_"):
            events.append(f".issue .load {words}")
        elif op.startswith(("global_store_", "buffer_store_", "scratch_store_")):
            events.append(f".issue .store {words}")
        elif op == "global_prefetch_b8":
            events.append(f".issue .xcntOnly {words}")
        elif op == "s_wait_xcnt":
            events.append(f".wait {int(line.split()[1], 16)}")
        elif line == "s_wait_kmcnt 0x0":
            events.append(".complete .km")
        elif line in ("s_wait_loadcnt 0x0", "s_wait_loadcnt_dscnt 0x0"):
            events.append(".complete .load")
        elif line == "s_wait_storecnt 0x0":
            events.append(".complete .store")
        if op == "s_bfe_i64":
            # bfeI64LowBit proves that neither result nor SCC uses the high word.
            words.pop()
        if words:
            # Slots above the physical register range name shared, independent results.
            defs = tuple((r, 256 + 16 * i + j) for j, r in enumerate(words[:count]))
            steps.append((tuple(words[count:]), defs))
    return shape, tuple(steps), events


def scalar_rename(a, b, *, shader=False, xcnt=False):
    left, src, before = scalar_trace(a, shader=shader)
    right, dst, after = scalar_trace(b, shader=shader)
    require(left == right and src != dst, "not a scalar rename")
    proof = ("trace", src, dst)
    if xcnt:
        proof = xcnt_proof(proof, before, after)
    return a, b, "scalar operand words", load_proof(proof, (a, b), partial=False)


def image_trace(ops):
    # Follow one initially active lane. WQM may add helpers, but only
    # lane-local copies can run before the original EXEC is restored.
    images = [i for i, x in enumerate(ops) if x.startswith("image_")]
    require(len(images) == 1, "expected one image operation")
    i = images[0]
    before, after = ops[:i], ops[i + 1 :]
    img = re.fullmatch(
        r"(image_(?:(?:gather4|sample)(?:_c)?(?:_b)?(?:_cl)?|sample_c_d_o|get_lod|msaa_load|load)) "
        r"(v\[\d+:\d+\]), "
        r"(v\d+|\[v[\d,: v\[\]]+\]), (s\[0:7\], )?rsrcidx\((s0|v\d+)\)"
        r"((?:, s\[0:3\])? dmask:0x([1-9a-f]) dim:SQ_RSRC_IMG_\w+(?: unorm)?"
        r"(?: tfe)?(?: [ad]16)?(?: th:TH_LOAD_\w+)?)",
        ops[i],
    )
    require(img, "unsupported indexed image")
    wait = "load" if img[1] == "image_load" else "sample"
    require(after[:1] == [f"s_wait_{wait}cnt 0x0"], "missing image wait")
    shape, steps = [], []
    if before and before[0].startswith("s_mov_b32 "):
        save = re.fullmatch(r"s_mov_b32 (s4|s8), exec_lo", before[0])
        require(
            save
            and before[1:2] == ["s_wqm_b32 exec_lo, exec_lo"]
            and before[-1] == f"s_and_b32 exec_lo, exec_lo, {save[1]}"
            and not (save[1] == "s4" and img[4]),
            "unmatched WQM save or restore",
        )
        shape.append(save[1])
        before = before[2:-1]

    def reg(s):
        require(re.fullmatch(r"v\d+", s) and int(s[1:]) < 256, "invalid image VGPR")
        return int(s[1:])

    def moves(lines, pack=False):
        for line in lines:
            single = re.fullmatch(r"v_mov_b32_e32 (v\d+), (v\d+|0)", line)
            dual = re.fullmatch(
                r"v_dual_mov_b32 (v\d+), (v\d+|0) :: v_dual_mov_b32 (v\d+), (v\d+|0)",
                line,
            )
            if single or dual:
                pairs = (single or dual).groups()
                copies = tuple(
                    (reg(d), 256 if s == "0" else reg(s))
                    for d, s in zip(pairs[::2], pairs[1::2])
                )
                require(len(dict(copies)) == len(copies), "overlapping dual writes")
                steps.append(((), copies))
                continue
            # Compare inputs to identical packing operations, including the
            # old high half of a partial write. Slot 256 denotes shared zero.
            perm = re.fullmatch(r"v_perm_b32 (v\d+), (v\d+), (v\d+), 0x5040100", line)
            half = re.fullmatch(r"v_mov_b16_e32 (v\d+)\.l, (v\d+)\.l", line)
            require(pack and (perm or half), "unsupported image copy")
            reads = (
                (reg(perm[2]), reg(perm[3])) if perm else (reg(half[1]), reg(half[2]))
            )
            shape.append(line.split()[0])
            steps.append((reads, ((reg((perm or half)[1]), 256 + len(shape)),)))

    moves(before, pack=True)
    dst = tuple(map(reg, register_words(img[2])))
    # LLVM validateMIMGDataSize treats MSAA loads as Gather4. Both select
    # one component and return four values. TFE adds a word after packing.
    components = int(img[7], 16).bit_count()
    if img[1].startswith("image_gather4") or img[1] == "image_msaa_load":
        require(components == 1, "invalid gather or MSAA mask")
        components = 4
    width = (components + 1) // 2 if " d16" in img[6] else components
    width += int(" tfe" in img[6])
    require(2 <= width <= 4 and len(dst) == width, "unsupported image result width")
    coords = img[3][1:-1].split(", ") if img[3].startswith("[") else [img[3]]
    groups = [register_words(token) for token in coords]
    inputs = tuple(reg(r) for group in groups for r in group)
    if img[5] != "s0":
        inputs += (reg(img[5]),)
    tfe = " tfe" in img[6]
    shape.append(
        (img[1], len(dst), tuple(map(len, groups)), img[4], img[5] == "s0", img[6])
    )
    results = tuple(range(256 + len(shape), 256 + len(shape) + width))
    # wordOrigins puts the last observations first. Check the returned
    # words, optional status store and the pre-issue TFE initialization.
    store = re.fullmatch(r"global_store_b32 (v\d+), (v\d+), s\[0:1\]", after[-1])
    steps.append(((dst if tfe else ()) + inputs, tuple(zip(dst, results))))
    moves(after[1:-1] if store else after[1:])
    outputs = tuple(range(width))
    if store:
        require(tfe, "unexpected status store")
        shape.append("store")
        outputs = (*outputs[:-1], reg(store[2]), reg(store[1]))
    steps.append((outputs, ()))
    return shape, tuple(steps), (results, len(outputs), width if tfe else 0)


def image_rename(a, b):
    left, src, expected = image_trace(a)
    right, dst, other = image_trace(b)
    require(left == right and expected == other, "different image operations or masks")
    return a, b, "image operands and result words", ("image_trace", src, dst, expected)


def compare_slices(a, b):
    if any(line.startswith("ds_read_b64_tr_b16 ") for line in b):
        left, right = map(lds_addresses, (a, b))
        require(len(left) == len(right), "different LDS read counts")
        return "lds", (
            a,
            b,
            "read addresses relative to shared base",
            (32, left, right),
        )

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
    if a and a[0].startswith(("v_mul_legacy_", "v_mul_dx9_zero_")):
        return "magnitude", absolute_product(a, b)
    if len(a) == len(b) == 1 and a[0].startswith("v_bitop3_b16 "):
        require(
            re.fullmatch(r"v_bitop3_b16 v0, v\d+, v\d+, v\d+ bitop3:\w+", a[0])
            and b[0].startswith(("v_bitop3_b32 v0, ", "v_xor3_b32 v0, ")),
            "unsupported half BITOP3",
        )
        lhs, rhs = (
            expression([line])[1] for line in (a[0].replace("_b16 ", "_b32 "), b[0])
        )
        return "low16", (
            a,
            b,
            "v0 low half",
            (
                16,
                f"(({lhs} : BitVec 32).setWidth 16)",
                f"(({rhs} : BitVec 32).setWidth 16)",
            ),
        )
    if (
        prefix
        and prefix[-1] == "s_mov_b32 s0, 0xffff0000"
        and any(x.startswith("v_pk_fma_f32 ") for x in a)
    ):
        return "fma_inputs", packed_fma_inputs(prefix[-1:] + a, prefix[-1:] + b)
    if (
        len(a) >= 2
        and a[1].endswith((", exec", ", exec_lo"))
        and a[0].startswith("s_mov_")
        and b
    ):
        return "liveness", exec_copy(a, b, suffix[::-1])
    if len(a) == len(b) == 1:
        field = re.fullmatch(r"s_bfe_u32 (s\d+), (s\d+|ttmp\d+), (0x[0-9a-f]+)", a[0])
        mask = re.fullmatch(r"s_and_b32 (s\d+), (s\d+|ttmp\d+), (0x[0-9a-f]+|[0-9]+)", b[0])
        if field and mask and field.groups()[:2] == mask.groups()[:2]:
            x, descriptor, bits = field[2], value(field[3]), value(mask[3])
            return "field", (
                a,
                b,
                field[1] + " and SCC",
                (
                    32,
                    tuple(f"(bfeU {x} {descriptor}).{i}" for i in (1, 2)),
                    tuple(f"(andB {x} {bits}).{i}" for i in (1, 2)),
                ),
            )
    if (
        a
        and b
        and any(
            x.startswith(
                (
                    "buffer_load_ushort ",
                    "global_load_ubyte ",
                    "global_load_u8 ",
                    "global_load_dword ",
                    "ds_read_u16 ",
                )
            )
            for x in a
        )
        and len(a) > 4
    ):
        return "dataflow", load_results(prefix, a, b, suffix[::-1])
    if a and b and any(x.startswith("flat_load_") for x in a):
        return "load", flat_half(a, b)
    if (
        not b
        and a == ["v_and_b32_e32 v0, 0xffff, v0"]
        and prefix[-2:] == ["ds_read_u16 v0, v0", "s_waitcnt lgkmcnt(0)"]
    ):
        lo = "((v0.setWidth 16).setWidth 32)"
        return "load", (
            prefix[-2:] + a,
            prefix[-2:],
            "v0",
            (32, lo + " &&& 65535#32", lo),
        )
    if a and a[0] == "s_waitcnt vmcnt(1)" and not b:
        return "load", pack_load(prefix, a, suffix)
    if len(a) in (4, 5) and len(b) == 2 and "_d16" in a[1]:
        # GFX11 also drops the dependency wait after the removed move.
        require(
            len(a) == 4 or a[4] == "s_waitcnt_depctr depctr_va_vdst(0)",
            "unexpected D16 suffix",
        )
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
    # The packed reduction overwrites its temporary with the high half
    # before reading it again. Check sources before applying each write.
    if (
        len(suffix) == 3
        and re.fullmatch(r"v_alignbit_b32 v\d+, s\d+, v\d+, 16", suffix[2])
        and re.fullmatch(r"v_(?:or|xor)_b32_e32 v0, v\d+, v\d+", suffix[1])
        and suffix[0] == "s_setpc_b64 s[30:31]"
    ):
        live = explicit_inputs(reversed(suffix))
    else:
        require(
            not scratch or not re.search(r"[sv]\[\d+:\d+\]", " ".join(suffix)),
            "possible scratch register range use",
        )
        live = set(re.findall(REG, " ".join(suffix)))
    require(not scratch.intersection(live), "additional register use after slice")
    # A common mask can be an input on just one side. Walk back only
    # through single-destination operations that preserve both operands.
    inputs = [set(re.findall(REG, side)) for side in (lhs, rhs)]
    written = set()
    for i in reversed(range(len(prefix))):
        line = prefix[i]
        m = re.fullmatch(
            r"v_(?:and_b32|ffbh_u32|sub_u32|lshlrev_b32)_e(?:32|64) (v\d+), (.+)", line
        )
        if not m:
            break
        reg = m[1]
        if (
            reg in inputs[0] ^ inputs[1]
            and reg not in written
            and line.startswith("v_and_")
        ):
            args = set(re.findall(REG, m[2]))
            if (
                args
                and not args.intersection(written | {reg})
                and args <= (inputs[0] | inputs[1])
            ):
                definition = instruction(line, {})[reg]
                lhs, rhs = (re.sub(rf"\b{reg}\b", definition, x) for x in (lhs, rhs))
                a, b = prefix[i:] + a, prefix[i:] + b
                break
        written.add(reg)
    return "changed", (a, b, out, (32, lhs, rhs))


def arithmetic(lines):
    return [s for s in lines if not s.startswith(("s_waitcnt ", "s_setpc_b64 "))]


def outputs(lines, bank, count, *, live_in=None):
    regs = execute(lines)
    if live_in:
        regs.setdefault(live_in, live_in)
    dst = tuple(f"{bank}{i}" for i in range(count))
    require(all(r in regs for r in dst), "missing output register")
    return tuple(regs[r] for r in dst)


def shader_words(a, b, count):
    # Start with arbitrary shared words immediately after the last load wait.
    require("s_wait_kmcnt 0x0" in a, "missing shader load wait")
    start = a.index("s_wait_kmcnt 0x0") + 1
    require(a[:start] == b[:start], "changed shader load prefix")

    def unpack(ops):
        tail = ops[start:]
        require(
            tail
            and all(
                re.fullmatch(
                    r"s_(?:mov_b32 s\d+, s\d+|or_b32 s\d+, s\d+, s\d+"
                    r"|lsh[lr]_b32 s\d+, s\d+, (?:8|16|24))",
                    x,
                )
                for x in tail
            ),
            "unsupported shader unpack",
        )
        regs = execute(tail)
        return tuple(regs.get(f"s{i}", f"s{i}") for i in range(count))

    return a, b, f"s[0:{count - 1}]", (32, unpack(a), unpack(b))


def wide_change(a, b, *, live_in=None):
    a, b = arithmetic(a), arithmetic(b)
    require(a and b, "missing wide sequence")
    bank = a[0][0]
    require(bank in ("v", "s") and b[0][0] == bank, "mismatched wide results")
    # The low i65 word can pass through in v0. Compare it even if only
    # one side writes the register.
    lhs, rhs = (outputs(ops, bank, 3, live_in=live_in) for ops in (a, b))
    return a, b, f"{bank}[0:2]", (32, lhs, rhs)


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
        m = re.fullmatch(r"(i(?:16|32|64)|<2 x i16>) (inreg )?(%[\w.]+)", arg)
        require(m and m[3] not in values, "unsupported argument")
        bank = "s" if m[2] else "v"
        count = 2 if m[1] == "i64" else 1
        values[m[3]] = tuple(f"{bank}{counts[bank]+i}" for i in range(count))
        counts[bank] += count
    scalar = bool(header[1] and header[2] in ("i32", "i64") and not counts["v"])

    def read(token, ty=None):
        if token in values:
            return values[token]
        if ty == "i64":
            require(re.fullmatch(r"-?[0-9]+", token), "unsupported i64 operand")
            n = int(token)
            require(-(1 << 63) <= n < 1 << 64, "immediate outside i64")
            return hex(n & 0xFFFFFFFF), hex((n >> 32) & 0xFFFFFFFF)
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
        binary = re.fullmatch(
            r"(and|or|xor|add) (i(?:16|32|64)|<2 x i16>) (\S+), (\S+)", rhs
        )
        shift = re.fullmatch(r"(shl|ashr) i(8|16|32) (\S+), (\d+)", rhs)
        cast = re.fullmatch(r"(trunc|sext) i(8|16|32) (\S+) to i(8|16|32)", rhs)
        field = re.fullmatch(
            r"call i(32|64) @llvm\.amdgcn\.([us])bfe\.i\1\(i\1 (\S+), i32 (\S+), i32 (\S+)\)",
            rhs,
        )
        mul = re.fullmatch(
            r"call i32 @llvm\.amdgcn\.mul(hi)?\.([ui])24(?(1)|\.i32)\(i32 (\S+), i32 (\S+)\)",
            rhs,
        )
        minimum = re.fullmatch(
            r"call i16 @llvm\.smin\.i16\(i16 (\S+), i16 (\S+)\)", rhs
        )
        bitcast = re.fullmatch(
            r"bitcast (?:i16|i32|i64|<2 x i16>|<2 x i32>) (\S+) to (?:half|float|<2 x float>)",
            rhs,
        )
        insert = re.fullmatch(
            r"(?:insertelement <2 x i32>|insertvalue \{ half, half \}) (\S+), (?:i32|half) (\S+), (?:i32 )?([01])",
            rhs,
        )
        if invert := re.fullmatch(r"xor <2 x i16> (%[\w.]+), splat \(i16 -1\)", rhs):
            result = (f"({word(invert[1])} ^^^ 0xffffffff)",)
        elif zext := re.fullmatch(r"zext i32 (%[\w.]+) to i64", rhs):
            result = (word(zext[1]), "0x0")
        elif binary:
            op = {"and": "&&&", "or": "|||", "xor": "^^^", "add": "+"}[binary[1]]
            lhs, other = read(binary[3], binary[2]), read(binary[4], binary[2])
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
        elif minimum:
            x, y = word(minimum[1]), word(minimum[2])
            result = (f"(if {x}.slt {y} then {x} else {y})",)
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
            signed = "true" if mul[2] == "i" else "false"
            high = "true" if mul[1] else "false"
            result = (
                f"(integerMulLane 24 {signed} {high} false {word(mul[3])} {word(mul[4])})",
            )
        elif re.fullmatch(r"freeze i32 %[\w.]+", rhs):
            # Only model defined, concrete inputs to the freeze.
            result = (word(rhs.split()[-1]),)
        elif double := re.fullmatch(r"bitcast i64 (%[\w.]+) to double", rhs):
            result = read(double[1])
        elif bitcast:
            result = read(bitcast[1])
        elif insert:
            prev = () if insert[1] == "poison" else read(insert[1])
            require(len(prev) == int(insert[3]), "unsupported element order")
            result = prev + (word(insert[2]),)
        else:
            raise ValueError("unsupported IR operation " + rhs.split()[0])
        require(sum(map(len, result)) < 4096, "expression too large")
        values[dst] = result
    ret = re.fullmatch(r"ret " + re.escape(header[2]) + r" (%[\w.]+)", ir[-2])
    require(ret and ret[1] in values, "unsupported return")
    result = values[ret[1]]
    require(
        len(result)
        == (2 if header[2] in ("i64", "double", "<2 x float>", "{ half, half }") else 1),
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


def added_bfe_output(text, fn, run, kernel, expected):
    targets = {
        "; RUN: llc -mtriple=amdgpu6.00 < %s": "amdgpu6.00-unknown-unknown-unknown-gfx600",
        "; RUN: llc -mtriple=amdgpu8.02 -mattr=-flat-for-global < %s":
            "amdgpu8.02-unknown-unknown-unknown-gfx802",
        "; RUN: llc -global-isel -mtriple=amdgpu6.00-amd-amdpal -amdgpu-load-store-vectorizer=0 < %s":
            "amdgpu6.00-amd-amdpal-unknown-gfx600",
    }
    target = targets.get(" ".join(run.split()))
    require(target, "unsupported BFE target")
    ops = function_output(text, fn, target)
    if kernel:
        require(
            ops == expected
            and ops[-1:] == ["s_endpgm"]
            and [x for x in ops if x.startswith(("s_setpc", "s_waitcnt"))]
            == ["s_waitcnt lgkmcnt(0)"],
            "unexpected BFE kernel",
        )
    else:
        # Handwritten checks can omit the entry wait and return.
        require(
            ops == [
                "s_waitcnt vmcnt(0) expcnt(0) lgkmcnt(0)",
                *arithmetic(expected),
                "s_setpc_b64 s[30:31]",
            ]
            and expected in (ops, ops[1:-1]),
            "unexpected BFE function",
        )
    return ops


def bfe_width_witness(ir, a, b):
    # InstCombine folds width 32 to zero. Scalar BFE retains bit 5 of
    # the width. Check both revisions at the same single-bit input.
    m = re.fullmatch(
        r"define amdgpu_kernel void @[\w.]+\(ptr addrspace\(1\) (%\w+), i32 (%\w+), i32 (%\w+)\)(?: #\d+)? \{ "
        r"(%\w+) = call i32 @llvm\.amdgcn\.([su])bfe\.i32\(i32 \2, i32 (\d+), i32 \3\) "
        r"store i32 \4, ptr addrspace\(1\) \1, align 4 ret void \}",
        " ".join(ir),
    )
    require(m and int(m[6]) < 2**32, "unsupported dynamic BFE arguments")
    offset = int(m[6]) & 31
    op = "i" if m[5] == "s" else "u"

    def stored(lines):
        require(
            len(lines) == 10
            and lines[:3] == [
                "s_load_dwordx4 s[0:3], s[4:5], 0x0",
                "s_waitcnt lgkmcnt(0)",
                "s_lshl_b32 s3, s3, 16",
            ]
            and lines[4:] == [
                f"s_bfe_{op}32 s3, s2, s3",
                "s_mov_b32 s2, -1",
                "v_mov_b32_e32 v0, s3",
                "s_mov_b32 s3, 0xf000",
                "buffer_store_dword v0, off, s[0:3], 0",
                "s_endpgm",
            ],
            "unsupported dynamic BFE store",
        )
        field = re.fullmatch(r"s_or_b32 s3, (\d+), s3", lines[3])
        require(
            field and int(field[1]) < 65536 and int(field[1]) & 31 == offset,
            "changed BFE descriptor",
        )
        return execute(lines[2:8])["v0"]

    (ref,) = bfe(m[5], 32, "s2", hex(int(m[6])), "s3", True)
    return a, b, "store data at width 32", ("bfe_width", 1 << offset, ref, stored(a), stored(b))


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


VOTE_LANES = """
private def packedVote {w : Nat} (a : BitVec w) :=
  let q := (a ||| (a >>> 1) ||| (a >>> 2) ||| (a >>> 3)) &&& 0x1111111111111111
  q ||| (q <<< 1) ||| (q <<< 2) ||| (q <<< 3)

private def quadAny {w : Nat} (a : BitVec w) (i : Nat) : Bool :=
  let j := i / 4 * 4
  a.getLsbD j || a.getLsbD (j + 1) || a.getLsbD (j + 2) || a.getLsbD (j + 3)

private theorem voteLane {w : Nat} (h : w = 32 ∨ w = 64)
    (a : BitVec w) (i : Nat) (hi : i < w) :
    (packedVote a).getLsbD i = quadAny a i := by
  have mask (k : Nat) (hk : k < w) :
      (0x1111111111111111 : BitVec w).getLsbD k = decide (k % 4 = 0) := by
    rcases h with rfl | rfl
    · exact (by decide +kernel : ∀ j : Fin 32,
        (0x1111111111111111 : BitVec 32).getLsbD j.val = decide (j.val % 4 = 0)) ⟨k, hk⟩
    exact (by decide +kernel : ∀ j : Fin 64,
      (0x1111111111111111 : BitVec 64).getLsbD j.val = decide (j.val % 4 = 0)) ⟨k, hk⟩
  let q := (a ||| (a >>> 1) ||| (a >>> 2) ||| (a >>> 3)) &&& 0x1111111111111111
  have part (k : Nat) (hk : k < 4) :
      (q <<< k).getLsbD i = if i % 4 = k then quadAny a i else false := by
    simp only [q, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_or, BitVec.getLsbD_and,
      BitVec.getLsbD_ushiftRight, mask (i - k) (by omega)]
    split
    · have base : i - k = i / 4 * 4 := by omega
      simp [hi, show ¬ i < k by omega, base, quadAny, Nat.add_comm]
    · by_cases h : i < k
      · simp [h]
      · simp [show (i - k) % 4 ≠ 0 by omega]
  have zero := part 0 (by decide)
  rw [BitVec.shiftLeft_zero] at zero
  change (q ||| (q <<< 1) ||| (q <<< 2) ||| (q <<< 3)).getLsbD i = _
  simp only [BitVec.getLsbD_or, zero, part 1 (by decide), part 2 (by decide), part 3 (by decide)]
  have h : i % 4 = 0 ∨ i % 4 = 1 ∨ i % 4 = 2 ∨ i % 4 = 3 := by omega
  rcases h with h | h | h | h <;> simp [h]
"""

ATOMIC_LEMMAS = """
private def serialAdd (p : Nat → Bool) (old : BitVec 32) (n : Nat) :=
  ((List.range n).map fun i => if p i then (5 : BitVec 32) else 0).foldl (· + ·) old

private theorem serialCount (p : Nat → Bool) (old : BitVec 32) (n : Nat) :
    serialAdd p old n = old + BitVec.ofNat 32 ((List.range n).countP p) * 5 := by
  induction n with
  | zero => simp [serialAdd]
  | succ n ih =>
    unfold serialAdd at *
    simp only [List.range_succ, List.map_append, List.foldl_append, ih]
    cases h : p n <;> simp [h, BitVec.ofNat_add, BitVec.add_mul, BitVec.add_assoc]

private theorem madRank (r old : BitVec 32) (h : r.toNat < 64) :
    integerMadLane 24 false false 0 0 5 r old = old + r * 5 := by
  have m : r &&& 0xffffff = r := by
    rw [show r &&& 0xffffff = 0#8 ++ r.setWidth 24 from BitVec.and_setWidth_allOnes 8 24 r]
    apply BitVec.eq_of_toNat_eq
    simp [Nat.mod_eq_of_lt (show r.toNat < 2 ^ 24 by omega)]
  change (5#64 * (r &&& 0xffffff).setWidth 64 + (old &&& BitVec.allOnes 32).setWidth 64).setWidth 32 = _
  rw [m, BitVec.and_allOnes, BitVec.setWidth_add _ _ (by decide), BitVec.setWidth_mul _ _ (by decide)]
  simp [BitVec.add_comm, BitVec.mul_comm]

private def laneRank (p : Nat → Bool) (i : Nat) :=
  (List.range (min i 32)).countP p + ((List.range (i - 32)).map (32 + ·)).countP p

private theorem rankCount (p : Nat → Bool) (i : Nat) :
    laneRank p i = (List.range i).countP p := by
  unfold laneRank
  by_cases h : i ≤ 32
  · simp [Nat.min_eq_left h, Nat.sub_eq_zero_of_le h]
  · rw [Nat.min_eq_right (by omega), ← List.countP_append, ← List.range_add, Nat.add_sub_of_le (by omega)]

private theorem rankZero {w : Nat} (hw : w ≤ 64) (p : Nat → Bool) (i : Fin w) :
    BitVec.ofNat 32 (laneRank p i) = 0 ↔ ∀ j < i.val, p j = false := by
  have b := List.countP_le_length (p := p) (l := List.range i.val)
  rw [List.length_range] at b
  rw [rankCount, ← BitVec.toNat_inj, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  simp [List.countP_eq_zero]

private def electionMask {w : Nat} (active : BitVec w) :=
  let ranks := Vector.ofFn fun i : Fin w => BitVec.ofNat 32 (laneRank active.getLsbD i)
  voteCmp false active (Vector.replicate w 0) ranks

-- CMPX writes EXEC directly. CMP followed by SAVEEXEC intersects it with EXEC again.
private def atomicBroadcast {w : Nat} (active : BitVec w) (old : BitVec 32) : Prop :=
  let mask := electionMask active
  (andSaveexec mask active).exec = mask ∧ (mask = 0 ↔ active = 0) ∧
    (active ≠ 0 →
      (∀ i : Fin w, mask.getLsbD i ↔ i.val = RjArith.Lane.firstActiveLane active) ∧
      ∀ rest : RjArith.Vgpr w, RjArith.Lane.readFirstLane 0 0 active
        (RjArith.Vgpr.mapExec mask rest fun _ => old) = .ok old)

private theorem atomicBroadcastOk {w : Nat} (hw : w ≤ 64) (active : BitVec w) (old : BitVec 32) :
    atomicBroadcast active old := by
  unfold atomicBroadcast
  intro mask
  constructor
  · simp only [mask, electionMask, voteCmp_eq, andSaveexec, storeExec, andB, withScc]
    rw [BitVec.and_comm active, BitVec.and_assoc, BitVec.and_self]
  by_cases h : active = 0
  · simp [mask, electionMask, voteCmp_eq, h]
  have elected (i : Fin w) : mask.getLsbD i ↔
      active.getLsbD i = true ∧ BitVec.ofNat 32 (laneRank active.getLsbD i) = 0 := by
    simp only [mask, electionMask, voteCmp_eq, Bool.false_eq_true, ↓reduceIte, irEqual,
      BitVec.getLsbD_and, RjArith.getLsbD_laneMask, dite_eq_left i.isLt]
    simp [and_comm]
    exact fun _ => eq_comm
  obtain ⟨live, lower⟩ := RjArith.Lane.firstActiveLane_spec active h
  have bound : RjArith.Lane.firstActiveLane active < w := by
    apply Nat.lt_of_not_ge
    intro ge
    simp [BitVec.getLsbD_of_ge active _ ge] at live
  have unique (i : Fin w) : mask.getLsbD i ↔ i.val = RjArith.Lane.firstActiveLane active := by
    rw [elected, rankZero hw]
    constructor
    · rintro ⟨hi, earlier⟩
      apply Nat.le_antisymm
      · exact Nat.le_of_not_lt fun lt => by simpa only [live, Bool.true_eq_false] using earlier _ lt
      · exact Nat.le_of_not_lt fun lt => by simpa only [hi, Bool.true_eq_false] using lower i lt
    · intro hi
      rw [hi]
      exact ⟨live, lower⟩
  have chosen := (unique ⟨_, bound⟩).mpr rfl
  have nonempty : mask ≠ 0 := by
    intro zero
    simp [zero] at chosen
  refine ⟨iff_of_false nonempty h, fun _ => ⟨unique, fun rest => ?_⟩⟩
  change Except.ok (RjArith.Vgpr.lane _ _) = _
  simp [RjArith.Vgpr.lane, RjArith.Vgpr.mapExec, bound, ← BitVec.getLsbD_eq_getElem, chosen]

-- Lists denote sums of the indexed words modulo 2^32. Concatenation
-- represents addition, preserving repeated inputs as well as their order.
private def rowStep (d : Nat) (xs : Nat → List Nat) (i : Nat) :=
  if i % 16 < d then xs i else xs (i - d) ++ xs i

private def readTag (w : Nat) (lane : BitVec 32) :=
  let tags : RjArith.Vgpr w := Vector.ofFn fun i => BitVec.ofNat 32 i.val
  RjArith.Lane.readLane 0 0 tags lane

-- GFX8/9 use two row broadcasts. Later targets use PERMLANEX16
-- with all-one selectors, then READLANE 31 for the upper half.
private def inclusive (w : Nat) (legacy : Bool) (i : Nat) :=
  let rows := rowStep 8 (rowStep 4 (rowStep 2 (rowStep 1 (fun j => [j]))))
  let pairs := fun j =>
    let src := if legacy then dppSource w 0x142 0xa 15 j
      else (dppSource w 0xe4 0xa 15 j).map
        (permlaneX16Source (BitVec.allOnes 32) (BitVec.allOnes 32))
    match src with
    | some k => rows k ++ rows j
    | none => rows j
  if w = 32 then pairs i else
  let src := if legacy then dppSource w 0x143 0xc 15 i
    else (dppSource w 0xe4 0xc 15 i).bind fun _ => (readTag w 31).toOption.map BitVec.toNat
  match src with
  | some k => pairs k ++ pairs i
  | none => pairs i

-- The DPP move starts with a zero destination. Tag w denotes this
-- untouched word. Newer targets repair the row starts with lane transfers.
private def shiftTags (w : Nat) (wave : Bool) : Except RjArith.RjError (RjArith.Vgpr w) := do
  let tags : RjArith.Vgpr w := Vector.ofFn fun i =>
    BitVec.ofNat 32 ((dppSource w (if wave then 0x138 else 0x111) 15 15 i).getD w)
  if wave then return tags
  let tags ← RjArith.Lane.writeLane 0 0 tags (← readTag w 15) 16
  if w = 32 then return tags
  let tags ← RjArith.Lane.writeLane 0 0 tags (← readTag w 31) 32
  RjArith.Lane.writeLane 0 0 tags (← readTag w 47) 48

private def shifted (w : Nat) (wave : Bool) (i : Fin w) :=
  match shiftTags w wave with
  | .ok tags =>
    let j := tags[i].toNat
    if j = w then [] else inclusive w wave j
  | .error _ => [w]

private def scanSum (value : Nat → BitVec 32) (xs : List Nat) :=
  (xs.map value).sum

private def serialScan (p : Nat → Bool) (x : Nat → BitVec 32) (old : BitVec 32) (n : Nat) :=
  (List.range n).foldl (fun acc i => if p i then acc + x i else acc) old

private theorem serialScan_eq (p : Nat → Bool) (x : Nat → BitVec 32) (old : BitVec 32) (n : Nat) :
    serialScan p x old n = old + scanSum (fun i => if p i then x i else 0) (List.range n) := by
  induction n with
  | zero => simp [serialScan, scanSum]
  | succ n ih =>
    unfold serialScan scanSum at *
    simp only [List.range_succ, List.foldl_append, ih, List.map_append, List.sum_append]
    cases h : p n <;> simp [h, BitVec.add_assoc]

private theorem scanAdd (a b : BitVec 32) : (carryLane .add false a b false).1 = a + b := by
  change (a.setWidth 64 + b.setWidth 64 + 0#64).setWidth 32 = _
  rw [BitVec.add_zero, BitVec.setWidth_add _ _ (by decide)]
  simp

-- The same row controls run on each 32-lane half. BOUND_CTRL writes
-- zero for an out-of-row source, so the add keeps the unshifted sum.
private def scanControl (k : Fin 4) : BitVec 64 :=
  RjArith.dpp16 ||| RjArith.dppBoundCtrl ||| RjArith.dppRowMask ||| RjArith.dppBankMask |||
    (BitVec.ofNat 64 (0x110 + 2 ^ k.val) <<< RjArith.dppCtrlShift)

private def scanStep : Prop :=
  ∀ (k : Fin 4) (i : Fin 32) (value : Nat → BitVec 32) (xs : Nat → List Nat),
    let a := Vector.ofFn fun j : Fin 32 => scanSum value (xs j)
    let r := RjArith.Dpp.dpp16Source (BitVec.allOnes 32) (scanControl k) a
    RjArith.Dpp.valid (scanControl k) ∧ r.2 = BitVec.allOnes 32 ∧
      (carryLane .add false r.1[i.val] a[i.val] false).1 = scanSum value (rowStep (2 ^ k.val) xs i)

private theorem scanStepOk : scanStep := by
  intro k i value xs a r
  have controls : ∀ t : Fin 4, RjArith.Dpp.valid (scanControl t) ∧
      RjArith.Dpp.dpp16Destinations (scanControl t) = BitVec.allOnes 32 ∧
      scanControl t &&& RjArith.dppBoundCtrl ≠ 0 := by decide +kernel
  obtain ⟨valid, dest, bound⟩ := controls k
  refine ⟨valid, ?_, ?_⟩
  · simp only [r, RjArith.Dpp.dpp16Source, dest, bne_iff_ne.mpr bound, ↓reduceIte, BitVec.and_self]
  have lanes : ∀ (t : Fin 4) (j : Fin 32),
      let c := RjArith.dppCtrl (scanControl t)
      let src := (RjArith.Dpp.dpp16Lane c (BitVec.ofNat 5 j)).toNat
      (RjArith.Dpp.dpp16ValidRow c).getLsbD (j.val % 16) = decide (2 ^ t.val ≤ j.val % 16) ∧
        (2 ^ t.val ≤ j.val % 16 → src = j.val - 2 ^ t.val) := by decide +kernel
  obtain ⟨read, index⟩ := lanes k i
  simp only [scanAdd, r, RjArith.Dpp.dpp16Source, Vector.getElem_ofFn, rowStep]
  rw [read]
  by_cases h : i.val % 16 < 2 ^ k.val
  · simp [h, Nat.not_le.mpr h, a]
  · have lt : i.val - 2 ^ k.val < 32 := by omega
    rw [index (Nat.le_of_not_lt h), BitVec.getLsbD_eq_getElem lt, BitVec.getElem_allOnes]
    simp [h, Nat.le_of_not_lt h, RjArith.Vgpr.lane, lt, a, scanSum, List.sum_append]
"""

VOTE_COMPARE = """
private def irEqual {w : Nat} (a b : RjArith.Vgpr w) : BitVec w :=
  RjArith.laneMask fun i : Fin w => a[i] == b[i]

-- Project the unmodified U32 compare onto the lanes of either wave size.
private def voteCmp {w : Nat} (ne : Bool) (active : BitVec w) (a b : RjArith.Vgpr w) :=
  let cmp := fun i : Fin w => laneCompare .b32 false 0 a[i] 0 b[i] 0
  activeMask active (RjArith.integerCompareResult (if ne then .notEqual else .equal)
    (RjArith.laneMask fun i => (cmp i).1) (RjArith.laneMask fun i => (cmp i).2))

private theorem voteCmp_eq {w : Nat} (ne : Bool) (active : BitVec w) (a b : RjArith.Vgpr w) :
    voteCmp ne active a b = (if ne then ~~~(irEqual a b) else irEqual a b) &&& active := by
  have widen (x y : BitVec 32) : (x.setWidth 64 == y.setWidth 64) = (x == y) := by
    rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]
    constructor
    · intro h
      simpa using congrArg (BitVec.setWidth 32) h
    · exact congrArg (BitVec.setWidth 64)
  rw [voteCmp, activeMask_eq, BitVec.and_comm active]
  cases ne <;> simp [RjArith.integerCompareResult, laneCompare, laneValue,
    laneOperand, widen, irEqual]
"""

VOTE_LEMMAS = """
-- Avoid reducing the recursive laneMask at concrete wave widths during unification.
@[irreducible] private def vote {w : Nat} (a : BitVec w) : BitVec w :=
  RjArith.laneMask fun i : Fin w => quadAny a i.val

private theorem votePacked {w : Nat} (h : w = 32 ∨ w = 64) (a : BitVec w) :
    vote a = packedVote a := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  unfold vote
  rw [RjArith.getLsbD_laneMask, dite_eq_left hi, voteLane h _ i hi]

private theorem voteResult {w : Nat}
    (h : w = 32 ∨ w = 64) (a : BitVec w) :
    (wqm a).1 = vote a := by
  let m : BitVec w := 0x1111111111111111
  let b := a ||| (a >>> 1) ||| (a >>> 2) ||| (a >>> 3)
  let q := b &&& m
  have disj (i j : Nat) (hij : i < j) (hj : j ≤ 3) :
      (q <<< i) &&& (q <<< j) = 0 := by
    have hm : (m <<< i) &&& (m <<< j) = 0 := by
      have small : i = 0 ∨ i = 1 ∨ i = 2 := by omega
      have big : j = 1 ∨ j = 2 ∨ j = 3 := by omega
      rcases h with rfl|rfl <;> rcases small with rfl|rfl|rfl <;>
        rcases big with rfl|rfl|rfl <;> first | decide +kernel | omega
    apply BitVec.eq_of_getLsbD_eq
    intro k hk
    have := congrArg (fun x => BitVec.getLsbD x k) hm
    simp [q, BitVec.getLsbD_shiftLeft] at this ⊢
    grind
  have mul : q * (15 : BitVec w) = q ||| (q <<< 1) ||| (q <<< 2) ||| (q <<< 3) := by
    rw [show (15 : BitVec w) = BitVec.twoPow w 0 + BitVec.twoPow w 1 + BitVec.twoPow w 2 + BitVec.twoPow w 3 by
          rcases h with rfl|rfl <;> decide +kernel]
    simp only [BitVec.mul_add, BitVec.shiftLeft_zero, BitVec.mul_twoPow_eq_shiftLeft]
    have base (j : Nat) (hj : 0 < j) (hle : j ≤ 3) : q &&& (q <<< j) = 0 := by
      simpa using disj 0 j hj hle
    rw [BitVec.add_eq_or_of_and_eq_zero q, BitVec.add_eq_or_of_and_eq_zero _ (q <<< 2),
      BitVec.add_eq_or_of_and_eq_zero]
    all_goals try simp only [BitVec.and_or_distrib_right, BitVec.or_eq_zero_iff]
    all_goals repeat' first | apply And.intro | apply disj | apply base | decide
  simp only [wqm, quad, Bool.not_false, withScc, votePacked h, packedVote, BitVec.ushiftRight_or_distrib,
    BitVec.or_assoc]
  simpa [q, b, m, BitVec.or_assoc] using mul

private theorem voteActive {w : Nat}
    (h : w = 32 ∨ w = 64) (a : BitVec w) : vote a &&& a = a := by
  let m : BitVec w := 0x1111111111111111
  have hm : m ||| (m <<< 1) ||| (m <<< 2) ||| (m <<< 3) = ~~~0 := by
    rcases h with rfl|rfl <;> decide +kernel
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have := congrArg (fun x => BitVec.getLsbD x i) hm
  simp [votePacked h, packedVote, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight, hi, m] at this ⊢
  grind

private theorem voteScc {w : Nat} (h : w = 32 ∨ w = 64) (a : BitVec w) :
    (wqm a).2 = scc (a != 0) := by
  change scc ((wqm a).1 != 0) = _
  rw [voteResult h]
  by_cases ha : a = 0#w
  · simp [ha, votePacked h, packedVote]
  · have hv : vote a ≠ 0#w := by
      intro he
      apply ha
      simpa [he] using (voteActive h a).symm
    rw [show (vote a != 0) = true from bne_iff_ne.mpr hv,
        show (a != 0) = true from bne_iff_ne.mpr ha]

-- Prove the unmodified B32 selection without a native decision procedure.
private theorem voteWord (c : Bool) (old a b : BitVec 32) :
    RjArith.Lane.cndmaskWord false 0 c old a b = if c then b else a := by
  change (if c then (b >>> (0 : BitVec 32)) &&& BitVec.allOnes 32 ^^^ 0
      else (a >>> (0 : BitVec 32)) &&& BitVec.allOnes 32 ^^^ 0) = _
  simp only [BitVec.and_allOnes]
  simp

private theorem voteFlip {w : Nat} (a b : BitVec w) :
    (a ^^^ b) &&& b = ~~~a &&& b := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [hi]
  grind

private def atomicMasks {w : Nat} (active pred : BitVec w) : Prop :=
    let source := vote active &&& vote active &&& active
    let first := (wqm active).1
    let outer := andSaveexec active active
    let inner := andSaveexec pred outer.exec
    let joined := (orB inner.exec inner.d).1
    let restored := (orB joined outer.d).1
    let second := (wqm restored).1
    let guard := andB (andB first second).1 restored
    source = active ∧
      outer.exec = active ∧ joined = active ∧ restored = active ∧
      (andB second restored).1 = active ∧ ((andB second restored).2 = 0 ↔ active = 0) ∧
      guard.1 = active ∧ (guard.2 = 0 ↔ active = 0)

private theorem atomicMasksOk {w : Nat} (h : w = 32 ∨ w = 64)
    (active pred : BitVec w) : atomicMasks active pred := by
  unfold atomicMasks
  have join : (active &&& pred) ||| active = active := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp
    grind
  simp only [andSaveexec, storeExec, orB, andB, withScc,
    ← BitVec.and_assoc, BitVec.and_self, BitVec.or_self, join, voteResult h, voteActive h]
  simp [scc]
"""


def vote_registers(width):
    if width == 64:
        return "exec", "vcc", "s[0:1]", "s[2:3]"
    return "exec_lo", "vcc_lo", "s0", "s1"


def vote_return(fn, ir, ops, width):
    ex, cc, lo, hi = vote_registers(width)
    call = "call i1 @llvm.amdgcn.wqm.vote"
    cmp = f"v_cmp_eq_u32_e32 {cc}, v0, v1"
    select = f"v_cndmask_b32_e64 v0, 0, 1.0, {lo}"
    wqm = f"s_wqm_b{width}"
    header = f"define amdgpu_ps float @{fn}"
    compare = "%c = icmp eq i32 %v0, %v1"
    result = "%w"
    scalar = False
    if ir[0] == header + "() #1 {":
        value = ir[2] == f"%w = {call}(i1 true)"
        body = [f"%w = {call}(i1 {str(value).lower()})"]
        expected = "vote active" if value else "vote 0"
        mask = f"{wqm} {lo}, {ex}" if value else f"s_mov_b{width} {lo}, 0"
        if ops == [mask, select]:
            actual = "(wqm active).1" if value else "0"
        else:
            flag = mask if value else f"s_cmp_lg_u{width} 0, 0"
            require(
                ops == [flag, "s_cselect_b32 s0, 1.0, 0", "v_mov_b32_e32 v0, s0"],
                "unexpected scalar vote selection",
            )
            scalar = True
            actual = "(wqm active).2" if value else f"(scc ((0 : BitVec {width}) != 0))"
    else:
        require(ir[0] == header + "(i32 %v0, i32 %v1) #1 {", "unsupported vote arguments")
        if ops == [cmp, f"{wqm} {lo}, {cc}", select]:
            body = [compare, f"%w = {call}(i1 %c)"]
            expected, actual = "vote (irEqual v0 v1 &&& active)", "(wqm (voteCmp false active v0 v1)).1"
        else:
            # Negation may flip all bits or only active bits. Either form
            # must be masked before the second vote.
            require(len(ops) == 6, "unsupported vote sequence")
            first = lo if ops[1] == f"{wqm} {lo}, {cc}" else hi
            flip = "-1" if first == lo else ex
            require(
                ops == [
                    cmp, f"{wqm} {first}, {cc}", f"s_xor_b{width} {lo}, {first}, {flip}",
                    f"s_and_b{width} {lo}, {lo}, {ex}", f"{wqm} {lo}, {lo}", select,
                ],
                "unmatched nested vote mask",
            )
            body = [
                compare, f"%w1 = {call}(i1 %c)", "%n = xor i1 %w1, true",
                f"%w2 = {call}(i1 %n)",
            ]
            result = "%w2"
            rhs = "BitVec.allOnes _" if flip == "-1" else "active"
            expected = "vote (~~~(vote (irEqual v0 v1 &&& active)) &&& active)"
            actual = f"(wqm (((wqm (voteCmp false active v0 v1)).1 ^^^ {rhs}) &&& active)).1"
    require(
        ir[1:] == [
            "main_body:", *body, f"%r = select i1 {result}, float 1.0, float 0.0",
            "ret float %r", "}",
        ],
        "unsupported vote IR",
    )
    return "wqm_vote", width, expected, actual, scalar


def vote_branch(fn, ir, ops, width):
    ex, cc, lo, hi = vote_registers(width)
    header = f"define amdgpu_ps float @{fn}"
    branch = ["br i1 %cond, label %if, label %end", "if:"]
    call = "%w = call i1 @llvm.amdgcn.wqm.vote"
    if ir[0] == header + "(i32 %x, float %y) #1 {":
        body = [
            "%cond = icmp eq i32 %x, 0", "%not.cond = xor i1 %cond, true",
            "%not.cond.f = uitofp i1 %not.cond to float", *branch, f"{call}(i1 %not.cond)",
        ]
        merge = [
            "%p = phi float [ %f, %if ], [ %not.cond.f, %entry ]", "%r = fmul float %p, %y",
        ]
        # The two selectors either compare twice or invert the saved comparison.
        if ops and ops[0] == f"v_cmp_eq_u32_e64 {lo}, 0, v0":
            setup = [ops[0], f"v_cmp_ne_u32_e32 {cc}, 0, v0"]
            cond, saved, mask = lo, hi, lo
            inside = [f"s_and_b{width} {lo}, {cc}, {ex}"]
            source = "(voteCmp true active z x)"
        else:
            setup = [f"v_cmp_eq_u32_e32 {cc}, 0, v0", f"s_mov_b{width} {hi}, {ex}"]
            cond, saved, mask = cc, lo, hi
            inside = [f"s_xor_b{width} {hi}, {cc}, {hi}", f"s_and_b{width} {hi}, {hi}, {ex}"]
            source = "((voteCmp false active z x) ^^^ active)"
        setup.append(f"v_cndmask_b32_e64 v0, 1.0, 0, {cond}")
        dest, src, final = "v0", mask, "v_mul_f32_e32 v0, v0, v1"
        operand, pred = f"({source} &&& path.exec)", "~~~cond"
        initial = "RjArith.Lane.cndmaskWord false 0 ((voteCmp false active z x).getLsbD i) _old 0x3f800000 0"
        fallback = "0x3f800000"
    else:
        require(ir[0] == header + "(i32 %a, i32 %b, i32 %x) #1 {", "unsupported branch arguments")
        compare = "%vote = icmp eq i32 %a, %b"
        body = ["%cond = icmp eq i32 %x, 0", *branch]
        body.insert(0 if ir[2] == compare else len(body), compare)
        body.append(f"{call}(i1 %vote)")
        merge = ["%r = phi float [ %f, %if ], [ 0.0, %entry ]"]
        test = f"v_cmp_eq_u32_e32 {cc}, 0, v2"
        setup = [test, "v_mov_b32_e32 v2, 0"]
        if ops and ops[0] == "s_mov_b32 s0, 0":
            setup = [ops[0], test, "v_mov_b32_e32 v2, s0"]
        cond, saved, mask = cc, lo, hi
        inside = [f"v_cmp_eq_u32_e32 {cc}, v0, v1"]
        dest, src, final = "v2", cc, "v_mov_b32_e32 v0, v2"
        operand, pred = "(voteCmp false path.exec a b)", "irEqual a b"
        initial = fallback = "0"
    require(
        ir[1:] == [
            "entry:", *body, "%f = select i1 %w, float 1.0, float 2.0",
            "br label %end", "end:", *merge, "ret float %r", "}",
        ],
        "unsupported branch vote IR",
    )
    require(
        ops == [
            *setup, f"s_and_saveexec_b{width} {saved}, {cond}", "; %bb.1: ; %if",
            *inside, f"s_wqm_b{width} {mask}, {src}",
            f"v_cndmask_b32_e64 {dest}, 2.0, 1.0, {mask}", "; %bb.2: ; %end",
            f"s_or_b{width} {ex}, {ex}, {saved}", final,
        ],
        "unmatched branch vote mask",
    )
    return f"""let z := Vector.replicate {width} (0 : BitVec 32)
    let cond := irEqual z x
    let path := andSaveexec (voteCmp false active z x) active
    let lanes := active &&& cond
    let actual := (wqm {operand}).1
    let expected := vote ({pred} &&& lanes)
    path.exec = lanes ∧ (orB path.exec path.d).1 = active ∧
      actual &&& path.exec = expected &&& lanes ∧
      ∀ (i : Nat) (_old : BitVec 32), active.getLsbD i = true →
        let init : BitVec 32 := {initial}
        let selected := RjArith.Lane.cndmaskWord false 0 (actual.getLsbD i) init 0x40000000 0x3f800000
        (if path.exec.getLsbD i then selected else init) =
          if cond.getLsbD i then (if expected.getLsbD i then 0x3f800000 else 0x40000000)
          else {fallback}"""


def vote_both(ir, ops, width, triple):
    call = "call i1 @llvm.amdgcn.wqm.vote(i1 %vote)"
    require(
        ir[1:] == [
            "entry:", "%vote = icmp eq i32 %a, %b", "%cond = icmp eq i32 %x, 0",
            "br i1 %cond, label %then, label %else",
            "then:", f"%w1 = {call}", "%f1 = select i1 %w1, float 1.0, float 2.0",
            "br label %end",
            "else:", f"%w2 = {call}", "%f2 = select i1 %w2, float 3.0, float 4.0",
            "br label %end", "end:", "%p = phi float [ %f1, %then ], [ %f2, %else ]",
            "%r = fmul float %p, %y", "ret float %r", "}",
        ],
        "unsupported two-arm vote IR",
    )
    ex, cc, lo, hi = vote_registers(width)
    compare = f"v_cmp_eq_u32_e32 {cc}, v0, v1"
    branch = f"v_cmp_ne_u32_e64 {lo}, 0, v2"
    if width == 64:
        tests, saved, mask = [compare, branch], hi, lo
        load, three = ["v_mov_b32_e32 v0, 0x40400000"], "v0"
    else:
        tests, saved, mask = [branch, compare], lo, hi
        load, three = [], "0x40400000"
    switch = "s_and_not1" if triple == "amdgpu11.00" else "s_andn2"
    require(
        ops == [
            *tests, "; implicit-def: $vgpr0", f"s_and_saveexec_b{width} {hi}, {lo}",
            f"s_xor_b{width} {saved}, {ex}, {hi}", "; %bb.1: ; %else",
            f"s_and_b{width} {mask}, {cc}, {ex}", *load, f"s_wqm_b{width} {mask}, {mask}",
            f"v_cndmask_b32_e64 v0, 4.0, {three}, {mask}", "; %bb.2: ; %Flow",
            f"{switch}_saveexec_b{width} {lo}, {saved}", "; %bb.3: ; %then",
            f"s_and_b{width} {hi}, {cc}, {ex}", f"s_wqm_b{width} {hi}, {hi}",
            f"v_cndmask_b32_e64 v0, 2.0, 1.0, {hi}", "; %bb.4: ; %end",
            f"s_or_b{width} {ex}, {ex}, {lo}", "v_mul_f32_e32 v0, v0, v3",
        ],
        "unmatched two-arm vote masks",
    )
    return "wqm_both", width


def vote_kill(fn, ir, ops, width, triple):
    require(
        ir == [
            f"define amdgpu_ps float @{fn}(i32 %v0, i32 %v1) #1 {{", "main_body:",
            "%c = icmp eq i32 %v0, %v1", "%w = call i1 @llvm.amdgcn.wqm.vote(i1 %c)",
            "call void @llvm.amdgcn.kill(i1 %w)", "ret float 0.0", "}",
        ],
        "unsupported kill vote IR",
    )
    ex, cc, lo, hi = vote_registers(width)
    save, expand = f"s_mov_b{width} {lo}, {ex}", f"s_wqm_b{width} {hi}, {cc}"
    setup = [expand, save] if width == 64 else [save, expand]
    gfx11 = triple == "amdgpu11.00"
    clear = "s_and_not1" if gfx11 else "s_andn2"
    export = "exp mrt0, off, off, off, off done" if gfx11 else "exp null, off, off, off, off done vm"
    target = len(ops) > 5 and re.fullmatch(r"s_cbranch_scc0 (\.LBB[0-9]+)_2", ops[5])
    require(target, "missing empty-wave branch")
    label = target[1]
    require(
        ops == [
            f"v_cmp_eq_u32_e32 {cc}, v0, v1", *setup,
            f"{clear}_b{width} {hi}, {ex}, {hi}", f"{clear}_b{width} {lo}, {lo}, {hi}",
            f"s_cbranch_scc0 {label}_2", "; %bb.1: ; %main_body",
            f"s_and_b{width} {ex}, {ex}, {lo}", "v_mov_b32_e32 v0, 0", f"s_branch {label}_3",
            f"{label}_2:", f"s_mov_b{width} {ex}, 0", export, "s_endpgm", f"{label}_3:",
        ],
        "unmatched kill vote paths",
    )
    return "wqm_kill", width


def vote_phi_kill(fn, ir, ops, triple):
    # The conversion result is shared where defined. The false edge from
    # if1 cannot change the phi. Only lanes with bit zero clear vote true.
    require(
        ir[:15] == [
            f"define amdgpu_ps float @{fn}(float %a, i32 %b, float %c) {{", "entry:",
            "%.1 = fptosi float %a to i32", "%.2 = or i32 %b, %.1",
            "%.3 = and i32 %.2, 1", "%.not = icmp eq i32 %.3, 0",
            "br i1 %.not, label %endif1, label %if1", "if1:",
            "br i1 false, label %if3, label %endif1", "if3:", "br label %endif1",
            "endif1:", "%.0 = phi i1 [ false, %if3 ], [ false, %if1 ], [ true, %entry ]",
            "%.4 = call i1 @llvm.amdgcn.wqm.vote(i1 %.0)",
            "call void @llvm.amdgcn.kill(i1 %.4)",
        ],
        "unmatched kill phi",
    )
    require(
        ops[:18] == [
            "v_cvt_i32_f32_e32 v0, v0", "s_mov_b64 s[0:1], exec", "s_mov_b64 s[2:3], -1",
            "v_or_b32_e32 v0, v1, v0", "v_and_b32_e32 v0, 1, v0",
            "v_cmp_eq_u32_e32 vcc, 1, v0", "s_and_saveexec_b64 s[4:5], vcc",
            "; %bb.1: ; %if1", "s_xor_b64 s[2:3], exec, -1", "; %bb.2: ; %endif1",
            "s_or_b64 exec, exec, s[4:5]", "s_and_b64 s[4:5], s[2:3], exec",
            "s_wqm_b64 s[4:5], s[4:5]", "s_andn2_b64 s[4:5], exec, s[4:5]",
            "s_andn2_b64 s[0:1], s[0:1], s[4:5]", "s_cbranch_scc0 .LBB0_6",
            "; %bb.3: ; %endif1", "s_and_b64 exec, exec, s[0:1]",
        ]
        and ops.count(".LBB0_6:") == 1
        and ops[-5:] == [
            ".LBB0_6:", "s_mov_b64 exec, 0", "exp null, off, off, off, off done vm",
            "s_endpgm", ".LBB0_7:",
        ],
        "unmatched phi mask or kill branch",
    )
    if ir[15:] == ["ret float 0.0", "}"]:
        require(ops[18:-5] == ["v_mov_b32_e32 v0, 0", "s_branch .LBB0_7"], "unmatched kill return")
        return ("wqm_phi_kill",)

    # The true arm uses the original phi, not the quad vote. Its descriptor
    # comes from poison, so only check lane selection and reconvergence.
    wait = "s_waitcnt vmcnt(0)" + (" expcnt(0)" if triple == "amdgpu6.01" else "")
    require(
        ir[15:] == [
            "%.test0 = fadd nsz arcp float %c, 1.0", "%.test1 = fptosi float %.test0 to i32",
            "br i1 %.0, label %if2, label %endif2", "if2:",
            "%.5 = getelementptr inbounds ptr addrspace(8), ptr addrspace(6) poison, i32 31, !amdgpu.uniform !0",
            "%.6 = load ptr addrspace(8), ptr addrspace(6) %.5, align 16, !invariant.load !0",
            "%.7 = call i32 @llvm.amdgcn.raw.ptr.buffer.atomic.swap.i32(i32 %.test1, ptr addrspace(8) %.6, i32 4, i32 0, i32 0)",
            "%.8 = sitofp i32 %.7 to float", "br label %endif2", "endif2:",
            "%.9 = phi float [ %.8, %if2 ], [ 0.0, %endif1 ]", "ret float %.9", "}",
        ]
        and ops[18:-5] == [
            "v_mov_b32_e32 v0, 0", "s_and_saveexec_b64 s[0:1], s[2:3]",
            "s_cbranch_execz .LBB0_5", "; %bb.4: ; %if2", "s_mov_b32 s3, 0",
            "s_load_dwordx2 s[4:5], s[2:3], 0x0", "v_add_f32_e32 v0, 1.0, v2",
            "v_cvt_i32_f32_e32 v0, v0", "s_waitcnt lgkmcnt(0)", "s_mov_b32 s6, s4",
            "s_mov_b32 s7, s5", "buffer_atomic_swap v0, off, s[4:7], 0 offset:4 glc",
            wait, "v_cvt_f32_i32_e32 v0, v0", ".LBB0_5: ; %endif2",
            "s_or_b64 exec, exec, s[0:1]", "s_branch .LBB0_7",
        ],
        "unmatched post-kill branch or EXEC restore",
    )
    return ("wqm_phi_kill",)


def atomic_scan(width, gfx, inner):
    # All-lane intervals run the DPP sums with inactive inputs zeroed.
    # MBCNT must instead run with the original EXEC.
    ex = "exec" if width == 64 else "exec_lo"
    widen = f"s_or_saveexec_b{width} {inner}, -1"
    narrow = f"s_mov_b{width} {ex}, {inner}"
    carry = "vcc, " if gfx == 8 else ""
    if gfx < 10:
        steps = [
            widen, "v_mov_b32_e32 v1, 0", narrow,
            "v_mbcnt_lo_u32_b32 v3, exec_lo, 0", "v_mbcnt_hi_u32_b32 v3, exec_hi, v3",
            widen, f"v_cndmask_b32_e64 v2, 0, v0, {inner}",
        ]
        add = f"v_add_u32_dpp v2, {carry}v2, v2"
    else:
        steps = [widen]
        if gfx == 13 and width == 32:
            steps.append("v_dual_cndmask_b32 v1, 0, v0, s10 :: v_dual_mov_b32 v3, 0")
        else:
            steps += [f"v_cndmask_b32_e64 v1, 0, v0, {inner}", "v_mov_b32_e32 v3, 0"]
        add = "v_add_nc_u32_dpp v1, v1, v1"
    steps += [
        f"{add} row_shr:{d} row_mask:0xf bank_mask:0xf bound_ctrl:1" for d in (1, 2, 4, 8)
    ]
    if gfx < 10:
        return steps + [
            f"{add} row_bcast:15 row_mask:0xa bank_mask:0xf",
            f"{add} row_bcast:31 row_mask:0xc bank_mask:0xf",
            "v_readlane_b32 s14, v2, 63",
            "v_mov_b32_dpp v1, v2 wave_shr:1 row_mask:0xf bank_mask:0xf", narrow,
        ]

    # PERMLANEX16 supplies the previous row's total to odd rows.
    add = "v_add_nc_u32_dpp v1, v2, v1 quad_perm:[0,1,2,3]"
    steps += ["v_permlanex16_b32 v2, v1, -1, -1", f"{add} row_mask:0xa bank_mask:0xf"]
    if width == 64:
        steps += [
            "v_readlane_b32 s14, v1, 31", "v_mov_b32_e32 v2, s14",
            f"{add} row_mask:0xc bank_mask:0xf",
        ]
    else:
        steps.append("v_readlane_b32 s12, v1, 31")
    steps.append("v_mov_b32_dpp v3, v1 row_shr:1 row_mask:0xf bank_mask:0xf")
    lo = "v_mbcnt_lo_u32_b32 v0, exec_lo, 0"
    if width == 32:
        return steps + [
            "v_readlane_b32 s11, v1, 15", narrow, lo, widen, "v_writelane_b32 v3, s11, 16", narrow,
        ]
    return steps + [
        "v_readlane_b32 s14, v1, 15", "v_readlane_b32 s15, v1, 31",
        "v_writelane_b32 v3, s14, 16", narrow, lo, widen,
        "v_readlane_b32 s14, v1, 63", "v_readlane_b32 s16, v1, 47",
        "v_writelane_b32 v3, s15, 32",
        *(["s_waitcnt_depctr depctr_sa_sdst(0)"] if gfx == 11 else []),
        narrow, "v_mbcnt_hi_u32_b32 v0, exec_hi, v0",
        widen, "v_writelane_b32 v3, s16, 48", narrow,
    ]


def atomic_vote_masks(ops, width, varying, gfx):
    ex, cc, _, _ = vote_registers(width)
    if width == 64:
        result, first, outer, inner = "s[4:5]", "s[8:9]", "s[10:11]", "s[12:13]"
        word, count = "s14", "s[14:15]"
    else:
        result, first, outer, inner = "s4", "s8", "s9", "s10"
        word, count = "s11", "s11"
    mov = f"s_mov_b{width}"
    expand = f"s_wqm_b{width}"
    save = f"s_and_saveexec_b{width}"
    restore = f"s_or_b{width} {ex}, {ex},"
    combine = f"s_and_b{width} {result},"
    trace = []
    for line in ops:
        op = assembly_item(line, False)
        if op and op.split()[0] not in ("s_delay_alu", "s_nop"):
            trace.append(op)

    label = ".LBB1" if varying else ".LBB0"
    single = varying and gfx == 6
    legacy = varying and gfx in (8, 9)
    data = "v0" if varying else "v1"
    stored = "v3" if legacy else "v4" if varying and not single else "v0"
    atomic = "buffer_atomic_add_u32" if gfx >= 11 else "buffer_atomic_add"
    store = "buffer_store_b32" if gfx >= 11 else "buffer_store_dword"
    flags = "null th:TH_ATOMIC_RETURN" if gfx == 13 else "0 glc"
    atomic = f"{atomic} {data}, off, s[4:7], {flags}"
    store = f"{store} {stored}, off, s[0:3], {'null' if gfx == 13 else '0'}"
    wait = "s_wait_loadcnt 0x0" if gfx == 13 else "s_waitcnt vmcnt(0)"
    if single:
        expected = [atomic]
    else:
        vote, copy = f"{expand} {first}, {ex}", f"{mov} {inner}, {ex}"
        if legacy:
            expected = [f"{mov} {outer}, {ex}", vote, f"{mov} {inner}, {outer}"]
        elif varying:
            expected = [f"{mov} {first}, {ex}", f"{mov} {inner}, {first}", vote]
        else:
            expected = [vote, copy] if gfx < 10 else [copy, vote]
        expected += [f"{save} {outer}, {inner}", f"s_cbranch_execz {label}_4"]
        cmpx = not varying and gfx >= 11
        if varying:
            expected += atomic_scan(width, gfx, inner)
        else:
            lo = "_e64" if gfx == 6 else ""
            hi = "_e32" if gfx == 6 else ""
            expected.append(f"v_mbcnt_lo_u32_b32{lo} v0, exec_lo, 0")
            copies = [f"{mov} {count}, {ex}"] + ([copy] if cmpx else [])
            if width == 64:
                copies.insert(0 if gfx < 10 else len(copies), f"v_mbcnt_hi_u32_b32{hi} v0, exec_hi, v0")
            expected += copies
        if cmpx:
            expected.append("v_cmpx_eq_u32_e32 0, v0")
        else:
            rank = "v3" if legacy else "v0"
            expected += [f"v_cmp_eq_u32_e32 {cc}, 0, {rank}", f"{save} {inner}, {cc}"]
        expected.append(f"s_cbranch_execz {label}_3")
        if varying:
            expected.append(f"v_mov_b32_e32 v0, {'s14' if width == 64 else 's12'}")
        else:
            expected += [
                f"s_bcnt1_i32_b{width} {word}, {count}", f"s_mul_i32 {word}, {word}, 5",
                f"v_mov_b32_e32 v1, {word}",
            ]
        expected += [atomic, f"{label}_3:"]
        if gfx == 10:
            expected.append("s_waitcnt_depctr depctr_vm_vsrc(0)")
        expected += [f"{restore} {inner}", wait, f"v_readfirstlane_b32 s4, {data}"]
        if varying:
            add = "v_add_u32_e32" if legacy else "v_add_nc_u32_e32"
            carry = "vcc, " if gfx == 8 else ""
            expected += [
                f"v_mov_b32_e32 v0, {'v1' if legacy else 'v3'}", f"{add} {stored}, {carry}s4, v0",
            ]
        else:
            expected.append("v_mad_u32_u24 v0, 5, v0, s4")
        expected += [f"{label}_4:", f"{restore} {outer}"]
    expected.append(f"{expand} {result}, {ex}")
    if not single:
        expected.append(f"{combine} {first}, {result}")
    end = label + ("_2" if single else "_6")
    expected += [f"{combine} {result}, {ex}", f"s_cbranch_scc0 {end}"]
    if single:
        expected.append(wait)
    expected += [store, end + ":", "s_endpgm"]
    require(trace == expected, "unmatched atomic vote data, waits, masks or branches")
    if single:
        return "wqm_atomic", width
    if varying:
        return "wqm_scan", width, legacy
    return "wqm_constant", width


def atomic_vote_cases(before, after, output):
    runs, blocks = parse(after)
    if before:
        prev, old = parse(before)
        require(prev == runs and old.keys() == blocks.keys(), "changed atomic vote targets")
    require(runs and not re.search(r'"target-(cpu|features)"', after), "unsupported vote target")
    for line, (cmd, prefixes) in runs.items():
        run = re.fullmatch(
            r"; RUN: llc +-mtriple=(amdgpu(?:6\.00|8\.02|9\.00|10\.10|11\.00|13\.10))-- "
            r"(?:-mattr=\+wavefrontsize(32|64) )?(?:-mattr=-flat-for-global )?"
            r"- -amdgpu-atomic-optimizer-strategy=DPP < %s ", cmd,
        )
        require(run, "unsupported atomic vote run")
        triple = run[1]
        width = int(run[2] or (32 if triple == "amdgpu13.10" else 64))
        require(run[2] or triple not in ("amdgpu10.10", "amdgpu11.00"), "missing wave size")
        require(width == 64 or triple in ("amdgpu10.10", "amdgpu11.00", "amdgpu13.10"), "unsupported wave size")
        for fn, body in blocks.items():
            try:
                ir = [s for x in body.splitlines() if (s := x.partition(";")[0].strip())]
                varying = fn == "add_i32_varying"
                param, value = (", i32 %val", "%val") if varying else ("", "5")
                vote = "call i1 @llvm.amdgcn.wqm.vote(i1 true)"
                require(
                    ir == [
                        f"define amdgpu_ps void @{fn}(ptr addrspace(8) inreg %out, ptr addrspace(8) inreg %inout{param}) {{",
                        "entry:", f"%cond1 = {vote}",
                        f"%old = call i32 @llvm.amdgcn.raw.ptr.buffer.atomic.add(i32 {value}, ptr addrspace(8) %inout, i32 0, i32 0, i32 0)",
                        f"%cond2 = {vote}", "%cond = and i1 %cond1, %cond2",
                        "br i1 %cond, label %if, label %else", "if:", "%bitcast = bitcast i32 %old to float",
                        "call void @llvm.amdgcn.raw.ptr.buffer.store.f32(float %bitcast, ptr addrspace(8) %out, i32 0, i32 0, i32 0)",
                        "ret void", "else:", "ret void", "}",
                    ],
                    "unsupported atomic vote IR",
                )
                ops = contiguous_checks(
                    body, prefixes, fn, comments=(
                        "; %bb.1:", "; %bb.2:", "; %bb.1: ; %if", "; %bb.5: ; %if",
                        "; implicit-def: $vgpr0", "; implicit-def: $vgpr1",
                        "; implicit-def: $vgpr3", "; implicit-def: $vgpr4",
                    ),
                )
                if output:
                    actual = function_output(output(line, head_only=True)[-1], fn, ASSEMBLY_TARGETS[triple], full=True)
                    require(actual == [assembly_item(x, True) for x in ops], "emitted atomic vote differs")
                pair = atomic_vote_masks(ops, width, varying, int(triple.removeprefix("amdgpu").split(".")[0]))
            except ValueError as e:
                yield fn, line, "atomic_vote", None, str(e)
            else:
                scope = "store mask and direct return words" if pair[0] == "wqm_atomic" else "store mask, atomic delta and old words"
                yield fn, line, "atomic_vote", (ir, ops, scope, pair), ""


def vote_cases(before, after, output):
    runs, blocks = parse(after)
    prev, old = parse(before) if before else ({}, {})
    require(not re.search(r'"target-(?:cpu|features)"', after), "vote target override")
    phi_runs = {
        "; RUN: llc < %s -mtriple=amdgpu6.01 ": "amdgpu6.01",
        "; RUN: llc < %s -mtriple=amdgpu8.02 -mattr=-flat-for-global ": "amdgpu8.02",
    }
    phi = runs and all(cmd in phi_runs for cmd, _ in runs.values())
    # A default selector run was split into two explicit runs per target.
    # Check both against the head IR without inferring the old selector.
    configs = {}
    for line, (cmd, prefixes) in runs.items():
        if phi:
            configs[line] = (phi_runs[cmd], prefixes)
            continue
        m = re.fullmatch(
            r"; RUN: llc -global-isel=([01]) -mtriple=(amdgpu(?:8\.02|10\.10|11\.00)) < %s ",
            cmd,
        )
        require(m, "unsupported vote target")
        configs[line] = (m[2], prefixes)
    if prev and phi:
        require(prev == runs, "changed kill targets")
    elif prev:
        require(
            {cmd for cmd, _ in runs.values()} == {
                cmd.replace("llc ", f"llc -global-isel={isel} ")
                for cmd, _ in prev.values() for isel in (0, 1)
            },
            "unmatched vote targets",
        )
    for fn in sorted(old.keys() - blocks.keys()):
        yield fn, 0, "removed", None, "removed test"
    for fn, body in blocks.items():
        ir = [s for x in body.splitlines() if (s := x.partition(";")[0].strip())]
        for line, (triple, prefixes) in configs.items():
            try:
                require(
                    ir[0].startswith(f"define amdgpu_ps float @{fn}(") and len(ir) >= 6,
                    "unsupported vote shader",
                )
                checked = contiguous_checks(
                    body, prefixes, fn, "; return to shader part epilog",
                    comments=(
                        "; %bb.1: ; %if", "; %bb.2: ; %end", "; implicit-def: $vgpr0",
                        "; %bb.1: ; %else", "; %bb.2: ; %Flow", "; %bb.3: ; %then",
                        "; %bb.4: ; %end", "; %bb.1: ; %main_body",
                        "; %bb.1: ; %if1", "; %bb.2: ; %endif1", "; %bb.3: ; %endif1",
                        "; %bb.4: ; %if2",
                    ),
                )
                if output:
                    actual = function_output(
                        output(line, head_only=True)[-1], fn, ASSEMBLY_TARGETS[triple], full=True
                    )
                    require(
                        actual == [assembly_item(x, True) for x in checked],
                        "emitted vote disagrees with checks",
                    )
                delays = {
                    "s_delay_alu instid0(SALU_CYCLE_1)",
                    "s_delay_alu instid0(SALU_CYCLE_1) | instskip(NEXT) | instid1(SALU_CYCLE_1)",
                    "s_delay_alu instid0(VALU_DEP_1)",
                    "s_waitcnt_depctr depctr_va_vdst(0)",
                } if triple == "amdgpu11.00" else set()
                ops = [x for x in checked[:-1] if x not in delays]
                width = 64 if triple == "amdgpu8.02" else 32
                if phi:
                    pair = vote_phi_kill(fn, ir, ops, triple)
                elif ir[0] == f"define amdgpu_ps float @{fn}(i32 %a, i32 %b, i32 %x, float %y) #1 {{":
                    pair = vote_both(ir, ops, width, triple)
                elif "call void @llvm.amdgcn.kill(i1 %w)" in ir:
                    pair = vote_kill(fn, ir, ops, width, triple)
                elif ir[1] == "entry:":
                    pair = "wqm_branch", width, vote_branch(fn, ir, ops, width)
                else:
                    pair = vote_return(fn, ir, ops, width)
                label = {
                    "wqm_vote": "active return words",
                    "wqm_branch": "merged vote words",
                    "wqm_both": "merged vote words",
                    "wqm_kill": "kill mask and return words",
                }.get(pair[0], "active vote masks")
                result = ir, checked, label, pair
                yield fn, line, "wqm_vote", result, ""
            except ValueError as e:
                yield fn, line, "wqm_vote", None, str(e)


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
    actual = "(andB v0 (xorB (activeMask v0 v1) s0).1).1"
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
    if "v_bitop3_b16 " not in "\n".join(b) or " = xor i16 " not in body:
        ir = [line.strip() for line in body.splitlines() if line.strip()]
        if ir[0].startswith("define amdgpu_kernel "):
            return kernel_field(ir, b)
        bank, ref = ir_result(ir)
        ops = arithmetic(b)
        if ops[:4] == [
            "s_setreg_imm32_b32 hwreg(HW_REG_WAVE_MODE, 25, 1), 1",
            "s_mov_b64 s[64:65], 0",
            "v_nop",
            "global_prefetch_b8 v0, s[64:65] scope:SCOPE_SE",
        ]:
            ops = ops[4:]
        actual = outputs(ops, bank, len(ref))
        if " half " in ir[0]:
            ref, actual = (
                tuple(f"(({e} : BitVec 32).setWidth 16)" for e in es)
                for es in (ref, actual)
            )
            return ir, ops, bank + "0", (16, ref, actual)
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


def lean_events(events):
    return "[" + ", ".join(
        f"⟨.{op}, {list(reads)}, {list(writes)}⟩" for op, reads, writes in events
    ) + "]"


WAIT_CHECKS = {
    "capture": ("XEvent", "safeXWait"),
    "ds_wait": ("DsEvent", "safeDsWait"),
    "load_wait": ("LoadEvent", "safeLoadWait"),
}


# A binary32 value is non-signaling if its magnitude is at most infinity
# or the quiet bit is set. Bound the final encoding without expanding the
# dot product alignment and rounding computations.
BIT_SELECT_LEMMAS = """
private theorem selectBit (x y : BitVec 32) (i : Nat) (hi : i < 32) :
    (if x &&& BitVec.twoPow 32 i = 0 then 0 else y) =
    bitfieldLane .extractSigned x (BitVec.ofNat 32 i) 1 &&& y := by
  have offset : BitVec.ofNat 32 i &&& 31 = BitVec.ofNat 32 i := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, show (31 : BitVec 32).toNat = 2^5 - 1 by rfl, Nat.and_two_pow_sub_one_eq_mod]
    simp
    omega
  have sign : x >>> 31 = (BitVec.ofBool (x.getLsbD 31)).setWidth 32 := by
    ext j hj
    by_cases h : j = 0
    · simp [h]
    · simp [h, BitVec.getElem_ushiftRight, BitVec.getLsbD_of_ge _ _ (show 32 ≤ 31 + j by omega)]
  have nz : BitVec.twoPow 32 i ≠ 0#32 := by
    intro h
    simpa [hi] using congrArg (fun z => BitVec.getLsbD z i) h
  simp only [BitVec.and_twoPow, bitfieldLane, offset, sign]
  have ones : (4294967295#32)[i] = true := BitVec.getElem_allOnes i hi
  cases x.getLsbD 31 <;> simp [BitVec.and_one_eq_setWidth_ofBool_getLsbD, BitVec.getLsbD_ushiftRight,
    Nat.mod_eq_of_lt (show i < 2^32 by omega), hi, nz, ones]
  all_goals cases x[i] <;> simp
  all_goals exact BitVec.allOnes_and.symm

private theorem selectScalarBit (x y : BitVec 32) (i : Nat) (hi : i < 32) :
    (if x &&& BitVec.twoPow 32 i = 0 then 0 else y) =
    (bfeI x (BitVec.ofNat 32 (65536 + i))).1 &&& y := by
  have offset : BitVec.ofNat 32 (65536 + i) &&& 31#32 = BitVec.ofNat 32 i := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, show (31#32).toNat = 2^5 - 1 by rfl, Nat.and_two_pow_sub_one_eq_mod]
    simp
    omega
  have width : BitVec.ofNat 32 (65536 + i) >>> 16 = 1 := by
    apply BitVec.eq_of_toNat_eq
    simp [Nat.shiftRight_eq_div_pow]
    omega
  have room : (32#32 - BitVec.ofNat 32 i).ult 1#32 = false := by
    simp [BitVec.ult, BitVec.toNat_sub]
    omega
  have nz : BitVec.twoPow 32 i ≠ 0#32 := by
    intro h
    simpa [hi] using congrArg (fun z => BitVec.getLsbD z i) h
  simp [BitVec.and_twoPow, bfeI, RjArith.Scalar.extract, withScc, width, offset, room,
    BitVec.and_one_eq_setWidth_ofBool_getLsbD, BitVec.getLsbD_ushiftRight,
    Nat.mod_eq_of_lt (show i < 2^32 by omega), hi, nz]
  cases x[i] <;> simp
  exact BitVec.allOnes_and.symm
"""


DOT_LEMMAS = """
open RjArith.Amdgpu.Dot

private abbrev dotNonSignaling (x : BitVec 32) : Prop :=
  x &&& 0x7fffffff ≤ 0x7f800000 ∨ x &&& 0x400000 ≠ 0

section
open RjArith.Amdgpu RjArith.Amdgpu.Fp

private theorem dotMaxSelf (x : BitVec 32) (h : dotNonSignaling x)
    (rule : SelectionNaN) (ieee : Bool) : select rule true x x ieee = x := by
  by_cases hn : isNaNF32 x = true
  · have hq : x &&& BitVec.twoPow 32 22 ≠ 0 := by
      simp only [isNaNF32, decide_eq_true_eq, GT.gt, BitVec.lt_def] at hn
      exact h.resolve_left (fun he => Nat.not_le_of_lt hn (BitVec.le_def.mp he))
    have mask : x &&& BitVec.twoPow 32 22 = 0x400000#32 := by
      rw [BitVec.and_twoPow] at hq ⊢
      split <;> rename_i he
      · rfl
      · exact False.elim (hq (ite_eq_right he))
    have quiet : x ||| 0x400000#32 = x := by
      rw [← mask]
      ext i hi
      simp <;> grind
    cases rule <;> simp [select, minmaxLegacy, minmax, hn, quiet]
  · cases rule <;> simp [select, minmaxLegacy, minmax, hn]

private def dotResult (x : BitVec 32) : Prop :=
  dotNonSignaling x ∧ ∀ (rule : SelectionNaN) (ieee : Bool) (y : BitVec 32),
    let mx := select rule true x x ieee
    let my := select rule true y y ieee
    mx = x ∧ select rule false mx my ieee = select rule false x my ieee

private theorem dotResultOfNonSignaling {x : BitVec 32} (h : dotNonSignaling x) :
    dotResult x := by
  refine ⟨h, fun rule ieee y => ?_⟩
  dsimp only
  rw [dotMaxSelf x h rule ieee]
  exact ⟨rfl, rfl⟩
end

private theorem dotWordIf {c : Prop} [Decidable c] {a b : BitVec 32}
    (ha : dotNonSignaling a) (hb : dotNonSignaling b) :
    dotNonSignaling (if c then a else b) := by split <;> assumption

private theorem dotBitsIf {c : Prop} [Decidable c] {a b : Nat}
    (ha : dotNonSignaling (.ofNat 32 a)) (hb : dotNonSignaling (.ofNat 32 b)) :
    dotNonSignaling (.ofNat 32 (if c then a else b)) := by split <;> assumption

private theorem dotBound (bits : Nat) (neg : Prop) [Decidable neg] :
    dotNonSignaling (.ofNat 32 (min bits 0x7f800000 ||| (if neg then 0x80000000 else 0))) := by
  have h : BitVec.ofNat 32 (min bits 0x7f800000) ≤ 0x7f800000 := by
    rw [BitVec.le_def, BitVec.toNat_ofNat]
    exact Nat.le_trans (Nat.mod_le _ _) (Nat.min_le_right _ _)
  rw [BitVec.ofNat_or]
  generalize BitVec.ofNat 32 (min bits 0x7f800000) = x at *
  left
  rw [BitVec.and_or_distrib_right]
  have hz : BitVec.ofNat 32 (if neg then 0x80000000 else 0) &&& 0x7fffffff = 0#32 := by split <;> rfl
  rw [hz, BitVec.or_zero, BitVec.le_def, BitVec.toNat_and]
  exact Nat.le_trans Nat.and_le_left (BitVec.le_def.mp h)

private theorem dotQuiet (acc : Nat) : dotNonSignaling (.ofNat 32 (acc ||| quietNanBit)) := by
  right
  rw [BitVec.ofNat_or, BitVec.and_or_distrib_right]
  intro h
  have := congrArg (fun x : BitVec 32 => x.getLsbD 22) h
  simp [quietNanBit] at this

private theorem dotFields (e : Int) (sig : Nat) (neg : Prop) [Decidable neg] :
    let s : Nat := if neg then 0x80000000 else 0
    dotNonSignaling (.ofNat 32 (if e < -126 then 0 else if e > 127 then s ||| 0x7f800000
      else s ||| (e + 127).toNat <<< 23 ||| (sig &&& 0x7fffff))) := by
  dsimp only
  split
  · decide +kernel
  split
  · split <;> decide +kernel
  rw [Nat.or_assoc, Nat.or_comm]
  have h : (e + 127).toNat <<< 23 ||| (sig &&& 0x7fffff) ≤ 0x7f800000 := by
    apply Nat.le_trans Nat.or_le_add
    rw [Nat.shiftLeft_eq]
    have : sig &&& 0x7fffff ≤ 0x7fffff := Nat.and_le_right
    omega
  have hs := dotBound ((e + 127).toNat <<< 23 ||| (sig &&& 0x7fffff)) neg
  rw [Nat.min_eq_left h] at hs
  exact hs

private theorem dotPack (units grid : Int) (neg : Bool) :
    dotNonSignaling (.ofNat 32 (gfx11Pack units grid neg)) := by
  unfold gfx11Pack
  apply dotBitsIf (by decide +kernel)
  apply dotFields
"""


def theorem(name, pair):
    if pair[0] == "vote_vcc":
        return f"""
theorem {name} (active : BitVec 64) (a b : RjArith.Vgpr 64) (i : Nat) (hi : i < 64) :
    let src := active &&& ~~~(irEqual a b)
    let dst := voteCmp true active a b
    dst = src ∧ (packedVote dst).getLsbD i = quadAny src i := by
  have mask : voteCmp true active a b = active &&& ~~~(irEqual a b) := by
    rw [voteCmp_eq, BitVec.and_comm _ active]
    rfl
  exact ⟨mask, by simp only [mask, voteLane (by decide) _ i hi]⟩
#print axioms {name}
"""
    if pair[0] == "vote_scc":
        return f"""
theorem {name} (active : BitVec 64) (a b : BitVec 32) (upper : BitVec 31)
    (i : Nat) (hi : i < 64) :
    let src := if a = b then 0 else active
    let word := upper ++ BitVec.ofBool (a != b)
    let dst := cselect active 0 (andB word 1).1
    (andB word 1).1 = scc (a != b) ∧ dst = src ∧
      (packedVote dst).getLsbD i = quadAny src i := by
  have low (bit : Bool) : (andB (upper ++ BitVec.ofBool bit) 1).1 = scc bit := by
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    cases bit <;> simp [andB, withScc, scc, BitVec.getLsbD_append] <;> grind
  simp only [low, voteLane (by decide) _ i hi]
  by_cases h : a = b <;> simp [h, scc, cselect]
#print axioms {name}
"""
    if pair[0] == "vote_sgpr":
        return f"""
theorem {name} (active : BitVec 64) (x : BitVec 32) (i : Nat) (hi : i < 64) :
    let src := if x.setWidth 1 = 0 then 0 else active
    let dst := cselect active 0 (x &&& 1)
    x &&& 1 = (x.setWidth 1).setWidth 32 ∧ dst = src ∧
      (packedVote dst).getLsbD i = quadAny src i := by
  have low : x &&& 1 = (x.setWidth 1).setWidth 32 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp [BitVec.getLsbD_setWidth]
    grind
  have broadcast : cselect active 0 (x &&& 1) = (if x.setWidth 1 = 0 then 0 else active) := by
    simp only [cselect, BitVec.and_assoc, BitVec.and_self, low]
    have h : x.setWidth 1 = 0 ∨ x.setWidth 1 = 1 := by
      generalize x.setWidth 1 = b
      exact (by decide +kernel : ∀ y : BitVec 1, y = 0 ∨ y = 1) b
    rcases h with h|h <;> simp [h] <;> decide +kernel
  exact ⟨low, broadcast, by simp only [broadcast, voteLane (by decide) _ i hi]⟩
#print axioms {name}
"""
    if pair[0] == "wqm_scan":
        _, width, legacy = pair
        wave = str(legacy).lower()
        return f"""
theorem {name} (active : BitVec {width}) (old : BitVec 32) (x : Nat → BitVec 32)
    (prior : RjArith.Vgpr {width}) (i : Fin {width}) :
    let p := active.getLsbD
    let wide := orSaveexec (BitVec.allOnes {width}) active
    let value := fun j => if p j then x j else 0
    let inputs := RjArith.Vgpr.mapExec wide.exec prior fun j =>
      RjArith.Lane.cndmaskWord false 0 (wide.d.getLsbD j) prior[j] 0 (x j)
    wide.d = active ∧ wide.exec = BitVec.allOnes {width} ∧ inputs[i] = value i ∧
    atomicMasks active (electionMask active) ∧ atomicBroadcast active old ∧
      (BitVec.ofNat 32 (laneRank p i) = 0 ↔ ∀ j < i.val, p j = false) ∧
      scanStep ∧
      (∀ a b, scanSum value (a ++ b) =
        (carryLane .add false (scanSum value a) (scanSum value b) false).1) ∧
      old + scanSum value (inclusive {width} {wave} {width - 1}) = serialScan p x old {width} ∧
      (carryLane .add false old (scanSum value (shifted {width} {wave} i)) false).1 =
        serialScan p x old i := by
  have full : (orSaveexec (BitVec.allOnes {width}) active).exec = BitVec.allOnes {width} := by
    simp only [orSaveexec, storeExec, BitVec.or_allOnes]
  refine ⟨rfl, full, ?_, atomicMasksOk (by decide) active _, atomicBroadcastOk (by decide) active old,
    rankZero (by decide) _ i, scanStepOk, ?_, ?_, ?_⟩
  · have live := BitVec.getElem_allOnes i.val i.isLt
    simp only [full, RjArith.Vgpr.mapExec, Fin.getElem_fin, Vector.getElem_ofFn, voteWord,
      BitVec.getLsbD_eq_getElem i.isLt, live, ↓reduceIte]
    rfl
  · simp [scanSum, List.sum_append, scanAdd]
  · rw [show inclusive {width} {wave} {width - 1} = List.range {width} by decide +kernel]
    simp only [serialScan_eq]
  · have order : ∀ j : Fin {width}, shifted {width} {wave} j = List.range j := by decide +kernel
    rw [order i]
    simp only [serialScan_eq, scanAdd]
#print axioms {name}
"""
    if pair[0] in ("wqm_atomic", "wqm_constant"):
        width = pair[1]
        if pair[0] == "wqm_atomic":
            return f"""
theorem {name} (active : BitVec {width}) (v0 prior : RjArith.Vgpr {width}) :
    let src := vote active &&& vote active &&& active
    let guard := andB (wqm active).1 active
    let result := RjArith.Vgpr.mapExec active v0 (fun i => prior[i])
    guard.1 = src ∧ (guard.2 = 0 ↔ src = 0) ∧
      ∀ i : Fin {width}, result[i] = if src[i] then prior[i] else v0[i] := by
  have h : {width} = 32 ∨ {width} = 64 := by decide
  simp only [andB, withScc, voteResult h, BitVec.and_self, voteActive h]
  simp [scc, RjArith.Vgpr.mapExec]
#print axioms {name}
"""
        return f"""
theorem {name} (active : BitVec {width}) (old : BitVec 32) (i : Fin {width}) :
    let p := active.getLsbD
    let rank := BitVec.ofNat 32 (laneRank p i)
    let total := BitVec.ofNat 32 ((List.range {width}).countP p)
    atomicMasks active (electionMask active) ∧ atomicBroadcast active old ∧
      (rank = 0 ↔ ∀ j < i.val, p j = false) ∧
      old + mulI32 total 5 = serialAdd p old {width} ∧
      integerMadLane 24 false false 0 0 5 rank old = serialAdd p old i := by
  refine ⟨atomicMasksOk (by decide) active _, atomicBroadcastOk (by decide) active old,
    rankZero (by decide) _ i, ?_⟩
  have b := List.countP_le_length (p := active.getLsbD) (l := List.range i.val)
  rw [List.length_range] at b
  have small : (List.range i.val).countP active.getLsbD < 64 := by omega
  have exactRank : (BitVec.ofNat 32 ((List.range i.val).countP active.getLsbD)).toNat =
      (List.range i.val).countP active.getLsbD := Nat.mod_eq_of_lt (by omega)
  simp only [rankCount, serialCount, mulI32, and_self, madRank _ _ (exactRank ▸ small)]
#print axioms {name}
"""
    if pair[0] == "wqm_phi_kill":
        return f"""
theorem {name} (active : BitVec 64) (b converted : Fin 64 → BitVec 32) :
    let odd := RjArith.laneMask fun i : Fin 64 => (1 &&& (b i ||| converted i)) == 1
    let even := RjArith.laneMask fun i : Fin 64 => ((b i ||| converted i) &&& 1) == 0
    let taken := andSaveexec (activeMask active odd) active
    let phi := (xorB taken.exec (BitVec.allOnes 64)).1
    let joined := (orB taken.exec taken.d).1
    let input := (andB phi joined).1
    let dead := (andNot1B joined (wqm input).1).1
    let live := andNot1B active dead
    let survivors := (andB joined live.1).1
    let swap := andSaveexec phi survivors
    let expected := active &&& vote (active &&& even)
    joined = active ∧ input = active &&& even ∧
      (live.2 = 0 ↔ expected = 0) ∧ survivors = expected ∧
      swap.exec = expected &&& even ∧ (orB swap.exec swap.d).1 = expected := by
  intro odd even
  have complement : even = ~~~odd := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [even, odd, BitVec.getLsbD_not, hi, RjArith.getLsbD_laneMask, dite_eq_left]
    suffices ∀ x : BitVec 32, (x &&& 1#32 == 0) = (!(1#32 &&& x == 1)) from
      this (b ⟨i, hi⟩ ||| converted ⟨i, hi⟩)
    intro x
    rw [BitVec.and_comm 1#32 x, BitVec.and_one_eq_setWidth_ofBool_getLsbD (x := x)]
    cases x.getLsbD 0 <;> rfl
  have h : 64 = 32 ∨ 64 = 64 := by decide
  have join : (active &&& odd) ||| active = active := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp
    grind
  have arg : ~~~(active &&& odd) &&& active = active &&& ~~~odd := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp [hi]
    grind
  have keep (a : BitVec 64) : active &&& ~~~(active &&& ~~~a) = active &&& a := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp [hi]
    grind
  have selectMask (q : BitVec 64) :
      (active &&& q) &&& ~~~(active &&& odd) = (active &&& q) &&& ~~~odd := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp [hi]
    grind
  have restore (q : BitVec 64) : (q &&& ~~~odd) ||| q = q := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp [hi]
    grind
  simp only [complement, andSaveexec, storeExec, activeMask_eq, xorB, orB, withScc,
    BitVec.xor_allOnes, ← BitVec.and_assoc, BitVec.and_self, join, andB, arg,
    voteResult h, andNot1B, keep, selectMask, restore]
  simp [scc]
#print axioms {name}
"""
    if pair[0] == "wqm_kill":
        width = pair[1]
        return f"""
theorem {name} (active : BitVec {width}) (v0 v1 : RjArith.Vgpr {width}) :
    let mask := (wqm (voteCmp false active v0 v1)).1
    let dead := (andNot1B active mask).1
    let live := andNot1B active dead
    let expected := active &&& vote (irEqual v0 v1 &&& active)
    let survivors := (andB active live.1).1
    let result := RjArith.Vgpr.mapExec survivors v0 (fun _ => 0)
    (live.2 = 0 ↔ expected = 0) ∧ survivors = expected ∧
      ∀ i : Fin {width}, result[i] = if expected[i] then 0 else v0[i] := by
  have h : {width} = 32 ∨ {width} = 64 := by decide
  have keep (a : BitVec {width}) : active &&& ~~~(active &&& ~~~a) = active &&& a := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp [hi]
    grind
  simp only [voteCmp_eq, Bool.false_eq_true, ↓reduceIte, voteResult h, andNot1B, andB, withScc, keep, ← BitVec.and_assoc, BitVec.and_self]
  simp [scc, RjArith.Vgpr.mapExec]
#print axioms {name}
"""
    if pair[0] == "wqm_both":
        width = pair[1]
        return f"""
theorem {name} (active : BitVec {width}) (a b x : RjArith.Vgpr {width}) :
    let z := Vector.replicate {width} (0 : BitVec 32)
    let cond := irEqual z x
    let pred := irEqual a b
    let cc := voteCmp false active a b
    let no := andSaveexec (voteCmp true active z x) active
    let yes := andNot1Saveexec (xorB no.exec no.d).1 no.exec
    let left := active &&& ~~~cond
    let right := active &&& cond
    let noVote := (wqm (andB cc no.exec).1).1
    let yesVote := (wqm (andB cc yes.exec).1).1
    no.exec = left ∧ yes.exec = right ∧ (orB yes.exec yes.d).1 = active ∧
      noVote &&& no.exec = vote (pred &&& left) &&& left ∧
      yesVote &&& yes.exec = vote (pred &&& right) &&& right ∧
      ∀ (i : Fin {width}) (old : BitVec 32), active.getLsbD i = true →
        let first := RjArith.Lane.cndmaskWord false 0 (noVote.getLsbD i) old 0x40800000 0x40400000
        let saved := if no.exec.getLsbD i then first else old
        let second := RjArith.Lane.cndmaskWord false 0 (yesVote.getLsbD i) saved 0x40000000 0x3f800000
        (if yes.exec.getLsbD i then second else saved) =
          if cond.getLsbD i then
            (if (vote (pred &&& right)).getLsbD i then 0x3f800000 else 0x40000000)
          else
            (if (vote (pred &&& left)).getLsbD i then 0x40400000 else 0x40800000) := by
  have h : {width} = 32 ∨ {width} = 64 := by decide
  intro z
  simp only [voteCmp_eq, Bool.false_eq_true, ↓reduceIte]
  generalize irEqual z x = cond
  generalize irEqual a b = pred
  have no : active &&& (~~~cond &&& active) = active &&& ~~~cond := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp [hi]
    grind
  have yes : ((active &&& ~~~cond) ^^^ active) &&& ~~~(active &&& ~~~cond) =
      active &&& cond := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp [hi]
    grind
  have mask (a : BitVec {width}) :
      (pred &&& active) &&& (active &&& a) = pred &&& (active &&& a) := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp
    grind
  simp only [andSaveexec, andNot1Saveexec, storeExec, xorB, andB, orB, withScc,
    voteResult h, no, yes, mask, true_and, voteWord]
  constructor
  · apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp [hi]
    grind
  · intro i old ha
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, i.isLt, ha]
    cases hc : cond.getLsbD i <;> simp [hc]
#print axioms {name}
"""
    if pair[0] == "wqm_branch":
        _, width, goal = pair
        args = "a b x" if "irEqual a b" in goal else "x"
        return f"""
theorem {name} (active : BitVec {width}) ({args} : RjArith.Vgpr {width}) :
    {goal} := by
  have h : {width} = 32 ∨ {width} = 64 := by decide
  intro z
  simp only [voteCmp_eq, Bool.false_eq_true, ↓reduceIte]
  generalize irEqual z x = cond
  have path : active &&& (cond &&& active) = active &&& cond := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp
    grind
  have inv : (cond &&& active) ^^^ active = ~~~cond &&& active := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp [hi]
    grind
  have mask : (~~~cond &&& active) &&& (active &&& cond) = ~~~cond &&& (active &&& cond) := by
    rw [BitVec.and_assoc, ← BitVec.and_assoc active active, BitVec.and_self]
  simp only [andSaveexec, storeExec, orB, withScc, path, voteResult h, inv, mask, true_and, voteWord]
  constructor
  · apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp
    grind
  · intro i old ha
    cases hc : cond.getLsbD i <;> simp [ha, hc]
#print axioms {name}
"""
    if pair[0] == "wqm_vote":
        _, width, expected, actual, scalar = pair
        args = f" (v0 v1 : RjArith.Vgpr {width})" if "irEqual" in expected else ""
        old = "" if scalar else " (old : BitVec 32)"
        if scalar:
            word = f"cselect (0x3f800000 : BitVec 32) 0 {actual}"
        else:
            bit = f"({actual} : BitVec {width}).getLsbD i"
            word = f"RjArith.Lane.cndmaskWord false 0 ({bit}) old 0 0x3f800000"
        return f"""
theorem {name} (active : BitVec {width}){args}{old}
    (i : Nat) (ha : active.getLsbD i = true) :
    {word} =
      if ({expected} : BitVec {width}).getLsbD i then 0x3f800000 else 0 := by
  have h : {width} = 32 ∨ {width} = 64 := by decide
  have live := congrArg (fun x => BitVec.getLsbD x i) (voteActive h active)
  simp [ha] at live
  have nonempty : active ≠ 0 := by
    intro he
    simp [he] at ha
  simp only [voteCmp_eq, Bool.false_eq_true, ↓reduceIte, voteWord, voteResult h, voteFlip, voteScc h,
    BitVec.xor_allOnes, live, votePacked h 0, bne_iff_ne.mpr nonempty]
  all_goals simp [cselect, scc, packedVote]
#print axioms {name}
"""
    if pair[0] == "fdot2":
        if pair[1] == "9.50":
            return f"""
theorem {name} (a b c d : BitVec 16) (acc : BitVec 32) :
    dotResult (gfx950Exact a b c d acc) := by
  apply dotResultOfNonSignaling
  unfold gfx950Exact
  repeat' first | apply dotWordIf | apply dotBitsIf | apply dotBound | decide +kernel
#print axioms {name}
"""
        return f"""
theorem {name} (a b c d acc : Nat) :
    dotResult (.ofNat 32 (gfx11Dot2Bits false false a b c d acc)) := by
  apply dotResultOfNonSignaling
  simp only [gfx11Dot2Bits, Bool.false_eq_true, ite_false]
  refine dotBitsIf (by decide +kernel) ?_
  refine dotBitsIf (by decide +kernel) ?_
  refine dotBitsIf (by decide +kernel) ?_
  refine dotBitsIf (dotQuiet _) ?_
  refine dotBitsIf ?_ ?_
  · apply dotBitsIf (by decide +kernel)
    apply dotBitsIf <;> decide +kernel
  · apply dotBitsIf (by decide +kernel)
    apply dotPack
#print axioms {name}
"""

    capture = intro = ""
    while pair[0] in WAIT_CHECKS:
        kind, pair, paths = pair
        event, check = WAIT_CHECKS[kind]
        checks = ", ".join("[" + ", ".join(path) + "]" for path in paths)
        capture += f"([{checks}] : List (List {event})).all {check} = true ∧\n    "
        intro += "\n  refine ⟨by decide +kernel, ?_⟩"
    if pair[0] == "abi_records":
        _, fields, data = pair
        return f"""
theorem {name} :
    ({list(fields)} : List (Nat × Nat)).flatMap (fun (tag, n) =>
      if tag ∈ [1, 7, 8] then [tag, 8] ++ List.replicate 8 0
      else [tag, 4, n % 256, n / 256 % 256, n / 65536 % 256, n / 16777216 % 256])
      = {list(data)} := by decide +kernel
#print axioms {name}
"""
    if pair[0] == "abi_roundtrip":
        _, value, payload = pair
        occupancy = "none" if value is None else f"some {value}"
        return f"""
theorem {name} :
    match ({occupancy} : Option Nat) with
    | none => ({list(payload)} : List Nat) = []
    | some n => 1 ≤ n ∧ n ≤ 10 ∧
        {list(payload)} = [11, 4, n % 256, n / 256 % 256, n / 65536 % 256, n / 16777216 % 256] := by decide
#print axioms {name}
"""
    if pair[0] == "abi_range":
        return f"""
theorem {name} : ¬ (1 ≤ ({pair[1]} : Int) ∧ ({pair[1]} : Int) ≤ 10) := by decide
#print axioms {name}
"""
    if pair[0] == "abi_flag":
        _, merge, width, expected = pair
        return f"""
theorem {name} :
    (if {merge} ≠ 1 then "MERGE" else if {width} ≠ 32 then "TYPE" else "OK") =
      "{expected}" := by decide
#print axioms {name}
"""
    if pair[0] == "descriptor":
        _, expected, actual, uniform, guard = pair
        assumptions = [f"{x.replace('lane ', 'first ')} = {x}" for x in uniform]
        tests = [f"{x} = {y}" for x, y in guard]
        # A nonempty iteration must select its representative lane. Every
        # selected lane must see its own original descriptor and offset.
        progress = [t.replace("lane ", "picked ") for t in tests]
        equal = f"[{', '.join(expected)}] = [{', '.join(actual)}]"
        claim = " → ".join(assumptions + tests + [equal])
        if progress:
            claim = "(" + " ∧ ".join(progress) + ") ∧\n    (" + claim + ")"
        inputs = " ".join(
            x for x in ("scalar", "lane", "first", "picked") if x in claim
        )
        return f"""
theorem {name} ({inputs} : Nat → BitVec 32) :
    {claim} := by
  simp only [List.cons.injEq, and_true, true_and, eq_self, true_implies] <;> grind
#print axioms {name}
"""
    if pair[0] == "buffer_product":
        return f"""
private theorem {name}Product (a b c d : BitVec 32) :
    let p := a.setWidth 64 * c.setWidth 64
    ((p.extractLsb' 32 32 + a * d + b * c) ++ (p.extractLsb' 0 32)) =
       ((b ++ a) * (d ++ c) : BitVec 64) := by
  apply BitVec.toNat_inj.mp
  simp only [BitVec.toNat_append_eq_mul_add, BitVec.toNat_mul, BitVec.toNat_add, BitVec.extractLsb',
    BitVec.toNat_setWidth_of_le (by decide : 32 ≤ 64), Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat]
  rw [show (b.toNat * 2^32 + a.toNat) * (d.toNat * 2^32 + c.toNat) =
      b.toNat*d.toNat * 2^64 + (a.toNat*d.toNat + b.toNat*c.toNat) * 2^32 + a.toNat*c.toNat by
        grind]
  omega

theorem {name} (id first lo hi baseLo baseHi tid : BitVec 32) (uniform : first = id) :
    let p := first.setWidth 64 * lo.setWidth 64
    let off := ({pair[1]} ++ {pair[2]}) <<< 2
    let sum := baseLo.setWidth 33 + (off.extractLsb' 0 32).setWidth 33
    let top := baseHi + off.extractLsb' 32 32 + (sum.extractLsb' 32 1).setWidth 32
    let ptr := (baseHi ++ baseLo) + ((id.signExtend 64 * (hi ++ lo)) <<< 2)
    [sum.setWidth 32, top &&& 0xffff#32, 0xffffffff, 0x31004000, tid <<< 2] =
      [ptr.extractLsb' 0 32, ptr.extractLsb' 32 16 |>.setWidth 32, -1, 822099968, tid <<< 2] := by
  subst first
  dsimp only
  rw [{name}Product, show id.sshiftRight 31 ++ id = id.signExtend 64 by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp [BitVec.getLsbD_signExtend]
    all_goals grind]
  generalize (id.signExtend 64 * (hi ++ lo)) <<< 2 = offset
  simp only [List.cons.injEq, and_true]
  refine ⟨?_, ?_, rfl⟩ <;> apply BitVec.toNat_inj.mp
  all_goals simp only [BitVec.toNat_and, show (0xffff#32).toNat = 2^16-1 by rfl,
    Nat.and_two_pow_sub_one_eq_mod, BitVec.toNat_append_eq_mul_add, BitVec.toNat_add,
    BitVec.extractLsb', BitVec.toNat_setWidth, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat]
  all_goals omega
#print axioms {name}
"""
    if pair[0] == "uniform_words":
        return f"""
theorem {name} (arg : Nat → BitVec 32) (vm : Nat → Nat → BitVec 32)
    (packedId : Nat → BitVec 32) (_flatId : BitVec 4)
    (first lane : Nat) (uniform : ∀ i, vm i first = vm i lane) :
    [{", ".join(pair[1])}] = [{", ".join(pair[2])}] := by
  have index (mask id : BitVec 32) : truthTable mask id 0 0x40 = id &&& mask := by
    ext i hi
    have all : (4294967295#32)[i] = true := BitVec.getElem_allOnes i hi
    simp [truthTable, truthTableWords, tableWords, all]
    all_goals grind
  have mix (a b c : BitVec 32) : truthTable a b c 0x78 = a ^^^ (b &&& c) := by
    ext i hi
    have all : (4294967295#32)[i] = true := BitVec.getElem_allOnes i hi
    simp [truthTable, truthTableWords, tableWords, all]
    cases a[i] <;> cases b[i] <;> cases c[i] <;> decide
  simp only [index, mix, uniform, BitVec.add_comm]
#print axioms {name}
"""
    if pair[0] == "scheduled":
        return f"""
theorem {name} (s4 s5 v0 : BitVec 32)
    (op : String → List (BitVec 32) → Nat → BitVec 32) :
    {capture}({pair[1]}) =
    ({pair[2]}) := by{intro}
  rfl
#print axioms {name}
"""
    if pair[0] in ("trace", "image_trace"):

        def steps(trace):
            return ",\n       ".join(
                f"({list(reads)}, {list(copies)})" for reads, copies in trace
            )

        if pair[0] == "image_trace":
            results, outputs, zeros = pair[3]
            return f"""
theorem {name} :
    let src := wordOrigins [{steps(pair[1])}]
    let dst := wordOrigins [{steps(pair[2])}]
    src = dst ∧ src.take {len(results)} = {list(results)} ∧
    (src.drop {outputs}).take {zeros} = List.replicate {zeros} 256 := by decide +kernel
#print axioms {name}
"""
        return f"""
theorem {name} (initial : Nat → BitVec 32) :
    {capture}(wordOrigins [{steps(pair[1])}]).map initial =
    (wordOrigins [{steps(pair[2])}]).map initial := by{intro}
  apply congrArg (List.map initial)
  decide +kernel
#print axioms {name}
"""
    if pair[0] == "xcnt":
        steps = ",\n       ".join(
            f"⟨{list(reads)}, {list(writes)}, {str(wait).lower()}⟩"
            for reads, writes, wait in pair[1]
        )
        return f"""
theorem {name} :
    exactXWait [{steps}] = true := by decide
#print axioms {name}
"""
    if pair[0] == "carry_sum":
        # Keep the per-lane proof within the standard kernel axiom set.
        return f"""
theorem {name} (a0 a1 b0 b1 : BitVec 32) :
    let lo := carryLane .add false a0 b0 false
    let hi := carryLane .add false a1 b1 lo.2
    hi.1 ++ lo.1 = (a1 ++ a0) + (b1 ++ b0) := by
  apply BitVec.toNat_inj.mp
  simp [carryLane, -BitVec.toNat_append,
    BitVec.slt_iff_toInt_lt, BitVec.toInt_eq_toNat_cond]
  rw [BitVec.toNat_append_eq_mul_add, BitVec.toNat_append_eq_mul_add,
    BitVec.toNat_append_eq_mul_add]
  repeat' split
  all_goals simp <;> omega
#print axioms {name}
"""
    if pair[0] == "monitor_scope":
        _, scope, dest, wait = pair
        return f"""
theorem {name} :
    ({scope} : Nat) = 1 ∧
    safeLoadWait [.issue .atomic {list(dest)}, .loadWait {wait}, .access {list(dest)}] = true := by
  decide
#print axioms {name}
"""
    if pair[0] == "cfs_pair":
        _, read, write, load_size, store_size = pair
        return f"""
theorem {name} :
    ({load_size}, {store_size}) = ((256 : Nat) >>> {read}, (256 : Nat) >>> {write}) := by decide
#print axioms {name}
"""
    if pair[0] == "lds_shift":
        _, mask, count, addend = pair
        return f"""
theorem {name} (v0 : BitVec 32) :
    {addend}#32 + shiftLane32 .left {count} (v0 &&& {mask}#32) =
      ((v0.setWidth 10).setWidth 32) * 4 := by
  rw [BitVec.zero_add, show (4 : BitVec 32) = BitVec.twoPow 32 2 by rfl,
    BitVec.mul_twoPow_eq_shiftLeft]
  have h : v0 &&& 1023#32 = (v0.setWidth 10).setWidth 32 := by
    apply BitVec.toNat_inj.mp
    rw [BitVec.toNat_and, show (1023#32).toNat = 2^10-1 by rfl,
      Nat.and_two_pow_sub_one_eq_mod, BitVec.toNat_setWidth, BitVec.toNat_setWidth]
    omega
  rw [h]
  rfl
#print axioms {name}
"""
    if pair[0] == "select_vector":
        words = ", ".join(pair[1])
        return f"""
theorem {name} (s0 s1 s2 v0 : BitVec 32) :
    (if v0 = 7 then (s0, 16#32, v0, s2) else (s1, 16#32, v0, s2)) =
      ({words}) := by
  by_cases h : v0 = 7 <;> simp only [h, ite_true, ite_false] <;> rfl
#print axioms {name}
"""
    if pair[0] == "mir_cselect":
        width = pair[1]
        return f"""
theorem {name} (a b : BitVec {width}) :
    (∀ scc : BitVec 32, cselect a b scc = a) ↔ a = b := by
  constructor
  · intro h
    exact (show b = a from h 0).symm
  · rintro rfl scc
    simp [cselect]
#print axioms {name}
"""
    if pair[0] == "mir_shift_add":
        return f"""
theorem {name} (x count addend : BitVec 32) :
    Ternary.evaluate .shiftAdd x count addend = shiftLane32 .left count x ↔
      addend = 0 := by
  simp [Ternary.evaluate, shiftLane32]
#print axioms {name}
"""
    if pair[0] == "zero_wait":
        fields = ", ".join(f"{field} := 0" for field in pair[1])
        ready = " ∧ ".join(f"c.{field}.toNat = 0" for field in pair[1])
        return f"""
open RjIsa in
theorem {name} (c : WaitCounters) (h : c.Valid) :
    WaitTarget.satisfied {{ {fields} }} c = true ↔ {ready} := by
  simp [WaitCounters.Valid, WaitCounters.vmcntMax, WaitCounters.lgkmcntMax,
    WaitCounters.expcntMax, WaitCounters.vscntMax, WaitCounters.dscntMax,
    WaitCounters.kmcntMax, WaitCounters.tensorcntMax, WaitCounters.asynccntMax,
    WaitCounters.samplecntMax, WaitCounters.bvhcntMax] at h
  simp [WaitTarget.satisfied, BitVec.le_def]
  omega
#print axioms {name}
"""
    if pair[0] == "bvh_wait":
        return f"""
theorem {name} (c : RjIsa.WaitCounters) (h : c.Valid) (hz : c.bvhcnt = 0) :
    RjIsa.WaitTarget.satisfied {{ bvhcnt := 0 }} c = true := by
  simp only [RjIsa.WaitTarget.satisfied, Bool.and_eq_true, decide_eq_true_eq]
  obtain ⟨a, b, d, e, f, g, i, j, k, _⟩ := h
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨a, b⟩, d⟩, e⟩, f⟩, g⟩, i⟩, j⟩, k⟩, by simp [hz]⟩
#print axioms {name}
"""
    if pair[0] == "cfs_policy":
        _, field, scope, hint, actual = pair
        return f"""
theorem {name} :
    ({actual} : Nat) = ({field} <<< 7) ||| ({scope} <<< 3) ||| {hint} := by decide
#print axioms {name}
"""
    if pair[0] == "add_co":
        _, gfx, bits = pair
        return f"""
theorem {name} :
    RjIsa.Encoding.addCoU32Width {gfx} {bits} = true := by decide
#print axioms {name}
"""
    if pair[0] == "fp64_signs":
        _, old, new = pair
        return f"""
theorem {name} :
    {capture}(let expected := (List.range 64).map fun i => (i, if i % 2 = 1 then 0x80000000 else 0)
     {list(old)} = expected ∧ {list(new)} = expected) := by{intro}
  decide +kernel
#print axioms {name}
"""
    if pair[0] == "wmma_scale":
        _, forms, old, new = pair

        def source(value):
            literal, word = value
            return f"({str(literal).lower()}, {word})"

        def form(value):
            return "none" if value is None else f"some {source(value)}"

        def operand(scale):
            if scale is None:
                return "none"
            reg, value = scale
            return f"some ({reg}, {source(value)})"

        expected = ", ".join(f"({form(a)}, {form(b)})" for a, b in forms)

        def allocations(ops):
            return "[" + ", ".join(
                f"({d}, {x}, {y}, {operand(a)}, {operand(b)})" for d, x, y, a, b in ops
            ) + "]"

        return f"""
theorem {name} :
    {capture}(let Scale := Bool × Nat
     let expected : List (Option Scale × Option Scale) := [{expected}]
     let Group := Nat × Nat
     let valid := fun (ops : List (Group × Group × Group × Option (Nat × Scale) × Option (Nat × Scale))) =>
       (ops.map fun (_, _, _, a, b) => (a.map Prod.snd, b.map Prod.snd)).Perm expected ∧
       (ops.all fun (d, x, y, a, b) =>
         RjIsa.Encoding.wmmaScaleF8 512 d x y (a.map Prod.fst) (b.map Prod.fst)) = true
     valid {allocations(old)} ∧ valid {allocations(new)}) := by{intro}
  decide
#print axioms {name}
"""
    if pair[0] == "lo256":
        _, low, wide = pair
        return f"""
theorem {name} (initial : Nat → BitVec 32) :
    let starts : List Nat := {list(wide)}
    let limit := RjIsa.Arch.gfx1250.maxVgprs
    let copy := fun (regs : Nat → BitVec 32) (dst src r : Nat) =>
      if dst ≤ r ∧ r < dst + 32 then regs (src + (r - dst)) else regs r
    let saved := copy initial {wide[0]} 0
    let added := fun r => if r = {low} then saved 32 + saved 33 else saved r
    let final := starts.tail.foldl (fun regs dst => copy regs dst {wide[0]}) added
    ({low} < limit ∧
     (∀ v ∈ starts, RjIsa.Encoding.vgprGroup 512 v 32 = true ∧ ({low} < v ∨ v + 32 ≤ {low})) ∧
     starts.Pairwise (fun a b => a + 32 ≤ b ∨ b + 32 ≤ a) ∧
     (starts.any (limit ≤ ·)) = true) ∧
    final {low} = initial 32 + initial 33 ∧
    ∀ v ∈ starts, (List.range 32).map (fun i => final (v + i)) =
      (List.range 32).map initial := by
  refine ⟨by decide, ?_⟩
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const, and_true]
  repeat' first | rfl | constructor
#print axioms {name}
"""
    if pair[0] == "loop_align":
        _, requested, power, limit = pair
        policy = (
            f"start % {requested} = 0" if requested else "padding ≤ 4"
        )
        return f"""
theorem {name} : ∀ word : Fin 32,
    let pc := 4 * word.val
    let alignment := 2 ^ {power}
    let gap := (alignment - pc % alignment) % alignment
    let padding := if gap ≤ {limit} then gap else 0
    let start := pc + padding
    {policy} ∧ start % 32 + 8 ≤ 32 := by decide +kernel
#print axioms {name}
"""
    if pair[0] == "shuffle":
        _, wave, lhs, rhs = pair
        return f"""
theorem {name} : ∀ lane : Fin {wave},
    let i := lane.val
    {lhs} = {rhs} := by decide +kernel
#print axioms {name}
"""
    if pair[0] == "bfe_width":
        _, data, ref, old, new = pair
        return f"""
theorem {name} :
    let s2 : BitVec 32 := {hex(data)}
    let s3 : BitVec 32 := 32
    {ref} = 0 ∧ {old} = {new} ∧ {new} ≠ {ref} := by decide +kernel
#print axioms {name}
"""
    if pair[0] == "bf8_constant":
        _, width, sat, actual, expected = pair
        relation = "=" if actual == expected else "≠"
        ref = f"(Narrow.narrowFp8 true .nearestEven 0x7f800000 {sat} .ocp).setWidth 8"
        if width == 16:
            ref = f"(Narrow.narrowFp8 true .nearestEven 0xff800000 {sat} .ocp).setWidth 8 ++ {ref}"
        return f"""
theorem {name} : ({hex(actual)} : BitVec {width}) {relation} ({ref}) ∧
    ({ref}) = ({hex(expected)} : BitVec {width}) := by decide +kernel
#print axioms {name}
"""
    if pair[0] == "mixed_ovfl":
        _, requested, actual = pair
        return f"""
theorem {name} :
    ({requested} : List (BitVec 1)) = [1, 1] ∧
    {actual} = [0, 1] ∧ ({requested} : List (BitVec 1)) ≠ {actual} := by decide +kernel
#print axioms {name}
"""
    if pair[0] == "bf8_snan":
        # Instantiate the low return byte of the same pack, including MODE.
        _, width, low = pair
        witness = "0x7c01" if width == 16 else "0x7f800001"
        regs = sorted(set(re.findall(rf"\b{REG}\b", low)) - {"v0"})
        zeros = "".join(f"    let {reg} : BitVec 32 := 0\n" for reg in regs)
        return f"""
theorem {name} :
    let v0 : BitVec 32 := {witness}
    let mode : BitVec 32 := 0
{zeros}    let byte := {low}.setWidth 8
    Format.f{width}.classify (v0.setWidth {width}) = .signalingNaN ∧
    byte = 0x7f ∧ Format.bf8E5M2.classify byte = .quietNaN := by decide +kernel
#print axioms {name}
"""
    if pair[0] == "fp8_zero":
        _, width, fmt, code, nan = pair
        bf8 = str(fmt == "bf8").lower()
        neg = hex(1 << (width - 1))
        return f"""
private def {name}Select (x other : BitVec {width}) : BitVec 8 :=
  let sign := (x >>> {width-8}) &&& 0x80
  let finite := if Format.f{width}.isZero x then sign else other
  let selected := if Format.f{width}.isInf x then sign ||| {hex(code)} else finite
  (if Format.f{width}.isNaN x then {hex(nan)} else selected).setWidth 8

theorem {name} (other : BitVec {width}) :
    {name}Select 0 other = convert8 {bf8} true 0 ∧
    {name}Select {neg} other = convert8 {bf8} true 0x80000000 := by
  have pos : {name}Select 0 other = 0 := rfl
  have neg : {name}Select {neg} other = 0x80 := rfl
  rw [pos, neg]
  decide +kernel
#print axioms {name}
"""
    if pair[0] == "fp8_nan":
        _, width, fmt, nan, category, matches = pair
        target = "bf8E5M2" if fmt == "bf8" else "fp8E4M3"
        witness = {
            (16, "quiet"): "0x7e00",
            (32, "quiet"): "0x7fc00000",
            (16, "signaling"): "0x7c01",
            (32, "signaling"): "0x7f800001",
        }[width, category]
        relation = "=" if matches else "≠"
        return f"""
theorem {name} :
    Format.f{width}.classify {witness} = .{category}NaN ∧
    ∀ x other : BitVec {width}, Format.f{width}.classify x = .{category}NaN →
      Format.{target}.classify
        ((if Format.f{width}.isNaN x then {hex(nan)} else other).setWidth 8) {relation} .{category}NaN := by
  refine ⟨by decide +kernel, ?_⟩
  intro x other h
  have hn : Format.f{width}.isNaN x = true := by
    unfold Format.classify at h
    grind
  rw [ite_eq_left hn]
  decide +kernel
#print axioms {name}
"""
    if pair[0] == "infinity":
        _, width, fmt, code, nan, limit = pair
        bf8 = str(fmt == "bf8").lower()
        pos, neg = ("0x7c00", "0xfc00") if width == 16 else ("0x7f800000", "0xff800000")
        relation = "=" if code == limit else "≠"
        return f"""
private def {name}Select (x other : BitVec {width}) : BitVec 8 :=
  let sign := (x >>> {width-8}) &&& 0x80
  let selected := if Format.f{width}.isInf x then sign ||| {hex(code)} else other
  (if Format.f{width}.isNaN x then {hex(nan)} else selected).setWidth 8

theorem {name} (other : BitVec {width}) :
    {name}Select {pos} other {relation} (Narrow.narrowFp8 {bf8} .nearestEven 0x7f800000 true .ocp).setWidth 8 ∧
    {name}Select {neg} other {relation} (Narrow.narrowFp8 {bf8} .nearestEven 0xff800000 true .ocp).setWidth 8 := by
  have pos : {name}Select {pos} other = {hex(code)} := rfl
  have neg : {name}Select {neg} other = {hex(code | 128)} := rfl
  have refPos : (Narrow.narrowFp8 {bf8} .nearestEven 0x7f800000 true .ocp).setWidth 8 = {hex(limit)} := by decide +kernel
  have refNeg : (Narrow.narrowFp8 {bf8} .nearestEven 0xff800000 true .ocp).setWidth 8 = {hex(limit | 128)} := by decide +kernel
  rw [pos, neg, refPos, refNeg]
  decide +kernel
#print axioms {name}
"""
    if pair[0] == "field_domain":
        _, bits, offset, width, folded = pair
        relation = "≤" if folded + width <= bits else ">"
        return f"""
theorem {name} :
    ¬ (0 < {width} ∧ {offset} + {width} ≤ {bits}) ∧
    {offset} % {bits} = {folded} ∧
    {folded} + {width} {relation} {bits} := by decide
#print axioms {name}
"""
    if pair[0] == "vmem_wait":
        _, reads, defs, mov, consumers, prior, post = pair
        return f"""
theorem {name} :
    exactVmemWait {list(reads)} {list(defs)} {mov} {list(consumers)}
      [{", ".join(prior)}] [{", ".join(post)}] = true := by decide
#print axioms {name}
"""
    if pair[0] == "loop_wait":
        _, before, after, entry, backedge, uses = pair
        return f"""
theorem {name} :
    ({before} : Nat × Nat × Nat) = {after} ∧
    explicitWait {lean_events(entry)} {after[0]} {list(uses)} = true ∧
    explicitWait {lean_events(backedge)} {after[1]} {list(uses)} = true := by decide
#print axioms {name}
"""
    if pair[0] == "explicit_wait":
        _, before, after, events, uses = pair
        return f"""
theorem {name} :
    ({before} : Nat × Nat) = {after} ∧
    explicitWait {lean_events(events)} {after[1]} {list(uses)} = true := by decide
#print axioms {name}
"""
    if pair[0] in ("ordered", "scale_order"):
        windows = ",\n      ".join(
            f"⟨{lean_events(events)}, {end}, {threshold}, {list(uses)}, {list(defs)}⟩"
            for events, end, threshold, uses, defs in pair[1]
        )
        result = "xs.all (·.safe false) = true"
        if pair[0] == "scale_order":
            result = "xs.all (·.safe false) = false ∧ xs.all (·.safe true) = true"
        return f"""
theorem {name} :
    let xs : List Access := [{windows}]
    {result} := by decide
#print axioms {name}
"""
    if pair[0] == "wait":
        _, expert, reads, writes, use, define, observed = pair
        return f"""
theorem {name} :
    exactAsmWait {str(expert).lower()} {list(reads)} {list(writes)} {list(use)} {list(define)}
      {str(observed).lower()} = true := by decide
#print axioms {name}
"""
    if pair[0] == "clause":
        _, src, dst, bundles, limit = pair
        goals = [f"([{', '.join(src)}] : List (Option Nat)) = [{', '.join(dst)}]"]
        goals.extend(
            f"({imm} + 1 = {size} ∧ {size} ≤ {limit})" for imm, size in bundles
        )
        statement = " ∧\n    ".join(goals)
        return (
            f"\ntheorem {name} :\n    {statement} := by decide\n#print axioms {name}\n"
        )
    width, lhs, rhs, *assumptions = pair
    if isinstance(lhs, str):
        lhs, rhs = (lhs,), (rhs,)
    require(len(lhs) == len(rhs) and lhs, "mismatched result words")
    binder_width = 32 if width == 16 and ".setWidth 16)" in lhs[0] else width
    vs = sorted(set(re.findall(rf"\b{REG}\b", " ".join(lhs + rhs))))
    binder = f"({' '.join(vs)} : BitVec {binder_width})" if vs else ""
    if assumptions == ["wave"]:
        binder += " (lanes : List Bool)"
        if len(lhs) > 1:
            binder += " (lane : Nat)"
    elif assumptions and assumptions[0] == "mir" and len(assumptions) > 1:
        binder += f" (_inRange : v1.toNat + {assumptions[1]} ≤ {width})"
    if width == "List (BitVec 1)" and vs:
        binder = f"({' '.join(vs)} : BitVec 32)"
    if width == "Exact":
        binder = f"({' '.join(vs)} : Exact)"
    elif width == "Nat":
        binder = "(s4 : BitVec 32)" + "".join(
            f" (nuw{i} : {h})" for i, h in enumerate(assumptions[0])
        )
    for fn, signature in (
        ("clampF", "BitVec 32 → BitVec 32"),
        ("mulF", "BitVec 32 → BitVec 32 → BitVec 32"),
        ("addF", "BitVec 32 → BitVec 32 → BitVec 32"),
        ("cvtByte", "BitVec 8 → BitVec 32"),
        ("pkMaxf", "BitVec 32 → BitVec 32 → BitVec 32"),
        ("pkMaxi", "BitVec 32 → BitVec 32 → BitVec 32"),
    ):
        if fn in " ".join(lhs + rhs):
            binder += f" ({fn} : {signature})"
    ty = width if isinstance(width, str) else f"BitVec {width}"
    goals = [f"({a} : {ty}) = {b}" for a, b in zip(lhs, rhs)]
    proofs = [word_proof(width, a, b, assumptions == ["mir"]) for a, b in zip(lhs, rhs)]
    if assumptions == ["scalar_bit_select"]:
        proofs = ["  simp (disch := decide) only [selectScalarBit] <;> rfl"]
    if assumptions == ["bit_select"]:
        proofs = ["  simp (disch := decide) only [selectBit] <;> rfl"] * len(goals)
    if assumptions in (["group_size"], ["uniform"], ["partial"]):
        ids = "gid count" if assumptions == ["group_size"] else "gid count grid"
        binder = f"({ids} : BitVec 32) (full rem : BitVec 16)"
        if assumptions != ["partial"]:
            binder += " (active : gid.toNat < count.toNat) (positive : 0 < full.toNat)"
        if assumptions == ["partial"]:
            binder += " (_defined : 0 < (if gid.toNat < count.toNat then full else rem).toNat)"
            proofs = ["  split <;> rfl"]
        elif assumptions == ["uniform"]:
            binder += " (layout : grid.toNat = count.toNat * full.toNat)"
            proofs = [
                """  apply BitVec.toNat_inj.mp
  rw [ite_eq_left active, BitVec.toNat_udiv, BitVec.toNat_setWidth,
      Nat.mod_eq_of_lt (by omega), layout, Nat.mul_div_cancel _ positive]"""
            ]
        elif assumptions == ["group_size"]:
            binder += " (limit : full.toNat ≤ 1024)"
            goals.append("1 ≤ full.toNat ∧ full.toNat < 1025")
            proofs = ["  rw [ite_eq_left active]", "  omega"]
    if assumptions and assumptions[0] == "fptoint":
        signed = assumptions[1]

        def in_range(n):
            limit = 1 << (n - 1 if signed else n)
            return f"({-limit if signed else 0} ≤ toIntRtz x ∧ toIntRtz x < {limit})"

        binder = "(v0 : BitVec 32) (x : Exact)"
        if width != 1:
            binder += " (high : BitVec 16)"
        binder += f"""
    (_finite : Format.f16.decode (v0.setWidth 16) = .finite x)
    (defined : {in_range(width)})"""
        goals.insert(0, in_range(16))
        trim = (
            ""
            if width == 1
            else f"""  rw [← BitVec.setWidth_setWidth_of_le _ (show {width} ≤ 16 by decide),
    BitVec.setWidth_append_eq_right]
"""
        )
        proofs = [
            "  omega",
            trim
            + """  apply BitVec.toNat_inj.mp
  simp [BitVec.toNat_ofInt]
  all_goals omega""",
        ]
    if assumptions and assumptions[0] == "inttofp":
        binder = "(v0 : BitVec 32)"
        step = (
            """  have h (y : BitVec 8) : (y.signExtend 32).setWidth 16 = y.signExtend 16 := by
    ext i hi
    simp [BitVec.getElem_signExtend, BitVec.msb_eq_getLsbD_last, show i < 32 by omega]
  rw [h, BitVec.toInt_signExtend_of_le (by decide)]"""
            if assumptions[1]
            else """  rw [BitVec.toNat_and, show (255#16).toNat = 2^8 - 1 by rfl, Nat.and_two_pow_sub_one_eq_mod]
  simp"""
        )
        proofs = ["  apply congrArg toHalf\n" + step]
    if assumptions == ["fp8"]:
        binder += " (mode : BitVec 32)"
        goals.append("modeFp16Ovfl (write (write mode (field 23 1) 1) (field 23 1) 0) = false")
        proofs.append("""  simp [modeFp16Ovfl, write, field, RjIsa.Hwreg.insertField,
    RjIsa.Hwreg.decode]""")
    if assumptions == ["round"]:
        binder = "(v0 : BitVec 32)"
        proofs = [
            """  simp [round_bits, modeFp16Ovfl, write, field, RjIsa.Hwreg.insertField,
    RjIsa.Hwreg.decode, BitVec.and_or_distrib_right, BitVec.and_assoc]"""
            for _ in goals
        ]
    if assumptions == ["minmax"]:
        for i, (goal, result) in enumerate(zip(lhs, rhs)):
            prefix = "  "
            if result.startswith("(MinMax.lane "):
                op, signed, _, operands = result[len("(MinMax.lane ") : -1].split(
                    " ", 3
                )
                prefix += f"rcases select3 {op} {signed} {operands} (by simp) with h | h | h <;> rw [h] <;>\n    "
            if goal.endswith(" &&& 255)"):
                proofs[i] = prefix + "simp [BitVec.and_assoc]"
            else:
                proofs[i] = (
                    prefix
                    + """ext i hi <;>
    simp [BitVec.getElem_signExtend, BitVec.getLsbD_signExtend, BitVec.msb_eq_getLsbD_last] <;> grind"""
                )
    if assumptions == ["lds_base"]:
        proofs[0] = "  first | rfl | simp only [BitVec.and_comm]"
        proofs[1] = """  apply ldsBase
  all_goals intro h
  all_goals try contradiction
  all_goals rw [BitVec.toNat_and]
  all_goals exact Nat.lt_of_le_of_lt Nat.and_le_left (by decide)"""
    statement = " ∧\n    ".join(goals)
    proof = (
        proofs[0]
        if len(proofs) == 1
        else "  refine ⟨"
        + ", ".join(["?_"] * len(proofs))
        + "⟩\n"
        + "\n".join("  · " + p.strip().replace("\n", "\n  ") for p in proofs)
    )
    return f"\ntheorem {name} {binder} :\n    {capture}{statement} := by{intro}\n{proof}\n#print axioms {name}\n"


def word_proof(width, lhs, rhs, mir=False):
    if rhs.startswith("ovflReads "):
        return """  simp [ovflReads, modeFp16Ovfl, write, field, RjIsa.Hwreg.insertField,
    RjIsa.Hwreg.decode]"""
    if lhs == rhs:
        return "  rfl"
    # Fold the two LDS offsets without bit-blasting the address.
    if re.fullmatch(r"\(v0 \+ \d+\) \+ \d+", lhs):
        return "  simp only [BitVec.add_assoc] <;> rfl"
    if "convert8 " in lhs:
        return """  simp only [setOverflow, maskFp8Pair]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight,
    BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_allOnes, BitVec.getLsbD_append]
  all_goals grind"""
    if "clampF " in lhs:
        return """  rw [BitVec.and_one_eq_setWidth_ofBool_getLsbD]
  cases v2.getLsbD 0 <;> rfl"""
    if rhs.startswith("truthTable ") and rhs.endswith(" v0 0 0x40"):
        return """  ext i hi
  have mask : (4294967295#32)[i] = true := BitVec.getElem_allOnes i hi
  simp [truthTable, truthTableWords, tableWords, mask]
  all_goals grind"""
    if "truthTable " in rhs and " 0x36)" in rhs:
        return "  simp only [table36, table6c, BitVec.or_comm]"
    if width == 16 and "truthTable " in lhs:
        return """  ext i hi
  have h : i < 32 := by omega
  have mask : (65535#16)[i] = true := BitVec.getElem_allOnes i hi
  simp [BitVec.getElem_setWidth, h, truthTable, truthTableWords, tableWords, mask]
  all_goals grind"""
    if lhs.startswith("waveAdd "):
        return "  exact waveSub _ _"
    if mir:
        hints = []
        for n, bits in sorted(set(re.findall(r"(\d+)#(\d+)", lhs + rhs))):
            length = int(n).bit_length()
            if int(n) == (1 << length) - 1:
                hints.append(
                    f"show {n}#{bits} = (BitVec.allOnes {length}).setWidth {bits} by rfl"
                )
        hints.extend(
            [
                "BitVec.getLsbD_setWidth",
                "BitVec.getLsbD_allOnes",
                "BitVec.getLsbD_and",
                "BitVec.getLsbD_ushiftRight",
            ]
        )
        return f"""  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [{", ".join(hints)}]
  all_goals grind"""
    if "bfeU " in lhs and " 0x2e0000).1" in lhs:
        return """  have low (hi lo : BitVec 32) :
      (bfeU (hi ++ lo) 0x2e0000).1 = (hi &&& 0x3fff) ++ lo := by
    simp [bfeU, withScc, RjArith.Scalar.extract]
    rw [show 0x3fffffffffff#64 = 0x3fff#32 ++ BitVec.allOnes 32 by rfl]
    rw [BitVec.and_append, BitVec.and_allOnes]
  simp only [low, BitVec.extractLsb'_append_eq_left, BitVec.setWidth_append_eq_right]"""
    if "bfeU " in lhs and "0x1f0000" in lhs and "0x7fffffff" in rhs:
        return """  have low (x : BitVec 32) : (bfeU x 0x1f0000).1 = x &&& 0x7fffffff := by
    simp [bfeU, withScc, RjArith.Scalar.extract]
  rw [low]"""
    if "ttmp" in lhs + rhs and (".setWidth 16" in lhs + rhs):
        return """  have mask (x : BitVec 16) : x.setWidth 32 &&& 65535#32 = x.setWidth 32 := by
    apply BitVec.toNat_inj.mp
    rw [BitVec.toNat_and, show (65535#32).toNat = 2^16-1 by rfl,
      Nat.and_two_pow_sub_one_eq_mod, BitVec.toNat_setWidth]
    have := x.isLt
    omega
  have zero (x : BitVec 16) : 0#16 ++ x = x.setWidth 32 := by
    apply BitVec.toNat_inj.mp
    simp
    all_goals omega
  simp only [mask, zero]"""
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
    if rhs.startswith("(andB v0 (xorB (activeMask "):
        return """  simp only [activeMask_eq, andB, xorB, withScc]
  ext i hi
  simp
  cases v0[i] <;> simp"""
    if rhs == "activeMask v0 v1":
        return "  simp only [save_activeMask, and_activeMask]"
    if lhs.startswith("(andSaveexec "):
        return "  rfl"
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
    if lhs.startswith("(factor24 "):
        return "  exact mulhiSpec _ _ _"
    if "integerMulLane" in lhs:
        if ".logicalRight" in lhs and "integerMulLane 24 true false false" in lhs:
            return """  simp only [integerMulLane, ite_true, Bool.false_eq_true, ite_false,
    ← factorSigned, factor24, BitVec.setWidth_or]
  rfl"""
        if " false false " in lhs:
            return "  simp only [integerMulLane, BitVec.mul_comm, BitVec.and_comm, BitVec.or_comm]"
        if "<<< 16" in lhs and "&&& 0x2)" in lhs:
            if "shiftLane32" in rhs:
                return "  rw [BitVec.and_comm 2]; rfl"
            return "  exact squareHigh _"
        if lhs == "(integerMulLane 24 false true false v0 0xff)":
            return "  exact unsignedSmall _"
        signed = "integerMulLane 24 true" in lhs
        if len(vs) == 1 and "&&& 0x1)" in lhs:
            lemma = "signedSmall" if signed else "unsignedSmall"
            if "integerMulLane" in rhs:
                return f"""  rw [{lemma}]
  change (0#32) = _
  symm
  refine Eq.trans ?_ ({lemma} v0)
  simp only [integerMulLane, BitVec.and_comm, BitVec.mul_comm]"""
            return f"  rw [{lemma}]; rfl"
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
    proof = """  try simp only [bitfieldLane, shiftLane32, shiftLane64, ashr, lshr, lshl, shiftCount, bitset1, sextI32I16, signExtendWord, minI32, bfeI, bfeU, withScc, RjArith.Scalar.extract,
    truthTable, truthTableWords, tableWords, Vector.getElem_ofFn]
  all_goals try simp [BitVec.and_or_distrib_right, BitVec.ushiftRight_or_distrib]
  all_goals first | ac_rfl | bv_decide"""
    proof = """  first
  | rfl
  | solve | simp only [minExt, width8, width13, width4, scalar15, vector15,
      sbfeMask, signedHigh, unsignedHigh]
  | solve | simp only [andB, orB, xorB, xnorB, nandB, norB, notB, withScc,
      BitVec.setWidth_and, BitVec.setWidth_or, BitVec.setWidth_xor,
      BitVec.setWidth_not (show 32 ≤ 64 by decide), BitVec.setWidth_append_eq_right,
      BitVec.extractLsb'_and, BitVec.extractLsb'_or, BitVec.extractLsb'_xor,
      highNot, BitVec.extractLsb'_append_eq_left, BitVec.or_zero,
      show (0xffffffff : BitVec 32) = BitVec.allOnes 32 by rfl,
      BitVec.xor_allOnes, ← BitVec.not_xor_left, ← BitVec.not_xor_right,
      BitVec.not_not] <;> ac_rfl
  | solve | simp [bitfieldLane,BitVec.and_assoc]
  | """ + proof.strip().replace("\n", "\n  ")
    if ("truthTable " in lhs + rhs or ".insert " in lhs + rhs) and 0 < len(vs) <= 4:
        fallback = proof.strip().replace("\n", "\n  ")
        # Generalize data constants only. The BITOP3 table is an 8-bit operand.
        constants = sorted(
            set(re.findall(r"0x[0-9a-f]+", lhs + rhs)) - {"0x0", "0xffffffff"}
        )
        generalize = ""
        if width == 32:
            for c in constants:
                if (
                    re.search(
                        rf"{c}(?![0-9a-f])",
                        re.sub(r" 0x[0-9a-f]+\)", ")", lhs + " " + rhs),
                    )
                    and len(vs) < 4
                ):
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
    goals = {name: pair for pair, name in proofs.items()}

    prelude = IMPORTS + LEMMAS
    kinds = {pair[0] for pair in goals.values()}
    mir_votes = kinds & {"vote_sgpr", "vote_scc", "vote_vcc"}
    asm_votes = kinds & {
        "wqm_vote", "wqm_branch", "wqm_both", "wqm_kill", "wqm_phi_kill", "wqm_atomic", "wqm_constant", "wqm_scan",
    }
    if mir_votes or asm_votes:
        prelude += VOTE_LANES
    if asm_votes or "vote_vcc" in kinds:
        prelude += VOTE_COMPARE
    if kinds & {"wqm_constant", "wqm_scan"}:
        prelude += ATOMIC_LEMMAS
    if asm_votes:
        prelude += VOTE_LEMMAS
    if any(pair[-1] in ("bit_select", "scalar_bit_select") for pair in goals.values()):
        prelude += BIT_SELECT_LEMMAS
    if any(pair[0] == "fdot2" for pair in goals.values()):
        prelude += DOT_LEMMAS

    def write_batch():
        source.write_text(
            prelude + "".join(theorem(n, p) for n, p in goals.items())
        )

    write_batch()
    if not goals:
        return {}
    model = prepare_model(out)
    passed = check(model, source, out / "proofs.log")
    if passed is None:
        # A scale diagnostic proves both that the ordinary bound fails and
        # that the stronger one suffices. Keep that distinction on replay.
        retry = False
        for name, pair in goals.items():
            if pair[0] != "ordered" or not any(
                threshold >= 2 and any(op == "wmmaScale" for op, _, _ in events[:end])
                for events, end, threshold, _, _ in pair[1]
            ):
                continue
            diagnostic = out / f"{name}_conditional.lean"
            alternate = ("scale_order", pair[1])
            diagnostic.write_text(IMPORTS + LEMMAS + theorem(name, alternate))
            result = check(model, diagnostic, out / f"{name}_conditional.log")
            if result and result.get(name) == "PROVED":
                goals[name] = alternate
                retry = True
        if retry:
            write_batch()
            passed = check(model, source, out / "proofs.log")
    if passed is None:
        # Isolate failures so one unproved goal cannot hide the others.
        print("Lean errors, see", out / "proofs.log")
        passed = {}
        for name, pair in goals.items():
            single = out / f"{name}.lean"
            single.write_text(prelude + theorem(name, pair))
            passed.update(check(model, single, out / f"{name}.log") or {})
    for name, pair in goals.items():
        if (
            pair[0] in ("scale_order", "field_domain", "bf8_snan")
            and passed.get(name) == "PROVED"
        ):
            # A diagnostic theorem does not prove the original property.
            passed[name] = "UNKNOWN"
        mismatch = pair[0] in ("bfe_width", "mixed_ovfl") or (
            pair[0] in ("infinity", "bf8_constant") and pair[3] != pair[-1]
        )
        if pair[0] == "fp8_nan":
            mismatch = not pair[-1]
        if mismatch and passed.get(name) == "PROVED":
            passed[name] = "MISMATCH"
    return passed


def check_toolchain(model):
    require(
        (model / "lean-toolchain").read_text().strip() == TOOLCHAIN,
        "unexpected ISA toolchain",
    )
    commit = subprocess.check_output(["lean", "--githash"], cwd=model, text=True)
    require(commit.strip() == LEAN_COMMIT, "unexpected Lean compiler")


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
            "https://github.com/lialan/lean-rj-isa.git",
            ISA,
        ],
        cwd=model,
        check=True,
    )
    subprocess.run(["git", "checkout", "-q", "--detach", ISA], cwd=model, check=True)
    check_toolchain(model)
    packages = json.loads((model / "lake-manifest.json").read_text())["packages"]
    require(
        [p["rev"] for p in packages if p["name"].strip("«»") == "lean-rj-arith"]
        == [MODEL],
        "unexpected arithmetic dependency in the ISA manifest",
    )
    # The standalone verifier also runs from stdin without GitHub SSH access.
    env = os.environ.copy()
    index = int(env.get("GIT_CONFIG_COUNT", 0))
    env["GIT_CONFIG_COUNT"] = str(index + 1)
    env[f"GIT_CONFIG_KEY_{index}"] = "url.https://github.com/.insteadOf"
    env[f"GIT_CONFIG_VALUE_{index}"] = "git@github.com:"
    subprocess.run(["lake", "build", *modules], cwd=model, env=env, check=True)
    arith = model / ".lake" / "packages" / "lean-rj-arith"
    require(
        (arith / "lean-toolchain").read_text().strip() == TOOLCHAIN
        and subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=arith, text=True).strip()
        == MODEL,
        "unexpected arithmetic checkout or toolchain",
    )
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


def atomic_cases(text):
    # Accept the single elected update and, when present, its broadcast
    # and exclusive-prefix adjustment. Validate the full checked use chain.
    runs = re.findall(r"^; RUN: (.*)$", text, re.M)
    require(
        len(runs) == 1
        and re.fullmatch(
            r"opt -S -mtriple=[\w.-]+ -passes=amdgpu-atomic-optimizer %s \| FileCheck %s",
            runs[0],
        ),
        "unsupported atomic RUN",
    )
    blocks = re.findall(r"^define [^\n]+\n.*?^}", text, re.M | re.S)
    require(
        blocks
        and len(blocks)
        == len(re.findall(r"^define\s", text, re.M))
        == text.count("CHECK-LABEL:"),
        "unmatched atomic function",
    )
    line = text[: text.index("; RUN:")].count("\n") + 1
    for block in blocks:
        ir = [
            row.strip()
            for row in block.splitlines()
            if row.strip() and not row.startswith(";")
        ]
        m = re.fullmatch(
            r"define amdgpu_kernel void @(\w+)\(ptr addrspace\(([13])\) %ptr(, ptr addrspace\(1\) %out)?\) \{",
            ir[0],
        )
        require(m, "unsupported atomic signature")
        name, space, out = m.groups()
        try:
            op = re.fullmatch(
                r"%old = atomicrmw add ptr addrspace\("
                + space
                + r'\) %ptr, i(32|64) -1 syncscope\("agent"\) monotonic',
                ir[1],
            )
            require(op, "expected atomic add -1")
            bits = int(op[1])
            store = ["store i32 %old, ptr addrspace(1) %out"] if out else []
            require(
                (not out or bits == 32) and ir[2:] == store + ["ret void", "}"],
                "untracked atomic result",
            )
            checks = [
                " ".join(row.split())
                for row in block.splitlines()
                if row.startswith(";") and row.strip() != ";"
            ]
            pointer = f"ptr addrspace({space}) [[PTR:%.*]]"
            if out:
                pointer += ", ptr addrspace(1) [[OUT:%.*]]"
            expected = [
                f"; CHECK-LABEL: define amdgpu_kernel void @{name}(",
                "; CHECK-SAME: " + pointer + ") {",
                "; CHECK-NEXT: [[TMP1:%.*]] = call i32 @llvm.amdgcn.ballot.i32(i1 true)",
                "; CHECK-NEXT: [[TMP2:%.*]] = call i32 @llvm.amdgcn.mbcnt.lo(i32 [[TMP1]], i32 0)",
                f"; CHECK-NEXT: [[TMP3:%.*]] = call i{bits} @llvm.amdgcn.wave.reduce.add.i{bits}(i{bits} 1, i32 1)",
                "; CHECK-NEXT: [[TMP4:%.*]] = icmp eq i32 [[TMP2]], 0",
                "; CHECK-NEXT: br i1 [[TMP4]], label %[[BB5:.*]], label %[[BB7:.*]]",
                "; CHECK: [[BB5]]:",
                f'; CHECK-NEXT: [[TMP6:%.*]] = atomicrmw sub ptr addrspace({space}) [[PTR]], i{bits} [[TMP3]] syncscope("agent") monotonic, align {bits//8}',
                "; CHECK-NEXT: br label %[[BB7]]",
                "; CHECK: [[BB7]]:",
            ]
            masks = ["lanes"]
            if out:
                expected.extend(
                    [
                        "; CHECK-NEXT: [[TMP8:%.*]] = phi i32 [ poison, [[TMP0:%.*]] ], [ [[TMP6]], %[[BB5]] ]",
                        "; CHECK-NEXT: [[TMP9:%.*]] = call i32 @llvm.amdgcn.readfirstlane.i32(i32 [[TMP8]])",
                        "; CHECK-NEXT: [[TMP10:%.*]] = sub i32 [[TMP9]], [[TMP2]]",
                        "; CHECK-NEXT: store i32 [[TMP10]], ptr addrspace(1) [[OUT]], align 4",
                    ]
                )
                masks.append("(lanes.take lane)")
            require(
                checks == expected + ["; CHECK-NEXT: ret void"],
                "unmatched wave reduction, election or return",
            )
            lhs = tuple(f"waveAdd v0 {mask}" for mask in masks)
            rhs = tuple(
                f"v0 - BitVec.ofNat {bits} ({mask}.count true)" for mask in masks
            )
        except ValueError as e:
            yield name, line, "wave", None, str(e)
        else:
            yield name, line, "wave", (
                ir,
                checks,
                "serialized update and active prefixes",
                (bits, lhs, rhs, "wave"),
            ), ""


def dag_mulhi(ir, body, prefixes):
    # The debug dump does not bind operands. Compare the two operations on
    # the same pair of inputs, only for a direct call followed by a return.
    m = re.fullmatch(
        r"define i32 @[^ (]+\(i32 (%[\w.]+), i32 (%[\w.]+)\) \{ "
        r"(%[\w.]+) = call i32 @llvm\.amdgcn\.mulhi\.([iu])24\(i32 \1, i32 \2\) "
        r"ret i32 \3 \}",
        " ".join(ir),
    )
    require(m and len(set(m.groups()[:3])) == 3, "expected plain mulhi operands")
    flavor = m[4]
    expected = [
        "; CHECK: replacing: {{.*}} = llvm.amdgcn.mulhi." + flavor + "24",
        "; CHECK-NEXT: with: {{.*}} = AMDGPUISD::MULHI_" + flavor.upper() + "24",
    ]
    require(
        prefixes == {"CHECK"}
        and [s.strip() for s in body.splitlines() if "CHECK" in s] == expected,
        "unmatched legalization records",
    )
    sign = "true" if flavor == "i" else "false"
    lhs = f"(factor24 {sign} v0 * factor24 {sign} v1).extractLsb' 32 32"
    return (
        ir,
        expected,
        "mulhi",
        (32, lhs, f"integerMulLane 24 {sign} true false v0 v1"),
    )


def mulhi_address(ir, lines):
    tail = re.fullmatch(
        r"(%[\w.]+) = inttoptr i32 (%[\w.]+) to ptr addrspace\(3\) "
        r"(%[\w.]+) = load i32, ptr addrspace\(3\) \1 ret i32 \3 \}",
        " ".join(ir[-4:]),
    )
    require(tail and ir[0].startswith("define i32 "), "expected one LDS read")
    bank, (addr,) = ir_result(ir[:-4] + [f"ret i32 {tail[2]}", "}"])
    ops = arithmetic(lines)
    read = re.fullmatch(r"ds_read_b32 v0, (v\d+) offset:(\d+)", ops[-1] if ops else "")
    require(
        bank == "v"
        and read
        and int(read[2]) < 65536
        and ops[-2:-1] == ["s_mov_b32 m0, -1"],
        "expected gfx6 LDS offset",
    )
    require(len(ops) > 2, "missing LDS index")
    reg, base = expression(ops[:-2])
    require(reg == read[1], "wrong LDS address register")
    require(base and base.startswith("(integerMulLane 24 "), "missing LDS base")
    # GFX6 needs a nonnegative base. Prove the stronger 16-bit bound.
    pair = (
        32,
        (addr, f"({base} &&& 0xffff)"),
        (f"({base} + {hex(int(read[2]))})", base),
        "lds_base",
    )
    return ir, ops, "address", pair


def mul_store_inputs(lines):
    # A pointer load may move across the index calculation. Compare both
    # addends of the carry chain and the value sent to the same store.
    ops = arithmetic(lines)
    load = "s_load_dwordx2 s[0:1], s[8:9], 0x0"
    require(
        load in ops[:2]
        and ops[-2:] == ["global_store_dword v[0:1], v2, off", "s_endpgm"],
        "unsupported store or base",
    )
    ops.remove(load)
    require(
        len(ops) in (11, 12)
        and re.fullmatch(
            r"v_and_b32_e32 v0, -?(?:0x[0-9a-f]+|[0-9]+), v0 v_mul_i32_i24_e32 v0, -?(?:0x[0-9a-f]+|[0-9]+), v0 "
            r"v_and_b32_e32 v0, -?(?:0x[0-9a-f]+|[0-9]+), v0 v_ashrrev_i32_e32 v1, (\d+), v0 "
            r"v_lshlrev_b64 v\[0:1\], \d+, v\[0:1\]",
            " ".join(ops[:5]),
        ),
        "unsupported index calculation",
    )
    regs = execute(ops[:5])
    for copy in ops[5:-5]:
        require(re.fullmatch(r"v_mov_b32_e32 v[23], s[01]", copy), "invalid base copy")
        regs.update(instruction(copy, regs))
    low = re.fullmatch(r"v_add_co_u32_e32 v0, vcc, (s0|v[23]), v0", ops[-5])
    high = re.fullmatch(r"v_addc_co_u32_e32 v1, vcc, (v[23]), v1, vcc", ops[-4])
    require(
        low
        and high
        and (low[1] == "s0" or low[1] in regs)
        and high[1] in regs
        and ops[-3] == "v_mov_b32_e32 v2, 0",
        "unsupported carry chain or data",
    )
    return (
        regs.get(low[1], low[1]),
        regs.get(high[1], high[1]),
        regs["v0"],
        regs["v1"],
        "0",
    )


def split_isel(prev, runs):
    # Only compare matching targets. Retain the old checks as a reference
    # for unchanged IR, without guessing which selector llc used by default.
    if len(prev) != 1 or len(runs) != 2:
        return False
    cmd, _ = next(iter(prev.values()))
    if not re.fullmatch(r"; RUN: llc -mtriple=amdgpu[\w.-]+ < %s ", cmd):
        return False
    return {c for c, _ in runs.values()} == {
        cmd.replace(" < ", f" {flags} < ")
        for flags in (
            "-global-isel=0",
            "-global-isel=1 -global-isel-abort=1 -verify-machineinstrs",
        )
    }


def kernel_ops(axis, size, checked, folded):
    # Name each definition by its ABI role. The dispatch and implicit
    # argument pointers use different layouts for the same dimension.
    i = "xyz".index(axis)
    ptr = "ptr addrspace(4)"
    call = "tail call" if size else "call"
    gep = "getelementptr"
    if checked:
        gep += " inbounds nuw"
    elif size:
        gep += " inbounds"
    gid = f"{call} i32 @llvm.amdgcn.workgroup.id.{axis}()"
    if not size and not folded:
        yield "dispatch", f"call {ptr} @llvm.amdgcn.dispatch.ptr()"
        bits = 64 if checked else 32
        yield "gridPtr", f"{gep} i8, {ptr} $dispatch, i{bits} {12 + 4 * i}"
        yield "grid", f"load i32, {ptr} $gridPtr, align 4"
    if size and not folded:
        yield "id", gid
    attr = "dereferenceable(256) " if checked else ""
    yield "implicit", f"{call} {attr}{ptr} @llvm.amdgcn.implicitarg.ptr()"
    if not size or not folded:
        if i:
            yield "countPtr", f"{gep} i8, {ptr} $implicit, i64 {4 * i}"
        metadata = ", !invariant.load [[META0]], !noundef [[META0]]" if folded else ""
        base = "$countPtr" if i else "$implicit"
        yield "count", f"load i32, {ptr} {base}, align 4{metadata}"
    if not folded:
        if not size:
            yield "id", gid
        yield "cmp", "icmp ult i32 $id, $count"
        yield "offset", f"select i1 $cmp, i64 {12 + 2 * i}, i64 {18 + 2 * i}"
    if folded and not size:
        yield "", "ret i32 $count"
        return
    offset = str(12 + 2 * i) if folded else "$offset"
    if not folded and not size:
        gep = "getelementptr"
    yield "sizePtr", f"{gep} i8, {ptr} $implicit, i64 {offset}"
    align = 4 if folded and i != 1 else 2
    suffix = ", !range !{i16 1, i16 1025}" if folded else ""
    yield "size", f"load i16, {ptr} $sizePtr, align {align}{suffix}"
    if size:
        yield (
            "",
            "store i16 $size, ptr addrspace(1) $out" + (", align 2" if checked else ""),
        )
        yield "", "ret void"
    else:
        yield "divisor", "zext i16 $size to i32"
        yield "quotient", "udiv i32 $grid, $divisor"
        yield "", "ret i32 $quotient"


def match_kernel(lines, axis, size, checked, folded):
    ops = list(kernel_ops(axis, size, checked, folded))
    require(len(lines) == len(ops), "unexpected kernel instructions")
    names = {"out": "%out"} if size and not checked else {}
    for (role, pattern), line in zip(ops, lines):
        if role:
            dst, sep, line = line.partition(" = ")
            if checked:
                m = re.fullmatch(r"\[\[(\w+):%\.\*\]\]", dst)
                require(m, "invalid FileCheck definition")
                dst = "[[" + m[1] + "]]"
            require(
                sep
                and (checked or re.fullmatch(r"%[\w.]+", dst))
                and dst not in names.values(),
                "invalid kernel definition",
            )
            names[role] = dst
        if checked and size and pattern.startswith("store "):
            require(
                "[[OUT:%.*]]" in line and "[[OUT]]" not in names.values(),
                "invalid kernel output",
            )
            names["out"] = "[[OUT:%.*]]"
        require(
            line == re.sub(r"\$(\w+)", lambda m: names[m[1]], pattern),
            "kernel data flow or ABI offset mismatch",
        )


def shuffle_map(ir, wave):
    # Only accept a straight-line i32 shuffle of the sole argument. Keep
    # bpermute addresses in bytes, with no wave-size reduction.
    require(
        ir and re.fullmatch(r"define i32 @\w+\(i32 %val\) \{", ir[0]),
        "shuffle signature",
    )
    require(ir[-1] == "}" and len(ir) >= 3, "incomplete shuffle")
    if ir[1:] == ["ret i32 %val", "}"]:
        return "lane", "i"
    values = {}
    bounds = {}
    for line in ir[1:-3]:
        dst, sep, op = line.partition(" = ")
        require(
            sep and re.fullmatch(r"%\w+", dst) and dst != "%val" and dst not in values,
            "shuffle SSA",
        )
        lo = re.fullmatch(
            r"call (?:range\(i32 0, (\d+)\) )?i32 @llvm\.amdgcn\.mbcnt\.lo\(i32 -1, i32 0\)",
            op,
        )
        hi = re.fullmatch(
            r"call (?:range\(i32 0, (\d+)\) )?i32 @llvm\.amdgcn\.mbcnt\.hi\(i32 -1, i32 (%\w+)\)",
            op,
        )
        if lo:
            require(not lo[1] or int(lo[1]) == min(wave, 33), "mbcnt.lo range")
            expr, bound = "(mbcntLo i)", min(wave - 1, 32)
        elif hi:
            require(
                values.get(hi[2]) == "(mbcntLo i)" and (not hi[1] or int(hi[1]) == wave),
                "mbcnt.hi input or range",
            )
            expr, bound = "(mbcntHi i (mbcntLo i))", wave - 1
        else:
            m = re.fullmatch(
                r"(add|sub|xor|and|shl)( nuw nsw| nsw)? i32 (%\w+), (-?\d+)", op
            )
            require(m and m[3] in values and abs(int(m[4])) <= 64, "shuffle arithmetic")
            lhs, k = values[m[3]], int(m[4])
            # Only allow underflow in the final add/sub before a shuffle.
            # Its low bits agree with unsigned i32 wrap for both wave sizes.
            upper = bounds[m[3]]
            require(upper < 2**30, "unbounded shuffle operand")
            if m[1] == "shl":
                require(k == 2 and upper <= 64, "bpermute shift")
                expr, bound = f"({lhs} * 4)", upper * 4
            elif m[1] in ("add", "sub"):
                offset = k if m[1] == "add" else -k
                require(
                    m[2] != " nuw nsw" or (m[1] == "add" and k >= 0),
                    "unsafe no-wrap flags",
                )
                expr, bound = f"({lhs} + {offset % 2**32})", upper + offset % 2**32
            else:
                require(not m[2] and k >= 0, "shuffle mask")
                symbol = "^^^" if m[1] == "xor" else "&&&"
                expr, bound = f"({lhs} {symbol} {k})", upper + k
        bounds[dst] = bound
        values[dst] = expr

    dst, sep, op = ir[-3].partition(" = call i32 @llvm.amdgcn.")
    require(
        sep
        and re.fullmatch(r"%\w+", dst)
        and dst != "%val"
        and dst not in values
        and ir[-2] == "ret i32 " + dst,
        "shuffle return",
    )
    shuffle = re.fullmatch(r"wave\.shuffle\.i32\(i32 %val, i32 (%\w+)\)", op)
    addr = re.fullmatch(r"ds\.bpermute\(i32 (%\w+), i32 %val\)", op)
    if shuffle or addr:
        key = (shuffle or addr)[1]
        require(key in values, "unknown shuffle index")
        if addr:
            return "address", f"{values[key]} % 4294967296"
        return "lane", f"{values[key]} % {wave}"
    if op == "permlane64.i32(i32 %val)" and wave == 64:
        return "lane", "permlane64Source lane"
    rotate = re.fullmatch(r"ds\.swizzle\(i32 %val, i32 (\d+)\)", op)
    require(rotate and int(rotate[1]) & ~0x3E0 == 0xC000, "unsupported swizzle")
    return "lane", f"(RjArith.Lane.swizzleSource {int(rotate[1])} (BitVec.ofNat 32 i)).toNat"


def xor_shuffle(a, b, cpu):
    # Both i32 and float move a single unchanged word under full EXEC.
    sig = re.fullmatch(r"define (i32|float) @\w+\(\1 %val\) \{", a[0])
    require(sig and len(a) in (7, 12) and a[0] == b[0] and len(b) == 4, "XOR shuffle signature")
    ty = sig[1]
    suffix = "i32" if ty == "i32" else "f32"
    require(
        a[1:3]
        == [
            "%lo = call i32 @llvm.amdgcn.mbcnt.lo(i32 -1, i32 0)",
            "%lane = call i32 @llvm.amdgcn.mbcnt.hi(i32 -1, i32 %lo)",
        ]
        and a[-2:] == [f"ret {ty} %result", "}"],
        "XOR shuffle lane or return",
    )
    lane = "(mbcntHi i (mbcntLo i))"
    plain = re.fullmatch(r"%idx = xor i32 %lane, (\d+)", a[3])
    if plain:
        require(
            int(plain[1]) < 32
            and a[4:-2]
            == [
                f"%result = call {ty} @llvm.amdgcn.wave.shuffle.{suffix}({ty} %val, i32 %idx)"
            ],
            "XOR wave shuffle",
        )
        lhs = f"({lane} ^^^ {int(plain[1])})"
    else:
        # The shifted byte address selects a word in this Wave32. Both
        # operands of the signed comparison are nonnegative and at most 32.
        group = re.fullmatch(r"%add = add i32 %lane, (1|2|4|8|16|32)", a[3])
        mask = re.fullmatch(r"%dst = xor i32 %lane, (\d+)", a[5])
        require(group and mask and int(mask[1]) < 32 and ty == "i32", "shuffle group")
        width = int(group[1])
        require(
            a[4] == f"%end = and i32 %add, -{width}"
            and a[6:-2]
            == [
                "%inrange = icmp slt i32 %dst, %end",
                "%src = select i1 %inrange, i32 %dst, i32 %lane",
                "%idx = shl i32 %src, 2",
                "%result = call i32 @llvm.amdgcn.ds.bpermute(i32 %idx, i32 %val)",
            ],
            "guarded bpermute address",
        )
        dst = f"({lane} ^^^ {int(mask[1])})"
        end = f"(({lane} + {width}) &&& {2**32 - width})"
        lhs = f"(if {dst} < {end} then {dst} else {lane})"

    result, sep, op = b[1].partition(f" = call {ty} @llvm.amdgcn.")
    require(
        sep
        and re.fullmatch(r"%\w+", result)
        and result != "%val"
        and b[2:] == [f"ret {ty} {result}", "}"],
        "XOR shuffle result",
    )
    xor = re.fullmatch(
        rf"permlane\.xor\.{suffix}\({ty} %val, i32 (\d+), i32 (1|2|4|8|16|32)\)", op
    )
    perm = re.fullmatch(
        rf"permlane(x?)16\.{suffix}\({ty} poison, {ty} %val, i32 (-?\d+), i32 (-?\d+), i1 false, i1 false\)",
        op,
    )
    if xor:
        require(cpu in ("12.50", "13.10") and int(xor[1]) < 32, "permlane XOR target")
        rhs = f"(RjArith.Lane.groupSource .xor 32 {xor[2]} {int(xor[1])} (BitVec.ofNat 32 i)).toNat"
    elif perm:
        lo, hi = map(int, perm.groups()[1:])
        require(all(-(2**31) <= n < 2**31 for n in (lo, hi)), "permlane selector")
        sel = f"(RjArith.Lane.permlaneSelector {lo % 2**32} {hi % 2**32} (BitVec.ofNat 5 i))"
        rhs = f"(RjArith.Lane.permlaneLane {'true' if perm[1] else 'false'} {sel} (BitVec.ofNat 5 i)).toNat"
    else:
        dpp = re.fullmatch(
            r"update\.dpp\.i32\(i32 poison, i32 %val, i32 (\d+), i32 15, i32 15, i1 true\)",
            op,
        )
        require(ty == "i32" and dpp and 0x160 <= int(dpp[1]) <= 0x16F, "DPP row XOR")
        rhs = f"(RjArith.Dpp.dpp16Lane {int(dpp[1])} (BitVec.ofNat 5 i)).toNat"
    return lhs, rhs


def shuffle_cases(before, after, output):
    def blocks(text):
        funcs = {
            m[1]: m[0]
            for m in re.finditer(
                r"^define [^\n]*?@([\w.$-]+)\(.*?^}", text, re.M | re.S
            )
        }
        require(
            len(funcs) == len(re.findall(r"^define\s", text, re.M)),
            "unparsed shuffle functions",
        )
        return funcs

    def instructions(body):
        return [
            s.strip() for s in body.splitlines() if s.strip() and not s.startswith(";")
        ]

    old, new = blocks(before), blocks(after)
    require(old.keys() <= new.keys(), "removed shuffle functions")
    runs = re.findall(r"^; RUN: (.*)$", after, re.M)
    require(
        runs and (not before or runs == re.findall(r"^; RUN: (.*)$", before, re.M)),
        "changed shuffle runs",
    )
    for cmd in runs:
        run = re.fullmatch(
            r"opt -mtriple=amdgpu(11\.00|9\.00|12\.50|13\.10)-amd-amdhsa( -mattr=\+wavefrontsize64)? -passes=instcombine -S < %s \| FileCheck %s --check-prefixes=[\w-]+",
            cmd,
        )
        require(run, "unsupported shuffle run")
        wave = 64 if run[1] == "9.00" or run[2] else 32
        line = after.splitlines().index("; RUN: " + cmd) + 1
        text = output(line) if output else ""
        if output:
            require(
                f'target triple = "amdgpu{run[1]}-amd-amdhsa"' in text.splitlines(),
                "wrong opt triple",
            )
        actual = blocks(text)
        for fn, body in new.items():
            if body == old.get(fn):
                continue
            try:
                require(fn in actual, "missing opt output for shuffle")
                a, b = instructions(body), instructions(actual[fn])
                if run[2]:
                    attr = re.search(r" (#\d+) \{$", b[0])
                    require(
                        attr
                        and f'attributes {attr[1]} = {{ "target-features"="+wavefrontsize64" }}'
                        in text.splitlines(),
                        "missing wave64 attribute",
                    )
                    b[0] = b[0][: attr.start()] + " {"
                if wave == 32 and any(
                    token in b[1] for token in ("amdgcn.permlane", "amdgcn.update.dpp")
                ):
                    kind = "lane"
                    lhs, rhs = xor_shuffle(a, b, run[1])
                else:
                    kind, lhs = shuffle_map(a, wave)
                    target, rhs = shuffle_map(b, wave)
                    require(kind == target, "changed bpermute access")
                result = a, b, f"wave{wave} {kind}", ("shuffle", wave, lhs, rhs)
            except ValueError as e:
                yield fn, line, "shuffle", None, str(e)
            else:
                yield fn, line, "shuffle", result, ""


def kernel_cases(before, after):
    def parse_opt(text):
        runs = re.findall(r"^\s*;\s*RUN:[ \t]*(.*)$", text, re.M)
        require(len(runs) == 1, "expected one kernel RUN")
        run = re.fullmatch(
            r"opt -mtriple=amdgpu-amd-amdhsa -S -passes=amdgpu-lower-kernel-attributes,instcombine(,infer-alignment)? %s \| FileCheck (-check-prefix=GCN )?%s",
            runs[0],
        )
        require(run and bool(run[1]) == bool(run[2]), "unsupported kernel RUN")
        prefix = "GCN" if run[2] else "CHECK"
        ranges = re.findall(
            r"^; " + prefix + r": \[\[(RNG\d+)\]\] = (!\{.+\})$", text, re.M
        )
        require(len(dict(ranges)) == len(ranges), "duplicate range")
        for key, bounds in ranges:
            # Ignore pure FileCheck metadata renumbering.
            text = re.sub(r"\[\[" + key + r"(?::!\[0-9\]\+)?\]\]", bounds, text)
        funcs = {
            m[1]: m[0]
            for m in re.finditer(
                r"^define [^\n]*?@([\w.$-]+)\(.*?^}", text, re.M | re.S
            )
        }
        require(
            len(funcs)
            == len(re.findall(r"^define\s", text, re.M))
            == text.count(prefix + "-LABEL:"),
            "unparsed kernel functions",
        )
        return runs[0], prefix, funcs

    cmd, prefix, blocks = parse_opt(after)
    prev, _, old = parse_opt(before) if before else (cmd, prefix, {})
    require(
        cmd == prev and old.keys() <= blocks.keys(),
        "kernel RUN changed or function removed",
    )
    line = next(i for i, s in enumerate(after.splitlines(), 1) if s.endswith(cmd))
    for fn, body in blocks.items():
        if body == old.get(fn) and (
            " #0 {" not in body
            or re.findall("^attributes #0 = .*$", before, re.M)
            == re.findall("^attributes #0 = .*$", after, re.M)
        ):
            continue
        ir = [
            x.strip()
            for x in body.splitlines()
            if x.strip() and not x.lstrip().startswith(";")
        ]
        size = ir[0].startswith("define amdgpu_kernel ")
        kind = "group_size" if size else "block_count"
        try:
            uniform = ir[0].endswith(" #0 {")
            signature = (
                f"amdgpu_kernel void @{fn}(ptr addrspace(1) %out)"
                if size
                else f"i32 @{fn}()"
            )
            require(
                ir[0] == "define " + signature + (" #0 {" if uniform else " {"),
                "unsupported kernel signature",
            )
            if uniform:
                attrs = re.findall(r"^attributes #0 = (.*)$", after, re.M)
                require(
                    attrs
                    in (
                        ['{ "uniform-work-group-size" }'],
                        [
                            '{ nounwind "amdgpu-flat-work-group-size"="256,256" "uniform-work-group-size" }'
                        ],
                    ),
                    "missing uniform attribute",
                )
            axes = re.findall(r"@llvm\.amdgcn\.workgroup\.id\.([xyz])\(", "\n".join(ir))
            require(
                len(axes) == 1
                and (size or ir[1] == "entry:")
                and (not size or uniform),
                "expected workgroup ID",
            )
            axis = axes[0]
            match_kernel(ir[1 if size else 2 : -1], axis, size, False, False)
            checks = [
                s.strip()
                for s in body.splitlines()
                if re.match(rf"^\s*;\s*{prefix}[-:]", s)
            ]
            label = f"; {prefix}-LABEL: "
            if size:
                require(checks[:1] == [label + f"@{fn}("], "wrong kernel label")
                checks = checks[1:]
            else:
                if uniform:
                    require(
                        checks[:1] == [label + f"define i32 @{fn}("]
                        and checks[1:2]
                        in (
                            ["; CHECK-SAME: ) #[[ATTR0:[0-9]+]] {"],
                            ["; CHECK-SAME: ) #[[ATTR0]] {"],
                        ),
                        "wrong uniform label",
                    )
                    checks = checks[2:]
                else:
                    require(checks[:1] == [label + ir[0]], "wrong kernel label")
                    checks = checks[1:]
                require(
                    checks
                    and re.fullmatch(r"; CHECK-NEXT: +\[\[ENTRY:\.\*:\]\]", checks[0]),
                    "missing kernel entry",
                )
                checks = checks[1:]
            marker = f"; {prefix}-NEXT:"
            require(
                all(x.startswith(marker) for x in checks), "unsupported kernel check"
            )
            output = [x[len(marker) :].strip() for x in checks]
            match_kernel(output, axis, size, True, uniform)
            selected = "(if gid.toNat < count.toNat then full else rem)"
            if size:
                pair = (16, selected, "full", "group_size")
            else:
                quotient = f"grid / ({selected}.setWidth 32)"
                if uniform:
                    pair = (32, quotient, "count", "uniform")
                else:
                    # Keep the remainder path for the last, partial group.
                    expected = "if gid.toNat < count.toNat then grid / (full.setWidth 32) else grid / (rem.setWidth 32)"
                    pair = (32, quotient, expected, "partial")
        except ValueError as error:
            yield fn, line, kind, None, str(error)
        else:
            yield fn, line, kind, (ir, output, axis, pair), ""


def function_output(text, fn, target, *, full=False):
    directives = ["amdgcn_target"] if "-amdhsa-" in target else ["amd_amdgpu_isa"]
    if "-amdpal-" in target:
        directives = ["amdgcn_target", "amd_amdgpu_isa"]
    targets = re.findall(r"^[ \t]*\.(amdgcn_target|amd_amdgpu_isa)\b(.*)$", text, re.M)
    require(
        [(key, value.strip()) for key, value in targets]
        == [(key, f'"{target}"') for key in directives],
        "wrong kernel target",
    )
    blocks = re.findall(
        rf"^{re.escape(fn)}:(.*?)^\.Lfunc_end\d+:$", text, re.M | re.S
    )
    require(len(blocks) == 1, "missing or ambiguous kernel output")
    return [
        s for line in blocks[0].splitlines() if (s := assembly_item(line, full))
    ]


# These checks consume complete functions at both revisions. Include delays
# even when the proof only uses the surrounding dataflow.
PAIRED_ASSEMBLY = {
    "arithmetic_flow", "async_flow", "async_loop", "atomic_flow", "av_load",
    "barrier_call", "bf16_insert", "bit_stores", "branch_index", "buffer_loop", "bvh_wait",
    "cfs_flow", "cluster_flow", "division_flow", "field", "image_rename", "lds_fma",
    "lds_pointer", "minmax_flow", "mqsad", "packed_scalar", "prefetch",
    "scheduled", "select_loop", "sgpr_rename", "shader_words",
}

ASSEMBLY_TARGETS = {
    "amdgpu6.00": "amdgpu6.00-unknown-unknown-unknown-gfx600",
    "amdgpu6.01": "amdgpu6.01-unknown-unknown-unknown-gfx601",
    "amdgpu8.02": "amdgpu8.02-unknown-unknown-unknown-gfx802",
    "amdgpu6.00-amd-amdpal": "amdgpu6.00-amd-amdpal-unknown-gfx600",
    "amdgpu8.03-amd-amdpal": "amdgpu8.03-amd-amdpal-unknown-gfx803",
    "amdgpu9.00-amd-amdpal": "amdgpu9.00-amd-amdpal-unknown-gfx900",
    "amdgpu10.10-amd-amdpal": "amdgpu10.10-amd-amdpal-unknown-gfx1010",
    "amdgpu11.00-amd-amdpal": "amdgpu11.00-amd-amdpal-unknown-gfx1100",
    "amdgpu12.00-amd-amdpal": "amdgpu12.00-amd-amdpal-unknown-gfx1200",
    "amdgpu9.00": "amdgpu9.00-unknown-unknown-unknown-gfx900",
    "amdgpu9.06": "amdgpu9.06-unknown-unknown-unknown-gfx906",
    "amdgpu9.42": "amdgpu9.42-unknown-unknown-unknown-gfx942",
    "amdgpu9.50": "amdgpu9.50-unknown-unknown-unknown-gfx950",
    "amdgpu9.50--": "amdgpu9.50-unknown-unknown-unknown-gfx950",
    "amdgpu10.10": "amdgpu10.10-unknown-unknown-unknown-gfx1010",
    "amdgpu11.00": "amdgpu11.00-unknown-unknown-unknown-gfx1100",
    "amdgpu12.00": "amdgpu12.00-unknown-unknown-unknown-gfx1200",
    "amdgpu12.5": "amdgpu12.5-unknown-unknown-unknown-gfx12-5-generic",
    "amdgpu12.50": "amdgpu12.50-unknown-unknown-unknown-gfx1250",
    "amdgpu12.50--": "amdgpu12.50-unknown-unknown-unknown-gfx1250",
    "amdgpu12.50--amdhsa": "amdgpu12.50-unknown-amdhsa-unknown-gfx1250",
    "amdgpu12.50-amd-amdhsa": "amdgpu12.50-amd-amdhsa-unknown-gfx1250",
    "amdgpu12.50--amdpal": "amdgpu12.50-unknown-amdpal-unknown-gfx1250",
    "amdgpu12.50-amd-amdpal": "amdgpu12.50-amd-amdpal-unknown-gfx1250",
    "amdgpu12.50s--amdpal": "amdgpu12.50s-unknown-amdpal-unknown-gfx1250-strict",
    "amdgpu12.51": "amdgpu12.51-unknown-unknown-unknown-gfx1251",
    "amdgpu13.10": "amdgpu13.10-unknown-unknown-unknown-gfx1310",
    "amdgpu13.10-amd-amdhsa": "amdgpu13.10-amd-amdhsa-unknown-gfx1310",
    "amdgpu13.10-amd-amdpal": "amdgpu13.10-amd-amdpal-unknown-gfx1310",
}


def match_assembly(pair, cmd, fn, before, base, after, new):
    triples = re.findall(r"-mtriple=(\S+)", cmd)
    require(len(triples) == 1 and triples[0] in ASSEMBLY_TARGETS, "unsupported assembly target")
    target = ASSEMBLY_TARGETS[triples[0]]
    left, right = pair
    for text, block, prefixes in ((left, before, base), (right, after, new)):
        require(
            function_output(text, fn, target, full=True) == checks(block, prefixes, full=True),
            "emitted assembly disagrees with checks",
        )


def kernel_output(text, fn, target):
    ops = function_output(text, fn, target)
    require(ops[-1:] == ["s_endpgm"], "missing kernel exit")
    return ops


def buffer_product(ops):
    # The MAD reads the old v0. All lane reads select the same active lane.
    require(
        len(ops) == 9
        and ops[:2]
        == [
            "v_readfirstlane_b32 s4, v0",
            "v_mad_u64_u32 v[0:1], s[0:1], v0, s6, 0",
        ],
        "unsupported wide multiply",
    )
    regs = {
        "s4": "first",
        "s6": "lo",
        "s7": "hi",
        "v0": "(p.extractLsb' 0 32)",
        "v1": "(p.extractLsb' 32 32)",
    }
    for op in ops[2:]:
        m = re.fullmatch(r"(\w+) (s[0145]), ([sv]\d+)(?:, (s\d+|31))?", op)
        require(m and m[3] in regs, "untracked product operand")
        code, dst, x, y = m.groups()
        if code == "s_ashr_i32" and x.startswith("s") and y == "31":
            expr = f"({regs[x]}.sshiftRight 31)"
        elif code == "v_readfirstlane_b32" and x.startswith("v") and not y:
            expr = regs[x]
        else:
            require(
                code in ("s_mul_i32", "s_add_i32") and x.startswith("s") and y in regs,
                "unsupported product instruction",
            )
            symbol = "*" if code == "s_mul_i32" else "+"
            expr = f"({regs[x]} {symbol} {regs[y]})"
        regs[dst] = expr
    require("s0" in regs and "s1" in regs, "incomplete product")
    return "buffer_product", regs["s1"], regs["s0"]


def uniform_buffer(ir, ops, fn):
    require(
        ir
        == [
            f"define amdgpu_kernel void @{fn}(ptr addrspace(1) %table, ptr addrspace(1) %blocks, ptr addrspace(1) %out, i64 %stride) {{",
            "%tid = call i32 @llvm.amdgcn.workitem.id.x()",
            "%dst = getelementptr i32, ptr addrspace(1) %out, i32 %tid",
            "store i32 %tid, ptr addrspace(1) %dst",
            "%id = load i32, ptr addrspace(1) %table",
            "%wide = sext i32 %id to i64",
            "%offset = mul i64 %wide, %stride",
            "%block = getelementptr i32, ptr addrspace(1) %blocks, i64 %offset",
            "%rsrc = call ptr addrspace(8) @llvm.amdgcn.make.buffer.rsrc.p8.p1.i32(ptr addrspace(1) %block, i16 0, i32 -1, i32 822099968)",
            "%voffset = shl i32 %tid, 2",
            "%x = call i32 @llvm.amdgcn.raw.ptr.buffer.load.i32(ptr addrspace(8) %rsrc, i32 %voffset, i32 0, i32 0)",
            "store i32 %x, ptr addrspace(1) %dst",
            "ret void",
            "}",
        ],
        "unsupported buffer address IR",
    )
    # Bind the arithmetic slice to the kernarg load and the actual buffer use.
    prefix = [
        "s_load_dwordx8 s[0:7], s[8:9], 0x0",
        "v_lshlrev_b32_e32 v5, 2, v0",
        "s_add_i32 s12, s12, s17",
        "s_mov_b32 flat_scratch_lo, s13",
        "s_lshr_b32 flat_scratch_hi, s12, 8",
        "s_waitcnt lgkmcnt(0)",
        "v_mov_b32_e32 v4, s5",
        "v_add_u32_e32 v3, vcc, s4, v5",
        "v_addc_u32_e32 v4, vcc, 0, v4, vcc",
        "v_mov_b32_e32 v1, s0",
        "v_mov_b32_e32 v2, s1",
        "flat_store_dword v[3:4], v0",
        "flat_load_dword v0, v[1:2]",
        "s_mov_b32 s11, 0x31004000",
        "s_mov_b32 s10, -1",
        "s_waitcnt vmcnt(0)",
    ]
    suffix = [
        "s_lshl_b64 s[0:1], s[0:1], 2",
        "s_add_u32 s8, s2, s0",
        "s_addc_u32 s0, s3, s1",
        "s_and_b32 s9, s0, 0xffff",
        "buffer_load_dword v0, v5, s[8:11], 0 offen",
        "s_waitcnt vmcnt(0)",
        "flat_store_dword v[3:4], v0",
        "s_endpgm",
    ]
    require(
        ops[: len(prefix)] == prefix and ops[-len(suffix) :] == suffix,
        "unexpected buffer setup or carry chain",
    )
    return (
        ir,
        ops,
        "descriptor and vector offset",
        buffer_product(ops[len(prefix) : -len(suffix)]),
    )


def tensor_words(ops, mixed):
    # A vector expression is evaluated at the current lane or the first one.
    regs = {"v0": "packedId lane"}
    tid = "(packedId lane &&& 0x3ff#32)"
    observed, expected = [], []
    reads = loads = uses = stores = 0
    saw_xor = False
    inc = 4 if mixed else 6
    args_live = True
    pending = {"s": set(), "v": set()}
    condition = None

    def get(r):
        require(r in regs, "untracked descriptor input")
        require(r not in pending[r[0]], "tensor load used before wait")
        return regs[r]

    def check_write(words):
        require(
            pending[words[0][0]].isdisjoint(words),
            "tensor load overwritten before wait",
        )

    def scalar(token):
        if re.fullmatch(r"0x[0-9a-f]{1,8}|1[0-5]", token):
            return f"{token}#32"
        require(re.fullmatch(r"s\d+", token), "unexpected scalar input")
        return get(token)

    for line in ops[:-1]:
        op, _, rest = line.partition(" ")
        dst, *src = rest.split(", ")
        if line == "s_wait_kmcnt 0x0":
            pending["s"].clear()
            continue
        if line == "s_wait_loadcnt 0x0":
            pending["v"].clear()
            continue
        if op in (
            "s_clause",
            "s_delay_alu",
            "s_setreg_imm32_b32",
            "v_nop",
            "global_prefetch_b8",
        ) or re.fullmatch(r"s_wait_(?:load|km|tensor)cnt", op):
            continue
        if op == "global_store_b32":
            require(
                len(src) == 2
                and src[1].endswith(" scale_offset")
                and ((stores == loads == 0) or (mixed and stores == uses == 1)),
                "unexpected tensor output store",
            )
            base = register_words(src[1].removesuffix(" scale_offset"))
            require(len(base) == 2 and base[0].startswith("s"), "wrong output base")
            value = f"((vm 0 lane + arg {inc}) ^^^ {tid})" if stores else tid
            expected.extend([f"arg {inc - 2}", f"arg {inc - 1}", tid, value])
            observed.extend(map(get, [*base, dst, src[0]]))
            stores += 1
            continue
        if op in ("tensor_load_to_lds", "tensor_store_from_lds"):
            load = op == "tensor_load_to_lds"
            operands = [dst, *src]
            require(
                len(operands) == (4 if load else 2)
                and load == (not mixed and not uses)
                and loads == uses + 1,
                "unexpected tensor descriptor",
            )
            # HSA aligns d0 to 16 bytes and d1 to 32 bytes.
            for i, token in enumerate(operands):
                words = register_words(token)
                require(
                    words[0].startswith("s") and len(words) == (8 if i == 1 else 4),
                    "wrong tensor operand shape",
                )
                for j, reg in enumerate(words):
                    value = f"arg {(8, 16, 24, 28)[i] + j}"
                    if load and i == 1 and j == 0:
                        # AMDGPULowerIntrinsics::visitMcastLoad clamps a full
                        # mask to 0 on workgroup 15 and 0x7fff elsewhere.
                        value = (
                            "(if (arg 16 &&& 0xffff#32) = 0xffff#32 then "
                            "((if _flatId.setWidth 32 = 15#32 then 0xffff0000#32 "
                            "else 0xffff7fff#32) &&& arg 16) else arg 16)"
                        )
                    elif i == int(load) and j == 2:
                        value = f"(vm {uses} lane + arg {inc})"
                    expected.append(value)
                    observed.append(get(reg))
            uses += 1
            continue
        if op == "v_bitop3_b32":
            require(
                mixed
                and len(src) == 3
                and src[1:] == ["v0", "0x3ff bitop3:0x78"]
                and not saw_xor
                and not uses,
                "unexpected mixed use",
            )
            require(re.fullmatch(r"v\d+", dst), "unexpected XOR destination")
            check_write([dst])
            saw_xor = True
            regs[dst] = f"(truthTable ({get(src[0])}) ({get(src[1])}) 0x3ff#32 0x78)"
            continue
        if op == "v_dual_mov_b32":
            dual = re.fullmatch(
                r"v_dual_mov_b32 (v\d+), 0 :: v_dual_bitop2_b32 (v\d+), (s\d+), v0 bitop3:0x40",
                line,
            )
            require(dual and dual[1] != dual[2], "unsupported dual operation")
            check_write([dual[1], dual[2]])
            # The dual instructions read the old packed work-item ID together.
            index = f"(truthTable ({get(dual[3])}) ({get('v0')}) 0 0x40)"
            regs[dual[1]] = "0"
            regs[dual[2]] = index
            continue
        words = register_words(dst)
        require(
            words[0][0]
            == ("v" if op.startswith(("v_mov", "v_add", "global_load")) else "s"),
            "unexpected register class",
        )
        check_write(words)
        if op == "s_getreg_b32":
            require(
                rest == f"{dst}, hwreg(HW_REG_IB_STS2, 21, 4)",
                "unexpected cluster workgroup field",
            )
            regs[dst] = "(_flatId.setWidth 32)"
        elif op == "s_cmp_eq_u32":
            require(len(src) == 1, "unexpected mask comparison")
            condition = f"{scalar(dst)} = {scalar(src[0])}"
            continue
        elif op in ("s_and_b32", "s_cselect_b32"):
            require(len(src) == 2, "unexpected mask operands")
            x, y = map(scalar, src)
            if op == "s_and_b32":
                regs[dst] = f"({x} &&& {y})"
                condition = None
            else:
                require(condition, "missing mask comparison")
                regs[dst] = f"(if {condition} then {x} else {y})"
        elif op == "s_mov_b32" and len(src) == 1 and src[0].startswith("0x"):
            regs[dst] = scalar(src[0])
        elif op.startswith("s_load_b"):
            require(
                args_live
                and op == f"s_load_b{32 * len(words)}"
                and len(src) == 2
                and src[0] == "s[4:5]"
                and re.fullmatch(r"0x[0-9a-f]+ nv", src[1]),
                "unexpected kernarg load",
            )
            offset = int(src[1].split()[0], 16)
            require(offset % 4 == 0, "unaligned kernarg")
            for i, r in enumerate(words):
                regs[r] = f"arg {offset // 4 + i}"
            pending["s"].update(words)
        elif op == "global_load_b32":
            require(
                len(src) == 2
                and get(src[0]) == "0"
                and list(map(get, register_words(src[1])))
                == [f"arg {2 * loads}", f"arg {2 * loads + 1}"],
                "unexpected VMEM address",
            )
            regs[dst] = f"vm {loads} lane"
            pending["v"].add(dst)
            loads += 1
        elif op == "v_readfirstlane_b32":
            require(len(src) == 1 and src[0].startswith("v"), "unexpected lane read")
            regs[dst] = get(src[0]).replace(" lane", " first")
            reads += 1
        elif op in ("s_add_co_i32", "v_add_nc_u32_e32"):
            require(len(src) == 2 and mixed == op.startswith("v"), "wrong add domain")
            regs[dst] = f"({get(src[0])} + {get(src[1])})"
            if op == "s_add_co_i32":
                condition = None
        elif (
            op in ("v_mov_b32_e32", "s_mov_b32", "v_mov_b64_e32")
            and len(src) == 1
            and src[0].startswith(("s", "v"))
        ):
            values = list(map(get, register_words(src[0])))
            require(len(words) == len(values), "wrong copy width")
            regs.update(zip(words, values))
        else:
            require(
                op in ("s_mov_b32", "s_mov_b64"),
                "unsupported tensor instruction",
            )
            for r in words:
                regs.pop(r, None)
        if {"s4", "s5"}.intersection(words):
            require(not pending["s"], "kernarg pointer overwritten before wait")
            args_live = False
    require(
        loads == uses == (1 if mixed else 2)
        and reads == (4 if mixed else 2)
        and saw_xor == mixed
        and stores == (2 if mixed else 1),
        "wrong number of lane reads or tensor uses",
    )
    return "uniform_words", tuple(expected), tuple(observed)


def tensor_cases(after, output):
    cmd = "; RUN: llc -mtriple=amdgpu12.50-amd-amdhsa -global-isel=0 -verify-machineinstrs < %s | FileCheck %s"
    require(
        [x for x in after.splitlines() if "RUN:" in x] == [cmd], "unexpected tensor RUN"
    )
    line = after.splitlines().index(cmd) + 1
    require(output, "tensor lane reads require llc output")
    text = output(line)[-1]
    _, blocks = parse(after.replace("; CHECK-COUNT-2:", "; CHECK:"))
    for fn, block in blocks.items():
        try:
            ir = [x.strip() for x in block.splitlines() if x and not x.startswith(";")]
            mixed = " = xor i32 " in block
            args = "ptr addrspace(1) %p, " + ("" if mixed else "ptr addrspace(1) %q, ")
            args += "ptr addrspace(1) %out, i32 %inc, <4 x i32> %d0, <8 x i32> %d1"
            if not mixed:
                args += ", <4 x i32> %d2, <4 x i32> %d3"
            require(
                ir[0] == f"define amdgpu_kernel void @{fn}({args}) {{"
                and len(ir) == (12 if mixed else 14)
                and ir[1:4]
                == [
                    "%tid = call i32 @llvm.amdgcn.workitem.id.x()",
                    "%dst = getelementptr i32, ptr addrspace(1) %out, i32 %tid",
                    "store i32 %tid, ptr addrspace(1) %dst",
                ]
                and ir[-2:] == ["ret void", "}"]
                and block.count(" = load i32,") == (1 if mixed else 2)
                and block.count("call void @llvm.amdgcn.tensor.")
                == (1 if mixed else 2),
                "unexpected tensor arguments",
            )
            for i, ptr in enumerate(["p"] if mixed else ["p", "q"]):
                load = not mixed and i == 0
                ty, base, op = (
                    ("<8 x i32>", "%d1", "load.to.lds")
                    if load
                    else ("<4 x i32>", "%d0", "store.from.lds")
                )
                seq = re.search(
                    rf"^  (%\w+) = load i32, ptr addrspace\(1\) %{ptr}\n"
                    rf"  (%\w+) = add i32 \1, %inc\n"
                    rf"  (%\w+) = insertelement {ty} {base}, i32 \2, i32 2\n"
                    rf"  call void @llvm\.amdgcn\.tensor\.{re.escape(op)}\("
                    + (r"<4 x i32> %d0, " if load else "")
                    + rf"{ty} \3, "
                    + (
                        r"<4 x i32> %d2, <4 x i32> %d3, "
                        if load
                        else r"<8 x i32> %d1, <4 x i32> zeroinitializer, <4 x i32> zeroinitializer, "
                    )
                    + r"<8 x i32> zeroinitializer, i32 0\)$",
                    block,
                    re.M,
                )
                require(
                    seq
                    and seq[0].splitlines()[0].strip() == ir[4 + 4 * i]
                    and (
                        not mixed
                        or ir[-4:-2]
                        == [
                            f"%x = xor i32 {seq[2]}, %tid",
                            "store i32 %x, ptr addrspace(1) %dst",
                        ]
                    ),
                    "unsupported tensor insert",
                )
            ops = kernel_output(text, fn, "amdgpu12.50-amd-amdhsa-unknown-gfx1250")
            pair = tensor_words(ops, mixed)
        except ValueError as e:
            yield fn, line, "tensor", None, str(e)
        else:
            yield (
                fn,
                line,
                "tensor",
                (block.splitlines(), ops, "tensor descriptor words", pair),
                "",
            )


def wmma_writes(line, assembly, sources):
    # (True, n) is a literal. (False, n) is the low TR8 word at LDS address n.
    # Other writes kill the corresponding word, even in a larger tuple.
    if not assembly:
        dst, _, op = line.partition(" = ")
        # The final rewrite uses one straight-line block with fixed EXEC.
        # The async counter is its only implicit definition.
        if op:
            supported = re.match(
                r"(?:nofpexcept )?(?:V_|DS_|S_LOAD_|S_MOV_|SI_SPILL_|SI_RESTORE_"
                r"|(?:lr-split )?COPY |IMPLICIT_DEF\b)", op
            )
        else:
            supported = line == "> S_ENDPGM 0" or re.match(
                r"> (?:SI_SPILL_V\d+_SAVE|BUFFER_STORE_DWORDX4_VBUFFER_OFFSET_exact"
                r"|GLOBAL_LOAD_ASYNC_TO_LDS_B32) ", line
            )
        require(
            supported and "$exec" not in line.replace("implicit $exec", "")
            and "implicit-def" not in line.replace("implicit-def dead $asynccnt", ""),
            "unsupported WMMA rewrite effects",
        )
        regs = [int(i) for i in re.findall(r"vgpr(\d+)", dst)] if op else []
        copy = re.fullmatch(r"(?:lr-split )?COPY (?:killed )?renamable \$vgpr\d+(?:_vgpr\d+)*", op)
        if copy:
            src = [int(i) for i in re.findall(r"vgpr(\d+)", op)]
            require(len(regs) == len(src), "invalid WMMA register copy")
            return {d: sources.get(r) for d, r in zip(regs, src)}
        literal = re.fullmatch(r"V_MOV_B32_e32 (\d+), implicit \$exec", op)
        load = op.startswith("DS_LOAD_TR8_B64 ")
        if load:
            address = re.fullmatch(
                r"DS_LOAD_TR8_B64 (?:killed )?renamable \$vgpr(\d+), 0, 0, implicit \$exec",
                op.partition(" :: ")[0],
            )
    else:
        code, _, args = line.partition(" ")
        if code.startswith(("s_load_", "s_wait_", "v_cmp_o_", "buffer_store_")) or code in {
            "s_mov_b32", "s_mov_b64", "s_setreg_imm32_b32", "s_clause", "s_sendmsg", "s_endpgm",
            "v_nop", "global_prefetch_b8", "global_load_async_to_lds_b32", "ds_or_b32",
        }:
            return {}
        require(
            code.startswith("v_") or code in {"ds_load_tr8_b64", "ds_swizzle_b32"},
            "unsupported WMMA instruction",
        )
        dst, _, src = args.partition(", ")
        single = re.fullmatch(r"v(\d+)(?:\.[lh])?", dst)
        if single:
            regs = [int(single[1])]
        else:
            group = re.fullmatch(r"v\[(\d+):(\d+)\]", dst)
            require(group and int(group[1]) <= int(group[2]) < 512, "invalid WMMA destination")
            regs = list(range(int(group[1]), int(group[2]) + 1))
        literal = (
            code in {"v_dual_mov_b32", "v_mov_b32_e32"}
            and dst == f"v{regs[0]}"
            and re.fullmatch(r"(0x[0-9a-f]+|0|[1-9]\d*)", src)
        )
        load = code == "ds_load_tr8_b64"
        if load:
            address = re.fullmatch(r"v(\d+)", src)
    writes = dict.fromkeys(regs)
    if load:
        require(len(regs) == 2 and regs[1] == regs[0] + 1, "invalid WMMA TR8 load")
        base = sources.get(int(address[1])) if address else None
        require(base and base[0], "unknown WMMA TR8 address")
        writes[regs[0]] = (False, base[1])
    elif literal:
        value = int(literal[1], 0)
        require(len(regs) == 1 and value < 2**32, "invalid WMMA literal")
        writes[regs[0]] = (True, value)
    return writes


def wmma_scales(text, fn, mode):
    if mode is None:
        require(
            re.findall(r"^; (?:ScratchSize|Occupancy): .+$", text, re.M)
            == ["; ScratchSize: 0", "; Occupancy: 1"],
            "unexpected WMMA scratch size or occupancy",
        )
        ops = kernel_output(text, fn, "amdgpu12.50-unknown-unknown-unknown-gfx1250")
        pattern = (
            r"v_wmma_scale_f32_16x16x128_f8f6f4 "
            r"(v\[\d+:\d+\]), (v\[\d+:\d+\]), (v\[\d+:\d+\]), 0, "
            r"(?:0|v(\d+)), (?:0|v(\d+))"
        )
    else:
        # Earlier rewrite dumps still contain virtual scale registers.
        marker = "********** REWRITE VIRTUAL REGISTERS **********\n"
        _, found, final = text.rpartition(marker)
        require(
            found and final.startswith(f"********** Function: {fn}\n")
            and final.rstrip().endswith("> S_ENDPGM 0")
            and "GREEDY REGISTER ALLOCATION" in text
            and ("can reassign:" in text) == mode,
            "incomplete or unexpected reassignment diagnostics",
        )
        ops = [x for x in final.splitlines() if x.startswith("> ")]
        scale_reg = r"(?:0|(?:killed )?\$vgpr(\d+))"
        group = r"(\$vgpr\d+(?:_vgpr\d+)*)"
        pattern = (
            rf"> early-clobber renamable {group} = "
            r"V_WMMA_SCALE_F32_16X16X128_F8F6F4_f8_f8_w32_threeaddr "
            rf"(?:killed )?{group}, (?:killed )?{group}, 8, 0, "
            rf"{scale_reg}, {scale_reg}(?:, 0){{10}}, implicit \$exec"
        )

    def tuple_bounds(token):
        regs = list(map(int, re.findall(r"\d+", token)))
        if mode is None:
            first, last = regs
            require(first <= last, "invalid WMMA register tuple")
            return first, last - first + 1
        require(regs == list(range(regs[0], regs[0] + len(regs))), "invalid WMMA register tuple")
        return regs[0], len(regs)

    def scale(token):
        if token is None:
            return None
        reg = int(token)
        value = sources.get(reg)
        require(value and (not value[0] or value[1] == 0x7F7F7F7F), "unknown WMMA scale producer")
        return reg, value

    lines, allocations, sources = [], [], {}
    exit_op = "s_endpgm" if mode is None else "> S_ENDPGM"
    require(not any(op.startswith(exit_op) for op in ops[:-1]), "early WMMA exit")
    saved_exec = restore = None
    for i, line in enumerate(ops):
        # The LDS flush temporarily enables six lanes. Keep definitions
        # across the flush except for the VGPR written under the short mask.
        if mode is None:
            if i == restore:
                sources.pop(0, None)
                saved_exec = restore = None
                continue
            if save := re.fullmatch(r"s_mov_b32 (s\d+), exec_lo", line):
                saved_exec = save[1]
            elif line == "s_mov_b32 exec_lo, 63":
                require(
                    saved_exec
                    and ops[i + 1 : i + 4] == [
                        "v_mov_b32_e32 v0, 0",
                        "ds_or_b32 v0, v0",
                        f"s_mov_b32 exec_lo, {saved_exec}",
                    ],
                    "unexpected WMMA EXEC mask",
                )
                restore = i + 3
            elif "exec" in line or line.startswith("v_cmpx"):
                raise ValueError("unexpected WMMA EXEC write")
            elif saved_exec and restore is None and not line.startswith(("v_mov_", "s_wait_")):
                mov = re.fullmatch(r"s_mov_b32 (s\d+), 0", line)
                if not mov or mov[1] == saved_exec:
                    saved_exec = None
        if "wmma" in line.lower():
            match = re.fullmatch(pattern, line)
            require(match, "unexpected WMMA scale operands")
            dst, lhs, rhs, a, b = match.groups()
            lines.append(line)
            allocations.append((tuple_bounds(dst), tuple_bounds(lhs), tuple_bounds(rhs), scale(a), scale(b)))
        writes = {}
        for op in line.split(" :: ") if mode is None else [line]:
            update = wmma_writes(op, mode is None, sources)
            require(writes.keys().isdisjoint(update), "overlapping WMMA dual writes")
            writes.update(update)
        sources.update(writes)
    require(any(x is not None for op in allocations for x in op[3:]), "no physical WMMA scales")
    return lines, tuple(allocations), ds_events(ops) if mode is None else ()


def wmma_scale_forms(ir):
    # Scheduling can reorder calls. Keep the two scale positions together
    # so that the proof can compare the multiset of operand pairs.
    call = "call <8 x float> @llvm.amdgcn.wmma.scale.f32.16x16x128."
    # The test uses 0x7f7f7f7f as its only nonzero scale literal.
    scale = r"i32 (0|%[\w.]+|2139062143)"
    pattern = (
        r"  %[\w.]+ = tail " + re.escape(call)
        + r"f8f6f4\.v8f32\.v16i32\.v16i32\(i32 0, <16 x i32> [^,]+, "
        r"i32 0, <16 x i32> [^,]+, i16 0, <8 x float> zeroinitializer, "
        rf"i32 0, i32 0, {scale}, i32 0, i32 0, {scale}, i1 false, i1 false\)"
    )
    # None denotes an immediate zero, distinct from a load at address zero.
    sources = {"0": None, "2139062143": (True, 0x7F7F7F7F)}
    loads = {}
    forms = []
    for line in ir.splitlines():
        load = re.fullmatch(
            r"  (%[\w.]+) = tail call <2 x i32> @llvm\.amdgcn\.ds\.load\.tr8\.b64\.v2i32\("
            r"ptr addrspace\(3\) (?:zeroinitializer|"
            r"getelementptr \(i8, ptr addrspace\(3\) zeroinitializer, i32 (\d+)\))\)",
            line,
        )
        if load:
            loads[load[1]] = int(load[2] or 0)
        extract = re.fullmatch(r"  (%[\w.]+) = extractelement <2 x i32> (%[\w.]+), i64 0", line)
        if extract and extract[2] in loads:
            sources[extract[1]] = (False, loads[extract[2]])
        if call in line:
            match = re.fullmatch(pattern, line)
            require(match, "unsupported WMMA scale call")
            require(all(x in sources for x in match.groups()), "unknown IR scale producer")
            forms.append((sources[match[1]], sources[match[2]]))
    return tuple(forms)


def wmma_cases(before, after, output):
    require(output, "WMMA allocation requires assembly and regalloc logs")
    cmd = "; RUN: llc -mtriple=amdgpu12.50 < %s | FileCheck %s"
    stress = (
        "; RUN: %if asserts %{ llc -mtriple=amdgpu12.50 -stress-regalloc=24 "
        "-mattr=-needs-lds-flush-for-async-lds-access "
    )
    runs = [cmd]
    for option in ["", "-enable-local-reassign=true ", "-enable-local-reassign=false "]:
        check = "REASSIGN" if "true" in option else 'NO-REASSIGN --implicit-check-not="can reassign:"'
        runs.append(
            stress + option + "-debug-only=regalloc -o /dev/null %s 2>&1 | FileCheck %s "
            + "--check-prefix=" + check + " %}"
        )
    names = re.findall(r"^define amdgpu_kernel void @(\w+)\(", after, re.M)
    forms = wmma_scale_forms(after)
    require(
        before.replace("-stress-regalloc=16 ", "-stress-regalloc=24 ") == after
        and after.splitlines()[:4] == runs and after.count("RUN:") == 4
        and len(names) == after.count("define ") == 1 and forms
        and re.findall(r"^; (?:CHECK|(?:NO-)?REASSIGN).*", after, re.M)
        == ["; REASSIGN: can reassign:", "; NO-REASSIGN: GREEDY REGISTER ALLOCATION",
            "; CHECK: ; ScratchSize: 0", "; CHECK: ; Occupancy: 1"],
        "unexpected WMMA allocation test",
    )
    fn = names[0]
    for line, mode in enumerate([None, False, True, False], 1):
        try:
            (a, old, left), (b, new, right) = [wmma_scales(t, fn, mode) for t in output(line)]
            require(len(a) == len(b) == len(forms), "missing WMMA instructions")
        except ValueError as e:
            yield fn, line, "wmma_scale", None, str(e)
        else:
            proof = ("wmma_scale", forms, old, new)
            if mode is None:
                proof = "ds_wait", proof, (left, right)
            yield fn, line, "wmma_scale", (a, b, "scale VGPRs", proof), ""


def loop_alignment(module, ir, ops):
    # Match metadata on the back edge, not an unrelated alignment in the module.
    require(
        ir.count("header:") == ir.count("body:") == 1
        and sum(op.startswith("br ") for op in ir) == 3,
        "unsupported GFX950 loop",
    )
    body = ir.index("body:")
    require(
        body > ir.index("header:")
        and ir[body - 1] == "br i1 %cmp, label %body, label %exit"
        and ir[body + 1 : body + 3]
        == [
            "%acc.next = fmul double %acc, %acc",
            "%i.next = add i32 %i, 1",
        ]
        and ir[body + 4 : body + 5] == ["exit:"],
        "unsupported GFX950 loop body",
    )
    edge = re.fullmatch(r"br label %header(?:, !llvm\.loop !(\d+))?", ir[body + 3])
    require(edge, "unsupported GFX950 back edge")

    def metadata(index, pattern):
        nodes = re.findall(rf"^!{index} = (.*)$", module, re.M)
        match = len(nodes) == 1 and re.fullmatch(pattern, nodes[0])
        require(match, "missing or ambiguous loop metadata")
        return match[1]

    requested = 0
    if edge[1]:
        node = metadata(edge[1], r"distinct !\{!" + edge[1] + r", !(\d+)\}")
        requested = int(metadata(node, r'!\{!"llvm\.loop\.align", i32 (64|128)\}'))

    directives = [i for i, op in enumerate(ops) if op.startswith(".p2align")]
    require(len(directives) == 1, "missing or ambiguous loop alignment")
    i = directives[0]
    align = re.fullmatch(r"\.p2align ([567])(, , 4)?", ops[i])
    require(
        align
        and i + 6 < len(ops)
        and re.fullmatch(r"\.LBB\d+_\d+:", ops[i + 1])
        and ops[i + 2] == "; =>This Inner Loop Header: Depth=1"
        and re.fullmatch(
            r"v_mul_f64 v\[\d+:\d+\], v\[\d+:\d+\], v\[\d+:\d+\]", ops[i + 3]
        )
        and ops[i + 4].startswith("s_add_i32 ")
        and ops[i + 5].startswith("s_cmp_ge_i32 ")
        and ops[i + 6] == "s_cbranch_scc0 " + ops[i + 1][:-1],
        "unmatched GFX950 loop header or branch",
    )
    power = int(align[1])
    require(
        (2**power == requested and not align[2])
        if requested
        else (power == 5 and align[2]),
        "wrong loop alignment or padding limit",
    )
    return "loop_align", requested, power, 4 if align[2] else 2**power


def cases(before, after, output=None):
    if "@llvm.amdgcn.wqm.vote(" in after and "-amdgpu-atomic-optimizer-strategy=DPP " in after:
        yield from atomic_vote_cases(before, after, output)
        return
    if (
        "@llvm.amdgcn.wqm.vote(" in after
        and "define amdgpu_ps float " in after
        and ("; RUN: llc -global-isel=" in after or "call void @llvm.amdgcn.kill(" in after)
    ):
        yield from vote_cases(before, after, output)
        return
    if "codeLenInByte" in before and "s_wait_bvhcnt" in before:
        yield from bvh_size_cases(before, after, output)
        return
    if "-stress-regalloc=" in after and "@llvm.amdgcn.wmma.scale." in after:
        yield from wmma_cases(before, after, output)
        return
    if (
        not before
        and "; CHECK-COUNT-2: v_readfirstlane_b32" in after
        and "@llvm.amdgcn.tensor." in after
    ):
        yield from tensor_cases(after, output)
        return
    if "-passes=amdgpu-lower-kernel-attributes," in after:
        yield from kernel_cases(before, after)
        return
    if not before and "-passes=amdgpu-atomic-optimizer " in after:
        yield from atomic_cases(after)
        return
    # Compare the assembly checks downstream of an unchanged Attributor run.
    # Keep line numbers intact for the llc configurations.
    setup = "; RUN: opt -mtriple=amdgpu-amd-amdhsa -passes=amdgpu-attributor %s -o %t.bc\n"
    cluster = before.startswith(setup) and after.startswith(setup)
    if cluster:
        require(
            [x for x in before.splitlines() if not x.startswith(";")]
            == [x for x in after.splitlines() if not x.startswith(";")],
            "changed Attributor input",
        )
        before, after = ["\n" + t[len(setup) :] for t in (before, after)]
    # The relocation test has no assembly stream. Exclude it only when
    # both object commands and their checks are unchanged.
    obj = (
        "; RUN: llc -mtriple=amdgpu12.50 -amdgpu-s-branch-bits=4 "
        "-amdgpu-long-branch-factor=0 -o %t.o -filetype=obj %s\n"
        "; RUN: llvm-readobj -r %t.o | FileCheck --check-prefix=OBJ %s\n"
        "\n; OBJ:       Relocations [\n; OBJ-NEXT: ]\n"
    )
    if all(t.count(obj) == 1 and t.count("OBJ") == 3 for t in (before, after)):
        before, after = [t.replace(obj, "\n" * 5) for t in (before, after)]
    # The independent opt run consumes the same IR. Leave it out only
    # when all differences are confined to the llc expectations.
    promote = (
        "; RUN: opt -S -mtriple=amdgpu-amd-amdhsa -passes=amdgpu-promote-alloca "
        "< %s | FileCheck --check-prefixes=OPT %s"
    )
    if before and promote in after and promote in after.splitlines():
        inputs = [
            [x for x in text.splitlines() if not re.match(r"^; LLC(?:-NEXT)?:", x)]
            for text in (before, after)
        ]
        require(inputs[0] == inputs[1], "changed promote-alloca input or opt checks")
        before, after = [
            re.sub(rf"^{re.escape(promote)}$", "", text, flags=re.M) for text in (before, after)
        ]
    # Exclude unchanged negative diagnostic runs, which emit no assembly.
    negative = (
        r"^; (?:RUN: not llc .*?-filetype=null .*?-check-prefix=ERR .*|ERR: error: .*)$"
    )
    if (
        before
        and re.findall(negative, before, re.M) == re.findall(negative, after, re.M)
        and not re.search(r"^; RUN: llc .*?prefix(?:es)?=.*ERR", after, re.M)
    ):
        before, after = [re.sub(negative, "", t, flags=re.M) for t in (before, after)]
    dag_checks = set()
    runs, blocks = parse(after, dag_checks=dag_checks)
    head_dags = dag_checks.copy()
    prev, old = parse(before, dag_checks=dag_checks) if before else (runs, {})
    # Preserve every original llc invocation. Match added RUN lines to
    # the IR instead of pairing unrelated architectures by line number.
    remaining = list(prev.items())
    base_lines = {}
    configs = []
    for line, (cmd, new) in runs.items():
        base = None
        for i, (number, (old_cmd, prefixes)) in enumerate(remaining):
            if cmd == old_cmd:
                remaining.pop(i)
                base_lines[line] = number
                base = prefixes
                break
        configs.append((line, new, base))
    split = split_isel(prev, runs) if remaining else False
    if split:
        require(not dag_checks, "unordered selector split")
        ((_, (_, original)),) = remaining
        require(configs[0][1] != configs[1][1], "missing selector prefixes")
        for fn in old.keys() & blocks.keys():
            require(
                [x for x in old[fn].splitlines() if not x.lstrip().startswith(";")]
                == [
                    x for x in blocks[fn].splitlines() if not x.lstrip().startswith(";")
                ]
                and checks(old[fn], original)
                and all(checks(blocks[fn], p) for _, p, _ in configs)
                and any(
                    checks(old[fn], original) == checks(blocks[fn], p)
                    for _, p, _ in configs
                ),
                "selector split changed existing test",
            )
    else:
        require(not remaining, "RUN configurations changed")
    target_override = re.search(r'"target-(?:cpu|features)"', before + after)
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
            # DAG checks do not establish instruction order. Do not drop
            # them even if all the remaining checks happen to agree.
            if any((fn, p) in dag_checks for p in new | (base or set())):
                if not (
                    output and kind == "changed"
                    and not any((fn, p) in head_dags for p in new)
                    and runs[line][0].strip() == "; RUN: llc -global-isel=0 -mtriple=amdgpu12.51 < %s"
                    and re.search(
                        r"^  %\w+ = fsub <32 x double> <double -0\.0(, double -0\.0){31}>, %\w+$",
                        body, re.M,
                    )
                    and [x for x in body.splitlines() if not x.startswith(";")]
                    == [x for x in old[fn].splitlines() if not x.startswith(";")]
                ):
                    yield fn, line, kind, None, "unordered FileCheck DAG"
                    continue
                try:
                    (a, src), (b, dst) = [fp64_sign_output(t, fn) for t in output(line)]
                    expected = contiguous_checks(body, new, fn)
                    require(
                        b == [assembly_item(op, True) for op in expected],
                        "emitted FP64 assembly disagrees with checks",
                    )
                except ValueError as e:
                    yield fn, line, "fp64_signs", None, str(e)
                else:
                    proof = load_proof(("fp64_signs", src, dst), (a, b), partial=True)
                    yield fn, line, "fp64_signs", (a, b, "32 FP64 sign bits", proof), ""
                continue
            a, b = checks(old.get(fn, ""), base or set()), checks(body, new)
            if split and fn in old:
                a = checks(old[fn], original)
            inline_select = (
                kind in ("added", "changed")
                and "-mtriple=amdgpu12.50 " in runs[line][0]
                and 'asm sideeffect "; use $0", "s"(<4 x i32>' in body
                and "select i1 " in body
            )
            if a == b and not inline_select:
                continue
            xcnt = (
                "-mtriple=amdgpu12.5" in runs[line][0]
                and re.findall(r"-mattr=(\S+)", runs[line][0]) != ["-wait-xcnt"]
            )
            try:
                if split and output:
                    # The single base RUN can have a different line number
                    # from either explicit selector in the new file.
                    base_line = next(iter(prev))
                    require(
                        prev[base_line][0].strip()
                        == "; RUN: llc -mtriple=amdgpu9.00-amd-amdhsa < %s",
                        "unsupported selector split target",
                    )
                    left, right = output(line, base_line=base_line)
                    target = "amdgpu9.00-amd-amdhsa-unknown-gfx900"
                    require(
                        (not a or function_output(left, fn, target) == a)
                        and function_output(right, fn, target) == b,
                        "selector output disagrees with checks",
                    )
                if kind == "changed" and re.search(
                    r"call i(?:32|64) @llvm\.amdgcn\.[su]bfe\.", body
                ):
                    kind = "lowering"
                ir = [
                    s
                    for inst in body.splitlines()
                    if (s := inst.partition(";")[0].strip())
                ]
                half_bitop = ir[0].startswith("define half ") and any(
                    op.startswith("v_bitop3_") for op in a + b
                )
                selector_run = re.fullmatch(
                    r"; RUN: llc (?:-global-isel(?:=[01])?|-O0) "
                    r"-mtriple=(amdgpu\d+\.\d+(?:--)?)"
                    r"(?: -mattr=[+-]real-true16| -amdgpu-enable-delay-alu=0)? < %s",
                    runs[line][0].strip(),
                )
                shader_run = (ir[0].startswith("define amdgpu_ps ") or half_bitop) and selector_run
                paired_selector = shader_run and kind == "changed"
                wait_shader = (
                    kind == "added" and ir[0].startswith("define amdgpu_ps ")
                    and any("@llvm.amdgcn.s.wait." in inst for inst in ir)
                )
                if output and shader_run and kind == "added" and not wait_shader:
                    require(shader_run[1] in ASSEMBLY_TARGETS, "unsupported assembly target")
                    target = ASSEMBLY_TARGETS[shader_run[1]]
                    require(
                        function_output(output(line)[-1], fn, target, full=True)
                        == checks(body, new, full=True),
                        "emitted shader disagrees with checks",
                    )
                if wait_shader:
                    kind = "zero_wait"
                    require(
                        not target_override and re.fullmatch(
                            r"; RUN: llc -global-isel=[01] -mtriple=amdgpu12\.00"
                            r"(?: -mattr=-bvh-ray-tracing-insts)? < %s", runs[line][0].strip()
                        ),
                        "unsupported wait target",
                    )
                    ops = contiguous_checks(body, new, fn)
                    proof = zero_wait(ir, ops, fn)
                    if output:
                        target = ASSEMBLY_TARGETS["amdgpu12.00"]
                        require(
                            function_output(output(line, head_only=True)[-1], fn, target, full=True) == ops,
                            "emitted wait disagrees with checks",
                        )
                    result = ir[1:-2], ops, "zero wait readiness", proof
                elif kind == "changed" and "s_wait_bvhcnt 0x0" in a and "s_wait_bvhcnt 0x0" not in b:
                    kind = "bvh_wait"
                    require(not target_override, "function overrides BVH subtarget")
                    result = bvh_removal(runs[line][0], fn, old[fn], base, body, new)
                elif (
                    kind == "added" and "@llvm.amdgcn.workitem.id.x()" in body
                    and "ptr addrspace(3) @lds," in body and "ds_write_b32 v0, v1" in b
                ):
                    kind = "lds_shift"
                    require(
                        not target_override and re.fullmatch(
                            r"; RUN: llc -mtriple=amdgpu9\.50-amd-amdhsa "
                            r"-global-isel=(?:0|1 -global-isel-abort=1) < %s", runs[line][0].strip()
                        ),
                        "unsupported LDS shift target",
                    )
                    ops = contiguous_checks(body, new, fn)
                    if output:
                        target = "amdgpu9.50-amd-amdhsa-unknown-gfx950"
                        require(
                            function_output(output(line)[-1], fn, target, full=True) == ops,
                            "emitted LDS store disagrees with checks",
                        )
                    result = ir, ops, "LDS byte offset", lds_shift(after, fn, ir, ops)
                elif "-debug-only=legalizedag " in runs[line][0]:
                    kind = "dag_mulhi"
                    result = dag_mulhi(ir, body, new)
                elif (
                    kind == "added"
                    and ir[0].startswith("define amdgpu_kernel ")
                    and any(op.startswith(".p2align ") for op in b)
                    and runs[line][0].strip() == "; RUN: llc -mtriple=amdgpu9.50-amd-amdhsa < %s"
                ):
                    kind = "loop_align"
                    contiguous_checks(body, new, fn, loop=True)
                    ops = checks(body, new, full=True)
                    if output:
                        target = "amdgpu9.50-amd-amdhsa-unknown-gfx950"
                        actual = function_output(output(line)[-1], fn, target, full=True)
                        require(
                            [op.replace("\t", " ") for op in actual] == ops,
                            "emitted loop disagrees with checks",
                        )
                    result = ir, ops, "loop padding", loop_alignment(after, ir, ops)
                elif (
                    paired_selector and shader_run[1] == "amdgpu12.50"
                    and "@llvm.amdgcn.global.load.monitor." in body
                ):
                    kind = "monitor_scope"
                    contiguous_checks(old[fn], base, fn)
                    contiguous_checks(body, new, fn)
                    require(
                        ir == [s for x in old[fn].splitlines() if (s := x.partition(";")[0].strip())],
                        "changed monitor IR",
                    )
                    a, b = checks(old[fn], base, full=True), checks(body, new, full=True)
                    result = a, b, "monitor scope and wait", monitor_scope(before, after, ir, a, b)
                elif (
                    kind == "added"
                    and (
                        ir[0].startswith("define amdgpu_kernel ")
                        or ir[0].startswith("define float ") and " = atomicrmw fadd ptr addrspace(7)" in body
                    )
                    and ("!amdgpu.cfs " in body or any(" cfs:" in x for x in b))
                    and re.fullmatch(
                        r"; RUN: llc (?:-global-isel=[01] )?-mtriple=amdgpu13\.10(?: -verify-machineinstrs)? < %s",
                        runs[line][0].strip(),
                    )
                ):
                    if body.count("!amdgpu.cfs ") == 2:
                        kind = "cfs_pair"
                    elif " @llvm.amdgcn." in body:
                        kind = "cfs_intrinsic"
                    elif any(
                        " = atomicrmw " in op and (" fadd " in op or " monotonic," in op)
                        for op in ir
                    ):
                        kind = "cfs_rmw"
                    else:
                        kind = "global_cfs"
                    end = "s_set_pc_i64 s[30:31]" if ir[0].startswith("define float ") else "s_endpgm"
                    contiguous_checks(body, new, fn, end, atomic=True)
                    ops = checks(body, new, full=True)
                    if output:
                        target = ASSEMBLY_TARGETS["amdgpu13.10"]
                        require(
                            function_output(output(line)[-1], fn, target, full=True) == ops,
                            "emitted CFS assembly disagrees with checks",
                        )
                    if kind == "cfs_rmw":
                        result = ir, ops, "atomic cache policy", cfs_rmw(ir, ops)
                    elif kind == "cfs_intrinsic":
                        result = ir, ops, "intrinsic cache policy", cfs_intrinsic(ir, ops)
                    elif kind == "cfs_pair":
                        result = ir, ops, "load and store fill sizes", cfs_pair(ir, ops)
                    else:
                        result = ir, ops, "global cache policy", global_cfs(ir, ops)
                elif (
                    kind == "changed"
                    and any(" = udiv i64 " in op for op in ir)
                    and re.search(r"-mtriple=amdgpu(?:12\.50|13\.10) ", runs[line][0])
                    and any(op.startswith("s_cbranch_scc0 ") for op in b)
                ):
                    kind = "division_flow"
                    contiguous_checks(old[fn], base, fn, comments=("; %bb.1:",))
                    contiguous_checks(body, new, fn, comments=("; %bb.1:",))
                    result = division_dataflow(a, b)
                elif (
                    kind == "changed"
                    and "-amdgpu-s-branch-bits=4 " in runs[line][0]
                    and re.search(r"-mtriple=amdgpu12\.5[01] ", runs[line][0])
                ):
                    kind = "branch_index"
                    comments = ("; %bb.3: ; %bb", ";;#ASMSTART", "; 32 bytes", ";;#ASMEND")
                    contiguous_checks(old[fn], base, fn, comments=comments)
                    contiguous_checks(body, new, fn, comments=comments)
                    result = branch_index(a, b)
                elif cluster:
                    kind = "cluster_flow"
                    require(
                        base and "@llvm.amdgcn.cluster.id.z()" in body
                        and re.fullmatch(
                            r"; RUN: llc (?:-global-isel )?-mtriple=amdgpu12\.50 %t\.bc -o -",
                            runs[line][0].strip(),
                        ),
                        "unexpected cluster ID configuration",
                    )
                    contiguous_checks(old[fn], base, fn)
                    contiguous_checks(body, new, fn)
                    result = arithmetic_dataflow(a, b, True)
                elif (
                    kind == "changed"
                    and "-mtriple=amdgpu13.10 " in runs[line][0]
                    and ir[0].startswith("define amdgpu_kernel ")
                    and ir[-5:-3] == ["call void @func1()", "call void @func2()"]
                    and "s_get_barrier_state " in body
                ):
                    kind = "barrier_call"
                    contiguous_checks(old[fn], base, fn)
                    contiguous_checks(body, new, fn)
                    result = barrier_call(a, b)
                elif (
                    "select <2 x i1>" in body
                    and any(op.startswith(("v_bfe_i32 ", "s_bfe_i32 ")) for op in b)
                ):
                    kernel = ir[0].startswith("define amdgpu_kernel ")
                    kind = "scalar_bit_select" if kernel else "bit_select"
                    run = re.fullmatch(
                        r"; RUN: llc -mtriple=amdgpu(9\.42|11\.00)-amd-amdhsa < %s",
                        runs[line][0].strip(),
                    )
                    require(run and not target_override, "unsupported bit test target")
                    end = "s_endpgm" if kernel else "s_setpc_b64 s[30:31]"
                    ops = contiguous_checks(body, new, fn, end)
                    if output:
                        target = f"amdgpu{run[1]}-amd-amdhsa-unknown-gfx{run[1].replace('.', '')}"
                        require(
                            function_output(output(line, head_only=True)[-1], fn, target, full=True) == ops,
                            "emitted bit test disagrees with checks",
                        )
                    result = ir, ops, "selected result words", bit_select(ir, fn, b, run[1])
                elif inline_select and kind == "added":
                    kind = "select_vector"
                    require(
                        not target_override
                        and runs[line][0].strip() == "; RUN: llc -mtriple=amdgpu12.50 < %s",
                        "unsupported vector select target",
                    )
                    ir = select_vector_ir(body, fn)
                    dst = select_loop(body, new, fn)
                    ops = checks(body, new, full=True)
                    if output:
                        target = ASSEMBLY_TARGETS["amdgpu12.50"]
                        require(
                            function_output(output(line)[-1], fn, target, full=True) == ops,
                            "emitted vector select disagrees with checks",
                        )
                    result = ir, ops, "inline asm words at arbitrary index", (kind, dst)
                elif inline_select:
                    kind = "select_loop"
                    src = select_loop(old[fn], base, fn)
                    dst = select_loop(body, new, fn)
                    result = a, b, "inline asm words at arbitrary index", (32, src, dst)
                elif (
                    kind == "changed"
                    and ir[0].startswith("define amdgpu_kernel ")
                    and (
                        re.search(r"-mtriple=amdgpu(?:12\.50s?|13\.10)-(?:amd)?-amdpal ", runs[line][0])
                        and any(x.startswith("s_getreg_b32 ") for x in b)
                        and any(x.startswith(("ds_store_", "v_mad")) for x in b)
                        or "-mtriple=amdgpu12.50 " in runs[line][0]
                        and "<32 x i8>" in ir[0]
                        and any(x.startswith("v_perm_b32 ") for x in b)
                        and any(x.startswith("v_mov_b16_e32 ") for x in b)
                    )
                ):
                    kind = "scheduled"
                    contiguous_checks(old[fn], base, fn)
                    contiguous_checks(body, new, fn)
                    result = scheduled_kernel(a, b, "-mtriple=amdgpu12.50" in runs[line][0])
                elif (
                    kind == "changed"
                    and ir[0].startswith("define amdgpu_kernel ")
                    and re.search(r"-mtriple=amdgpu12\.50s?--amdpal ", runs[line][0])
                    and "ds_store_b32 v3, v1 offset:32" in b
                ):
                    kind = "lds_pointer"
                    contiguous_checks(old[fn], base, fn)
                    contiguous_checks(body, new, fn)
                    result = lds_pointer_pair(a, b)
                elif (
                    kind == "changed"
                    and ir[0].startswith(("define amdgpu_kernel ", "define amdgpu_ps "))
                    and "-mtriple=amdgpu12.50 " in runs[line][0]
                    and any(
                        x.startswith(
                            ("global_load_async_to_lds_", "tensor_load_to_lds ")
                        )
                        for x in b
                    )
                    and "; asyncmark(" in body
                    and "s_mov_b32 exec_lo, 63" in b
                ):
                    loop = any(x.startswith("s_cbranch_") for x in a + b)
                    kind = "async_loop" if loop else "async_flow"
                    require(
                        async_events(old[fn], base, fn, loop=loop)
                        == async_events(body, new, fn, loop=loop),
                        "changed async stages",
                    )
                    result = async_loop(a, b) if loop else kernel_dataflow(a, b, kernarg_xcnt=True)
                elif (
                    kind == "changed"
                    and ir[0].startswith("define amdgpu_kernel ")
                    and "-mtriple=amdgpu13.10 " in runs[line][0]
                    and (
                        any(" cfs:" in x for x in a + b)
                        or any(
                            re.match(r"buffer_atomic_(?:min|max)_num_f(?:32|64) ", x)
                            for x in b
                        )
                        or "-amdgpu-atomic-optimizer-strategy=" in runs[line][0]
                        and any(re.match(r"buffer_atomic_|ds_\w+_rtn_", x) for x in b)
                    )
                ):
                    kind = (
                        "cfs_flow"
                        if any(" cfs:" in x for x in a + b)
                        else "atomic_flow"
                    )
                    contiguous_checks(old[fn], base, fn, atomic=True)
                    contiguous_checks(body, new, fn, atomic=True)
                    result = (
                        cfs_dataflow(ir, a, b)
                        if kind == "cfs_flow"
                        else kernel_dataflow(a, b)
                    )
                elif (
                    kind == "changed"
                    and ir[0].startswith("define amdgpu_kernel ")
                    and "-mtriple=amdgpu12.50-amd-amdhsa " in runs[line][0]
                    and re.search(r" = insertelement <(?:4|8|16) x bfloat>", body)
                    and any(x.startswith("global_store_b") for x in b)
                ):
                    kind = "bf16_insert"
                    contiguous_checks(old[fn], base, fn)
                    contiguous_checks(body, new, fn)
                    result = kernel_dataflow(a, b, kernarg_xcnt=True)
                elif (
                    kind == "changed"
                    and ir[0].startswith("define amdgpu_kernel ")
                    and "-mtriple=amdgpu12.50 " in runs[line][0]
                    and any(re.match(r"buffer_atomic_\w+_f64 ", x) for x in b)
                ):
                    kind = "atomic_flow"
                    contiguous_checks(old[fn], base, fn)
                    contiguous_checks(body, new, fn)
                    result = kernel_dataflow(a, b, kernarg_xcnt=xcnt)
                elif (
                    kind == "changed"
                    and ir[0].startswith("define amdgpu_kernel ")
                    and re.search(
                        r"-mtriple=amdgpu12\.50(?:-amd-amdhsa)? ", runs[line][0]
                    )
                    and re.search(
                        r" = icmp [su][gl][te] |@llvm\.(?:minnum|maxnum)\.", body
                    )
                    and any(
                        re.match(r"[sv]_(?:m(?:in|ax)3?_|cmp_[gl][te]_[iu]64_)", x)
                        for x in b
                    )
                ):
                    kind = "minmax_flow"
                    contiguous_checks(old[fn], base, fn)
                    contiguous_checks(body, new, fn)
                    result = kernel_dataflow(a, b, kernarg_xcnt=xcnt)
                elif kind == "changed" and (
                    "-mtriple=amdgpu12.50 " in runs[line][0]
                    and ir[0].startswith("define void ")
                    and "@llvm.prefetch." in body
                    or re.search(r"-mtriple=amdgpu(?:12\.50|13\.10) ", runs[line][0])
                    and ir[0].startswith("define amdgpu_ps float ")
                    and "@llvm.amdgcn.s.prefetch.data." in body
                ):
                    kind = "prefetch"
                    shader = ir[0].startswith("define amdgpu_ps ")
                    xcnt = "-mtriple=amdgpu12.50 " in runs[line][0]
                    end = (
                        "; return to shader part epilog"
                        if shader
                        else "s_set_pc_i64 s[30:31]"
                    )
                    contiguous_checks(old[fn], base, fn, end)
                    contiguous_checks(body, new, fn, end)
                    left, src, old_events = prefetch_trace(a, shader, xcnt)
                    right, dst, new_events = prefetch_trace(b, shader, xcnt)
                    require(left == right, "different prefetch operations")
                    proof = xcnt_proof(("trace", src, dst), old_events, new_events)
                    result = a, b, "prefetch address words", proof
                elif (
                    kind == "changed"
                    and "@llvm.amdgcn.av.load.b128." in body
                    and re.search(r"-mtriple=amdgpu(?:12\.50|13\.10) ", runs[line][0])
                    and any(x.startswith("v_readfirstlane_b32 ") for x in b)
                ):
                    kind = "av_load"
                    for block, prefixes in ((old[fn], base), (body, new)):
                        contiguous_checks(
                            block, prefixes, fn, "s_set_pc_i64 s[30:31]", loop=True
                        )
                    result = av_load(a, b, "-mtriple=amdgpu12.50 " in runs[line][0])
                elif (
                    kind == "changed"
                    and "-mtriple=amdgpu12.50 " in runs[line][0]
                    and ir[0].startswith("define amdgpu_kernel ")
                    and re.search(
                        r"@llvm\.amdgcn\.(?:raw|struct)\.(?:ptr\.)?(?:atomic\.)?buffer\.load\.",
                        body,
                    )
                    and any(x.startswith("buffer_load_b") for x in b)
                    and any(x.startswith("s_cbranch_execnz ") for x in b)
                ):
                    kind = "buffer_loop"
                    contiguous_checks(old[fn], base, fn, loop=True)
                    contiguous_checks(body, new, fn, loop=True)
                    left, src, old_events = buffer_loop_inputs(a)
                    right, dst, new_events = buffer_loop_inputs(b)
                    require(left == right, "different buffer loop operations")
                    proof = xcnt_proof((32, src, dst), old_events, new_events)
                    proof = load_proof(proof, (a, b), partial=False)
                    result = a, b, "buffer inputs and loop mask updates", proof
                elif (
                    kind == "changed"
                    and "-mtriple=amdgpu13.10 " in runs[line][0]
                    and ir[0].startswith(
                        ("define amdgpu_ps <4 x float>", "define amdgpu_ps <4 x half>")
                    )
                    and any(x.startswith("image_") and "rsrcidx(" in x for x in b)
                ):
                    kind = "image_rename"
                    for block, prefixes in ((old[fn], base), (body, new)):
                        contiguous_checks(
                            block, prefixes, fn, "; return to shader part epilog"
                        )
                    result = image_rename(a, b)
                elif (
                    kind == "changed"
                    and "-mtriple=amdgpu12.50-amd-amdpal " in runs[line][0]
                    and ir[0].startswith(("define amdgpu_ps <3 x i32>", "define amdgpu_ps <12 x i8>"))
                    and any(x.startswith("s_load_") for x in b)
                ):
                    kind = "shader_words"
                    for block, prefixes in ((old[fn], base), (body, new)):
                        contiguous_checks(block, prefixes, fn, "; return to shader part epilog")
                    result = shader_words(a, b, 3 if "<3 x i32>" in ir[0].split("@")[0] else 12)
                elif (
                    kind == "changed"
                    and (
                        "-mtriple=amdgpu12.50-amd-amdhsa " in runs[line][0]
                        and (
                            ir[0].startswith("define float ")
                            and any(x.startswith("s_cvt_f32_f16 ") for x in b)
                            or ir[0].startswith("define void ")
                            and any(" = load i56, ptr addrspace(6)" in x for x in ir)
                        )
                        or "-mtriple=amdgpu12.50 " in runs[line][0]
                        and ir[0].startswith("define amdgpu_ps ")
                        and (
                            " = getelementptr " in body
                            and any(x.startswith("s_load_") for x in b)
                            or ir[0].startswith("define amdgpu_ps float ")
                            and any(x.startswith("s_buffer_load_b64 ") for x in b)
                        )
                    )
                ):
                    kind = "sgpr_rename"
                    end = (
                        "s_set_pc_i64 s[30:31]"
                        if ir[0].startswith(("define float ", "define void "))
                        else "; return to shader part epilog"
                    )
                    contiguous_checks(old[fn], base, fn, end)
                    contiguous_checks(body, new, fn, end)
                    result = scalar_rename(a, b, shader=True, xcnt=xcnt)
                elif (
                    kind == "changed"
                    and ir[0].startswith("define amdgpu_kernel ")
                    and "-mtriple=amdgpu12.50 " in runs[line][0]
                    and any(" = load <64 x i1>, ptr addrspace(4)" in x for x in ir)
                    and any(re.search(r" = [sz]ext <64 x i1> .* to <64 x i64>$", x) for x in ir)
                ):
                    kind = "bit_stores"
                    spill = "; implicit-def: $vgpr1 : SGPR spill to VGPR lane"
                    for block, prefixes in ((old[fn], base), (body, new)):
                        lines = contiguous_checks(block, prefixes, fn, comments=(spill,))
                        if spill in lines:
                            require(
                                lines.count(spill) == 1
                                and not any(re.search(r"\bv1\b", x) for x in lines[:lines.index(spill)]),
                                "late lane spill marker",
                            )
                    left, src, old_events = expanded_bit_stores(a)
                    right, dst, new_events = expanded_bit_stores(b)
                    require(left == right, "changed bit store schedule")
                    proof = xcnt_proof((32, src, dst), old_events, new_events)
                    result = a, b, "expanded bit stores", proof
                elif (
                    kind == "changed"
                    and ir[0].startswith("define amdgpu_kernel ")
                    # A deleted EXEC save belongs to the liveness check.
                    and len(a) == len(b)
                    and (
                        "-mtriple=amdgpu13.10 " in runs[line][0]
                        and any(" = mul i64 " in x for x in ir)
                        and any(x.startswith("v_mul_lo_u32 ") for x in b)
                        and any(x.startswith("global_load_b") for x in b)
                        and any(x.startswith("buffer_store_b") for x in b)
                        or any(x.startswith("global_store_b") for x in b)
                        and (
                            "-mtriple=amdgpu13.10 " in runs[line][0]
                            and any(
                                x.startswith(("v_permlane16_", "v_permlanex16_")) for x in b
                            )
                            or "-mtriple=amdgpu12.5 " in runs[line][0]
                            and any(x.startswith("s_sub_co_i32 ") for x in b)
                            and any(" = icmp ugt " in x for x in ir)
                            or "-mtriple=amdgpu12.50 " in runs[line][0]
                            and any(
                                re.search(
                                    r" = load <\d+ x i(?:1|32)>, ptr addrspace\(4\)", x
                                )
                                for x in ir
                            )
                        )
                    )
                ):
                    kind = "sgpr_rename"
                    contiguous_checks(old[fn], base, fn)
                    contiguous_checks(body, new, fn)
                    result = scalar_rename(a, b, xcnt=xcnt)
                elif split and a and "global_store_dword" in " ".join(b):
                    kind = "mul_store"
                    result = (
                        a,
                        b,
                        "address addends and store data",
                        (32, mul_store_inputs(a), mul_store_inputs(b)),
                    )
                elif split and a and " = mul i32 " in body:
                    kind = "changed"
                    left, right = arithmetic(a), arithmetic(b)
                    require(left and right, "missing multiply sequence")
                    (dst, x), (other, y) = expression(left), expression(right)
                    require(dst == other == "v0", "unexpected product register")
                    result = a, b, dst, (32, x, y)
                elif (
                    kind == "added"
                    and "@llvm.amdgcn.mulhi." in body
                    and "inttoptr " in body
                ):
                    kind = "mulhi_lds"
                    require("-mtriple=amdgpu6.00 " in runs[line][0], "expected gfx6")
                    if output:
                        target = "amdgpu6.00-unknown-unknown-unknown-gfx600"
                        require(
                            runs[line][0].strip()
                            == "; RUN: llc -mtriple=amdgpu6.00 -global-isel=0 < %s"
                            and function_output(output(line)[-1], fn, target) == b,
                            "unexpected GFX6 mulhi output",
                        )
                    result = mulhi_address(ir, b)
                elif kind == "changed" and "@llvm.amdgcn.ballot.i32" in body:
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
                        x.startswith(
                            ("v_fma_legacy_", "v_fma_dx9_zero_", "v_mad_legacy_")
                        )
                        for x in b
                    )
                ):
                    kind = "contract"
                    result = contracted_fma(ir, b)
                elif (
                    not before
                    and "@llvm.amdgcn.make.buffer.rsrc." in body
                    and runs[line][0].strip()
                    == "; RUN: llc -mtriple=amdgpu8.02-amd-amdhsa -verify-machineinstrs < %s"
                ):
                    kind = "uniform_buffer"
                    require(output, "buffer address requires llc output")
                    ops = kernel_output(
                        output(line)[-1], fn, "amdgpu8.02-amd-amdhsa-unknown-gfx802"
                    )
                    result = uniform_buffer(ir, ops, fn)
                elif (
                    kind == "added"
                    and ".s.buffer.load." in body
                    and any(x.startswith("s_buffer_load_") for x in b)
                ):
                    kind = "offset"
                    result = buffer_offsets(ir, b)
                elif (
                    "@llvm.convert.to.arbitrary.fp." in body
                    and "Float8E5M2" in body
                    and "+inf" in body
                    and runs[line][0].strip()
                    == "; RUN: llc < %s -mtriple=amdgpu9.00-amd-amdhsa"
                ):
                    kind = "bf8_constant"
                    contiguous_checks(body, new, fn, "s_setpc_b64 s[30:31]")
                    if output:
                        b = function_output(
                            output(line)[-1], fn, "amdgpu9.00-amd-amdhsa-unknown-gfx900"
                        )
                    result = bf8_constant(ir, b)
                elif (
                    "@llvm.convert.to.arbitrary.fp." in body
                    and "Float8" in body
                    and (
                        runs[line][0].strip() == "; RUN: llc -mtriple=amdgpu12.50 < %s"
                        or (
                            len(ir) == 4 and ir[0].endswith(" strictfp {")
                            and runs[line][0].strip() == "; RUN: llc -mtriple=amdgpu13.10 < %s"
                        )
                    )
                ):
                    kind = "fp8_inf"
                    require(len(new) == 1, "multiple infinity check prefixes")
                    prefix = re.escape(next(iter(new)))
                    directives = re.findall(
                        rf"^[ \t]*;[ \t]*{prefix}([\w-]*):", body, re.M
                    )
                    require(
                        directives[:2] == ["-LABEL", ""]
                        and all(d == "-NEXT" for d in directives[2:]),
                        "incomplete infinity checks",
                    )
                    if output:
                        triple = (
                            "amdgpu12.50-unknown-unknown-unknown-gfx1250"
                            if "-mtriple=amdgpu12.50 " in runs[line][0]
                            else "amdgpu13.10-unknown-unknown-unknown-gfx1310"
                        )
                        ops = function_output(output(line)[-1], fn, triple)
                        b = [x for x in ops if not x.startswith("s_delay_alu ")]
                    if ir[0].startswith("define void "):
                        extract = fp8_call
                    elif any(" = fmul " in x for x in ir):
                        extract = fp8_multiply
                    else:
                        extract = fp8_infinity
                    result = extract(ir, b)
                    yield fn, line, kind, result, ""
                    for nan in fp8_nan_cases(result):
                        yield fn, line, "fp8_nan", nan, ""
                    kind = "fp8_zero"
                    _, width, fmt, code, nan, _ = extract(ir, b, check_zero=True)[-1]
                    result = ir, b, f"{fmt} signed zeros", (kind, width, fmt, code, nan)
                elif "@llvm.convert.to.arbitrary.fp." in body and "Float8" in body:
                    kind = "fp8"
                    target = re.search(
                        r"\s-mtriple=amdgpu13\.10(-amd-amdhsa)?\s", runs[line][0]
                    )
                    require(
                        target and "strictfp" not in ir[0],
                        "software or strict FP8 conversion outside proof",
                    )
                    expected = contiguous_checks(body, new, fn, "s_set_pc_i64 s[30:31]")
                    if output:
                        triple = (
                            "amdgpu13.10-amd-amdhsa-unknown-gfx1310"
                            if target[1]
                            else "amdgpu13.10-unknown-unknown-unknown-gfx1310"
                        )
                        ops = function_output(output(line)[-1], fn, triple)
                        require(
                            ops == [x.partition(";")[0].strip() for x in expected],
                            "llc differs from FP8 checks",
                        )
                    if any(" = fmul " in x or x.startswith("call void @") for x in ir):
                        kind = "ovfl"
                        result = overflow_mode(ir, b)
                        yield fn, line, kind, result, ""
                        if any(" = fmul " in x for x in ir):
                            kind = "fp8_product"
                            result = fp8_product(ir, b)
                        else:
                            kind = "fp8_argument"
                            result = fp8_call(ir, b, gfx13=True)
                    else:
                        result = saturated_pack(ir, b)
                        _, half, fmt = fp8_conversion(ir)
                        if fmt == "bf8":
                            yield fn, line, kind, result, ""
                            kind = "bf8_snan"
                            _, _, packed, _ = result[-1]
                            pair = (kind, 16 if half else 32, packed[0])
                            result = ir, b, "BF8 model signaling NaN witness", pair
                elif kind == "added" and any(
                    x.startswith(("v_dot2c_f32_f16", "v_dot2acc_f32_f16", "v_dot2_f32_f16"))
                    for x in b
                ):
                    kind = "fdot2"
                    ops = contiguous_checks(body, new, fn, "s_setpc_b64 s[30:31]")
                    arch = fdot2(ir, fn, runs[line][0], ops)
                    if output:
                        target = f"amdgpu{arch}-unknown-unknown-unknown-gfx{arch.replace('.', '')}"
                        require(
                            function_output(output(line)[-1], fn, target, full=True) == ops,
                            "emitted DOT2 disagrees with checks",
                        )
                    result = (
                        ir, ops, "DOT2 result is non-signaling and max(x, x) is redundant",
                        (kind, arch),
                    )
                elif (
                    kind == "added"
                    and " = select i1 " in body
                    and any(x.endswith(" clamp") for x in b)
                ):
                    kind = "clamp"
                    result = clamp_select(ir, b)
                elif kind == "added" and " = fptrunc " in body and " x bfloat>" in body:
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
                elif (
                    kind == "lowering"
                    and "-mtriple=amdgpu6.00-amd-amdpal " in runs[line][0]
                    and ir[0].startswith("define amdgpu_kernel ")
                    and "s_lshl_b32 s3, s3, 16" in a
                    and any(x.startswith("s_lshl_b32 s3, s3, ") for x in b)
                ):
                    kind = "bfe_width"
                    require(
                        ir == [s for x in old[fn].splitlines() if (s := x.partition(";")[0].strip())],
                        "changed BFE source",
                    )
                    a = contiguous_checks(old[fn], base, fn)
                    b = contiguous_checks(body, new, fn)
                    if output:
                        target = "amdgpu6.00-amd-amdpal-unknown-gfx600"
                        require(
                            [kernel_output(t, fn, target) for t in output(line)] == [a, b],
                            "BFE output disagrees with checks",
                        )
                    result = bfe_width_witness(ir, a, b)
                elif kind != "changed":
                    if output and kind == "added" and re.search(
                        r"call i(?:32|64) @llvm\.amdgcn\.[su]bfe\.", body
                    ):
                        b = added_bfe_output(
                            output(line)[-1], fn, runs[line][0],
                            ir[0].startswith("define amdgpu_kernel "), b,
                        )
                    result = added(body, b)
                elif re.search(r"^define (?:amdgpu_ps )?i65 ", body, re.M):
                    arg = re.fullmatch(r"define i65 @\S+\(i65 %[-.\w]+\) \{", ir[0])
                    paired_selector = True
                    result = wide_change(a, b, live_in="v0" if arg else None)
                elif (
                    output
                    and any(x.startswith("ds_read_b64_tr_b16 ") for x in b)
                    and re.fullmatch(
                        r"; RUN: llc -global-isel=[01] -mtriple=amdgpu9\.50 < %s",
                        runs[line][0].strip(),
                    )
                ):
                    kind = "lds_output"
                    require(runs == prev, "changed LDS runs")
                    left, right = output(line)
                    slots = {} if any(" = xor <4 x i16> " in op for op in ir) else None
                    src, lhs, old_words = lds_output(left, fn, a, slots)
                    dst, rhs, new_words = lds_output(right, fn, b, slots)
                    require(len(lhs) == len(rhs), "different LDS read counts")
                    label = "ordered read addresses from shared v0"
                    # A permutation proves only a multiset equality. Retain
                    # duplicates and never report it as an ordered comparison.
                    if lhs != rhs and sorted(lhs) == sorted(rhs):
                        kind = "lds"
                        label = "read address multiset from shared v0"
                        lhs, rhs = tuple(sorted(lhs)), tuple(sorted(rhs))
                    if slots is not None:
                        kind = "lds_reduction"
                        label += " and both stored words"
                    result = src, dst, label, (32, lhs + old_words, rhs + new_words)
                elif (
                    kind == "changed"
                    and ir[0].startswith("define amdgpu_kernel ")
                    and "-mtriple=amdgpu13.10 " in runs[line][0]
                    and any(x.startswith("v_mqsad_u32_u8 ") for x in b)
                ):
                    kind = "mqsad"
                    slots = {}
                    left, src = mqsad_trace(old[fn], base, fn, slots)
                    right, dst = mqsad_trace(body, new, fn, slots)
                    require(left == right, "different MQSAD loads")
                    result = a, b, "MQSAD operands and stores", ("trace", src, dst)
                elif (
                    ir[0].startswith("define amdgpu_kernel ")
                    and kind == "changed"
                    and re.search(
                        r"-mtriple=amdgpu(?:12\.5[01](?:-(?:amd)?-amdhsa)?|13\.10) ",
                        runs[line][0],
                    )
                    and any(
                        re.match(
                            r"s_(?:mul_u64|xor_b32|lshl_b64|add_co_i32|add_co_ci_u32|cvt_f32_[iu]32) "
                            r"|s_(?:add|sub)_nc_u64 s\[|[sv]_(?:add|sub)_co_u32 (?:v0, )?s\d+, s\d+, "
                            r"|global_store_d16_hi_b16 |buffer_load_(?:u8|b128) .* null offen.* nv$"
                            r"|v_(?:msad_u8|ashr_pk_u8_i32|med3_i32|perm_pk16_b4_u4|pk_\w+) ",
                            x,
                        )
                        for x in b
                    )
                ):
                    kind = "arithmetic_flow"
                    contiguous_checks(old[fn], base, fn)
                    contiguous_checks(body, new, fn)
                    if (
                        "-mtriple=amdgpu12.51 " in runs[line][0]
                        and any(x.startswith("ds_load_2addr_b32 ") for x in b)
                        and any(x.startswith("v_pk_fma_f64 ") for x in b)
                    ):
                        kind = "lds_fma"
                        result = lds_fma(a, b)
                    elif (
                        re.fullmatch(
                            r"; RUN: llc -global-isel=[01] -mtriple=amdgpu12\.51 < %s",
                            runs[line][0].strip(),
                        )
                        and any(PACKED_SCALAR.match(x) for x in b)
                    ):
                        kind = "packed_scalar"
                        _, _, label, proof = arithmetic_dataflow(
                            packed_inputs(a), packed_inputs(b), True
                        )
                        result = a, b, label, proof
                    else:
                        result = arithmetic_dataflow(a, b, xcnt)
                else:
                    kind, result = compare_slices(a, b)
                    paired_selector = selector_run
                if output and (kind in PAIRED_ASSEMBLY or paired_selector):
                    base_line = base_lines[line]
                    pair = output(line) if line == base_line else output(line, base_line=base_line)
                    match_assembly(pair, runs[line][0], fn, old[fn], base, body, new)
            except ValueError as e:
                yield fn, line, kind, None, str(e)
            else:
                yield fn, line, kind, result, ""


def mir_operations(lines):
    # Number virtual registers in definition order. Never guess a missing use.
    names = {}

    def resolve(m):
        key = m[1]
        if m[2]:
            require(key not in names, "duplicate MIR definition")
            names[key] = f"%{len(names)}"
        require(key in names, "undefined MIR operand")
        return names[key]

    return [
        re.sub(r"\[\[(\w+)(:%\[0-9\]\+)?\]\]", resolve, x)
        for x in lines
        if not x.startswith(("bb.", "successors:", "liveins:")) and x != "{{ $}}"
    ]


def check_generic_body(doc, entry, dst):
    # Legalization may allocate fresh virtual registers. Match definitions
    # in order and use that same mapping for every operand.
    names = {}

    def resolve(m):
        key = m[1]
        if m[2]:
            require(key not in names, "duplicate emitted MIR definition")
            names[key] = f"%{len(names)}"
        require(key in names, "undefined emitted MIR operand")
        return names[key] + (m[2] or "")

    actual = re.sub(r"(%[0-9]+)(:_|:sreg_32|:sreg_64|:vgpr_32|:sgpr|:vgpr|:vcc)?", resolve, "\n".join(mir_body(doc)))
    require(actual.splitlines() == entry + dst, "llc differs from generic MIR checks")


def mir_vote(entry, src, dst):
    # Both the scalar comparison and G_TRUNC supply bit zero. A vector
    # comparison already produces the lane predicate in the VCC bank.
    scalar = entry == ["bb.0:", "liveins: $sgpr0, $sgpr1"]
    bank = "sgpr" if scalar else "vgpr"
    require(entry == ["bb.0:", f"liveins: ${bank}0, ${bank}1"], "unexpected vote inputs")
    trunc = scalar and len(src) == 3
    inputs = range(1 if trunc else 2)
    raw = [f"%{i}:_(s32) = COPY ${bank}{i}" for i in inputs]
    ops = [f"%{i}:{bank}(s32) = COPY ${bank}{i}" for i in inputs]
    if trunc:
        raw.append("%1:_(s1) = G_TRUNC %0")
    else:
        cmp = "G_ICMP intpred(ne), %0"
        raw.append(f"%2:_(s1) = {cmp}, %1")
        result = "sgpr(i32)" if scalar else "vcc(s1)"
        ops.append(f"%2:{result} = {cmp}(s32), %1")
    if scalar:
        n = len(ops)
        ops.extend([
            f"%{n}:sgpr(i32) = G_CONSTANT i32 1",
            f"%{n+1}:sgpr(i32) = G_AND %{n-1}, %{n}",
            f"%{n+2}:vcc(s1) = G_AMDGPU_COPY_VCC_SCC %{n+1}(i32)",
        ])
    call = "G_INTRINSIC_CONVERGENT intrinsic(@llvm.amdgcn.wqm.vote)"
    raw.append(f"%{len(raw)}:_(s1) = {call}, %{len(raw)-1}")
    ops.append(f"%{len(ops)}:vcc(s1) = {call}, %{len(ops)-1}(s1)")
    require(src == raw and dst == ops, "unmatched vote predicate or register bank")
    if trunc:
        return ("vote_sgpr",)
    return ("vote_scc",) if scalar else ("vote_vcc",)


def mir_field(src, dst, *, diagnose=False):
    # Generic BFX has a nonempty in-bounds field, with no modulo reduction.
    ret = re.fullmatch(
        r"(\$[vs]gpr\d+(?:_[vs]gpr\d+)?) = COPY (%\d+)\([is](32|64)\)", src[-1]
    )
    require(ret, "missing field result")
    reg, bits = ret[1], int(ret[3])
    require(reg.count("gpr") == bits // 32, "wrong register width")

    def output(ops, *, folded_mask=False):
        dynamic_width = None
        end = re.fullmatch(re.escape(reg) + rf" = COPY (%\d+)\([is]{bits}\)", ops[-1])
        require(end, "changed field destination")
        regs = {}
        constant_bits = {}
        for op in ops[:-1]:
            m = re.fullmatch(r"(%\d+):_\([is](32|64)\) = (.+)", op)
            require(m and m[1] not in regs, "invalid field definition")
            inst = m[3]
            c = re.fullmatch(r"G_CONSTANT i(32|64) (-?\d+)", inst)
            mask = re.fullmatch(r"G_AND (%\d+), (%\d+)", inst)
            field = re.fullmatch(r"G_([SU])BFX (%\d+), (%\d+)\(i32\), (%\d+)", inst)
            if c:
                require(m[2] == c[1], "wrong constant width")
                constant_bits[m[1]] = int(c[1])
                regs[m[1]] = int(c[2])
                continue
            require(int(m[2]) == bits, "wrong field width")
            if inst == "COPY " + reg:
                value = "v0"
            elif bits == 32 and reg == "$vgpr0" and inst == "COPY $vgpr1":
                value = "v1"
            elif mask or field:
                x, k, *rest = [
                    regs.get(r) for r in (mask.groups() if mask else field.groups()[1:])
                ]
                require(
                    isinstance(x, str)
                    and (isinstance(k, int) or (field and k == "v1")),
                    "unknown field input",
                )
                if field:
                    n = rest[0]
                    require(isinstance(n, int), "dynamic field width")
                    require(
                        constant_bits[field[4]] == 32
                        and (k == "v1" or constant_bits[field[3]] == 32),
                        "wrong field count width",
                    )
                    if k == "v1":
                        require(
                            dynamic_width is None and 0 < n <= bits,
                            "unsupported dynamic field",
                        )
                        dynamic_width = n
                        k = "v1.toNat"
                    elif diagnose:
                        require(
                            x == "v0"
                            and op == ops[-2]
                            and m[1] == end[1]
                            and 0 <= k < 2**32
                            and 0 < n <= bits,
                            "unsupported field diagnostic",
                        )
                        return field[1], k, n
                    else:
                        require(
                            0 <= k < k + n <= bits,
                            f"G_{field[1]}BFX offset={k} width={n} out of range for i{bits}",
                        )
                    ext = "signExtend" if field[1] == "S" else "setWidth"
                    value = f"((({x} >>> {k}).setWidth {n}).{ext} {bits})"
                else:
                    require(
                        constant_bits[mask[2]] == bits and 0 <= k < 2**bits,
                        "bad field mask",
                    )
                    if folded_mask:
                        # A contiguous low mask encodes an unsigned field at
                        # offset zero. This recovers only the folded bounds.
                        require(
                            x == "v0"
                            and op == ops[-2]
                            and m[1] == end[1]
                            and k > 0
                            and k == (1 << k.bit_length()) - 1,
                            "unsupported folded field mask",
                        )
                        return "U", 0, k.bit_length()
                    value = f"({x} &&& {k}#{bits})"
            else:
                raise ValueError(
                    "dynamic field operand"
                    if inst.startswith("COPY ")
                    else "unsupported field operation"
                )
            regs[m[1]] = value
        require(not diagnose, "expected a constant field")
        x = regs.get(end[1])
        require(isinstance(x, str), "unknown field output")
        return x, dynamic_width

    if diagnose:
        op, offset, width = output(src)
        new_op, folded, new_width = output(dst, folded_mask=True)
        require(op == new_op and width == new_width, "changed field operation")
        return "field_domain", bits, offset, width, folded
    lhs, bound = output(src)
    rhs, target_bound = output(dst)
    require(bound == target_bound, "changed dynamic field domain")
    pair = bits, lhs, rhs, "mir"
    return pair if bound is None else (*pair, bound)


def mir_exec(src, dst, body, *, wave=None):
    # Compare only EXEC and any explicitly observed saved word. The predicate
    # is shared. An incomplete CMPX check cannot identify its operand.
    def clean(line):
        return re.sub(r"\b(killed|renamable) ", "", line)

    a, b = (
        [clean(x) for x in ops if not x.startswith("DBG_VALUE ")] for ops in (src, dst)
    )
    index = next((i for i, x in enumerate(b) if x.startswith("V_CMPX_")), None)
    require(index is not None, "missing CMPX result")
    m = re.fullmatch(
        r"V_CMPX_(\w+)_nosdst_e64 (.+), implicit-def \$exec(, implicit \$mode)?, implicit \$exec",
        b[index],
    )
    require(m, "partial CMPX operand check")
    cmp = f"V_CMP_{m[1]}_e64 {m[2]}{m[3] or ''}, implicit $exec"
    indices = [i for i, x in enumerate(a) if x.endswith(" = " + cmp)]
    require(len(indices) == 1, "unmatched compare operands")
    i = indices[0]
    pred = a[i].split()[0]
    require(
        re.fullmatch(r"\$(?:vcc(?:_lo)?|sgpr\d+(?:_sgpr\d+)?)", pred),
        "unsupported comparison destination",
    )
    saved = next(
        (
            j
            for j in range(i + 1, len(a))
            if " = S_AND_SAVEEXEC_" in a[j] or " = COPY $exec" in a[j]
        ),
        None,
    )
    require(saved is not None, "missing save")
    mid = a[i + 1 : saved]
    for op in mid:
        require(
            not set(re.findall(r"sgpr\d+", pred)) & set(re.findall(r"sgpr\d+", op)),
            "live compare result",
        )
        dest = op.partition(" = ")[0]
        require(
            (
                op.startswith("BUFFER_STORE_")
                or (
                    re.fullmatch(r"(\$vgpr\d+) = V_WRITELANE_B32 0, \$sgpr\d+, \1", op)
                    and dest[1:] not in re.findall(r"vgpr\d+", m[2])
                )
                or (
                    re.fullmatch(r"\$sgpr\d+", dest)
                    and dest not in (pred, m[2].split(",")[0])
                    and dest[1:] not in re.findall(r"sgpr\d+", m[2])
                    and re.search(r" = (?:V_CMP_NE_U32_e64|S_MOV_B32|COPY) ", op)
                )
            )
            and pred not in op
            and "implicit-def" not in op,
            "untracked compare dependency",
        )
    save = a[saved].split()[0]
    require(re.fullmatch(r"\$sgpr\d+(?:_sgpr\d+)?", save), "invalid EXEC save register")
    bits = 64 if "_" in save else 32
    require(wave is None or bits == wave, "EXEC save differs from wave size")
    require(
        (pred == "$vcc" or "_sgpr" in pred) == (bits == 64), "inconsistent EXEC width"
    )
    require(
        not set(re.findall(r"sgpr\d+", save))
        & set(re.findall(r"sgpr\d+", m[2] + " " + pred)),
        "saved EXEC clobbers compare input",
    )
    ex = "$exec" if bits == 64 else "$exec_lo"
    tmp = ""
    if "SAVEEXEC" in a[saved]:
        require(
            a[saved]
            == f"{save} = S_AND_SAVEEXEC_B{bits} {pred}, implicit-def $exec, implicit-def $scc, implicit $exec",
            "unmatched SAVEEXEC",
        )
        tail = a[saved + 1 :]
    else:
        require(len(a) >= saved + 3, "missing EXEC write")
        tmp = a[saved + 1].split()[0]
        require(
            re.fullmatch(r"\$sgpr\d+_sgpr\d+" if bits == 64 else r"\$sgpr\d+", tmp)
            and a[saved : saved + 3]
            == [
                f"{save} = COPY {ex}, implicit-def {ex}",
                f"{tmp} = S_AND_B{bits} {save}, {pred}, implicit-def dead $scc",
                f"{ex} = S_MOV_B{bits}_term {tmp}",
            ],
            "unmatched EXEC conjunction",
        )
        tail = a[saved + 3 :]
    require(
        all(
            re.fullmatch(
                r"S_ENDPGM 0(?:, implicit \$sgpr\d+)?|S_CBRANCH_EXECZ %bb\.\d+, implicit \$exec|S_BRANCH %bb\.\d+",
                x,
            )
            for x in tail
        )
        and tail == b[index + 1 :],
        "unsupported successor",
    )
    retained = b[:index] == a[:i] + mid + [f"{save} = S_MOV_B{bits} {ex}"]
    live = set(re.findall(r"sgpr\d+", " ".join(tail)))
    removed = set(re.findall(r"sgpr\d+", pred + " " + tmp))
    require(not live & removed, "live EXEC predicate or AND result")
    saved_words = set(re.findall(r"sgpr\d+", save))
    require(
        retained
        or (
            not live & saved_words
            and not re.search(r"^tracksRegLiveness:\s*false", body, re.M)
            and b[:index] == a[:i] + mid
        ),
        "live or untracked save dropped",
    )
    # Observe only the wave's lane bits. CMP and CMPX share the predicate.
    cmpx = "activeMask v0 v1"
    if tmp:
        update, saved_value = f"(andB v0 ({cmpx})).1", "v0"
    else:
        result = f"(andSaveexec ({cmpx}) v0)"
        update, saved_value = result + ".exec", result + ".d"
    goals = [(update, cmpx)]
    # An in-place AND overwrites the original save. Only EXEC is shared
    # when the old output still contains a dead copy of the unmasked value.
    if retained and not saved_words & removed:
        goals.append((saved_value, "v0"))
    lhs, rhs = zip(*goals)
    return bits, lhs, rhs


def mode_trace(required, events):
    require(required, "no FP16_OVFL reads")
    return "[" + ", ".join(required) + "]", "ovflReads 0 [" + ", ".join(events) + "]"


def mir_ovfl(src, dst, owns):
    # Match operations and operands independently of inserted mode writes.
    # A hand-written setreg suppresses the normal return requirement.
    immediate = r"S_SETREG_IMM32_B32 ([01]), 1473, implicit-def \$mode, implicit \$mode"
    dynamic = "S_SETREG_B32 $sgpr0, 1473, implicit-def $mode, implicit $mode"
    explicit = any(x.startswith("S_SETREG") for x in src)
    require(src and dst, "empty mode path")
    if explicit:
        require(
            src[0] == dst[0] and not any(x.startswith("S_SETREG") for x in src[1:]),
            "unsupported explicit mode write",
        )
    require(owns or src == dst, "changed mode sequence without saturating operations")

    # In the unsupported mixed case, compare the bit requested by the
    # explicit write at the builtin with the bit the output actually reads.
    mixed = (
        len(src) == 4
        and src[0] == "S_SETREG_IMM32_B32 1, 1473, implicit-def $mode, implicit $mode"
        and " = V_CVT_PK_" in src[1] and "_sat_" not in src[1]
        and " = V_CVT_PK_" in src[2] and "_sat_" in src[2]
        and all("implicit $mode" in line for line in src[1:3])
        and src[3].startswith("S_SETPC_B64_return ")
    )

    def trace(lines, source):
        require(
            lines[-1].startswith(("S_SETPC_B64_return ", "S_ENDPGM ")),
            "missing mode exit",
        )
        ops, events, required = [], [], []
        manual = "0"
        for line in lines:
            write = re.fullmatch(immediate, line)
            if line == dynamic:
                require(
                    dynamic in src and src[0] == dst[0] == dynamic,
                    "unmatched dynamic mode write",
                )
            if write or line == dynamic:
                manual = write[1] if write else "s0"
                events.append(f"some (1473, {manual})")
                continue
            if line == "S_SETREG_IMM32_B32 0, 2177, implicit-def $mode, implicit $mode":
                events.append("some (2177, 0)")
                continue
            opcode = line.split(" = ")[-1].split()[0]
            cvt = re.fullmatch(
                r"V_CVT_PK_(FP8|BF8)_F(16|32)(_sat)?_(fake16|t16)_e64", opcode
            )
            if cvt:
                require(source or not cvt[3], "saturating pseudo still present")
                require(
                    not source or not owns or cvt[3] or mixed,
                    "mixed builtin and saturating conversions",
                )
                bit = "1" if cvt[3] else manual
            elif opcode in ("V_MUL_F32_e32", "V_ADD_F64_pseudo_e64"):
                bit = "0" if owns else manual
            elif opcode == "S_SETPC_B64_return":
                bit = None if explicit else "0"
            else:
                require(
                    opcode
                    in (
                        "V_ADD_U32_e32",
                        "V_WMMA_F32_16X16X32_F16_w32_twoaddr",
                        "S_ENDPGM",
                    )
                    and "$mode" not in line,
                    "unsupported mode use",
                )
                bit = None
            ops.append(line.replace("_sat_", "_"))
            if bit is not None:
                required.append("BitVec.ofBool s0[0]" if bit == "s0" else bit)
                events.append("none")
        return ops, required, events

    old, required, _ = trace(src, True)
    new, observed, events = trace(dst, False)
    require(old == new, "changed MIR operands or instructions")
    pair = mode_trace(required, events)
    if mixed and observed == ["0", "1"]:
        return ("mixed_ovfl", *pair)
    return pair


def mode_paths(raw, expected):
    # Accept a single block or a conditional branch over a fallthrough block.
    def paths(lines):
        labels = [x for x in lines if x.startswith("bb.")]
        if len(labels) <= 1:
            return [mir_operations(lines)]
        require(labels == ["bb.0:", "bb.1:", "bb.2:"], "unsupported mode CFG")
        edges = [
            re.sub(r"\(0x[0-9a-fA-F]+\)", "", x)
            for x in lines
            if x.startswith("successors:")
        ]
        require(
            edges == ["successors: %bb.1, %bb.2", "successors: %bb.2"],
            "unsupported mode successors",
        )
        i, j = lines.index(labels[1]), lines.index(labels[2])
        entry = mir_operations(lines[:i])
        require(
            entry
            == [
                "S_CMP_EQ_U32 $sgpr0, 0, implicit-def $scc",
                "S_CBRANCH_SCC1 %bb.2, implicit $scc",
            ],
            "unsupported mode branch",
        )
        fallthrough, join = map(mir_operations, (lines[i:j], lines[j:]))
        return [fallthrough + join, join]

    src, dst = paths(raw), paths(expected)
    require(len(src) == len(dst), "changed mode CFG")
    owns = any("_sat_" in line for line in raw)
    pairs = [mir_ovfl(a, b, owns) for a, b in zip(src, dst)]
    if any(pair[0] == "mixed_ovfl" for pair in pairs):
        require(len(pairs) == 1, "mixed mode CFG")
        return pairs[0]
    return ("List (BitVec 1)", *map(tuple, zip(*pairs)))


def mir_half(src, dst):
    # The source specifies only the low bits of an ANYEXT result.
    first = "%0:_(i32) = COPY $vgpr0"
    if src[0] == first:
        m = re.fullmatch(
            r"%2:_\(i(\d+)\) = (G_FPTO[SU]I) %1", src[2] if len(src) > 2 else ""
        )
        require(m and 1 <= int(m[1]) <= 16, "unsupported FP-to-int width")
        width, op = int(m[1]), m[2]
        tail = (
            ["S_ENDPGM 0, implicit %2"]
            if width == 1
            else ["%3:_(i32) = G_ANYEXT %2", "$vgpr0 = COPY %3"]
        )
        require(
            src == [first, "%1:_(f16) = G_TRUNC %0", src[2], *tail],
            "unsupported FP-to-int use",
        )
        tail = (
            ["%3:_(i1) = G_TRUNC %2(i16)", "S_ENDPGM 0, implicit %3(i1)"]
            if width == 1
            else ["%3:_(i32) = G_ANYEXT %2(i16)", "$vgpr0 = COPY %3(i32)"]
        )
        require(
            dst
            == [
                first,
                "%1:_(f16) = G_TRUNC %0(i32)",
                f"%2:_(i16) = {op} %1(f16)",
                *tail,
            ],
            "unmatched FP-to-int conversion",
        )
        result = "BitVec.ofInt 16 (toIntRtz x)"
        if width != 1:
            result = "high ++ " + result
        return (
            width,
            f"BitVec.ofInt {width} (toIntRtz x)",
            f"({result}).setWidth {width}",
            "fptoint",
            op == "G_FPTOSI",
        )

    first = "%0:_(s32) = COPY $vgpr0"
    signed = any("G_SITOFP" in x for x in src)
    op = "G_SITOFP" if signed else "G_UITOFP"
    require(
        src
        == [
            first,
            "%1:_(s8) = G_TRUNC %0",
            f"%2:_(f16) = {op} %1",
            "%3:_(s32) = G_ANYEXT %2",
            "$vgpr0 = COPY %3",
        ],
        "unsupported int-to-FP use",
    )
    if signed:
        seq = ["%1:_(s32) = G_SEXT_INREG %0, 8", "%2:_(s16) = G_TRUNC %1(s32)"]
        arg = "(((v0.setWidth 8).signExtend 32).setWidth 16).toInt"
    else:
        seq = [
            "%1:_(s16) = G_TRUNC %0(s32)",
            "%2:_(s16) = G_CONSTANT i16 255",
            "%3:_(s16) = G_AND %1, %2",
        ]
        arg = "(v0.setWidth 16 &&& 255#16).toNat"
    i = len(seq)
    require(
        dst
        == [
            first,
            *seq,
            f"%{i + 1}:_(f16) = {op} %{i}(s16)",
            f"%{i + 2}:_(s32) = G_ANYEXT %{i + 1}(f16)",
            f"$vgpr0 = COPY %{i + 2}(s32)",
        ],
        "unmatched int-to-FP conversion",
    )
    cast = "toInt" if signed else "toNat"
    return 16, f"toHalf (v0.setWidth 8).{cast}", f"toHalf {arg}", "inttofp", signed


def mode_body(raw, expected):
    # Complete the two partial GFX9 checks with the unchanged source
    # operands and terminator. The loop also prints an explicit successor.
    if raw[-1] == "S_BRANCH %bb.0":
        ops = {"V_FRACT_F64": raw[-3], "V_INTERP_P1LL_F16": raw[-2]}
        return [
            raw[0],
            "successors: %bb.0(0x80000000)",
            raw[1],
            *(ops.get(op, op + ", implicit-def $mode, implicit $mode") for op in expected),
            raw[-1],
        ]
    if expected[-1] == "S_ENDPGM":
        return raw
    body = [op for op in expected if op != "{{ $}}"]
    if body[0].startswith("liveins:"):
        body.insert(0, "bb.0:")
    return body


def mir_round_loop(raw, checks):
    # The checked window omits the branch. Quantify over every incoming
    # MODE so that the proof applies equally to entry and the back edge.
    denorm = "S_SETREG_IMM32_B32 3, 2305"
    require(
        len(raw) in (5, 6)
        and raw[1].startswith("liveins: ")
        and " = V_FRACT_F64_e32 " in raw[-3]
        and " = V_INTERP_P1LL_F16 " in raw[-2]
        and all("implicit $mode" in op for op in raw[-3:-1])
        and checks
        and checks[0][0] == ""
        and all(k == "-NEXT" for k, _ in checks[1:]),
        "unsupported MODE loop",
    )
    if len(raw) == 6:
        require(
            raw[2] == denorm + ", implicit-def $mode, implicit $mode"
            and checks[0][1] == denorm,
            "changed denormal write",
        )
    else:
        require(all("2305" not in op for _, op in checks), "unexpected denormal write")
    state = "v0"
    reads, observed = [], []
    for _, op in checks:
        m = re.fullmatch(r"S_SETREG_IMM32_B32 ([0-3]), (2177|2305)", op)
        if m:
            state = f"(write {state} {m[2]} {m[1]})"
        else:
            reads.append(op)
            observed.append(f"modeRoundF16F64 {state}")
    require(reads == ["V_FRACT_F64", "V_INTERP_P1LL_F16"], "changed loop consumers")
    return 64, ("0", "3"), tuple(observed), "round"


def mir_round(raw, checks, dst):
    # A partial CHECK-NOT only supports a claim about the preceding write.
    # For a complete path also check FP16_OVFL at each consumer.
    require(
        raw[:1] == ["bb.0:"] and not any(x.startswith("bb.") for x in raw[1:]),
        "unsupported MODE blocks",
    )
    if raw[-1] == "S_BRANCH %bb.0":
        return mir_round_loop(raw, checks)
    src = mir_operations(raw)
    partial = ("-LABEL", "bb.0:") in checks
    if partial:
        require(
            len(src) == 3
            and src[0].startswith("S_SETREG_IMM32_B32 ")
            and src[0].endswith(", implicit-def $mode, implicit $mode")
            and " = V_FRACT_F64_e32 " in src[1]
            and src[2] == "S_ENDPGM 0"
            and checks
            == [
                ("-LABEL", "bb.0:"),
                ("", src[0].split(", implicit")[0]),
                ("-NOT", "S_SETREG_IMM32_B32"),
                ("", "S_ENDPGM"),
            ],
            "unmatched denormal checks",
        )
        ops = src[:1]
        reads = [(None, True)]
    else:
        require(
            len(raw) == 6
            and raw[1].startswith("liveins:")
            and checks[:2] == [("", raw[1]), ("-NEXT", "{{  $}}")]
            and len(checks) == len(dst) + 2
            and all(k == "-NEXT" for k, _ in checks[1:]),
            "incomplete MODE checks",
        )
        ops = dst
        require(
            [x.split(" = ")[-1].split()[0] for x in src]
            == [
                "V_CVT_PK_FP8_F32_sat_fake16_e64",
                "V_MUL_F32_e32",
                "V_ADD_F64_pseudo_e64",
                "S_SETPC_B64_return",
            ],
            "unsupported MODE consumers",
        )
        require(
            ops[-1] == src[-1]
            and [x for x in ops if not x.startswith("S_SETREG_IMM32_B32 ")]
            == [x.replace("_sat_", "_") for x in src],
            "changed MODE consumers",
        )
        reads = [(1, False), (0, False), (0, True), (0, False)]

    state = "(write v0 2177 0)"  # DP_ROUND is RNE on entry.
    required, observed = [], []
    consumers = iter(reads)
    for line in ops:
        if line.startswith("S_SETREG_IMM32_B32 "):
            m = re.fullmatch(
                r"S_SETREG_IMM32_B32 (\d+), (1473|2177|2305), implicit-def \$mode, implicit \$mode",
                line,
            )
            require(m, "unsupported MODE write")
            value, encoding = map(int, m.groups())
            require(value < (2 if encoding == 1473 else 4), "MODE immediate too large")
            state = f"(write {state} {encoding} {value})"
            if not partial:
                continue
        overflow, rounding = next(consumers)
        if overflow is not None:
            required.append(str(overflow))
            observed.append(f"(if modeFp16Ovfl {state} then 1 else 0)")
        if rounding:
            required.append("0")
            observed.append(f"modeRoundF16F64 {state}")
    return 64, tuple(required), tuple(observed), "round"


def tracking_fact(reg, bits="?" * 32, sign=1, nz=0):
    return f"{reg}:_ KnownBits:{bits} SignBits:{sign} IsKnownNeverZero:{nz}"


def mir_minmax(raw, expected):
    require(
        raw[:2] == ["bb.0:", "liveins: $vgpr0, $vgpr1, $vgpr2"]
        and len(raw) == len(expected) + 2,
        "missing minmax inputs or facts",
    )
    regs, lhs, rhs = {}, [], []
    for op, fact in zip(raw[2:], expected):
        inst = re.fullmatch(r"(%\w+):_\(s32\) = (.+)", op)
        require(inst and inst[1] not in regs, "invalid minmax definition")
        dst, expr = inst.groups()
        copy = re.fullmatch(r"COPY \$vgpr([012])", expr)
        mask = re.fullmatch(r"G_AND (%\w+), (%\w+)", expr)
        sext = re.fullmatch(r"G_SEXT_INREG (%\w+), (8|16)", expr)
        select = re.fullmatch(
            r"G_AMDGPU_([SU])(MIN3|MAX3) (%\w+), (%\w+), (%\w+)", expr
        )
        require(
            all(
                k in regs and "MinMax.lane" not in regs[k]
                for k in re.findall(r"%\w+", expr)
            ),
            "undefined or nested minmax operand",
        )
        if copy:
            result = "v" + copy[1]
        elif expr == "G_CONSTANT i32 255":
            require(
                fact == tracking_fact(dst, "0" * 24 + "1" * 8, 24, 1),
                "wrong mask facts",
            )
            regs[dst] = "255"
            continue
        elif mask and regs[mask[2]] == "255":
            result = f"({regs[mask[1]]} &&& 255)"
        elif sext:
            result = f"(({regs[sext[1]]}.setWidth {sext[2]}).signExtend 32)"
        elif select:
            args = " ".join(regs[x] for x in select.groups()[2:])
            signed = "true" if select[1] == "S" else "false"
            result = f"(MinMax.lane .{select[2].lower()} {signed} false {args})"
        else:
            raise ValueError("unsupported minmax operand")
        regs[dst] = result
        if fact == tracking_fact(dst):
            # All unknown bits and one sign bit impose no restriction.
            continue
        if fact == tracking_fact(dst, "0" * 24 + "?" * 8, 24):
            lhs.append(f"({result} &&& 255)")
        elif fact == tracking_fact(dst, sign=17):
            lhs.append(f"({result}.setWidth 16).signExtend 32")
        elif fact == tracking_fact(dst, sign=25):
            lhs.append(f"({result}.setWidth 8).signExtend 32")
        else:
            raise ValueError("unsupported minmax facts")
        rhs.append(result)
    require(any(x.startswith("(MinMax.lane ") for x in rhs), "no minmax result facts")
    return 32, tuple(lhs), tuple(rhs), "minmax"


def mir_mulhi(raw, expected):
    # A run of leading zeroes implies at least that many sign bits.
    # IsKnownNeverZero:0 makes no assertion about a particular input.
    m = re.fullmatch(
        r"bb\.0: liveins: \$vgpr0(, \$vgpr1)? (%\w+):_\(s32\) = COPY \$vgpr0 "
        r"(%\w+):_\(s32\) = (COPY \$vgpr1|G_CONSTANT i32 255) "
        r"(%\w+):_\(s32\) = G_INTRINSIC intrinsic\(@llvm\.amdgcn\.mulhi\.([iu])24\), "
        r"\2\(s32\), \3\(s32\) \$vgpr0 = COPY \5",
        " ".join(raw),
    )
    require(m and len({m[2], m[3], m[5]}) == 3, "unsupported mulhi data flow")
    constant = m[4].startswith("G_CONSTANT")
    signed = m[6] == "i"
    require(
        bool(m[1]) != constant and not (constant and signed), "unsupported mulhi inputs"
    )

    facts = [
        tracking_fact(m[2]),
        tracking_fact(m[3], "0" * 24 + "1" * 8, 24, 1)
        if constant
        else tracking_fact(m[3]),
    ]
    if constant:
        facts.append(tracking_fact(m[5], "0" * 32, 32))
        pair = (32, "(integerMulLane 24 false true false v0 0xff)", "0")
    elif signed:
        facts.append(tracking_fact(m[5], sign=17))
        prod = "(integerMulLane 24 true true false v0 v1)"
        pair = (32, f"(({prod} <<< 16).sshiftRight 16)", prod)
    else:
        facts.append(tracking_fact(m[5], "0" * 16 + "?" * 16, 16))
        prod = "(integerMulLane 24 false true false v0 v1)"
        pair = (32, f"({prod} &&& 0xffff)", prod)
    require(facts == expected, "unsupported mulhi facts")
    return pair


def exec_output(src, old, new, check):
    def block(doc):
        parts = re.split(r"^body:[ \t]*\|[ \t]*$", doc, flags=re.M)
        require(len(parts) == 2, "missing EXEC body")
        lines = [s.strip() for s in parts[1].splitlines() if s.strip()]
        require(
            len(lines) >= 3
            and lines[0] == "bb.0:"
            and lines[1].startswith("liveins: "),
            "unsupported EXEC block",
        )
        return lines

    raw, left, right = map(block, (src, old, new))
    require(
        raw[:2] == left[:2] == right[:2]
        and " = V_CMP_" in raw[2]
        and left[:-2] == right[:-1]
        and left[-1] == right[-1]
        and right[-1].startswith(check + ", ")
        and " = S_MOV_B64 $exec" in left[-2],
        "expected only a dropped EXEC save before the final CMPX",
    )
    # Check both emitted forms against the same source. No later instruction
    # can consume the saved word in this single-block slice.
    mir_exec(raw[2:], left[2:], src, wave=64)
    pair = mir_exec(raw[2:], right[2:], src, wave=64)
    return raw, right, "final EXEC after dropping " + left[-2], pair


def mir_clause(src, dst, limit):
    # Encode a store by its byte offset and a NOP by none. All other
    # operands are fixed, so flattening must preserve the entire sequence.
    def instruction(line):
        if line == "S_NOP 0":
            return "none"
        store = re.fullmatch(
            r"SCRATCH_STORE_DWORD_ST \$vgpr0, (\d+), 0, implicit \$exec, implicit \$flat_scr",
            line,
        )
        require(store, "unsupported clause instruction")
        return f"some {int(store[1])}"

    source = tuple(map(instruction, src))
    flat, bundles = [], []
    ops = iter(dst)
    for op in ops:
        if op != "BUNDLE implicit $vgpr0, implicit $exec, implicit $flat_scr {":
            flat.append(instruction(op))
            continue
        clause = re.fullmatch(r"S_CLAUSE (\d+)", next(ops, ""))
        require(clause, "missing clause length")
        start = len(flat)
        for line in ops:
            if line == "}":
                break
            flat.append(instruction(line))
        else:
            raise ValueError("unterminated clause")
        require(
            len(flat) >= start + 2 and "none" not in (flat[start], flat[-1]),
            "expected stores at both ends of clause",
        )
        bundles.append((int(clause[1]), len(flat) - start))
    require(bundles and source, "missing hard clause or input")
    return "clause", source, tuple(flat), tuple(bundles), limit


def checked_block(name, body, prefix, liveins=None, actual=None):
    raw = [
        s.strip()
        for s in body.splitlines()
        if s.strip() and not s.lstrip().startswith((";", "#"))
    ]
    checks = re.findall(
        rf"^[ \t]*; {re.escape(prefix)}(-[A-Z][\w-]*|): +(.+)$", body, re.M
    )
    require(
        len(raw) >= 4
        and raw[:3] == ["name: " + name, "body: |", "bb.0:"]
        and raw[3].startswith("liveins: ")
        and (liveins is None or raw[3] == liveins)
        and checks[:3] == [("-LABEL", raw[0]), ("", raw[3]), ("-NEXT", "{{  $}}")]
        and all(k == "-NEXT" for k, _ in checks[3:]),
        "incomplete MIR checks",
    )
    dst = [op for _, op in checks[3:]]
    if actual is not None:
        require(mir_body(actual[name]) == raw[2:4] + dst, "llc differs from MIR checks")
    return raw[4:], dst


def mir_wait(src, dst, arch, expert):
    # Check a single opaque asm and the first non-VALU access. The mode
    # setup and unrelated entry waits must precede the asm.
    entry = ["S_WAIT_LOADCNT_DSCNT .Loadcnt_0_Dscnt_0"]
    if expert:
        entry.insert(
            0, "S_SETREG_IMM32_B32 2, 2074, implicit-def $mode, implicit $mode"
        )
    if arch == "12.00":
        entry.extend(["S_WAIT_EXPCNT 0", "S_WAIT_SAMPLECNT 0", "S_WAIT_BVHCNT 0"])
    entry.append("S_WAIT_KMCNT 0")
    require(len(src) >= 3 and src[-1] == "S_ENDPGM 0", "unsupported wait block")
    wait = "S_WAITCNT_DEPCTR .VaVdst_0"
    observed = dst == entry + src[:-2] + [wait] + src[-2:]
    require(observed or dst == entry + src, "misplaced wait or changed instructions")

    def regs(operand, size):
        words = tuple(map(int, re.findall(r"vgpr(\d+)", operand)))
        require(
            len(words) == size
            and all(w == words[0] + i and w < 256 for i, w in enumerate(words)),
            "invalid VGPR tuple",
        )
        return words

    vgpr = r"\$vgpr\d+(?:_vgpr\d+)?"
    asm = re.fullmatch(
        rf'INLINEASM &"[^"]+", sideeffect attdialect, regdef:(VGPR_32|VReg_64), def ({vgpr}), reguse:\1, ({vgpr})',
        src[0],
    )
    if asm:
        size = 1 if asm[1] == "VGPR_32" else 2
        writes, reads = regs(asm[2], size), regs(asm[3], size)
    else:
        require(
            re.fullmatch(
                r'INLINEASM &"[^"]+", sideeffect attdialect, regdef:SReg_32, def \$sgpr\d+',
                src[0],
            ),
            "unsupported asm operands",
        )
        writes = reads = ()

    store = re.fullmatch(
        rf"GLOBAL_STORE_DWORD(X2)? ({vgpr}), ({vgpr}), 0, 0, implicit \$exec", src[-2]
    )
    load = re.fullmatch(
        rf"({vgpr}) = GLOBAL_LOAD_DWORD ({vgpr}), 0, 0, implicit \$exec", src[-2]
    )
    use = define = ()
    if store:
        use = regs(store[2], 2) + regs(store[3], 2 if store[1] else 1)
    elif load:
        define, use = regs(load[1], 1), regs(load[2], 2)

    # VALU consumers do not require this wait. Reject intervening VALUs
    # with their own hazards instead of assuming the asm is their only cause.
    for op in src[1:-2] if store or load else src[1:-1]:
        valu = re.fullmatch(
            rf"({vgpr}) = (V_ADD_F32_e32|V_EXP_F32_e32|V_DOT2_F32_F16|V_FMA_F64_e64) ((?:(?:[08]|{vgpr}), )*(?:0|{vgpr})), implicit \$mode, implicit \$exec",
            op,
        )
        require(valu, "unsupported intervening instruction")
        size = 2 if valu[2] == "V_FMA_F64_e64" else 1
        defs = regs(valu[1], size)
        uses = [r for operand in re.findall(vgpr, valu[3]) for r in regs(operand, size)]
        require(
            not set(defs).intersection(writes + reads + use + define)
            and not set(uses).intersection(define),
            "interfering VALU",
        )
    return "wait", expert, reads, writes, use, define, observed


# LLVM opcode spellings only. RjIsa checks tuple sizes and completion order.
VALU_OPS = {
    "V_SQRT_F64_e32": "sqrt64",
    "V_CVT_F64_I32_e32": "cvt64",
    "V_FMAC_F64_e32": "fmac64",
    "V_MIN_U64_e64": "minU64",
    "V_MUL_U64_e64": "mulU64",
    "V_WMMA_F64_16X16X4_F64_w32_twoaddr": "wmmaF64",
    "V_MUL_LO_U32_e64": "mul32",
    "V_MUL_HI_U32_e64": "mul32",
    "V_LSHLREV_B64_pseudo_e64": "int64",
    "V_LSHRREV_B64_e64": "int64",
    "V_ADD_U64_e64": "int64",
    "V_MOV_B64_e64": "int64",
    "V_WMMA_F32_16X16X64_FP8_FP8_w32_twoaddr": "wmmaFp8",
    "V_WMMA_SCALE_F32_16X16X128_F8F6F4_f8_f8_w32_threeaddr": "wmmaScale",
    "V_WMMA_SCALE_F32_16X16X128_F8F6F4_f8_f8_w32_twoaddr": "wmmaScale",
    "V_MOV_B32_e32": "mov32",
    "V_ADD_F32_e32": "add32",
    "V_DOT4_I32_IU8": "dot4",
    "V_ADD_F64_pseudo_e64": "add64",
    "V_EXP_F32_e32": "exp32",
    "V_SQRT_F32_e32": "sqrt32",
    "V_DOT2C_F32_F16_e32": "dot2c",
    "V_WMMA_F32_16X16X4_F32_w32_twoaddr": "wmmaF32",
    "V_WMMA_F16_16X16X64_FP8_FP8_w32_twoaddr": "wmmaF16",
    "V_WMMA_BF16F32_16X16X32_BF16_w32_twoaddr": "wmmaBf16F32",
    "V_WMMA_F32_16X16X32_BF16_w32_twoaddr": "wmmaBf16",
    "V_SWMMAC_I32_16X16X128_IU8_w32_twoaddr": "swmmacI32",
    "V_SWMMAC_BF16F32_16X16X64_BF16_w32_twoaddr": "swmmacBf16F32",
    "V_WMMA_F32_32X16X128_F4_w32_twoaddr": "wmmaF4",
}


def valu_event(op, target="gfx1250"):
    vgpr = r"\$vgpr\d+(?:_vgpr\d+)*"
    pair = r"\$vgpr\d+_vgpr\d+"

    def regs(text):
        return tuple(map(int, re.findall(r"vgpr(\d+)", text)))

    # A compare writes an SGPR but contributes a VA_VDST event.
    cmp = re.fullmatch(
        rf"\$sgpr\d+ = (?:V_CMP_EQ_U64_e64 {pair}, {pair}, |"
        rf"V_CMP_EQ_F64_e64 0, {pair}, 0, {pair}, 0, implicit \$mode, )implicit \$exec",
        op,
    )
    if cmp:
        return f"cmp64 .{target}", regs(op), ()
    if re.fullmatch(
        r"V_WMMA_LD_SCALE_PAIRED_B32 undef \$vgpr\d+, undef \$vgpr\d+, "
        r"0, 0, 0, 0, 0, 0, implicit \$exec",
        op,
    ):
        return "ldScale", regs(op), ()
    dpp = re.fullmatch(
        r"(\$vgpr\d+) = V_EXP_F32_e64_dpp undef \1, 0, (\$vgpr\d+), "
        r"0, 0, 257, 15, 15, 0, implicit \$mode, implicit \$exec",
        op,
    )
    if dpp:
        return "exp32", regs(dpp[2]), regs(dpp[1])
    dual = re.fullmatch(
        rf"({pair}, \$vgpr\d+) = V_DUAL_ADD_F64_pseudo_e32_X_ADD_F32_e32_e96_gfx1250 "
        rf"(0, {pair}, 0, {pair}, 0, \$vgpr\d+, 0, \$vgpr\d+)"
        r"(?:, implicit \$mode, implicit \$exec){3}",
        op,
    )
    if dual:
        return "dual64_32", regs(dual[2]), regs(dual[1])
    dual = re.fullmatch(
        r"(\$vgpr\d+, \$vgpr\d+) = V_DUAL_ADD_F32_e32_X_ADD_F32_e32_gfx1250 "
        r"((?:\$vgpr\d+, ){3}\$vgpr\d+), implicit \$mode, implicit \$exec",
        op,
    )
    if dual:
        return "dual32", regs(dual[2]), regs(dual[1])
    m = re.fullmatch(
        rf"({vgpr}) = (\w+) ((?:(?:{vgpr}|[018]), )+)(?:implicit \$mode, )?implicit \$exec",
        op,
    )
    require(m and m[2] in VALU_OPS, "unsupported VA_VDST event")
    dst, kind = regs(m[1]), VALU_OPS[m[2]]
    require(dst == tuple(range(dst[0], dst[0] + len(dst))), "bad VALU tuple")
    require(kind != "wmmaF64" or target == "gfx1251", "unsupported F64 WMMA target")
    if kind in ("mul32", "int64"):
        kind += f" .{target}"
    return kind, regs(m[3]), dst


def vmem_operands(op):
    address = r"\$vgpr(\d+)_vgpr(\d+)"
    load = re.fullmatch(
        rf"\$vgpr(\d+) = GLOBAL_LOAD_DWORD {address}, 0, 0, implicit \$exec"
        r"(?: :: \(load \(s32\), addrspace 1\))?",
        op,
    ) or re.fullmatch(
        rf"\$vgpr(\d+) = BUFFER_LOAD_DWORD_ADDR64 {address}, "
        r"\$sgpr\d+_sgpr\d+_sgpr\d+_sgpr\d+, 0, 0, 0, 0, implicit \$exec",
        op,
    )
    if load:
        dst, lo, hi = map(int, load.groups())
        reads, defs = (lo, hi), (dst,)
    else:
        copy = re.fullmatch(
            rf"GLOBAL_LOAD_ASYNC_TO_LDS_B32 \$vgpr(\d+), {address}, 0, 0, "
            r"implicit-def \$asynccnt, implicit \$exec, implicit \$asynccnt"
            r" :: \(load \(s32\), addrspace 1\), \(store \(s32\), addrspace 3\)",
            op,
        )
        store = re.fullmatch(
            rf"GLOBAL_STORE_DWORD {address}, \$vgpr(\d+), 0, 0, implicit \$exec"
            r" :: \(store \(s32\), addrspace 1\)",
            op,
        )
        require(copy or store, "unsupported VMEM access")
        if copy:
            data, lo, hi = map(int, copy.groups())
        else:
            lo, hi, data = map(int, store.groups())
        reads, defs = (lo, hi, data), ()
    require(hi == lo + 1, "bad VMEM address tuple")
    return reads, defs


def vmem_wait(path):
    # One immediate move between a pending VMEM read and/or a VMEM use.
    moves = [i for i, op in enumerate(path) if " = V_MOV_" in op]
    require(len(moves) == 1, "expected one move")
    i = moves[0]
    mov = re.fullmatch(r"\$vgpr(\d+) = V_MOV_B32_e32 1, implicit \$exec", path[i])
    require(mov, "unsupported VMEM move")
    reads = defs = consumers = ()
    waits = {
        "S_WAIT_XCNT 0": ".xcnt",
        "S_WAITCNT_DEPCTR .VmVsrc_0": ".vmVsrc",
        "S_WAITCNT_DEPCTR .VaVdst_0": ".vaVdst",
    }

    def extract(ops):
        require(all(op in waits for op in ops), "unsupported VMEM wait")
        return tuple(waits[op] for op in ops)

    if i:
        reads, defs = vmem_operands(path[0])
    if i + 1 < len(path):
        consumers, result = vmem_operands(path[-1])
        require(not defs and not result, "unsupported VMEM result dependency")
    prior, post = extract(path[1:i]), extract(path[i + 1 : -1])
    return "vmem_wait", reads, defs, int(mov[1]), consumers, prior, post


def ordered_wait(path, target="gfx1250"):
    # A wait can cover several later accesses. Take a snapshot at each
    # wait, never counting instructions issued after it toward its bound.
    # Before the first wait the completed prefix is empty. Access.safe
    # must establish independence for every such access.
    events, waited, goals = [], (0, 0), []
    pending_load = False
    for op in path:
        wait = re.fullmatch(r"S_WAITCNT_DEPCTR \.VaVdst_(\d+)", op)
        store = re.fullmatch(
            r"DS_WRITE_B32_gfx9 \$vgpr(\d+), \$vgpr(\d+), 0, 0, implicit \$exec", op
        )
        load = re.fullmatch(
            r"\$vgpr(\d+) = DS_READ_B32_gfx9 \$vgpr(\d+), 0, 0, implicit \$exec", op
        )
        if wait:
            waited = len(events), int(wait[1])
        elif op == "S_WAIT_LOADCNT 0":
            require(pending_load, "unexpected load wait")
            pending_load = False
        elif store or load or " = GLOBAL_LOAD_DWORD " in op:
            if store or load:
                uses = set(map(int, store.groups())) if store else {int(load[2])}
                defs = set() if store else {int(load[1])}
            else:
                # Only serialized loads after the VALU producers are modeled.
                require(not pending_load, "unwaited previous load")
                uses, defs = map(set, vmem_operands(op))
                pending_load = True
            goals.append((tuple(events), *waited, tuple(sorted(uses)), tuple(sorted(defs))))
        elif op != "S_NOP 0":
            require(not pending_load, "VALU after pending load")
            events.append(valu_event(op, target))
    return goals


ORDERED_RUN = (
    "llc -mtriple=amdgpu12.50 -amdgpu-expert-scheduling-mode"
    " -run-pass=si-insert-waitcnts %s -o - | FileCheck %s"
)


ORDERED_RUNS = {
    ORDERED_RUN.replace("12.50", "12.00") + " --check-prefix=GFX12": (
        "amdgpu12.00",
        None,
        "GFX12",
    ),
    ORDERED_RUN + " --check-prefix=GFX1250": ("amdgpu12.50", None, "GFX1250"),
    ORDERED_RUN: ("amdgpu12.50", "gfx1250", "CHECK"),
    ORDERED_RUN.replace("12.50", "12.51"): ("amdgpu12.51", "gfx1251", "CHECK"),
    **{
        ORDERED_RUN.replace("amdgpu12.50", spec)
        + " --check-prefixes=CHECK,"
        + target.upper(): (spec.split()[0], target, target.upper())
        for spec, target in (
            ("amdgpu12.50", "gfx1250"),
            ("amdgpu12.50s", "gfx1250"),
            ("amdgpu12.51", "gfx1251"),
            ("amdgcn-amd-amdhsa -mcpu=gfx12-5-generic", "generic"),
        )
    },
}


def ordered_paths(name, body, emitted=None, header=None):
    raw = [
        s.strip()
        for s in body.splitlines()
        if s.strip() and not s.lstrip().startswith((";", "#"))
    ]
    loop = False
    untracked = raw[1:4] == ["tracksRegLiveness: false", "body: |", "bb.0:"]
    if untracked:
        del raw[1]
    if untracked and "bb.1:" not in raw:
        checks = re.findall(r"^ *; CHECK(-[\w-]+|): +(.+)$", body, re.M)
        require(
            raw[0] == "name: " + name
            and len(checks) > 1
            and checks[0] == ("-LABEL", raw[0])
            and checks[1][0] == ""
            and all(k == "-NEXT" for k, _ in checks[2:]),
            "incomplete MIR checks",
        )
        src, dst = raw[3:], [s for _, s in checks[1:]]
        expected = raw[2:3] + dst
    elif "bb.1:" not in raw:
        src, dst = checked_block(name, body, "CHECK")
        expected = raw[2:4] + dst
    else:
        checks = re.findall(r"^ *; CHECK(-[\w-]+|): +(.+)$", body, re.M)
        require(
            raw[:3] == ["name: " + name, "body: |", "bb.0:"]
            and checks[:2] == [("-LABEL", raw[0]), ("", raw[2])]
            and all(k == "-NEXT" for k, _ in checks[2:]),
            "incomplete CFG checks",
        )
        src = raw[2:]
        dst = [s for _, s in checks[1:] if s != "{{  $}}"]
        expected = dst
        diamond = [
            "successors: %bb.2(0x40000000), %bb.1(0x40000000)",
            "successors: %bb.3(0x80000000)",
            "successors: %bb.3(0x80000000)",
        ]
        edges = [s for s in dst if s.startswith("successors:")]
        loop = edges == [
            "successors: %bb.1(0x80000000)",
            "successors: %bb.3(0x40000000), %bb.2(0x40000000)",
            "successors: %bb.1(0x80000000)",
        ]
        if not untracked:
            require(loop or edges == diamond, "unsupported CFG")
            dst = [s for s in dst if not s.startswith("successors:")]
    if emitted is not None:
        require(mir_body(emitted) == expected, "llc differs from MIR checks")
    entry = [
        "S_SETREG_IMM32_B32 2, 2074, implicit-def $mode, implicit $mode",
        "S_WAIT_LOADCNT_DSCNT .Loadcnt_0_Dscnt_0",
        "S_WAIT_KMCNT 0",
    ]
    if header == "GFX12":
        entry[2:2] = ["S_WAIT_EXPCNT 0", "S_WAIT_SAMPLECNT 0", "S_WAIT_BVHCNT 0"]
    start = 2 if "bb.1:" in raw else 0
    end = start + len(entry)
    require(dst[start:end] == entry, "missing expert mode setup")
    ops = dst[:start] + dst[end:]
    if not header:
        ops = [s.removeprefix("early-clobber ") for s in ops]
    if start and untracked:
        # Keep explicit successor lists in place when comparing the MIR.
        ops = [
            re.sub(r"\(0x[0-9a-fA-F]+\)", "", s) if s.startswith("successors:") else s
            for s in ops
        ]
    if header:
        require(start and untracked, "expected loop header")
        return src, dst, [ops]
    if not start and any("GLOBAL_" in op or "BUFFER_" in op for op in src):
        require(
            not any(op.startswith("S_WAIT") for op in src)
            and [op for op in ops if not op.startswith("S_WAIT")] == src,
            "changed VMEM block",
        )
        return src, dst, [ops]
    # Match explicit waits in place, allowing additional waits between
    # source instructions. ordered_wait checks each inserted threshold.
    pos = 0
    for op in ops:
        if pos < len(src) and op == src[pos]:
            pos += 1
        else:
            require(op.startswith("S_WAITCNT_DEPCTR "), "changed wait block")
    require(pos == len(src) and ops and ops[-1] == "S_ENDPGM 0", "changed wait block")
    if not start:
        return src, dst, [ops[:-1]]
    blocks = []
    require(ops[0] == "bb.0:", "missing entry block")
    for s in ops[:-1]:
        if s == f"bb.{len(blocks)}:":
            blocks.append([])
        elif s.startswith("liveins: "):
            continue
        else:
            blocks[-1].append(s)
    if untracked:
        require(len(blocks) == 3, "unsupported block count")
        first, middle, last = blocks
        split = "successors: %bb.1, %bb.2"
        if first[:1] == [split]:
            require(
                first[-1] == "S_CBRANCH_SCC1 %bb.2, implicit undef $scc"
                and middle[:1] == ["successors: %bb.2"],
                "unsupported join",
            )
            return src, dst, [first[1:-1] + arm + last for arm in ([], middle[1:])]
        require(
            first[:1] == ["successors: %bb.1"]
            and middle[:1] == [split]
            and middle[-1] == "S_CBRANCH_SCC1 %bb.1, implicit undef $scc"
            and not last
            and len(middle) >= 4
            and middle[-2].startswith("DS_WRITE_B32_gfx9 "),
            "unsupported self-loop",
        )
        # The first iteration must discharge all entry dependencies. Later
        # iterations cannot create new ones if the store operands are invariant.
        operands = set(map(int, re.findall(r"vgpr(\d+)", middle[-2])))
        for op in middle[1:-2]:
            if not op.startswith("S_WAITCNT_DEPCTR "):
                require(operands.isdisjoint(valu_event(op)[2]), "loop interference")
        return src, dst, [first[1:] + middle[1:-1]]
    require(len(blocks) == 4, "unsupported block count")
    if loop:
        require(
            blocks[0][-1:] == ["S_BRANCH %bb.1"]
            and blocks[1] == ["S_CBRANCH_SCC0 %bb.3, implicit undef $scc"]
            and blocks[2][-1:] == ["S_BRANCH %bb.1"],
            "unsupported loop",
        )
        # Erase any number of iterations only when the body consists of
        # VALUs with no exit memory conflicts. These can only add pending events.
        touched = set()
        for op in blocks[2][:-1]:
            _, reads, writes = valu_event(op)
            touched.update(reads + writes)
        for op in blocks[3]:
            if "DS_" in op or " = GLOBAL_LOAD_DWORD " in op:
                require(
                    touched.isdisjoint(map(int, re.findall(r"vgpr(\d+)", op))),
                    "loop interference",
                )
        return src, dst, [blocks[0][:-1] + blocks[3]]
    require(
        blocks[0][-1:] == ["S_CBRANCH_SCC0 %bb.2, implicit undef $scc"]
        and blocks[1][-1:] == ["S_BRANCH %bb.3"],
        "unsupported branches",
    )
    return (
        src,
        dst,
        [blocks[0][:-1] + arm + blocks[3] for arm in (blocks[1][:-1], blocks[2])],
    )


def explicit_wait(src, path, target):
    # With no DS conflict an explicit wait can still constrain execution.
    # Check its position and threshold, and count both scale increments.
    def position(ops):
        require(
            len(ops) >= 3 and ops[-1].startswith("DS_WRITE_B32_gfx9 "), "missing store"
        )
        wait = re.fullmatch(r"S_WAITCNT_DEPCTR \.VaVdst_(\d+)", ops[-2])
        require(wait, "missing explicit wait")
        return len(ops) - 2, int(wait[1])

    before, after = position(src[:-1]), position(path)
    events = tuple(valu_event(op, target) for op in path[:-2])
    uses = tuple(map(int, re.findall(r"vgpr(\d+)", path[-1])))
    return "explicit_wait", before, after, events, uses


def loop_wait(src, dst):
    # These explicit waits constrain the loop even when the DS store reads
    # independent registers. Check both incoming edges, including side fields.
    def split(ops):
        require(
            ops[:2] == ["bb.0:", "successors: %bb.1"]
            and ops[5:7] == ["bb.1:", "successors: %bb.1, %bb.2"]
            and ops[-3:]
            == ["S_CBRANCH_SCC1 %bb.1, implicit undef $scc", "bb.2:", "S_ENDPGM 0"],
            "unsupported wait loop",
        )
        first = re.fullmatch(r"S_WAITCNT_DEPCTR \.VaVdst_(\d+)", ops[4])
        waits = ops[7:-6]
        if waits[:1] == ["S_WAITCNT_DEPCTR .VmVsrc_0"]:
            waits = waits[1:]
            side = "VmVsrc_0"
        else:
            side = None
        require(first and len(waits) == 1, "missing loop wait")
        wait = re.fullmatch(
            r"S_WAITCNT_DEPCTR \.VaVdst_(\d+)(?:_(VmVsrc_0|SaSdst_0))?", waits[0]
        )
        require(wait and not (side and wait[2]), "unsupported loop wait fields")
        fields = (None, "VmVsrc_0", "SaSdst_0").index(side or wait[2])
        return (int(first[1]), int(wait[1]), fields), ops[2:4] + ops[-6:-3]

    before, original = split(src)
    after, ops = split(dst)
    require(original == ops, "changed loop instructions")
    store = re.fullmatch(
        r"DS_WRITE_B32_gfx9 \$vgpr(\d+), \$vgpr(\d+), 0, 0, implicit \$exec", ops[2]
    )
    require(store, "missing loop store")

    def events(path):
        result = tuple(valu_event(op) for op in path)
        require(
            all(op in ("mov32", "exp32") for op, _, _ in result),
            "unsupported loop producer",
        )
        return result

    return (
        "loop_wait",
        before,
        after,
        events(ops[:2]),
        events(ops[3:]),
        tuple(map(int, store.groups())),
    )


def ordered_cases(blocks, line, actual=None, target="gfx1250", prefix="CHECK"):
    for name, body in blocks.items():
        try:
            emitted = actual[name] if actual is not None else None
            if target is None:
                # Header runs select a single prefix, without common CHECK lines.
                require(
                    not re.search(r"^ *; CHECK[-:]", body, re.M),
                    "ambiguous loop checks",
                )
            if prefix != "CHECK":
                body = re.sub(rf"^( *; ){prefix}(?=[-:])", r"\1CHECK", body, flags=re.M)
            if target is None:
                src, dst, paths = ordered_paths(name, body, emitted, header=prefix)
                pair = loop_wait(src, paths[0])
                yield (
                    name,
                    line,
                    "mir_ordered",
                    (src, dst, "loop wait preservation", pair),
                    "",
                )
                continue
            src, dst, paths = ordered_paths(name, body, emitted)
            if (
                len(paths) == 1
                and src
                and src[-1] != "S_ENDPGM 0"
                and any(" = V_MOV_" in op for op in src)
            ):
                pair = vmem_wait(paths[0])
                yield (
                    name,
                    line,
                    "mir_ordered",
                    (src, dst, "VMEM register waits", pair),
                    "",
                )
                continue
            goals = tuple(g for path in paths for g in ordered_wait(path, target))
            require(goals and any(g[0] for g in goals), "no VALU access window")
            # Select the stronger explicit preservation check only for a
            # single unchanged, independent store. Lean rechecks independence.
            events, _, _, uses, defs = goals[0]
            if (
                len(paths) == len(goals) == 1
                and src == paths[0] + ["S_ENDPGM 0"]
                and len(src) >= 4
                and src[-3].startswith("S_WAITCNT_DEPCTR ")
                and not defs
                and all(set(uses).isdisjoint(writes) for _, _, writes in events)
            ):
                pair = explicit_wait(src, paths[0], target)
                label = "explicit VA_VDST preservation"
            else:
                pair = "ordered", goals
                label = "VA_VDST safety"
        except ValueError as e:
            yield name, line, "mir_ordered", None, str(e)
        else:
            yield name, line, "mir_ordered", (src, dst, label, pair), ""


def wait_cases(after, blocks, emitted):
    require(blocks, "missing wait tests")
    for line, text in enumerate(after.splitlines(), 1):
        if not text.startswith("# RUN: "):
            continue
        run = re.fullmatch(
            r"# RUN: llc -mtriple=amdgpu(12\.50|12\.00)( -amdgpu-expert-scheduling-mode)?"
            r" -run-pass=si-insert-waitcnts %s -o - \| FileCheck -check-prefix=([\w-]+) %s",
            text,
        )
        require(run, "unsupported wait run")
        actual = emitted(line, "amdgpu" + run[1], blocks)
        for name, body in blocks.items():
            try:
                src, dst = checked_block(name, body, run[3], actual=actual)
                pair = mir_wait(src, dst, run[1], bool(run[2]))
            except ValueError as e:
                yield name, line, "mir_wait", None, str(e)
            else:
                yield name, line, "mir_wait", (src, dst, "inline asm VA_VDST", pair), ""


def clause_cases(after, blocks, emitted):
    runs = [
        (i, s[7:])
        for i, s in enumerate(after.splitlines(), 1)
        if s.startswith("# RUN: ")
    ]
    require(runs and blocks, "missing hard clause tests")
    for line, run in runs:
        match = re.fullmatch(
            r"llc -mtriple=amdgpu12\.00 -passes=si-insert-hard-clauses"
            r"(?: -amdgpu-hard-clause-length-limit=(\d+))?"
            r" %s -o - \| FileCheck %s -check-prefix=([\w-]+)",
            run,
        )
        require(match, "unsupported hard clause run")
        actual = emitted(line, "amdgpu12.00", blocks)
        limit, prefix = min(32, int(match[1] or 32)), match[2]
        for name, body in blocks.items():
            try:
                src, dst = checked_block(
                    name, body, prefix, "liveins: $vgpr0", actual
                )
                pair = mir_clause(src, dst, limit)
            except ValueError as e:
                yield name, line, "mir_clause", None, str(e)
            else:
                yield name, line, "mir_clause", (
                    src,
                    dst,
                    f"limit {limit}",
                    pair,
                ), ""


def mir_xcnt(ops):
    # One memory pipeline per trace. A branch to the sole successor does
    # not clear the pending address reads. Only XCNT(0) clears them here.
    ops = [re.sub(r"\b(?:renamable|killed) ", "", op) for op in ops]
    require(
        ops
        and re.fullmatch(
            r"S_ENDPGM 0(?:, implicit \$(?:sgpr\d+(?:_sgpr\d+)*|vcc_lo|vcc_hi))+",
            ops[-1],
        ),
        "missing program end",
    )
    sgpr = r"\$sgpr\d+"
    pair = sgpr + r"_sgpr\d+"
    quad = pair + r"_sgpr\d+_sgpr\d+"
    load = r", 0, 0 :: \(dereferenceable invariant load \(s"
    forms = [
        rf"{pair} = IMPLICIT_DEF",
        rf"(?:{sgpr}|\$vcc_(?:lo|hi)) = S_MOV_B32 \d+",
        rf"{sgpr} = S_ADD_I32 {sgpr}, \d+, implicit-def dead \$scc",
        rf"{sgpr} = S_LOAD_DWORD_IMM {pair}{load}32\)\)",
        rf"{pair} = S_LOAD_DWORDX2_IMM {pair}{load}64\)\)",
        rf"{quad} = S_BUFFER_LOAD_DWORDX4_SGPR_IMM {quad}, {sgpr}{load}128\)\)",
        rf"BUFFER_STORE_DWORD_VBUFFER_OFFEN \$vgpr\d+, \$vgpr\d+, {quad}, {sgpr}, "
        r"0, 0, 0, implicit \$exec :: \(store \(s32\)\)",
    ]

    def words(text):
        regs = []
        for operand in re.findall(r"\$sgpr\d+(?:_sgpr\d+)*", text):
            group = list(map(int, re.findall(r"sgpr(\d+)", operand)))
            require(
                group == list(range(group[0], group[0] + len(group))),
                "noncontiguous SGPR tuple",
            )
            regs.extend(group)
        return tuple(regs)

    events = []
    wait = False
    pipelines = set()
    for op in ops[:-1]:
        if op == "S_WAIT_XCNT 0":
            require(not wait, "duplicate XCNT wait")
            wait = True
            continue
        if op in (
            "S_WAIT_LOADCNT_DSCNT .Loadcnt_0_Dscnt_0",
            "S_WAIT_KMCNT 0",
            "S_NOP 0",
            "S_BRANCH %bb.1",
        ):
            require(
                not wait and (not op.startswith("S_WAIT") or not pipelines),
                "unexpected wait placement",
            )
            continue
        require(
            any(re.fullmatch(pattern, op) for pattern in forms),
            "unsupported scalar address trace",
        )
        dest, _, inst = op.rpartition(" = ")
        reads = ()
        if inst.startswith(("S_LOAD_", "S_BUFFER_LOAD_", "BUFFER_STORE_")):
            reads = words(inst)
            pipelines.add(inst.startswith("S_"))
        events.append((reads, words(dest), wait))
        wait = False
    require(not wait and len(pipelines) == 1, "unsupported XCNT window")
    return "xcnt", tuple(events)


def mir_xcnt_values(src, dst):
    # mir_xcnt has already restricted the emitted operations. Compare reads
    # before writes, including when a load reuses one of its address words.
    slots = {}

    def slot(key):
        return slots.setdefault(key, len(slots))

    def physical(reg):
        if reg in ("$vcc_lo", "$vcc_hi"):
            return "s", (slot(reg),)
        require(
            re.fullmatch(r"\$(?:sgpr\d+(?:_sgpr\d+)*|vgpr\d+)", reg), "invalid register"
        )
        words = reg[1:].split("_")
        require(
            all(int(w[4:]) < 102 for w in words if w.startswith("s")), "special SGPR"
        )
        return reg[1], tuple(slot(w) for w in words)

    def trace(ops, virtual):
        defs, shape, steps = {}, [], []
        available, incoming = set(), None
        if not virtual and ops[:1] == ["successors: %bb.1(0x80000000)"]:
            ops = ops[1:]
        for i, line in enumerate(ops):
            if line == "bb.1:" and i and ops[i - 1] == "S_BRANCH %bb.1":
                # Virtual definitions span the edge. Physical words must be
                # declared again in the successor before any local read.
                incoming, available = available, set()
                continue
            if line.startswith("liveins: "):
                require(not i or ops[i - 1] == "bb.1:", "misplaced XCNT live-ins")
                for reg in line.removeprefix("liveins: ").split(", "):
                    _, words = physical(reg)
                    require(available.isdisjoint(words), "overlapping XCNT live-ins")
                    available.update(words)
                require(
                    incoming is None or available <= incoming, "undefined XCNT live-in"
                )
                continue
            if not virtual:
                line = re.sub(r"\b(?:renamable|killed) ", "", line)
                if line.startswith(("S_WAIT_", "S_NOP ")):
                    continue
            if line == "S_BRANCH %bb.1":
                require(ops[i + 1 : i + 2] == ["bb.1:"], "missing XCNT successor")
            dest, _, op = line.rpartition(" = ")
            writes, kind = (), ""
            if dest and virtual:
                m = re.fullmatch(
                    r"(%\d+):(sgpr_128|vgpr_32|sreg_(?:32|64)(?:_xm0)?(?:_xexec)?)",
                    dest,
                )
                require(m and m[1] not in defs, "invalid virtual definition")
                kind = m[2][0]
                writes = tuple(
                    slot((m[1], j)) for j in range(int(m[2].split("_")[1]) // 32)
                )
                if op.startswith("COPY "):
                    bank, inputs = physical(op[5:])
                    require(
                        bank == kind and len(inputs) == len(writes),
                        "changed copy width or bank",
                    )
                    require(available.issuperset(inputs), "missing XCNT copy live-in")
                    steps.append(((), tuple(zip(writes, inputs))))
                    defs[m[1]] = kind, writes
                    continue
            elif dest:
                kind, writes = physical(dest)

            reads = []

            def operand(match):
                reg = match[0]
                if virtual:
                    require(reg in defs, "undefined virtual operand")
                    bank, words = defs[reg]
                else:
                    bank, words = physical(reg)
                reads.extend(words)
                return f"{bank}<{len(words)}>"

            form = re.sub(
                r"%\d+|\$(?:[sv]gpr\d+(?:_sgpr\d+)*|vcc_lo|vcc_hi)", operand, op
            )
            if not virtual:
                require(available.issuperset(reads), "missing XCNT live-in")
                available.update(writes)
            results = tuple(
                (w, slot(("result", len(shape), j))) for j, w in enumerate(writes)
            )
            shape.append((kind, len(writes), form))
            steps.append((tuple(reads), results))
            if dest and virtual:
                defs[m[1]] = kind, writes
        return shape, tuple(steps)

    before, left = trace(src, True)
    after, right = trace(dst, False)
    require(before == after, "different XCNT operations")
    check_origins(left, right)
    return "trace", left, right


def mir_lo256(src, dst):
    # All eight 1024-bit copies are used together, while the add result
    # stays live through the final S_ENDPGM. One copy may be coalesced.
    def group(start):
        return "$" + "_".join(f"vgpr{i}" for i in range(start, start + 32))

    inputs = sorted([group(0), "$vgpr32", "$vgpr33"])
    for ops in (src, dst):
        require(
            ops
            and ops[0].startswith("liveins: ")
            and sorted(ops[0].removeprefix("liveins: ").split(", ")) == inputs,
            "changed Lo256 input registers",
        )
    src, dst = src[1:], dst[1:]
    wide = r"(\$vgpr(\d+)(?:_vgpr\d+){31})"
    add = "V_ADD_U32_e32 $vgpr32, $vgpr33, implicit $exec"
    uses = "S_NOP 0" + "".join(f", implicit %{i}" for i in range(1, 9))
    require(
        src
        == [f"%0:vreg_1024 = COPY {group(0)}", f"%c:vgpr_32_lo256 = {add}"]
        + [f"%{i}:vreg_1024 = COPY %0" for i in range(1, 9)]
        + [uses] * 3
        + ["S_ENDPGM 0, implicit %c"],
        "unsupported Lo256 live ranges",
    )
    ops = [re.sub(r"\b(?:renamable|killed) ", "", op) for op in dst]
    require(len(ops) == 13, "unexpected copy or spill")
    result = re.fullmatch(r"\$vgpr(\d+) = " + re.escape(add), ops[1])
    require(
        result and ops[-1] == f"S_ENDPGM 0, implicit $vgpr{result[1]}",
        "changed Lo256 definition or use",
    )
    starts = []
    for op in [ops[0], *ops[2:-4]]:
        source = group(starts[0] if starts else 0)
        copy = re.fullmatch(wide + " = COPY " + re.escape(source), op)
        require(copy and copy[1] == group(int(copy[2])), "invalid wide copy")
        starts.append(int(copy[2]))
    require(starts[0] > 33, "copy clobbers live inputs or overlaps source")
    use = "S_NOP 0" + "".join(f", implicit {group(v)}" for v in starts[1:] + starts[:1])
    require(ops[-4:-1] == [use] * 3, "changed wide uses")
    return "lo256", int(result[1]), tuple(starts)


def mir_cselect(src, dst):
    require(6 <= len(src) <= 8, "unexpected scalar select block")
    select = re.fullmatch(
        r"(%\d+):sreg_(32|64) = S_CSELECT_B\2 (%\d+|-?\d{1,5}), (%\d+|-?\d{1,5}), implicit \$scc",
        src[-2],
    )
    require(select, "unsupported scalar select")
    result, bits, left, right = select.groups()
    inputs = [
        "liveins: $sgpr0, $sgpr1",
        "%0:sreg_32 = COPY $sgpr0",
        "%1:sreg_32 = COPY $sgpr1",
    ]
    cmp = "S_CMP_EQ_U32 %0, %1, implicit-def $scc"
    moves = []
    if left == right == "%2":
        reg = "$sgpr2" if bits == "32" else "$sgpr2_sgpr3"
        inputs[0] += ", " + reg
        inputs.append(f"%2:sreg_{bits} = COPY {reg}")
        fold = "COPY %2"
    else:
        if (left, right) == ("%2", "%3") and bits == "32":
            # Only discard both definitions after resolving both sources.
            moves = src[3:-3]
            values = re.fullmatch(
                r"%2:sreg_32 = S_MOV_B32 (-?\d{1,5})\n%3:sreg_32 = S_MOV_B32 (-?\d{1,5})",
                "\n".join(moves),
            )
            require(values, "unsupported select inputs")
            left, right = values.groups()
        require("%" not in left + right, "unresolved select input")
        fold = f"S_MOV_B{bits} {left}"
    require(
        src[:-3] == inputs + moves
        and src[-3] == cmp and result == f"%{len(src) - 4}"
        and src[-1] == f"S_ENDPGM 0, implicit {result}",
        "changed select inputs or end use",
    )
    out = f"%{len(inputs) - 1}"
    expected = inputs + [cmp, f"{out}:sreg_{bits} = {fold}", f"S_ENDPGM 0, implicit {out}"]
    require(dst == (expected if left == right else src), "incorrect scalar select fold")
    return "mir_cselect", int(bits)


def mir_shift_add(src, dst):
    # Keep the copy order and the live-ins. Only the materialized zero
    # may disappear before the operation and the epilog use.
    require(len(src) in (4, 5), "unexpected shift block")
    inputs = ["liveins: $vgpr0", "%0:vgpr_32 = COPY $vgpr0"]
    count = "2"
    if src[0] == "liveins: $sgpr0":
        inputs = [src[0], "%0:sreg_32 = COPY $sgpr0"]
    elif src[0] == "liveins: $vgpr0, $vgpr1":
        inputs = [src[0], inputs[1], "%1:vgpr_32 = COPY $vgpr1"]
        count = "%1"
    materialized = src[-3] == "%1:sreg_32 = S_MOV_B32 0"
    args = inputs + (["%1:sreg_32 = S_MOV_B32 0"] if materialized else [])
    result = f"%{len(args) - 1}"
    add = re.fullmatch(
        rf"{result}:vgpr_32 = V_LSHL_ADD_U32_e64 %0, {count}, (0|1|%1), implicit \$exec",
        src[-2],
    )
    require(
        add and src[:-2] == args and (add[1] == "%1") == materialized
        and src[-1] == f"SI_RETURN_TO_EPILOG {result}",
        "unsupported shift-add operands",
    )
    out = f"%{len(inputs) - 1}"
    expected = src if add[1] == "1" else inputs + [
        f"{out}:vgpr_32 = V_LSHLREV_B32_e64 {count}, %0, implicit $exec",
        f"SI_RETURN_TO_EPILOG {out}",
    ]
    require(dst == expected, "incorrect shift-add fold or epilog use")
    return ("mir_shift_add",)


def mir_add_co(src, dst, gfx):
    # Check opcode availability only. Operand constraints and the value
    # of the carry are separate obligations.
    require(
        sum(" = V_ADD_CO_U32_e64 " in op for op in src) == 1
        and any(" = S_MOV_B64 target-flags(amdgpu-abs64) @" in op for op in src),
        "expected global address and carry add",
    )
    adds = [op for op in dst if "V_ADD_CO_U32" in op]
    require(len(adds) == 1, "expected one carry add")
    add = re.search(r" = V_ADD_CO_U32_e(32|64) ", adds[0])
    require(add, "unknown carry add encoding")
    return "add_co", gfx, int(add[1])


def mir_add64(src, dst):
    def address(ops):
        # Bind both halves, the carry and the returned pair to distinct SSA defs.
        defs = re.findall(r"(%[0-9]+):", "\n".join(ops))
        require(
            len(ops) == 9 and len(set(defs)) == len(defs) == 7,
            "invalid carry chain definitions",
        )
        x, addr, lo, carry, hi, dead, result = defs
        mov = re.fullmatch(
            rf"{addr}:sreg_64 = S_MOV_B64 target-flags\(amdgpu-abs64\) (@[\w.]+)",
            ops[3],
        )
        require(
            mov
            and ops
            == [
                "bb.0:",
                "liveins: $vgpr0_vgpr1",
                f"{x}:vreg_64 = COPY $vgpr0_vgpr1",
                mov[0],
                f"{lo}:vgpr_32, {carry}:sreg_64_xexec = V_ADD_CO_U32_e64 "
                f"{addr}.sub0, {x}.sub0, 0, implicit $exec",
                f"{hi}:vgpr_32, dead {dead}:sreg_64_xexec = V_ADDC_U32_e64 "
                f"{addr}.sub1, {x}.sub1, {carry}, 0, implicit $exec",
                f"{result}:vreg_64 = REG_SEQUENCE {lo}, %subreg.sub0, {hi}, %subreg.sub1",
                f"$vgpr0_vgpr1 = COPY {result}",
                "SI_RETURN implicit $vgpr0_vgpr1",
            ],
            "unsupported 64-bit carry chain",
        )
        return mov[1]

    require(address(src) == address(dst), "changed global symbol")
    return ("carry_sum",)


def mir_body(doc):
    parts = re.split(r"^body:[ \t]*\|[ \t]*$", doc, flags=re.M)
    require(len(parts) == 2, "missing MIR body")
    return [
        s.strip()
        for s in parts[1].splitlines()
        if s.strip() and not s.lstrip().startswith((";", "#"))
    ]


def descriptor_blocks(ops):
    # Separate the two first-lane scopes. Check the EXEC backedge and restore
    # before interpreting any equality as a guard on the buffer load.
    require(ops[:1] == ["bb.0:"] and len(ops) >= 5, "missing descriptor entry")
    defs = re.findall(r"^(%\d+):", "\n".join(ops), re.M)
    require(len(defs) == len(set(defs)), "duplicate descriptor definition")
    if "bb.1:" not in ops:
        return ops[1:-3], [], ops[-3:]
    loop = re.fullmatch(
        r"bb\.0:\nsuccessors: %bb\.1\(0x80000000\)\n(?P<entry>.+?)\n"
        r"(?P<save>%\d+):sreg_32_xm0_xexec = S_MOV_B32 \$exec_lo\n"
        r"(?P<init>%\d+):sreg_32_xm0_xexec = S_MOV_B32 \$exec_lo\n"
        r"bb\.1:\nsuccessors: %bb\.2\(0x80000000\)\n"
        r"(?P<mask>%\d+):sreg_32_xm0_xexec = PHI (?P=init), %bb\.0, (?P<next>%\d+), %bb\.2\n"
        r"(?P<guard>.+?)\nbb\.2:\nsuccessors: %bb\.1\(0x40000000\), %bb\.3\(0x40000000\)\n"
        r"(?P<load>[^\n]+)\n"
        r"(?P=next):sreg_32_xm0_xexec = S_ANDN2_B32 (?P=mask), \$exec_lo, implicit-def dead \$scc\n"
        r"\$exec_lo = S_MOV_B32_term (?P=next)\nSI_WATERFALL_LOOP %bb\.1, implicit \$exec\n"
        r"bb\.3:\n\$exec_lo = S_MOV_B32 (?P=save)\n(?P<ret>[^\n]+\n[^\n]+)",
        "\n".join(ops),
        re.S,
    )
    require(loop, "unsupported waterfall control flow")
    return (
        loop["entry"].splitlines(),
        loop["guard"].splitlines(),
        [loop["load"], *loop["ret"].splitlines()],
    )


def descriptor_words(ops, source=False):
    entry, loop, tail = descriptor_blocks(ops)
    require(not source or not loop, "expected straight-line source")
    require(entry and entry[0].startswith("liveins: "), "missing live-ins")
    liveins = entry[0].removeprefix("liveins: ").split(", ")
    regs = {"0": ["0"]}
    for reg in liveins:
        require(
            re.fullmatch(r"\$[vs]gpr\d+(?:_vgpr\d+)*", reg), "bad descriptor live-in"
        )
        regs[reg] = [
            f"({'lane' if r[0] == 'v' else 'scalar'} {r[4:]})"
            for r in reg[1:].split("_")
        ]

    def read(token, size=1):
        key, _, sub = token.partition(".")
        require(key in regs, "undefined descriptor operand")
        words = regs[key]
        if sub:
            require(
                re.fullmatch(r"sub[0-3]|sub0_sub1|sub2_sub3", sub),
                "invalid subregister",
            )
            indices = [int(x[-1]) for x in sub.split("_")]
            require(max(indices) < len(words), "subregister out of range")
            words = [words[i] for i in indices]
        require(len(words) == size, "wrong descriptor operand width")
        return words

    def word(token):
        return read(token)[0]

    scalar_inputs, broadcasts, comparisons = set(), set(), []
    for i, inst in enumerate(entry[1:] + loop):
        inside = i >= len(entry) - 1
        cmp = re.fullmatch(
            r"V_CMPX_EQ_U(32|64)_nosdst_e32_term (%\d+), (\S+), implicit-def \$exec, implicit \$exec",
            inst,
        )
        if cmp and inside:
            n = int(cmp[1]) // 32
            comparisons.extend(zip(read(cmp[2], n), read(cmp[3], n)))
            continue
        m = re.fullmatch(
            r"(%\d+):([sv](?:gpr|reg))_(32|64|128)(?:_xm0)? = (\w+) (.+)", inst
        )
        require(
            m and not comparisons and m[1] not in regs,
            "unexpected descriptor definition",
        )
        dst, bank, width, op, args = m.groups()
        size = int(width) // 32
        xs = args.split(", ")
        if op == "COPY" and xs[1:] in ([], ["implicit $exec"]):
            result = read(xs[0], size)
        elif op == "REG_SEQUENCE":
            require(
                xs[1::2] == [f"%subreg.sub{j}" for j in range(size)],
                "wrong tuple order",
            )
            result = [word(x) for x in xs[::2]]
        elif (
            op == "INSERT_SUBREG"
            and len(xs) == 3
            and xs[2] == "%subreg.sub2"
            and size == 4
        ):
            result = read(xs[0], 4).copy()
            result[2] = word(xs[1])
        elif (
            op == "V_READFIRSTLANE_B32" and xs[1:] == ["implicit $exec"] and not source
        ):
            x = word(xs[0])
            if not inside:
                broadcasts.add(x)
            result = [x.replace("lane ", "picked " if inside else "first ")]
        elif op in ("S_ADD_I32", "S_LSHL_B32", "V_ADD_U32_e64"):
            vector = op.startswith("V_")
            require(
                xs[2:]
                == (["0", "implicit $exec"] if vector else ["implicit-def dead $scc"]),
                "unexpected ALU flags",
            )
            x = word(xs[0])
            if source and not vector and re.fullmatch(r"\(lane \d+\)", x):
                scalar_inputs.add(x)
            if op == "S_LSHL_B32":
                require(xs[1] == "2", "unexpected offset shift")
                result = [f"({x} <<< 2)"]
            else:
                result = [f"({x} + {word(xs[1])})"]
        else:
            raise ValueError("unsupported descriptor operation")
        require(len(result) == size, "wrong descriptor result width")
        if not source and bank.startswith("s"):
            require(
                all("lane " not in x for x in result),
                "unresolved vector to scalar copy",
            )
        regs[dst] = result
    load = re.fullmatch(
        r"(%\d+):vgpr_32 = BUFFER_LOAD_DWORD_OFFSET (%\d+), (%\d+|0), 0, 0, 0, implicit \$exec",
        tail[0],
    )
    require(
        load
        and load[1] not in regs
        and tail[1:] == [f"$vgpr0 = COPY {load[1]}", "SI_RETURN_TO_EPILOG $vgpr0"],
        "unexpected buffer use",
    )
    result = read(load[2], 4) + read(load[3])
    require(
        source or all("lane " not in x for x in result), "non-scalar buffer operands"
    )
    require(bool(loop) == bool(comparisons), "missing waterfall comparisons")
    return tuple(result), scalar_inputs if source else broadcasts, tuple(comparisons)


def mir_descriptor(src, dst):
    expected, allowed, _ = descriptor_words(src, source=True)
    actual, uniform, guard = descriptor_words(dst)
    require(uniform <= allowed, "broadcast without direct scalar use")
    return "descriptor", expected, actual, tuple(sorted(uniform)), guard


def check_mir_target(text, triple, blocks, attr=""):
    require(
        re.findall(r'^  target triple = "(.+)"$', text, re.M) == [triple]
        and not re.search(r'"target-(cpu|features)"', text.replace(attr, "")),
        "unexpected MIR target",
    )
    if attr:
        groups = re.findall(r"^  attributes (#\d+) = \{ (.*) \}$", text, re.M)
        for name in blocks:
            refs = re.findall(
                rf"^  define .* @{re.escape(name)}\(\) (#\d+) \{{$", text, re.M
            )
            require(
                len(refs) == 1
                and [attrs.count(attr) for ref, attrs in groups if ref == refs[0]]
                == [1],
                "missing MIR function target",
            )


def mir_cfs(src, dst):
    # Both memory operands must carry the same fill size. Only the policy
    # operand may change when the legalizer inserts the volatile waits.
    require(
        len(src) == 3 and len(dst) == 6
        and src[0] == dst[0] == "liveins: $sgpr0_sgpr1, $vgpr0"
        and dst[1] == "S_WAIT_XCNT_soft 0"
        and dst[3:] == ["S_WAIT_SAMPLECNT_soft 0", "S_WAIT_LOADCNT_soft 0", "S_ENDPGM 0"]
        and src[2] == dst[-1],
        "unexpected volatile LDS DMA sequence",
    )
    load = re.fullmatch(
        r"GLOBAL_LOAD_ASYNC_TO_LDS_B32_SADDR \$vgpr0, \$sgpr0_sgpr1, \$vgpr0, 0, 0, "
        r"implicit-def dead \$asynccnt, implicit \$exec, implicit \$asynccnt :: "
        r'\(volatile ("amdgpu-cfs[01]") load \(s32\) from %ir\.\w+, addrspace 1\), '
        r'\(\1 store \(s32\) into @\w+, addrspace 3\)',
        src[1],
    )
    policy = re.search(r", 0, (\d{1,3}), implicit-def", dst[2])
    require(
        load and policy and src[1].replace(", 0, 0,", f", 0, {policy[1]},") == dst[2],
        "changed or unsupported LDS DMA operands",
    )
    field = 1 if load[1] == '"amdgpu-cfs0"' else 2
    return "cfs_policy", field, 3, 0, int(policy[1])


def allocation_cases(after, documents, output):
    blocks = documents(after)
    require(
        blocks and not re.search(r'"target-(cpu|features)"', after),
        "missing MIR functions or target overrides",
    )
    for line, run in enumerate(after.splitlines(), 1):
        if not run.startswith("# RUN: "):
            continue
        cmd = run.removeprefix("# RUN: ")
        prefix = "CHECK"
        fold = re.fullmatch(
            r"llc -mtriple=amdgpu(9\.00|10\.30|11\.00|12\.00|13\.10) "
            r"-mattr=\+wavefrontsize64 -run-pass=si-fold-operands -o - %s \| FileCheck %s",
            cmd,
        )
        if cmd == (
            "llc -mtriple=amdgpu13.10 -verify-machineinstrs "
            "-run-pass=si-memory-legalizer %s -o - | FileCheck %s"
        ):
            kind = "mir_cfs"
        elif cmd == "llc -mtriple=amdgpu9.50 -run-pass=si-fold-operands -o - %s | FileCheck %s":
            kind = "mir_shift_add"
        elif cmd == "llc -mtriple=amdgpu12.50 -run-pass=si-fold-operands -o - %s | FileCheck %s":
            kind = "mir_cselect"
        elif fold:
            kind = "mir_add_co"
        elif cmd == (
            "llc -mtriple=amdgcn -mcpu=gfx1250 -run-pass=greedy,virt-reg-rewriter "
            "-verify-machineinstrs -o - %s | FileCheck %s"
        ):
            kind = "mir_lo256"
        else:
            anti = re.fullmatch(
                r"llc -mtriple=amdgpu12\.50-amd-amdhsa -passes=amdgpu-pre-ra-optimizations,"
                r"greedy,virt-reg-rewriter,post-RA-hazard-rec,si-insert-waitcnts "
                r"-amdgpu-anti-hints-rules=(scalar-addr-war|none) %s -o - \| FileCheck %s "
                r"--check-prefix=(CHECK|NOAH)",
                cmd,
            )
            require(anti, "unsupported allocation run")
            prefix = anti[2]
            kind = "mir_xcnt"
        triple = cmd.split()[1].removeprefix("-mtriple=")
        if output:
            text = output(line)[-1]
            # llc writes -mcpu and -mattr into the IR attribute group of
            # each function. The amdgcn triple alone does not imply gfx1250.
            attr = {
                "mir_add_co": '"target-features"="+wavefrontsize64"',
                "mir_lo256": '"target-cpu"="gfx1250"',
                "mir_cfs": "",
                "mir_shift_add": "",
                "mir_cselect": "",
                "mir_xcnt": "",
            }[kind]
            check_mir_target(text, triple, blocks, attr)
            actual = documents(text)
            require(blocks.keys() == actual.keys(), "different MIR functions")
        for name, doc in blocks.items():
            try:
                raw = mir_body(doc)
                checks = re.findall(rf"^[ \t]*; {prefix}(-[\w-]+|): +(.+)$", doc, re.M)
                require(
                    len(checks) >= 2
                    and checks[0] == ("-LABEL", "name: " + name)
                    and checks[1][0] == ""
                    and all(k == "-NEXT" for k, _ in checks[2:]),
                    "incomplete allocation checks",
                )
                expected = [op for _, op in checks[1:] if op != "{{  $}}"]
                if not expected or expected[0] != "bb.0:":
                    expected.insert(0, "bb.0:")
                value_fold = kind in ("mir_shift_add", "mir_cselect")
                if fold or value_fold:
                    require(
                        len(expected) > 2
                        and expected[1].startswith("liveins: ")
                        and not any(
                            op.startswith(("bb.", "successors:", "liveins:"))
                            for op in expected[2:]
                        ),
                        "unsupported operand fold block",
                    )
                    expected[2:] = mir_operations(expected[2:])
                if output and value_fold:
                    check_generic_body(actual[name], expected[:2], expected[2:])
                elif output:
                    require(
                        expected == mir_body(actual[name]), "llc differs from MIR checks"
                    )
                src = [op for op in raw if not op.startswith("liveins: ")]
                dst = [op for op in expected if not op.startswith("liveins: ")]
                if kind == "mir_xcnt" and "S_BRANCH %bb.1" in dst:
                    i = dst.index("S_BRANCH %bb.1")
                    require(
                        dst[1] == "successors: %bb.1(0x80000000)"
                        and dst[i + 1 : i + 2] == ["bb.1:"],
                        "unsupported XCNT successor",
                    )
                    del dst[i + 1], dst[1]
                require(src[:1] == dst[:1] == ["bb.0:"], "missing entry block")
                src, dst = src[1:], dst[1:]
                if fold:
                    pair = mir_add_co(src, dst, int(fold[1].split(".")[0]))
                elif value_fold:
                    src, dst = raw[1:], expected[1:]
                    pair = mir_cselect(src, dst) if kind == "mir_cselect" else mir_shift_add(src, dst)
                elif kind in ("mir_lo256", "mir_cfs"):
                    src, dst = raw[1:], expected[1:]
                    pair = mir_lo256(src, dst) if kind == "mir_lo256" else mir_cfs(src, dst)
                else:
                    pair = mir_xcnt(dst)
            except ValueError as e:
                yield name, line, kind, None, str(e)
            else:
                yield name, line, kind, (src, dst, triple, pair), ""
                if kind == "mir_xcnt":
                    prop, compare = "mir_xcnt_values", mir_xcnt_values
                elif fold and any("V_ADDC_U32" in op for op in src):
                    prop, compare = "mir_add64", mir_add64
                else:
                    continue
                src, dst = (raw, expected) if fold else (raw[1:], expected[1:])
                try:
                    values = compare(src, dst)
                except ValueError as e:
                    yield name, line, prop, None, str(e)
                else:
                    yield name, line, prop, (src, dst, triple, values), ""


def mir_bvh(name, doc, before):
    directives = re.findall(r"^[ \t]*; GFX1310(-[\w-]+|): +(.+)$", doc, re.M)
    waits = ["S_WAIT_LOADCNT_DSCNT .Loadcnt_0_Dscnt_0", "S_WAIT_EXPCNT 0", "S_WAIT_SAMPLECNT 0"]
    if before:
        waits.append("S_WAIT_BVHCNT 0")
    waits.append("S_WAIT_KMCNT 0")
    raw = mir_body(doc)
    require(
        len(raw) == 3 and raw[0] == "bb.0:" and " = V_PERM_PK16_" in raw[1]
        and all("implicit $exec" in op and "BVH" not in op for op in raw[1:]),
        "unexpected permutation block",
    )
    # MIR printing makes the MQSAD destination constraint explicit.
    if " = V_MQSAD_PK_U16_U8_e64 " in raw[2] and raw[2].startswith("$"):
        raw[2] = "early-clobber " + raw[2]
    ops = waits + raw[1:]
    require(
        directives == [("-LABEL", "name: " + name), ("", ops[0])]
        + [("-NEXT", op) for op in ops[1:]],
        "unexpected permutation waits or instructions",
    )
    return ["bb.0:", *ops]


def mir_cases(before, after, output=None):
    def documents(text):
        docs = re.findall(r"^---[ \t]*\n(.*?)^\.\.\.", text, re.M | re.S)
        blocks = {}
        for doc in docs:
            m = re.search(r"^name:[ \t]*([\w.]+)\s*$", doc, re.M)
            if m:
                require(m[1] not in blocks, "duplicate MIR function")
                blocks[m[1]] = doc
        require(
            len(blocks) == len(re.findall("^name:", text, re.M)),
            "unparsed MIR function",
        )
        return blocks

    def runs(text):
        return re.findall(r"^# RUN: (.+)$", text, re.M)

    def emitted(line, triple, blocks, *, facts=None, attr=""):
        if not output:
            return None
        text = output(line)[-1]
        if facts is not None:
            report, sep, body = text.partition("--- |\n")
            sections = re.split(r"^name: @([\w.]+)\n", report, flags=re.M)
            require(
                sep and not sections[0] and sections[1::2] == list(blocks),
                "different tracking functions",
            )
            for name, records in zip(sections[1::2], sections[2::2]):
                facts[name] = [s.strip() for s in records.splitlines()]
            text = sep + body
        require(
            not re.search(r'"target-(cpu|features)"', after), "unexpected MIR target"
        )
        check_mir_target(text, triple, blocks, attr)
        actual = documents(text)
        require(actual.keys() == blocks.keys(), "different MIR functions")
        return actual

    commands = runs(after)
    if commands == [
        "llc -mtriple=amdgpu8.03 -run-pass='amdgpu-reg-bank-select,amdgpu-reg-bank-legalize' "
        "%s -o - | FileCheck %s"
    ] and "@llvm.amdgcn.wqm.vote" in after:
        blocks = documents(after)
        require(blocks and not re.search(r'"target-(cpu|features)"', after), "unexpected vote target")
        line = after.splitlines().index("# RUN: " + commands[0]) + 1
        actual = emitted(line, "amdgpu8.03", blocks)
        for name in sorted(documents(before).keys() - blocks.keys()):
            yield name, line, "removed", None, "removed test"
        for name, doc in blocks.items():
            try:
                raw = mir_body(doc)
                checks = re.findall(r"^\s*; CHECK([\w-]*): +(.+)$", doc, re.M)
                require(
                    len(raw) >= 5 and checks[:3] == [
                        ("-LABEL", "name: " + name), ("", raw[1]), ("-NEXT", "{{  $}}"),
                    ] and all(k == "-NEXT" for k, _ in checks[3:]),
                    "incomplete vote bank checks",
                )
                dst = mir_operations([op for _, op in checks[3:]])
                require(len(dst) == len(checks) - 3, "unexpected vote block")
                pair = mir_vote(raw[:2], raw[2:], dst)
                if actual:
                    check_generic_body(actual[name], raw[:2], dst)
            except ValueError as e:
                yield name, line, "mir_vote", None, str(e)
            else:
                yield name, line, "mir_vote", (raw, dst, "vote inputs and quad results", pair), ""
        return
    hazard = (
        "llc -mtriple=amdgpu13.10 -run-pass=si-insert-waitcnts,post-RA-hazard-rec "
        "%s -o - | FileCheck -check-prefix=GFX1310 %s"
    )
    if before and hazard in commands and "S_WAIT_BVHCNT " in before:
        old, blocks = documents(before), documents(after)
        line = after.splitlines().index("# RUN: " + hazard) + 1
        require(
            commands.count(hazard) == 1 and blocks and old.keys() == blocks.keys()
            and any(old[name] != doc for name, doc in blocks.items())
            and before.splitlines()[line - 1 : line] == ["# RUN: " + hazard]
            and not re.search(r'"target-(cpu|features)"', before + after)
            and re.sub(r"^[ \t]*; GFX1310-NEXT: S_WAIT_BVHCNT 0\n", "", before, flags=re.M) == after,
            "expected only GFX1310 MIR wait deletions",
        )
        emitted_pair = []
        if output:
            left, right = output(line)
            for text in (left, right):
                check_mir_target(text, "amdgpu13.10", blocks)
                actual = documents(text)
                require(actual.keys() == blocks.keys(), "different MIR functions")
                emitted_pair.append(actual)
        for name, doc in blocks.items():
            if old[name] == doc:
                continue
            try:
                src, dst = mir_bvh(name, old[name], True), mir_bvh(name, doc, False)
                if output:
                    require(
                        [mir_body(side[name]) for side in emitted_pair] == [src, dst],
                        "emitted permutation MIR disagrees with checks",
                    )
            except ValueError as e:
                yield name, line, "bvh_wait", None, str(e)
            else:
                yield name, line, "bvh_wait", (src, dst, "BVH wait readiness", ("bvh_wait",)), ""
        return
    if (
        not before
        and commands
        == [
            "llc -mtriple=amdgpu12.01 -run-pass=si-fix-sgpr-copies -verify-machineinstrs -o - %s | FileCheck %s"
        ]
        and "BUFFER_LOAD_DWORD_OFFSET" in after
    ):
        require(output, "descriptor copies require llc output")
        line = after.splitlines().index("# RUN: " + commands[0]) + 1
        text = output(line)[-1]
        require(
            re.findall(r'^  target triple = "(.+)"$', text, re.M) == ["amdgpu12.01"]
            and not re.search(r'"target-(cpu|features)"', after + text),
            "unexpected descriptor target",
        )
        blocks, actual = documents(after), documents(text)
        require(blocks and blocks.keys() == actual.keys(), "different MIR functions")
        for name, doc in blocks.items():
            try:
                src, dst = mir_body(doc), mir_body(actual[name])
                pair = mir_descriptor(src, dst)
            except ValueError as e:
                yield name, line, "mir_descriptor", None, str(e)
            else:
                yield (
                    name,
                    line,
                    "mir_descriptor",
                    (src, dst, "buffer operands", pair),
                    "",
                )
        return
    if not before and any(
        "greedy,virt-reg-rewriter" in cmd
        or "-run-pass=si-fold-operands " in cmd
        or "-run-pass=si-memory-legalizer " in cmd
        for cmd in commands
    ):
        yield from allocation_cases(after, documents, output)
        return
    if commands and all(cmd in ORDERED_RUNS for cmd in commands) and any(
        op in after for op in ("DS_", "GLOBAL_LOAD_", "BUFFER_LOAD_")
    ):
        blocks = documents(after)
        require(
            blocks and not re.search(r'"target-(cpu|features)"', after),
            "missing MIR functions or target overrides",
        )
        for line, run in enumerate(after.splitlines(), 1):
            if not run.startswith("# RUN: "):
                continue
            triple, target, prefix = ORDERED_RUNS[run[7:]]
            attr = '"target-cpu"="gfx12-5-generic"' if target == "generic" else ""
            actual = emitted(line, triple, blocks, attr=attr)
            yield from ordered_cases(blocks, line, actual, target, prefix)
        return
    if (
        not before
        and "INLINEASM " in after
        and any("-run-pass=si-insert-waitcnts " in cmd for cmd in commands)
    ):
        yield from wait_cases(after, documents(after), emitted)
        return
    if not before and any("si-insert-hard-clauses" in cmd for cmd in commands):
        yield from clause_cases(after, documents(after), emitted)
        return
    mode = "llc -mtriple=amdgpu13.10 -passes=si-mode-register %s -o - | FileCheck %s"
    ovfl = not before and commands == [mode] and "V_CVT_PK_" in after
    rounding = (
        bool(before)
        and commands
        and all(
            cmd == mode
            or re.fullmatch(
                r"llc -mtriple=amdgpu9\.00 -(?:passes=|run-pass )si-mode-register +%s -o - \| FileCheck %s",
                cmd,
            )
            for cmd in commands
        )
    )
    half = "-run-pass=legalizer " in after and re.search(
        r"\bG_(?:FPTO[SU]I|[SU]ITOFP)\b", after
    )
    tracking = (
        "# RUN: llc -mtriple=amdgpu9.00 -passes='print<gisel-value-tracking>' %s -filetype=null 2>&1 | FileCheck %s"
        in after.splitlines()
    )
    if (
        not tracking
        and not ovfl
        and not rounding
        and not half
        and not re.search(r"\b(?:G_[US]BFX|V_CMPX_\w+)\b", after)
    ):
        raise ValueError("MIR outside proof")
    old, blocks = documents(before), documents(after)

    require(
        commands and (not before or runs(before) == commands),
        "unsupported MIR RUN change",
    )
    if (
        output
        and before
        and any("--check-prefixes=GCN,GFX1030" in cmd for cmd in commands)
    ):
        require(
            old.keys() == blocks.keys()
            and not re.search(r'"target-(cpu|features)"', before + after)
            and old != blocks
            and before.splitlines()[: len(commands)]
            == after.splitlines()[: len(commands)]
            and all(
                x.startswith("# RUN: ") for x in after.splitlines()[: len(commands)]
            ),
            "changed EXEC functions or RUN positions",
        )
        for line, cmd in enumerate(after.splitlines(), 1):
            if not cmd.startswith("# RUN: "):
                continue
            if (
                cmd == "# RUN: llc -mtriple=amdgpu10.10 -mattr=+wavefrontsize64 "
                "-run-pass=si-optimize-exec-masking %s -o - | FileCheck --check-prefixes=GCN,GFX1010 %s"
            ):
                continue
            require(
                re.fullmatch(
                    r"# RUN: llc -mtriple=amdgpu10\.30 -mattr=\+wavefrontsize64 -run-pass="
                    r"(?:si-optimize-exec-masking|mir-debugify,si-optimize-exec-masking,mir-strip-debug -verify-machineinstrs)"
                    r" %s -o - \| FileCheck --check-prefixes=GCN,GFX1030 %s",
                    cmd,
                ),
                "unsupported EXEC run",
            )
            outputs = output(line)
            for text in outputs:
                check_mir_target(
                    text, "amdgpu10.30", blocks, '"target-features"="+wavefrontsize64"'
                )
            left, right = map(documents, outputs)
            require(
                left.keys() == right.keys() == blocks.keys(), "different MIR functions"
            )
            for name, body in blocks.items():
                if old[name] == body:
                    continue
                try:
                    updated, count = re.subn(
                        r"^# GFX1030: S_MOV_B64\n# GFX1030(?:-NEXT)?: ",
                        "# GFX1030-NOT: S_MOV_B64\n# GFX1030: ",
                        old[name],
                        flags=re.M,
                    )
                    checks = re.findall(r"^# GFX1030: (V_CMPX_.+)$", body, re.M)
                    require(
                        count == 1
                        and updated == body
                        and len(checks) == 1
                        and f"# GCN-LABEL: name: {name}\n" in body,
                        "unsupported EXEC check change",
                    )
                    result = exec_output(body, left[name], right[name], checks[0])
                except ValueError as e:
                    yield name, line, "mir_exec_output", None, str(e)
                else:
                    yield name, line, "mir_exec_output", result, ""
        return
    mode_outputs = []
    if output and (rounding or ovfl):
        for line, run in enumerate(after.splitlines(), 1):
            if not run.startswith("# RUN: "):
                continue
            triple = run.split("-mtriple=")[1].split()[0]
            mode_outputs.append(emitted(line, triple, blocks))
    prefixes = set()
    for run in commands:
        require(run.startswith("llc ") and "| FileCheck " in run, "unsupported MIR run")
        prefix = re.findall(r"--?check-prefix=([\w-]+)", run)
        require(prefix or "prefix" not in run, "unsupported MIR prefixes")
        prefixes.update(prefix or ["CHECK"])
    require(not (ovfl or tracking) or len(commands) == 1, "multiple MIR runs")
    facts = {}
    if output and tracking:
        line = after.splitlines().index("# RUN: " + commands[0]) + 1
        tracked = emitted(line, "amdgpu9.00", blocks, facts=facts)
    generic_outputs = []
    exec_outputs = []
    wave = None
    if half:
        # Only the GFX8 expectation may change. Do not merge two targets.
        require(
            prefixes in ({"SI", "VI"}, {"GFX6", "GFX8"}),
            "unsupported legalizer targets",
        )
        early, late = ("SI", "VI") if "VI" in prefixes else ("GFX6", "GFX8")
        require(
            commands
            == [
                f"llc -mtriple=amdgpu{arch}-mesa-mesa3d -run-pass=legalizer %s -o - | FileCheck -check-prefix={key} %s"
                for arch, key in [("6.00", early), ("8.03", late)]
            ],
            "unsupported legalizer runs",
        )
        prefixes.remove(early)
        if output:
            line = after.splitlines().index("# RUN: " + commands[1]) + 1
            generic_outputs.append(emitted(line, "amdgpu8.03-mesa-mesa3d", blocks))
    elif output and "V_CMPX_" in after:
        for line, run in enumerate(after.splitlines(), 1):
            if not run.startswith("# RUN: "):
                continue
            match = re.fullmatch(
                r"# RUN: llc -mtriple=(amdgpu(?:10\.30|11\.00)) "
                r"(-mattr=\+wavefrontsize64 )?-run-pass[= ]si-optimize-exec-masking "
                r"%s -o - \| FileCheck (?:-check-prefix=GFX1100 )?%s",
                run,
            )
            require(match, "unsupported EXEC run")
            bits = 64 if match[2] else 32
            require(wave is None or wave == bits, "different EXEC wave sizes")
            wave = bits
            attr = '"target-features"="+wavefrontsize64"' if match[2] else ""
            exec_outputs.append(emitted(line, match[1], blocks, attr=attr))
    elif output and re.search(r"\bG_[US]BFX ", after):
        for line, run in enumerate(after.splitlines(), 1):
            if not run.startswith("# RUN: "):
                continue
            match = re.fullmatch(
                r"# RUN: llc -mtriple=(amdgpu(?:9\.00|10\.10)-amd-amdhsa) "
                r"-(?:passes|run-pass)=amdgpu-postlegalizer-combiner %s -o - "
                r"\| FileCheck (?:--check-prefix=GCN )?%s",
                run,
            )
            require(match, "unsupported field run")
            generic_outputs.append(emitted(line, match[1], blocks))
    require(len(prefixes) == 1, "multiple MIR check prefixes")
    prefix = prefixes.pop()
    require(
        old.keys() <= blocks.keys() and old != blocks,
        "missing or removed MIR functions",
    )
    for name, body in blocks.items():
        if old.get(name) == body:
            continue
        kind = (
            ("mir_mulhi" if "@llvm.amdgcn.mulhi." in body else "mir_minmax")
            if tracking
            else "mir_half"
            if half
            else "mir_round"
            if rounding
            else "mir_ovfl"
            if ovfl
            else "mir_exec"
            if "V_CMPX_" in body
            else "mir_field"
        )
        try:
            errors = list(mir_range_errors("", body + "..."))
            if errors:
                require(kind == "mir_field" and len(errors) == 1, "; ".join(errors))
            parts = re.split(r"^body:[ \t]*\|[ \t]*$", body, flags=re.M)
            require(len(parts) == 2, "unsupported MIR body")
            raw = [
                " ".join(x.split())
                for x in parts[1].splitlines()
                if x.strip() and not x.strip().startswith(("#", ";"))
            ]
            checks = re.findall(
                rf"^\s*[;#] {re.escape(prefix)}([\w-]*): +(.+)$", body, re.M
            )
            require(
                checks
                and checks[0]
                == ("-LABEL", ("name: @" if tracking else "name: ") + name)
                and (rounding or all(k in ("", "-NEXT") for k, _ in checks[1:])),
                "missing or unsupported MIR checks",
            )
            expected = [" ".join(x.split()) for _, x in checks[1:]]
            src, dst = map(mir_operations, (raw, expected))
            require(src and dst, "empty MIR sequence")
            if tracking:
                require(
                    all(k == "-NEXT" for k, _ in checks[1:]), "missing tracking records"
                )
                pair = (
                    mir_mulhi(raw, expected)
                    if kind == "mir_mulhi"
                    else mir_minmax(raw, expected)
                )
                if output:
                    printed = raw.copy()
                    if kind == "mir_mulhi":
                        printed[-1] += "(s32)"
                    require(
                        mir_body(tracked[name]) == printed and facts[name] == expected,
                        "llc differs from tracking inputs or facts",
                    )
            elif kind == "mir_half":

                def unchanged(doc):
                    return re.sub(
                        rf"^\s*[;#] {prefix}(?:-NEXT)?: .+\n", "", doc, flags=re.M
                    )

                require(
                    name in old
                    and unchanged(old[name]) == unchanged(body)
                    and raw[:2] == ["bb.0:", "liveins: $vgpr0"]
                    and raw[2:] == src
                    and checks[1] == ("", "liveins: $vgpr0")
                    and all(k == "-NEXT" for k, _ in checks[2:])
                    and len(expected) == len(dst) + 2
                    and expected[1] == "{{ $}}",
                    "changed source or incomplete legalizer checks",
                )
                for actual in generic_outputs:
                    check_generic_body(actual[name], raw[:2], dst)
                pair = mir_half(src, dst)
            elif kind == "mir_round":
                pair = mir_round(raw, checks[1:], dst)
            elif kind == "mir_ovfl":
                pair = mode_paths(raw, expected)
            elif kind == "mir_exec":
                labels = [x for x in raw if x.startswith("bb.")]
                require(labels, "missing EXEC block")
                if len(labels) > 1:
                    # Successor labels and uses must stay in their original blocks.
                    def successors(lines):
                        return [
                            (
                                re.sub(r"\(0x[0-9a-fA-F]+\)", "", x)
                                if x.startswith("successors:")
                                else x
                            )
                            for x in lines
                            if x.startswith(("bb.", "successors:", "liveins:"))
                            or x.startswith("S_")
                            and "BRANCH" in x
                            or x.startswith("S_ENDPGM ")
                        ]

                    require(
                        successors(raw) == successors(expected),
                        "changed EXEC successors",
                    )
                if output:
                    require(exec_outputs, "missing EXEC output")
                    printed = [x for x in expected if x != "{{ $}}"]
                    if len(labels) == 1:
                        require(
                            raw[0] == "bb.0:"
                            and raw[1].startswith("liveins: ")
                            and printed[:1] == raw[1:2],
                            "different EXEC entry",
                        )
                        printed.insert(0, raw[0])
                    for actual in exec_outputs:
                        require(
                            mir_body(actual[name]) == printed,
                            "llc differs from EXEC checks",
                        )
                pair = mir_exec(src, dst, body, wave=wave)
            else:
                require(
                    (not output or generic_outputs)
                    and sum(x.startswith("bb.") for x in raw) == 1
                    and any("G_UBFX " in x or "G_SBFX " in x for x in src),
                    "unsupported MIR property",
                )
                for actual in generic_outputs:
                    require(
                        raw[0] in ("bb.0:", "bb.0.entry:")
                        and raw[1].startswith("liveins: ")
                        and raw[2:] == src
                        and expected[:2] == [raw[1], "{{ $}}"]
                        and len(expected) == len(dst) + 2
                        and all(k == "-NEXT" for k, _ in checks[2:]),
                        "incomplete field checks",
                    )
                    check_generic_body(actual[name], raw[:2], dst)
                if errors:
                    pair = mir_field(src, dst, diagnose=True)
                    _, bits, _, width, folded = pair
                    domain = "in range" if folded + width <= bits else "still out of range"
                    reason = f"{errors[0]}. Folded offset={folded} {domain}"
                    yield name, 0, kind, (raw, expected, "field bounds", pair), reason
                    continue
                pair = mir_field(src, dst)
            if mode_outputs:
                expected = mode_body(raw, expected)
                for actual in mode_outputs:
                    require(
                        mir_body(actual[name]) == expected, "llc differs from MODE checks"
                    )
            elif rounding:
                expected = [prefix + k + ": " + line for k, line in checks[1:]]
        except ValueError as e:
            yield name, 0, kind, None, str(e)
        else:
            yield name, 0, kind, (raw, expected, kind, pair), ""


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
            re.findall(r"^ +(%\d+):_\([si]32\) = G_CONSTANT i32 (-?\d+)$", body, re.M)
        )
        for bits, op, off, width in re.findall(
            r"^ +%\d+:_\([si](32|64)\) = (G_[SU]BFX) %\d+, (%\d+)\([si]32\), (%\d+)$",
            body,
            re.M,
        ):
            if off in constants and width in constants:
                x, n = int(constants[off]), int(constants[width])
                if not 0 <= x < x + n <= int(bits):
                    yield f"{name}: {op} offset={x} width={n} out of range for s{bits}"


def abi_tool(bindir, tool, args, data):
    require(bindir, "ABI probes require --abi-bin from the head revision")
    try:
        return subprocess.run(
            [bindir.resolve() / tool, *args],
            input=data,
            capture_output=True,
            timeout=30,
        )
    except (OSError, subprocess.TimeoutExpired) as exc:
        raise ValueError(f"cannot run {tool}: {exc}") from exc


def abi_flags(text, bindir):
    # Only pass isolated, fully parsed metadata to llvm-as. Never execute RUN text.
    header, *parts = re.split(r"^;--- (\w+\.ll)\n", text, flags=re.M)
    runs = {}
    for line, raw in enumerate(header.splitlines(), 1):
        if not raw.startswith("; RUN:") or raw == "; RUN: split-file %s %t":
            continue
        m = re.fullmatch(
            r"; RUN: (not )?llvm-as --disable-output < %t/(\w+\.ll)"
            r"(?: 2>&1 \| FileCheck %s --check-prefix=(MERGE|TYPE))?",
            raw,
        )
        require(
            m and bool(m[1]) == bool(m[3]) and m[2] not in runs, "unsupported ABI RUN"
        )
        runs[m[2]] = (line, m[3] or "OK")
    require(
        runs and len(parts) == 2 * len(runs) and set(parts[::2]) == runs.keys(),
        "ABI split inputs do not match RUN lines",
    )
    diagnostics = {
        "MERGE": "'amdgpu_abi_waves_per_eu' module flag must use 'error' merge behaviour",
        "TYPE": "'amdgpu_abi_waves_per_eu' module flag must have a constant i32 value",
    }
    for name, module in zip(parts[::2], parts[1::2]):
        line, expected = runs[name]
        try:
            m = re.fullmatch(
                r"!llvm.module.flags = !\{!0\}\n"
                r'!0 = !\{i32 ([17]), !"amdgpu_abi_waves_per_eu", '
                r'(?:i([1-9][0-9]{0,2}) [0-9]{1,40}|!"[0-9]+")\}',
                module.strip(),
            )
            require(m, "unsupported ABI module flag")
            run = abi_tool(bindir, "llvm-as", ["--disable-output"], module.encode())
            errors = run.stderr.decode().splitlines()
            if expected == "OK":
                require(run.returncode == 0 and not errors, "expected llvm-as success")
            else:
                diagnostic = diagnostics[expected]
                require(
                    f"; {expected}: {diagnostic}" in header.splitlines()
                    and run.returncode == 1
                    and errors[-1:] == [diagnostic],
                    "unexpected ABI flag diagnostic",
                )
            pair = ("abi_flag", int(m[1]), int(m[2] or 0), expected)
            yield (
                name,
                line,
                "abi_flag",
                (module.splitlines(), errors, expected, pair),
                "",
            )
        except ValueError as e:
            yield name, line, "abi_flag", None, str(e)


GFX9_TRIPLE = "-triple=amdgpu9.00-amd-amdhsa"


def abi_range(text, bindir):
    run = f"// RUN: not llvm-mc {GFX9_TRIPLE} %s -filetype=null 2>&1 | FileCheck %s"
    require(text.startswith(run + "\n"), "unsupported occupancy diagnostic target")
    diagnostic = "expected .amdgpu_occupancy in the range [1, 10]"
    check = "// CHECK: :[[@LINE-1]]:{{[0-9]+}}: error: " + diagnostic
    lines = text.splitlines()
    indices = [
        i
        for i, line in enumerate(lines)
        if line.strip().startswith(".amdgpu_occupancy")
    ]
    require(indices, "missing occupancy diagnostics")
    for i in indices:
        m = re.fullmatch(r"\.amdgpu_info (\w+)", lines[i - 1].strip())
        value = re.fullmatch(r"\.amdgpu_occupancy (-?[0-9]{1,19})", lines[i].strip())
        require(
            m and value and lines[i + 1 : i + 2] == [check],
            "unsupported occupancy diagnostic",
        )
        n = int(value[1])
        require(
            -(1 << 63) <= n < (1 << 63) and str(n) == value[1],
            "unsupported occupancy literal",
        )
        probe = [lines[i - 1], lines[i]]
        try:
            result = abi_tool(
                bindir,
                "llvm-mc",
                [GFX9_TRIPLE, "-filetype=null"],
                ("\n".join(probe) + "\n").encode(),
            )
            errors = result.stderr.decode().splitlines()
            require(
                result.returncode == 1
                and errors
                and re.fullmatch(
                    r"<stdin>:2:[0-9]+: error: " + re.escape(diagnostic), errors[0]
                )
                and sum("error:" in line for line in errors) == 1,
                "unexpected occupancy diagnostic",
            )
            yield m[1], 1, "abi_range", (probe, errors, "range", ("abi_range", n)), ""
        except ValueError as e:
            yield m[1], 1, "abi_range", None, str(e)


def abi_section(dump, name):
    sections = re.findall(
        r"Name: " + re.escape(name) + r" \(\d+\)[^}]*?SectionData \(\n([^)]*)\n +\)",
        dump,
    )
    require(len(sections) == 1, f"missing or duplicate {name} section")
    data = bytearray()
    for line in sections[0].splitlines():
        m = re.fullmatch(r"\s*([0-9A-Fa-f]+): ([0-9A-Fa-f ]+)\|.*\|", line)
        require(m and int(m[1], 16) == len(data), f"invalid {name} dump")
        data.extend(bytes.fromhex(m[2]))
    return data


def abi_records(blocks, bindir):
    # Assemble the records together so an occupancy field can move the
    # following relocations and affect the next function's record.
    tags = {
        "info": 1,
        "flags": 2,
        "num_sgpr": 3,
        "num_vgpr": 4,
        "num_agpr": 5,
        "private_segment_size": 6,
        "occupancy": 11,
        "use": 7,
        "call": 8,
        "indirect_call": 9,
        "typeid": 10,
    }
    entries, relocs, probe = [], [], []
    strings, offsets = bytearray(b"\0"), {}
    pos = 0
    for block in blocks:
        attrs = {"flags": "0", "num_sgpr": "0", "num_vgpr": "0"}
        seen = set()
        for line in block[:-1]:
            m = re.fullmatch(r"\.amdgpu_(\w+) (\S+)", line)
            require(m and m[1] in tags and m[1] not in seen, "unsupported ABI record")
            seen.add(m[1])
            attrs[m[1]] = m[2]
        require(
            "info" in seen and block[-1] == ".end_amdgpu_info", "invalid ABI record"
        )
        for field, tag in tags.items():
            if field not in attrs:
                continue
            raw = attrs[field]
            if tag in (1, 7, 8):
                require(re.fullmatch(r"[a-zA-Z_]\w*", raw), "invalid ABI symbol")
                relocs.append(f"0x{pos + 2:X} R_AMDGPU_ABS64 {raw} 0x0")
                n = 0
                pos += 10
            else:
                if tag in (9, 10):
                    require(re.fullmatch(r'"[a-zA-Z0-9_]+"', raw), "invalid type ID")
                    if raw not in offsets:
                        offsets[raw] = len(strings)
                        strings.extend(raw[1:-1].encode() + b"\0")
                    n = offsets[raw]
                else:
                    require(
                        re.fullmatch(r"[0-9]{1,10}", raw) and int(raw) < 2**32,
                        "invalid ABI scalar",
                    )
                    n = int(raw)
                pos += 6
            entries.append((tag, n))
        probe.extend(block)
    obj = abi_tool(
        bindir,
        "llvm-mc",
        [GFX9_TRIPLE, "-filetype=obj"],
        ("\n".join(probe) + "\n").encode(),
    )
    require(obj.returncode == 0 and not obj.stderr, "cannot assemble ABI records")
    dump = abi_tool(
        bindir, "llvm-readobj", ["-r", "--sections", "--section-data", "-"], obj.stdout
    )
    require(dump.returncode == 0 and not dump.stderr, "cannot read ABI records")
    text = dump.stdout.decode()
    tables = re.findall(r"Section \(\d+\) \.rela\.amdgpu\.info \{\n([^}]*)\}", text)
    require(
        len(tables) == 1
        and [s.strip() for s in tables[0].strip().splitlines()] == relocs,
        "wrong ABI relocations",
    )
    if offsets:
        require(
            abi_section(text, ".amdgpu.strtab") == strings, "wrong ABI string table"
        )
    data = abi_section(text, ".amdgpu.info")
    pair = ("abi_records", tuple(entries), tuple(data))
    return probe, [data.hex(), *relocs], "combined records", pair


def info_occupancy(dump):
    # Parse TLV boundaries rather than matching bytes inside other payloads.
    data = abi_section(dump, ".amdgpu.info")
    require(data[:2] == b"\x01\x08", "missing INFO_FUNC")
    pos = 10
    # The only scalar attributes of this probe are the default flags, SGPR
    # and VGPR counts, private segment size and optional occupancy.
    for tag in (2, 3, 4, 6):
        require(data[pos : pos + 2] == bytes([tag, 4]), "unexpected ABI attribute")
        pos += 6
    require(len(data) in (pos, pos + 6), "unexpected ABI payload length")
    return tuple(data[pos:])


def abi_roundtrip(text, bindir):
    lines = [s.strip() for s in text.splitlines()]
    require(
        lines[:2]
        == [
            f"// RUN: llvm-mc {GFX9_TRIPLE} -filetype=asm %s | FileCheck --check-prefix=ASM %s",
            f"// RUN: llvm-mc {GFX9_TRIPLE} -filetype=obj %s | llvm-readobj -r --sections --section-data --string-dump=.amdgpu.strtab - | FileCheck --check-prefix=OBJ %s",
        ],
        "unsupported occupancy round trip target",
    )
    starts = [i for i, s in enumerate(lines) if s.startswith(".amdgpu_info")]
    ends = [i for i, s in enumerate(lines) if s == ".end_amdgpu_info"]
    require(starts and len(starts) == len(ends), "missing ABI blocks")
    for i, j in zip(starts, ends):
        name = re.fullmatch(r"\.amdgpu_info (\w+)", lines[i])
        require(
            name and i < j and not any(i < k < j for k in starts), "invalid ABI block"
        )
        attrs = [
            s
            for s in lines[i + 1 : j]
            if s.startswith((".amdgpu_private_segment_size", ".amdgpu_occupancy"))
        ]
        require(
            len(attrs) in (1, 2)
            and re.fullmatch(r"\.amdgpu_private_segment_size [0-9]+", attrs[0]),
            "unsupported ABI attributes",
        )
        value = None
        if len(attrs) == 2:
            m = re.fullmatch(r"\.amdgpu_occupancy ([1-9][0-9]?)", attrs[1])
            require(m, "unsupported ABI occupancy")
            value = int(m[1])
        probe = [lines[i], *attrs, lines[j]]
        data = ("\n".join(probe) + "\n").encode()
        try:
            asm = abi_tool(bindir, "llvm-mc", [GFX9_TRIPLE, "-filetype=asm"], data)
            obj = abi_tool(bindir, "llvm-mc", [GFX9_TRIPLE, "-filetype=obj"], data)
            require(
                asm.returncode == obj.returncode == 0
                and not asm.stderr
                and not obj.stderr,
                "failed to assemble occupancy probe",
            )
            output = [" ".join(s.split()) for s in asm.stdout.decode().splitlines()]
            fields = [
                s
                for s in output
                if s.startswith(
                    (
                        ".amdgpu_info",
                        ".amdgpu_private_segment_size",
                        ".amdgpu_occupancy",
                        ".end_amdgpu_info",
                    )
                )
            ]
            require(fields == probe, "changed occupancy in assembly")
            dump = abi_tool(
                bindir,
                "llvm-readobj",
                ["--sections", "--section-data", "-"],
                obj.stdout,
            )
            require(dump.returncode == 0 and not dump.stderr, "cannot read ABI object")
            payload = info_occupancy(dump.stdout.decode())
            pair = ("abi_roundtrip", value, payload)
            yield (
                name[1],
                2,
                "abi_roundtrip",
                (probe, fields + [bytes(payload).hex()], "occupancy", pair),
                "",
            )
        except ValueError as e:
            yield name[1], 2, "abi_roundtrip", None, str(e)
    if len(starts) > 1:
        blocks = [lines[i : j + 1] for i, j in zip(starts, ends)]
        try:
            yield ".amdgpu.info", 2, "abi_records", abi_records(blocks, bindir), ""
        except ValueError as e:
            yield ".amdgpu.info", 2, "abi_records", None, str(e)


ABI_TESTS = {
    "llvm/test/MC/AMDGPU/amdgpu-info-roundtrip.s": abi_roundtrip,
    "llvm/test/MC/AMDGPU/amdgpu-info-err.s": abi_range,
    "llvm/test/Verifier/AMDGPU/module-flag-abi-waves-per-eu.ll": abi_flags,
}


def result_summary(totals):
    output = "\n".join(
        f"{kind} {status} {n}" for (kind, status), n in sorted(totals.items())
    )
    complete = bool(totals) and all(status == "PROVED" for _, status in totals)
    return output, 0 if complete else 1


def render_comment(template, base, head, totals, revision):
    lines = []
    scopes = {
        "bfe_width": (
            "dynamic BFE widths",
            "At width 32 we compared the GFX6 store data with the intrinsic under InstCombine's masked-width rule. We assume the expected kernel argument layout and completed loads.",
        ),
        "mul_store": (
            "multiply-based stores",
            "We compared the inputs to the address addition and the stored word given the same completed pointer load. This excludes load readiness.",
        ),
        "dag_mulhi": (
            "DAG mulhi24 replacements",
            "We compared signed or unsigned high products assuming the same operands. The legalization dump leaves the operands and node identities unspecified.",
        ),
        "mulhi_lds": (
            "GFX6 LDS offsets",
            "We checked the 32-bit effective address and the nonnegative base bound, excluding the load result.",
        ),
        "mir_minmax": (
            "MIR MIN3 and MAX3 facts",
            "We proved the claimed leading zeros and sign bits for defined inputs. Unknown bits make no assertion about precision.",
        ),
        "mir_mulhi": (
            "MIR mulhi24 facts",
            "We checked the stated result sign bits and known zeros on defined inputs. This excludes the analysis implementation.",
        ),
        "block_count": (
            "workgroup counts",
            "We checked the quotient under the HSA layout, assuming positive sizes, valid group IDs and exact tiling for uniform groups. We retain the dynamic size selection for partial groups.",
        ),
        "group_size": (
            "workgroup sizes",
            "We checked the selected value and range given the HSA layout, a uniform group, an active ID and a full dimension between 1 and 1024. This excludes pointer and alignment guarantees.",
        ),
        "wave": (
            "wave atomic deltas",
            "We proved the update and any returned prefix values for serialized active lanes. We assume a common address, correct population and rank, election and broadcast. This excludes concurrency and memory-model refinement.",
        ),
        "mir_descriptor": (
            "buffer descriptor copies",
            "We checked the four words and offset for selected lanes, including waterfall comparisons. Entry broadcasts assume uniform inputs to direct scalar operations. This excludes full loop execution and memory behavior.",
        ),
        "uniform_buffer": (
            "GFX8 buffer addresses",
            "We checked the four descriptor words and vector offset assuming the HSA argument layout and a uniform table load. This excludes memory effects.",
        ),
        "tensor": (
            "tensor descriptor inserts",
            "We checked tensor descriptor copies, inserts and the output store operands including any mixed-use XOR assuming uniform VMEM results and the HSA argument layout. We checked the full multicast mask adjustment given the cluster workgroup ID. This excludes multicast delivery and memory effects.",
        ),
        "av_load": (
            "128-bit global load broadcasts",
            "We checked scalar addresses, GFX1250 XCNT protection and four broadcast words given shared address-add and first-lane results. This excludes memory behavior and ABI correctness.",
        ),
        "buffer_loop": (
            "GFX1250 buffer load loops",
            "We checked buffer address invariance, load result waits and agreement of the accumulated mask and EXEC at entry and at an arbitrary step given shared load and comparison results. This excludes termination, memory ordering and hardware timing.",
        ),
        "image_rename": (
            "indexed image register moves",
            "We checked image inputs, TFE initialization, returned words and status stores for initially active lanes given shared packing and image results. This excludes helper lanes and memory timing.",
        ),
        "prefetch": (
            "prefetch address words",
            "We compared pointer words and shader load results, checking XCNT before GFX1250 address reuse. This assumes shared load and first-lane results and excludes cache behavior and hardware timing.",
        ),
        "barrier_call": (
            "barrier kernel call targets",
            "We compared the second GOT address and call target with shared PC, relocation and load results. This excludes implicit ABI inputs, callee behavior and barrier semantics.",
        ),
        "async_loop": (
            "asynchronous loop operands",
            "We compared stage order and scalar inputs at loop entry, an arbitrary iteration and exit. We checked XCNT address reuse on the first iteration and one taken backedge. We assume shared operation results and the GFX1250 implicit XCNT drain between scalar and vector memory operations. This excludes memory effects and hardware timing.",
        ),
        "async_flow": (
            "asynchronous transfer operands",
            "We compared stage markers, descriptor and address inputs, saved EXEC and waits with shared instruction results. This excludes memory effects and hardware counter timing.",
        ),
        "mqsad": (
            "MQSAD operand copies",
            "We compared load addresses, inline asm register uses, MQSAD inputs and store operands for an active lane. This assumes shared load and MQSAD results and excludes timing and IR constraints.",
        ),
        "scalar_bit_select": (
            "uniform single-bit selects",
            "We checked the stored XOR of both selected words assuming defined HSA kernel arguments. This excludes memory validity, scheduling and poison behavior.",
        ),
        "bit_select": (
            "single-bit vector selects",
            "We compared both selected words or their XOR with the IR for defined inputs in the expected VGPRs. This excludes scheduling and poison behavior.",
        ),
        "select_vector": (
            "vector select lowering",
            "We compared the four scalar words passed to inline assembly with the IR vector at any iteration, assuming the kernel argument mapping. This excludes loop termination and scheduling.",
        ),
        "select_loop": (
            "loop select operands",
            "We checked all four scalar words at the inline assembly use for an arbitrary iteration, assuming identical kernel arguments. This excludes execution of the inline assembly.",
        ),
        "scheduled": (
            "rescheduled kernel memory operands",
            "We compared active-lane load and store operands assuming stable hardware inputs, shared loads and deterministic operation results. This excludes instruction semantics and hardware timing.",
        ),
        "branch_index": (
            "vector branch address setup",
            "We checked the masked index and pointer uses before CMPX with shared loads and zero as the third BITOP2 input. This excludes branch encoding, relocation and inline assembly behavior.",
        ),
        "lds_pointer": (
            "global indices and LDS pointer pairs",
            "We checked the masked index and both load-to-store paths assuming shared memory inputs and zero as the third BITOP2 input. This excludes hardware timing and IR pointer semantics.",
        ),
        "cluster_flow": (
            "cluster ID store operands",
            "We compared scalar inputs and checked address reuse under XCNT with a shared TTMP7 value. This excludes Attributor behavior and the hardware ABI.",
        ),
        "lds_fma": (
            "packed FMA first-lane inputs",
            "We compared first-active-lane operands through the store under fixed EXEC, shared LDS results and ordered LDS completion. This excludes FP semantics and ALU timing.",
        ),
        "division_flow": (
            "scalar division paths",
            "We compared SGPR inputs on both sides of the SCC branch through the final store, assuming shared operation results and nontrapping FP operations. This excludes division accuracy and pipeline timing.",
        ),
        "packed_scalar": (
            "GFX1251 packed scalar operands",
            "We compared the low SGPR pair read by each packed FP64 or U64 operand under LLVM's scalar broadcast rule, assuming shared loads and operation results. This excludes hardware and arithmetic semantics.",
        ),
        "arithmetic_flow": (
            "kernel arithmetic operands",
            "We compared scalar words consumed by arithmetic, vector moves and stores assuming invariant kernel arguments and shared operation results. This excludes arithmetic semantics and hardware timing.",
        ),
        "bf16_insert": (
            "BF16 vector insert operands",
            "We compared scalar inputs, lane masks and half selections assuming invariant kernargs and shared vector results. This excludes the IR index semantics and hardware timing.",
        ),
        "minmax_flow": (
            "min/max operands",
            "We compared scalar inputs and operation order in GFX12.50 min/max kernels assuming invariant kernargs and identical results for identical operations. This excludes floating-point semantics and hardware timing.",
        ),
        "cfs_flow": (
            "cache fill sizes and scalar operands",
            "We checked GFX13 CFS modifiers against IR and compared scalar inputs on the fallthrough path assuming invariant kernargs and shared results. This excludes cache behavior and memory ordering.",
        ),
        "atomic_flow": (
            "atomic kernel scalar inputs",
            "We compared scalar operands including saved EXEC masks on the fallthrough path with a single loop visit. This assumes shared results and invariant kernargs and excludes atomic semantics, other paths and timing.",
        ),
        "shader_words": (
            "shader unpack results",
            "We compared all scalar return words after an identical load prefix and KMCNT wait. This assumes shared input words and excludes the shader ABI and memory timing.",
        ),
        "bit_stores": (
            "expanded bit stores",
            "We compared the words written at each offset for shared packed input bits and an active lane. This excludes load validity and hardware timing.",
        ),
        "sgpr_rename": (
            "scalar register renames",
            "We compared scalar input words at every use in matched GFX1250 and GFX13 code assuming shared instruction results. We checked load completion before destination reuse and, on XCNT-enabled GFX1250 runs, address capture before immediate scalar writes. This excludes hardware timing and scheduling.",
        ),
        "mir_xcnt": (
            "GFX1250 scalar address waits",
            "We checked XCNT(0) placement against pending SGPR address reads within one memory pipeline. This assumes XNACK and excludes timing and allocation quality.",
        ),
        "mir_xcnt_values": (
            "XCNT allocation dataflow",
            "We compared register inputs at each operation and program exit, assuming shared instruction results, EXEC and completed loads. This excludes memory timing.",
        ),
        "loop_align": (
            "GFX950 loop alignment",
            "We checked the padding policy for an eight-byte loop header at every word offset, assuming standard .p2align semantics. This excludes final object layout and loop arithmetic.",
        ),
        "zero_wait": (
            "GFX1200 zero waits",
            "We checked the zero wait instructions, including combined load or store and DS waits. Lean proves readiness exactly when the requested counters are zero for a valid counter snapshot. This excludes timing and instruction legality.",
        ),
        "bvh_wait": (
            "GFX1310 BVH wait removal",
            "We checked that only a zero BVH wait was removed. Lean proves it is already satisfied for valid counters with no outstanding BVH operations. This assumes GFX1310 has no BVH producers and excludes instruction legality.",
        ),
        "cfs_rmw": (
            "atomic cache policy",
            "We checked the fill field, scope and return hint on GFX1310 atomic add and compare-and-swap instructions. This excludes arithmetic, retry logic and memory ordering.",
        ),
        "cfs_intrinsic": (
            "intrinsic cache policy",
            "We checked GFX1310 intrinsic fill sizes and atomic return hints. This excludes addresses, values, waits and memory ordering.",
        ),
        "cfs_pair": (
            "load and store fill sizes",
            "We checked each GFX1310 fill size against its own metadata, plus the wait and result register. This excludes addresses, cache behavior and memory ordering.",
        ),
        "global_cfs": (
            "global cache policy",
            "We checked GFX1310 fill size, scope, atomic return hint and adjacent waits. This excludes addresses, values, cache behavior and memory ordering.",
        ),
        "mir_cfs": (
            "volatile LDS DMA cache policy",
            "We checked the GFX13 volatile LDS DMA policy and wait sequence against the two memory operands. This excludes cache behavior and memory ordering.",
        ),
        "lds_shift": (
            "GFX950 LDS store offsets",
            "We checked the byte offset assuming a zero LDS base, the X workitem ID in the low ten bits of v0 and the HSA argument layout. This excludes access validity and memory effects.",
        ),
        "mir_cselect": (
            "GFX1250 scalar select folds",
            "We checked the result used by S_ENDPGM and proved when either SCC outcome gives the first source. Encoding is excluded.",
        ),
        "mir_shift_add": (
            "GFX950 shift-add folds",
            "We checked the epilog value for active lanes and proved exactly when the addend can be dropped. This excludes encoding and scheduling.",
        ),
        "mir_add_co": (
            "carry add encodings",
            "We checked V_ADD_CO_U32 opcode availability for the selected targets. This excludes operand legality and arithmetic.",
        ),
        "mir_add64": (
            "64-bit carry chains",
            "We checked that an active lane returns the global address plus the input pair modulo 2^64. This assumes a shared resolved symbol and excludes relocation handling.",
        ),
        "mir_lo256": (
            "Lo256 allocations",
            "We checked a spill-free allocation and the values of the low VGPR sum and eight live tuples for an active lane. This excludes spill weights and other live ranges.",
        ),
        "mir_ordered": (
            "GFX1250 register waits",
            "We checked VA_VDST bounds, explicit wait preservation or VMEM register waits on the modeled paths. This assumes same-pipeline completion order, ordered wide XDL writes and correct event classification. It excludes hardware timing and memory ordering.",
        ),
        "mir_wait": (
            "inline asm waits",
            "We checked VA_VDST(0) placement for declared VGPR conflicts with a following load or store in expert mode and its absence in the controls. We assume opaque asm and exclude hardware timing.",
        ),
        "mir_clause": (
            "MIR hard clause configurations",
            "We checked the scratch store and NOP sequence, encoded bundle lengths and configured bounds. This excludes scheduling and memory effects.",
        ),
        "mir_exec": (
            "MIR EXEC masks",
            "We checked the active mask given a shared predicate, and the retained saved mask where present. This excludes other flags and register allocation.",
        ),
        "mir_field": (
            "MIR bitfields",
            "We checked generic bitfield results against MIR expectations only for nonempty fields within the source width.",
        ),
        "field": ("bitfield substitutions", "We checked the extracted word and SCC."),
        "dataflow": (
            "load consumers",
            "We compared explicit consumer inputs and store data given matching completed reads and shared byte conversions and packed maxima. This excludes implicit uses, waits and memory ordering.",
        ),
        "ovfl": (
            "overflow modes",
            "We checked only MODE bit 23 at FP operations, calls and return, given a clear entry bit and an arbitrary bit after calls. This excludes data results.",
        ),
        "mir_half": (
            "MIR half conversions",
            "We checked the GFX8 expectations against the source MIR on defined inputs using finite FP16 decoding and truncation toward zero or nearest-even integer-to-half rounding. ANYEXT constrains only the original low bits. This excludes exceptions and hardware behavior.",
        ),
        "mir_round": (
            "MIR rounding fields",
            "For a loop we checked RNE at F64 and RTZ at F16 interpolation for every MODE entering the checked window. Other paths assume RNE at entry. A partial negative check covers only preservation of bits 3:2 by the specified write. A complete path also checks bit 23 at the listed consumers.",
        ),
        "mir_ovfl": (
            "MIR overflow modes",
            "We checked MODE bit 23 at the listed conversions and FP operations and at ordinary returns without explicit mode writes. We assume a clear entry bit and omit other fields and numeric results.",
        ),
        "bf8_constant": (
            "BF8 infinity constants",
            "We checked the low return bits of scalar and packed infinity constants against OCP E5M2 conversion with the IR saturation flag.",
        ),
        "bf8_snan": (
            "GFX13 BF8 signaling NaNs",
            "The assumed OCP model alone cannot establish hardware signaling NaN preservation.",
        ),
        "fp8_zero": (
            "Software FP8 signed zeros",
            "We checked the sign bit selected for both zero inputs through the infinity and NaN selections and result packing.",
        ),
        "fp8_nan": (
            "Software FP8 NaN selections",
            "We checked quiet NaN preservation in E4M3FN and E5M2 and signaling NaN preservation in E5M2. This excludes sign, payload and exceptions.",
        ),
        "fp8_inf": (
            "Software FP8 infinity selections",
            "We compared only the selected bytes for both infinities with saturated OCP conversion. This excludes finite rounding, NaNs, exceptions and the GFX13 hardware path.",
        ),
        "fp8_argument": (
            "FP8 call arguments",
            "We checked the zero-extended GFX13 argument at the call, assuming MODE-controlled OCP narrowing and GOT resolution. This excludes callee behavior.",
        ),
        "fp8_product": (
            "FP8 multiply results",
            "We checked both GFX13 return bytes through the masked pair and unsigned conversion. This assumes MODE-controlled OCP narrowing and identical FP32 multiplication for equal operands.",
        ),
        "fp8": (
            "FP8 and BF8 packs",
            "We checked the GFX13 mode bracket and packed result bytes using OCP round-to-nearest-even with saturation controlled by MODE bit 23. We assume the bit starts clear and hardware implements this conversion.",
        ),
        "fdot2": (
            "DOT2 result classes",
            "We proved the GFX950 and GFX11 FP16 DOT2 models never return a signaling NaN. With denormals preserved, removing max(x, x) on that result preserves its bits and the modeled minimum with max(y, y). This excludes contraction, IR minnum semantics, exceptions and hardware behavior.",
        ),
        "clamp": (
            "clamp selects",
            "We checked selection and reuse given a common clamp and addition. This assumes the same clamp behavior for NaNs, signed zero and denormals.",
        ),
        "lds_reduction": (
            "LDS reduction stores",
            "We compared transpose read address multisets and both stored words after LGKM waits, assuming stable read results per address and a shared output pointer.",
        ),
        "lds_output": (
            "ordered LDS read addresses",
            "We compared emitted LDS read addresses in order from a shared v0. Read values and timing are outside the proof.",
        ),
        "lds": (
            "LDS read addresses",
            "We compared multisets of byte addresses relative to a shared base. This excludes read ordering, loaded values and their uses.",
        ),
        "low16": (
            "low half results",
            "We compared only the low 16 result bits for shared register inputs.",
        ),
        "fma_inputs": (
            "packed FMA inputs",
            "We compared the four operand triples before floating-point arithmetic.",
        ),
        "load": (
            "load results",
            "Load results assume the same completed 16-bit reads. We did not check addresses, waits or ordering.",
        ),
        "offset": (
            "offset calculations",
            "We checked byte offsets on the listed path, assuming the same descriptor and selected lane, with IR no-wrap premises where used. This excludes access validity and load merging.",
        ),
        "atomic_vote": (
            "atomic shader votes",
            "We checked the store guard and returned words for two true votes, assuming a shared address and a returning atomic add. The extractor requires a zero-count wait before first use. For combined adds we checked lane election, EXEC restoration, broadcast and the delta against serial lane order. Prefix counts and cross-row routing use local models. This excludes memory order and timing.",
        ),
        "mir_vote": (
            "legalized quad votes",
            "We checked per-lane quad votes after bank legalization, deriving predicates from U32 comparisons or scalar truncation. The scalar path models an SCC broadcast to active lanes. This excludes later instruction selection.",
        ),
        "wqm_vote": (
            "active quad votes",
            "We checked the OR of active predicates in each group of four lanes against the head IR, deriving U32 equality and inequality masks from lane inputs. This includes straight-line return words, conditional phi words, conditional EXEC restoration, kill masks, survivor return words and lane selection for the post-kill swap where present. It excludes memory behavior, exports, scheduling and floating-point arithmetic.",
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
            "We checked lane routing and packing given the same converted BF16 lanes. Conversion, rounding and store effects are assumed.",
        ),
        "magnitude": (
            "legacy product magnitudes",
            "We compared exact products and differences on normal inputs before rounding, excluding exceptional values and flushing.",
        ),
        "contract": (
            "contracted sums",
            "We compared exact sums before rounding for contracted legacy FMA and MAD with normal inputs. We did not compare fused and unfused results or check exceptional values, flushing or rounding.",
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
                "bf8_snan": "GFX13 BF8 signaling NaN cases under the OCP model",
            }.get(kind, kind + " cases")
            gaps.append(f"{n} {label}" if kind == "file" else f"{n} unchecked {label}")
    mismatches = totals.get(("fp8_inf", "MISMATCH"), 0)
    if mismatches:
        noun = "conversion" if mismatches == 1 else "conversions"
        summary += f". Lean proved a mismatch for both signs of infinity in {mismatches} software {noun}. This comparison alone does not establish a regression"
    if count := totals.get(("fp8_nan", "MISMATCH")):
        summary += f". Lean found {count} software NaN class mismatches"
    if count := totals.get(("bf8_constant", "MISMATCH")):
        summary += f". Lean proved {count} BF8 constant mismatches"
    if count := totals.get(("mir_ovfl", "MISMATCH")):
        noun = "case" if count == 1 else "cases"
        summary += f". Lean found a changed MODE bit at the builtin in {count} unsupported mixed conversion {noun}"
    if count := totals.get(("bfe_width", "MISMATCH")):
        summary += f". Lean proved {count} BFE width mismatches present in both revisions"
    excluded = "\nCoverage gaps include " + " and ".join(gaps) + "." if gaps else ""
    scope = ""
    if totals["changed", "PROVED"]:
        scope = "We compared old and new result bits for all matching inputs."
    if totals["lowering", "PROVED"]:
        scope += "\nFor revised bitfield lowerings, we compared the new instructions with the IR."
    if totals["added", "PROVED"] or totals["added", "NATIVE"]:
        scope += "\nFor added tests, we compared IR operations with expected instructions on defined inputs."
    for kind, (_, description) in scopes.items():
        if (
            totals[kind, "PROVED"]
            or totals.get((kind, "MISMATCH"))
            or (kind == "bf8_snan" and totals[kind, "UNKNOWN"])
        ):
            scope += "\n" + description
    output, exit_status = result_summary(totals)
    mir = any(kind.startswith("mir_") for kind, _ in totals)
    return template.read_text().format(
        files="selected FileCheck expectations" if mir else "only `.ll` files",
        exclusions="and whole functions" if mir else "whole functions and `.mir` files",
        counts=(
            "per MIR function or RUN configuration"
            if mir
            else "per `RUN` configuration"
        ),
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
    parser.add_argument(
        "--llc-output",
        type=Path,
        help="directory of trusted llc outputs by revision, test path and RUN line",
    )
    parser.add_argument(
        "--opt-output",
        type=Path,
        help="directory of trusted InstCombine IR by head revision, test name and RUN line",
    )
    parser.add_argument(
        "--abi-bin",
        type=Path,
        help="trusted LLVM head binary directory for AMDGPU ABI probes",
    )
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
    (out / "revisions.txt").write_text(f"base {base}\nhead {head}\nisa {ISA}\nmodel {MODEL}\n")
    rows, proofs, slices = [], {}, []
    for item in files:
        path = item["filename"]
        shuffle = path in (
            "llvm/test/Transforms/InstCombine/AMDGPU/wave-shuffle-permlane-xor.ll",
            "llvm/test/Transforms/InstCombine/AMDGPU/wave-shuffle-patterns.ll",
            "llvm/test/Transforms/InstCombine/AMDGPU/wave-shuffle-patterns-wave64.ll",
        )
        abi = ABI_TESTS.get(path)
        if not abi and not shuffle and not path.startswith(ROOT):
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
        label = Path(path).name if shuffle or abi else path[len(ROOT) :]
        try:
            require(
                (abi or path.endswith((".ll", ".mir")))
                and item["status"] in ("added", "modified"),
                "unsupported file or change type",
            )
            before = fetch(base, path) if not abi and item["status"] == "modified" else ""
            after = fetch(head, path)
            extract = mir_cases if path.endswith(".mir") else cases

            def read_output(line, *, base_line=None, head_only=False):
                run = after.splitlines()[line - 1]
                head_only = head_only or (
                    not before
                    or run.removeprefix("# RUN: ") in ORDERED_RUNS
                    or (
                        "-mtriple=amdgpu13.10" in run
                        and "@llvm.convert.to.arbitrary.fp." in after
                        and "Float8" in after
                    )
                    or (
                        path.endswith(".mir")
                        and (
                            "si-mode-register " in run
                            or "-run-pass=legalizer " in run
                            or "print<gisel-value-tracking>" in run
                            or "amdgpu-reg-bank-select,amdgpu-reg-bank-legalize" in run
                            or "amdgpu-postlegalizer-combiner " in run
                            or (
                                "si-optimize-exec-masking " in run
                                and "--check-prefixes=" not in run
                            )
                        )
                    )
                )
                require(
                    not Path(label).is_absolute() and ".." not in Path(label).parts,
                    "invalid llc output path",
                )
                runs = [(head, line)]
                if not head_only:
                    runs.insert(0, (base, base_line or line))
                files = []
                for sha, number in runs:
                    file = args.llc_output / sha / f"{label}.{number}.txt"
                    require(file.is_file(), f"missing llc output for RUN line {number}")
                    files.append(file)
                return [f.read_text() for f in files]

            def read_opt(line):
                file = args.opt_output / head / f"{label}.{line}.txt"
                require(file.is_file(), f"missing opt output for RUN line {line}")
                return file.read_text()

            if abi:
                rows_for_file = abi(after, args.abi_bin)
            elif shuffle:
                rows_for_file = shuffle_cases(
                    before, after, read_opt if args.opt_output else None
                )
            else:
                rows_for_file = extract(
                    before, after, read_output if args.llc_output else None
                )
            for fn, line, kind, result, reason in rows_for_file:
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
    by_name = {name: pair for pair, name in proofs.items()}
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
            if passed.get(lemma) == "UNKNOWN" and by_name[lemma][0] == "ordered":
                reason = "ordering of second matrix-scale increment unknown"
            if passed.get(lemma) == "UNKNOWN" and kind == "bf8_snan":
                width = by_name[lemma][1]
                reason = f"OCP model quiets an f{width} signaling NaN to 0x7f, GFX13 hardware unverified"
            if lemma and lemma not in passed:
                reason = "Lean did not prove the goal, see proofs.log"
            if status == "MISMATCH" and kind == "bf8_constant":
                _, _, _, actual, expected = by_name[lemma]
                reason = f"BF8 constant returned {actual:#x}, expected {expected:#x}"
            elif status == "MISMATCH" and kind == "fp8_nan":
                _, width, fmt, nan, category, _ = by_name[lemma]
                reason = f"f{width} {category} NaN selected {nan:#x}, not a {fmt} {category} NaN"
            elif status == "MISMATCH" and kind == "mir_ovfl":
                reason = "unsupported mixed conversions: builtin MODE[23] changed from 1 to 0"
            elif status == "MISMATCH" and kind == "bfe_width":
                data = by_name[lemma][1]
                reason = f"data={data:#x} width=32: both revisions store nonzero, masked intrinsic returns zero"
            elif status == "MISMATCH":
                _, _, fmt, code, _, limit = by_name[lemma]
                reason = f"{fmt} +/-Inf selected {code:#x}/{code|128:#x}, expected {limit:#x}/{limit|128:#x}"
            totals[kind, status] += 1
            print(status, kind, label, fn, line, lemma, reason, sep="\t", file=log)
    output, exit_status = result_summary(totals)
    print(output or "No comparable AMDGPU test sequences")
    if not args.llc_output and not args.opt_output and not args.abi_bin:
        comment(out, base, head, totals)
    return exit_status


if __name__ == "__main__":
    raise SystemExit(main())
