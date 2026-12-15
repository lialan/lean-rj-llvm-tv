#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Measure which elementwise i32 kernels the generated path accepts, and why the others fail.

usage: coverage.py [--work DIR] [--jobs N] [--json OUT.json] [--md OUT.md] [--baseline B.json]
                   [--only NAME,...]

The script generates a corpus of small elementwise kernels (`CORPUS`: every IR operation of the
plan alone and in small combinations), compiles each one with the pinned LLVM in four
configurations, and runs `rjtv scan` (`RjLLVMCli/Scan.lean`) on each result:

* IR: `opt -O3` of the generated source, then `scripts/strip_abi_hints.py` (as
  `scripts/mk_fixture.sh`). The same IR goes to every configuration.
* `llc -O3` and `llc -O0`, each with `-global-isel=0` and `-global-isel=1`; `ld.lld -shared`.
* The body: the words of the kernel's text between the common prologue
  (`scripts/gen_ew_launch.py`, `PROLOGUE`) and the final `s_endpgm`. A text without the
  prologue or the end: target rejection `prologue/end`.

For each kernel and configuration the record holds the four results of `rjtv scan` (`contract`,
`source`, `target`, `join`), the first IR instruction that the source analysis does not accept
(its text and a category), and the first machine instruction that the target analysis does not
accept (its `llvm-objdump` text and the mnemonic). The JSON file has every record; the Markdown
file has the acceptance rates and the most frequent rejection causes.

Acceptance:
* `tv3`: `contract`, `target` and `join` accept (the input of `rjtv prove`);
* `seq`: the extended source analysis with its obligations (`sourceX`, when `rjtv scan` reports
  it), `target` and its join (`joinX`) accept: the instruction-sequence theorem
  `RjLLVM.Gen.SeqTV.ew_seq_tv` applies;
* `level1`, `level2`: every check that the generated certificate of profile `checked-sync`
  (level 1) or `checked-async` (level 2) decides passes, for the kernel class of `rjtv scan`
  (`class`: `straight`, `obligations`, `controlFlow`; level 2 is never claimed for
  `controlFlow`). This counts analysis results only. No certificates are built or replayed.

Tools: LLVM_BIN (default $HOME/llvm-project/build/bin), LLD (default /opt/rocm/llvm/bin/ld.lld),
RJTV (default .lake/build/bin/rjtv).
"""
import argparse
import collections
import concurrent.futures
import json
import os
import pathlib
import re
import struct
import subprocess
import sys

ROOT = pathlib.Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "scripts"))
import gen_ew_launch  # noqa: E402

BIN = pathlib.Path(os.environ.get("LLVM_BIN", pathlib.Path.home() / "llvm-project/build/bin"))
LLD = os.environ.get("LLD", "/opt/rocm/llvm/bin/ld.lld")
RJTV = os.environ.get("RJTV", str(ROOT / ".lake/build/bin/rjtv"))
TGT = ["-mtriple=amdgcn-amd-amdhsa", "-mcpu=gfx1250", "-mattr=+wavefrontsize32"]
CONFIGS = [("O3", "sdag", ["-O3", "-global-isel=0"]), ("O3", "gisel", ["-O3", "-global-isel=1"]),
           ("O0", "sdag", ["-O0", "-global-isel=0"]), ("O0", "gisel", ["-O0", "-global-isel=1"])]

DL = ("e-p:64:64-p1:64:64-p2:32:32-p3:32:32-p4:64:64-p5:32:32-p6:32:32-p7:160:256:256:32-"
      "p8:128:128:128:48-p9:192:256:256:32-i64:64-v16:16-v24:32-v32:32-v48:64-v96:128-v192:256-"
      "v256:256-v512:512-v1024:1024-v2048:2048-n32:64-S32-A5-G1-ni:7:8:9")

# ---------------------------------------------------------------------------------------------
# The corpus. Each entry: name, body (LLVM IR lines computing %r from %x = a[i], %y = b[i] and
# the scalar %s), the intrinsics it declares. The memory forms (i8, i16, i64) have their own
# templates (`mem`).

I32_OPS = [
    # name, body
    ("add", "%r = add i32 %x, %y"),
    ("sub", "%r = sub i32 %x, %y"),
    ("mul", "%r = mul i32 %x, %y"),
    ("and", "%r = and i32 %x, %y"),
    ("or", "%r = or i32 %x, %y"),
    ("xor", "%r = xor i32 %x, %y"),
    ("add_nsw", "%r = add nsw i32 %x, %y"),
    ("add_nuw", "%r = add nuw i32 %x, %y"),
    ("sub_nsw", "%r = sub nsw i32 %x, %y"),
    ("sub_nuw", "%r = sub nuw i32 %x, %y"),
    ("mul_nsw", "%r = mul nsw i32 %x, %y"),
    ("mul_nuw", "%r = mul nuw i32 %x, %y"),
    ("shl_nsw_c", "%r = shl nsw i32 %x, 3"),
    ("shl_nuw_c", "%r = shl nuw i32 %x, 3"),
    ("or_disjoint", "%r = or disjoint i32 %x, %y"),
    ("shl_c", "%r = shl i32 %x, 5"),
    ("lshr_c", "%r = lshr i32 %x, 5"),
    ("ashr_c", "%r = ashr i32 %x, 5"),
    ("lshr_exact_c", "%r = lshr exact i32 %x, 2"),
    ("shl_v", "%r = shl i32 %x, %y"),
    ("lshr_v", "%r = lshr i32 %x, %y"),
    ("ashr_v", "%r = ashr i32 %x, %y"),
    ("shl_s", "%r = shl i32 %x, %s"),
    ("shl_v_mask", "%m = and i32 %y, 31\n  %r = shl i32 %x, %m"),
    ("add_lit", "%r = add i32 %x, 12345"),
    ("add_inline", "%r = add i32 %x, 64"),
    ("mul_lit", "%r = mul i32 %x, 100"),
    ("and_lit", "%r = and i32 %x, 65280"),
    ("not", "%r = xor i32 %x, -1"),
    ("neg", "%r = sub i32 0, %x"),
    ("add_s", "%r = add i32 %x, %s"),
    ("mul_s", "%r = mul i32 %x, %s"),
    ("sub_s", "%r = sub i32 %s, %x"),
    ("uniform_mul", "%u = mul i32 %s, %s\n  %r = add i32 %x, %u"),
    ("uniform_add", "%u = add i32 %s, 7\n  %r = xor i32 %x, %u"),
    ("smin", "%r = call i32 @llvm.smin.i32(i32 %x, i32 %y)"),
    ("smax", "%r = call i32 @llvm.smax.i32(i32 %x, i32 %y)"),
    ("umin", "%r = call i32 @llvm.umin.i32(i32 %x, i32 %y)"),
    ("umax", "%r = call i32 @llvm.umax.i32(i32 %x, i32 %y)"),
    ("abs", "%r = call i32 @llvm.abs.i32(i32 %x, i1 false)"),
    ("abs_poison", "%r = call i32 @llvm.abs.i32(i32 %x, i1 true)"),
    ("relu", "%r = call i32 @llvm.smax.i32(i32 %x, i32 0)"),
    ("clamp", "%t = call i32 @llvm.smax.i32(i32 %x, i32 -100)\n"
              "  %r = call i32 @llvm.smin.i32(i32 %t, i32 100)"),
    ("umin_c", "%r = call i32 @llvm.umin.i32(i32 %x, i32 255)"),
    ("sel_slt", "%c = icmp slt i32 %x, %y\n  %r = select i1 %c, i32 %x, i32 %y"),
    ("sel_eq0", "%c = icmp eq i32 %x, 0\n  %r = select i1 %c, i32 %y, i32 %x"),
    ("sel_ugt_c", "%c = icmp ugt i32 %x, 100\n  %r = select i1 %c, i32 %y, i32 7"),
    ("sel_absdiff", "%c = icmp sgt i32 %x, %y\n  %d1 = sub i32 %x, %y\n  %d2 = sub i32 %y, %x\n"
                    "  %r = select i1 %c, i32 %d1, i32 %d2"),
    ("zext_icmp", "%c = icmp eq i32 %x, %y\n  %r = zext i1 %c to i32"),
    ("sext_icmp", "%c = icmp ult i32 %x, %y\n  %r = sext i1 %c to i32"),
    ("udiv_c", "%r = udiv i32 %x, 7"),
    ("urem_c", "%r = urem i32 %x, 7"),
    ("sdiv_c", "%r = sdiv i32 %x, 7"),
    ("srem_c", "%r = srem i32 %x, 7"),
    ("udiv_pow2", "%r = udiv i32 %x, 8"),
    ("sdiv_pow2", "%r = sdiv i32 %x, 4"),
    ("urem_pow2", "%r = urem i32 %x, 16"),
    ("udiv_v", "%r = udiv i32 %x, %y"),
    # combinations
    ("addmul_s", "%t = add i32 %x, %y\n  %r = mul i32 %t, %s"),
    ("xorsub_s", "%t = xor i32 %x, %y\n  %r = sub i32 %t, %s"),
    ("shlor_s", "%t = shl i32 %x, 3\n  %r = or i32 %t, %s"),
    ("mad", "%t = mul i32 %x, %y\n  %r = add i32 %t, %s"),
    ("madd1", "%t = add i32 %y, 1\n  %r = mul i32 %t, %x"),
    ("andor_s", "%t = and i32 %x, %y\n  %r = or i32 %t, %s"),
    ("shifts_add", "%t = lshr i32 %x, 2\n  %u = shl i32 %y, 1\n  %r = add i32 %t, %u"),
    ("sub_mul3", "%t = mul i32 %y, 3\n  %r = sub i32 %x, %t"),
    ("avg", "%t = add i32 %x, %y\n  %r = lshr i32 %t, 1"),
    ("lshl_add", "%t = shl i32 %x, 4\n  %r = add i32 %t, %y"),
    ("xor3", "%t = xor i32 %x, %y\n  %r = xor i32 %t, %s"),
    ("or3", "%t = or i32 %x, %y\n  %r = or i32 %t, %s"),
    ("bfe", "%t = lshr i32 %x, 4\n  %r = and i32 %t, 255"),
    ("sext_inreg", "%t = shl i32 %x, 24\n  %r = ashr i32 %t, 24"),
    ("add_nsw_mul", "%t = mul nsw i32 %x, %y\n  %r = add nsw i32 %t, %s"),
    ("nuw_shl_add", "%t = shl nuw i32 %x, 2\n  %r = add nuw i32 %t, %y"),
    ("relu_add", "%t = add i32 %x, %y\n  %r = call i32 @llvm.smax.i32(i32 %t, i32 0)"),
    ("min_max", "%t = call i32 @llvm.umin.i32(i32 %x, i32 %y)\n"
                "  %r = call i32 @llvm.umax.i32(i32 %t, i32 %s)"),
    ("div_add", "%t = udiv i32 %x, 3\n  %r = add i32 %t, %y"),
    ("sel_add", "%c = icmp slt i32 %x, 0\n  %t = add i32 %x, %y\n  %r = select i1 %c, i32 %t, i32 %y"),
    # prefetches in the body (llvm.prefetch, llvm.amdgcn.global/flat.prefetch, s.prefetch.data)
    ("pf_add", "%pf = getelementptr i8, ptr addrspace(1) %pa, i64 256\n"
               "  call void @llvm.prefetch.p1(ptr addrspace(1) %pf, i32 0, i32 3, i32 1)\n"
               "  %r = add i32 %x, %y"),
    ("pf_in_add", "call void @llvm.prefetch.p1(ptr addrspace(1) %pb, i32 0, i32 3, i32 1)\n"
                  "  %r = add i32 %x, %y"),
    ("pf_wr_add", "call void @llvm.prefetch.p1(ptr addrspace(1) %out, i32 1, i32 3, i32 1)\n"
                  "  %r = add i32 %x, %y"),
    ("gpf_add", "%pf = getelementptr i8, ptr addrspace(1) %pb, i64 512\n"
                "  call void @llvm.amdgcn.global.prefetch(ptr addrspace(1) %pf, i32 0)\n"
                "  %r = add i32 %x, %y"),
    ("spf_add", "call void @llvm.amdgcn.s.prefetch.data.p1(ptr addrspace(1) %b, i32 0)\n"
                "  %r = add i32 %x, %y"),
    ("spf_len_mul", "call void @llvm.amdgcn.s.prefetch.data.p1(ptr addrspace(1) %a, i32 128)\n"
                    "  %r = mul i32 %x, %s"),
    ("pf_relu", "%pf = getelementptr i8, ptr addrspace(1) %pa, i64 -64\n"
                "  call void @llvm.prefetch.p1(ptr addrspace(1) %pf, i32 0, i32 0, i32 1)\n"
                "  %r = call i32 @llvm.smax.i32(i32 %x, i32 0)"),
    ("fpf_add", "%fp = addrspacecast ptr addrspace(1) %pb to ptr\n"
                "  call void @llvm.amdgcn.flat.prefetch(ptr %fp, i32 0)\n"
                "  %r = add i32 %x, %y"),
    # bitwise functions of up to three operands (v_bitop3_b32 on gfx1250)
    ("bitop3_mux", "%t = and i32 %x, %s\n  %ns = xor i32 %s, -1\n  %u = and i32 %y, %ns\n"
                   "  %r = or i32 %t, %u"),
    ("bitop3_orand", "%t = or i32 %x, %y\n  %r = and i32 %t, %s"),
    ("bitop3_xorand", "%t = xor i32 %x, %y\n  %r = and i32 %t, %s"),
    ("bitop3_xoror", "%t = xor i32 %x, %y\n  %r = or i32 %t, %s"),
    ("bitop3_andxor", "%t = and i32 %x, %y\n  %r = xor i32 %t, %s"),
    ("bitop3_nor", "%t = or i32 %x, %y\n  %u = xor i32 %t, -1\n  %r = and i32 %u, %s"),
    ("bitop3_nand", "%t = and i32 %x, %y\n  %u = xor i32 %t, -1\n  %r = and i32 %u, %s"),
    ("bitop3_andn_or", "%ny = xor i32 %y, -1\n  %t = and i32 %x, %ny\n  %r = or i32 %t, %s"),
    ("bitop3_and3n", "%ny = xor i32 %y, -1\n  %t = and i32 %x, %ny\n  %r = and i32 %t, %s"),
    ("bitop3_xnor3", "%t = xor i32 %x, %y\n  %u = xor i32 %t, %s\n  %r = xor i32 %u, -1"),
    ("bitop3_orxor_c", "%t = or i32 %x, %y\n  %r = xor i32 %t, 255"),
    ("bitop3_andnot", "%nx = xor i32 %x, -1\n  %r = and i32 %nx, %y"),
    ("bitop3_ornot", "%nx = xor i32 %x, -1\n  %r = or i32 %nx, %y"),
    ("bitop3_maj", "%t = and i32 %x, %y\n  %u = and i32 %x, %s\n  %v = and i32 %y, %s\n"
                   "  %w = or i32 %t, %u\n  %r = or i32 %w, %v"),
    ("bitop3_xorc_and", "%t = xor i32 %x, 1234\n  %u = and i32 %t, %x\n  %r = or i32 %u, %y"),
    # llvm/test/CodeGen/AMDGPU/bitop3-shared-operand.ll, @bitop3_umax_xor_and
    ("bitop3_shared", "%mix = xor i32 %x, %s\n  %sh = shl i32 %mix, 8\n"
                      "  %sel = call i32 @llvm.umax.i32(i32 %sh, i32 %mix)\n"
                      "  %xx = xor i32 %sel, %mix\n  %r = and i32 %xx, %sel"),
    # uniform scalar computations on %s (SALU code: s_bfe, s_and, s_lshl, s_max, ...)
    ("s_bfe_u", "%t = lshr i32 %s, 4\n  %u = and i32 %t, 255\n  %r = add i32 %x, %u"),
    ("s_bfe_i", "%t = shl i32 %s, 20\n  %u = ashr i32 %t, 24\n  %r = add i32 %x, %u"),
    ("s_and_mask", "%u = and i32 %s, 33554431\n  %r = add i32 %x, %u"),
    ("s_xor_mask", "%u = and i32 %s, 33554431\n  %r = xor i32 %x, %u"),
    ("s_shl_add", "%t = shl i32 %s, 2\n  %u = add i32 %x, %t\n  %r = add i32 %u, 7"),
    ("s_lshr", "%u = lshr i32 %s, 3\n  %r = add i32 %x, %u"),
    ("s_ashr", "%u = ashr i32 %s, 3\n  %r = add i32 %x, %u"),
    ("s_sub", "%u = sub i32 100, %s\n  %r = mul i32 %x, %u"),
    ("s_or", "%u = or i32 %s, 6\n  %r = mul i32 %x, %u"),
    ("s_xor", "%u = xor i32 %s, 1000\n  %r = mul i32 %x, %u"),
    ("s_not", "%u = xor i32 %s, -1\n  %r = mul i32 %x, %u"),
    ("s_andn", "%n = xor i32 %s, -1\n  %u = and i32 %n, 1000\n  %r = mul i32 %x, %u"),
    ("s_smax", "%u = call i32 @llvm.smax.i32(i32 %s, i32 3)\n  %r = mul i32 %x, %u"),
    ("s_smin", "%u = call i32 @llvm.smin.i32(i32 %s, i32 -3)\n  %r = mul i32 %x, %u"),
    ("s_umin", "%u = call i32 @llvm.umin.i32(i32 %s, i32 1000)\n  %r = mul i32 %x, %u"),
    ("s_umax", "%u = call i32 @llvm.umax.i32(i32 %s, i32 1000)\n  %r = mul i32 %x, %u"),
    ("s_abs", "%u = call i32 @llvm.abs.i32(i32 %s, i1 false)\n  %r = mul i32 %x, %u"),
    ("s_lshl2_add", "%t = shl i32 %s, 2\n  %u = add i32 %t, 1000\n  %r = mul i32 %x, %u"),
    ("s_shl_v", "%u = shl i32 %s, %s\n  %r = add i32 %x, %u"),
    ("s_chain", "%t = lshr i32 %s, 8\n  %u = and i32 %t, 4095\n  %v = shl i32 %u, 2\n"
                "  %w = add i32 %v, 12\n  %r = mul i32 %x, %w"),
    ("wgid_x", "%w = call i32 @llvm.amdgcn.workgroup.id.x()\n  %r = add i32 %x, %w"),
]

# Memory forms: (name, element type of a/b, of out, body lines with %x, %y of the element type;
# computes %r of the out type).
MEM_OPS = [
    ("i8_zext", "i8", "i32", "%xe = zext i8 %x to i32\n  %ye = zext i8 %y to i32\n"
                             "  %r = add i32 %xe, %ye"),
    ("i8_sext", "i8", "i32", "%xe = sext i8 %x to i32\n  %r = mul i32 %xe, 3"),
    ("i16_zext", "i16", "i32", "%xe = zext i16 %x to i32\n  %ye = zext i16 %y to i32\n"
                               "  %r = add i32 %xe, %ye"),
    ("i16_sext", "i16", "i32", "%xe = sext i16 %x to i32\n  %r = sub i32 0, %xe"),
    ("store_i8", "i32", "i8", "%t = add i32 %x, %y\n  %r = trunc i32 %t to i8"),
    ("store_i16", "i32", "i16", "%t = xor i32 %x, %y\n  %r = trunc i32 %t to i16"),
    ("i8_add_i8", "i8", "i8", "%r = add i8 %x, %y"),
    ("i64_add", "i64", "i64", "%r = add i64 %x, %y"),
    ("i64_mul", "i64", "i64", "%r = mul i64 %x, %y"),
    ("i64_from_i32", "i32", "i64", "%xe = sext i32 %x to i64\n  %ye = zext i32 %y to i64\n"
                                   "  %r = add i64 %xe, %ye"),
]

# Buffer forms (raw buffer intrinsics through a buffer resource `ptr addrspace(8) %ra`, and a
# fat pointer `ptr addrspace(7)`): (name, extra lines before the body, body). `%x` is a buffer
# load, `%y = b[i]`, `%r` the stored value. The `bstore` forms store `%r` through `%ra` instead of
# `out` (`buf_kernel_text`).
BUF_LD = "call i32 @llvm.amdgcn.raw.ptr.buffer.load.i32(ptr addrspace(8) %ra"
BUF_OPS = [
    ("buf_ld", f"%vo = shl i32 %i, 2\n  %x = {BUF_LD}, i32 %vo, i32 0, i32 0)", "%r = add i32 %x, %y"),
    ("buf_ld_c16_nuw", "%v4 = shl nuw nsw i32 %i, 2\n  %vo = add nuw nsw i32 %v4, 16\n"
     f"  %x = {BUF_LD}, i32 %vo, i32 0, i32 0)", "%r = xor i32 %x, %y"),
    ("buf_ld_c16", "%v4 = shl i32 %i, 2\n  %vo = add i32 %v4, 16\n"
     f"  %x = {BUF_LD}, i32 %vo, i32 0, i32 0)", "%r = xor i32 %x, %y"),
    ("buf_ld_c124_nuw", "%v4 = shl nuw nsw i32 %i, 2\n  %vo = add nuw nsw i32 %v4, 124\n"
     f"  %x = {BUF_LD}, i32 %vo, i32 0, i32 0)", "%r = add i32 %x, %y"),
    ("buf_ld_soff_c", f"%vo = shl i32 %i, 2\n  %x = {BUF_LD}, i32 %vo, i32 16, i32 0)",
     "%r = add i32 %x, %y"),
    ("buf_ld_soff_s", f"%vo = shl i32 %i, 2\n  %x = {BUF_LD}, i32 %vo, i32 %s, i32 0)",
     "%r = add i32 %x, %y"),
    ("buf_ld_glc", f"%vo = shl i32 %i, 2\n  %x = {BUF_LD}, i32 %vo, i32 0, i32 1)",
     "%r = add i32 %x, %y"),
    ("buf_ld_neighbor", f"%vo = shl i32 %i, 3\n  %x = {BUF_LD}, i32 %vo, i32 0, i32 0)",
     "%r = add i32 %x, %y"),
    ("buf_ld_uniform", f"%x = {BUF_LD}, i32 0, i32 0, i32 0)", "%r = add i32 %x, %y"),
    ("buf_ld_struct", "%x = call i32 @llvm.amdgcn.struct.ptr.buffer.load.i32(ptr addrspace(8) %ra,"
     " i32 %i, i32 0, i32 0, i32 0)", "%r = add i32 %x, %y"),
    ("buf_fat_ld", "%fp = addrspacecast ptr addrspace(8) %ra to ptr addrspace(7)\n"
     "  %pf = getelementptr i32, ptr addrspace(7) %fp, i32 %i\n  %x = load i32, ptr addrspace(7) %pf",
     "%r = add i32 %x, %y"),
    ("buf_st", f"%vo = shl i32 %i, 2\n  %x = {BUF_LD}, i32 %vo, i32 0, i32 0)",
     "%r = sub i32 %x, %y\n  bstore"),
    ("buf_st_only", "%vo = shl i32 %i, 2\n  %x = load i32, ptr addrspace(1) %pa",
     "%r = mul i32 %x, %y\n  bstore"),
    ("buf_st_c16_nuw", "%v4 = shl nuw nsw i32 %i, 2\n  %vo = add nuw nsw i32 %v4, 16\n"
     "  %x = load i32, ptr addrspace(1) %pa", "%r = add i32 %x, %y\n  bstore"),
]

INTRINSICS = ["smin", "smax", "umin", "umax"]


def kernel_text(name, body, ta="i32", tout="i32"):
    decls = ["declare i32 @llvm.amdgcn.workitem.id.x()"]
    for f in INTRINSICS:
        if f"@llvm.{f}.i32" in body:
            decls.append(f"declare i32 @llvm.{f}.i32(i32, i32)")
    if "@llvm.abs.i32" in body:
        decls.append("declare i32 @llvm.abs.i32(i32, i1)")
    if "@llvm.prefetch.p1" in body:
        decls.append("declare void @llvm.prefetch.p1(ptr addrspace(1), i32, i32, i32)")
    if "@llvm.amdgcn.global.prefetch" in body:
        decls.append("declare void @llvm.amdgcn.global.prefetch(ptr addrspace(1), i32)")
    if "@llvm.amdgcn.flat.prefetch" in body:
        decls.append("declare void @llvm.amdgcn.flat.prefetch(ptr, i32)")
    if "@llvm.amdgcn.s.prefetch.data.p1" in body:
        decls.append("declare void @llvm.amdgcn.s.prefetch.data.p1(ptr addrspace(1), i32)")
    if "@llvm.amdgcn.workgroup.id.x" in body:
        decls.append("declare i32 @llvm.amdgcn.workgroup.id.x()")
    return f'''target datalayout = "{DL}"
target triple = "amdgcn-amd-amdhsa"

{chr(10).join(decls)}

define amdgpu_kernel void @{name}(ptr addrspace(1) noalias %out, ptr addrspace(1) noalias readonly %a,
    ptr addrspace(1) noalias readonly %b, i32 %s) {{
entry:
  %i = call i32 @llvm.amdgcn.workitem.id.x()
  %pa = getelementptr {ta}, ptr addrspace(1) %a, i32 %i
  %pb = getelementptr {ta}, ptr addrspace(1) %b, i32 %i
  %x = load {ta}, ptr addrspace(1) %pa
  %y = load {ta}, ptr addrspace(1) %pb
  {body}
  %po = getelementptr {tout}, ptr addrspace(1) %out, i32 %i
  store {tout} %r, ptr addrspace(1) %po
  ret void
}}
'''


def buf_kernel_text(name, pre, body):
    """A buffer form of `BUF_OPS`: `out[i] = %r`, or with `bstore` in the body, the raw buffer store
    of `%r` at `%vo` through `%ra` (no `out`)."""
    store = "bstore" in body
    body = body.replace("\n  bstore", "")
    decls = ["declare i32 @llvm.amdgcn.workitem.id.x()",
             "declare i32 @llvm.amdgcn.raw.ptr.buffer.load.i32(ptr addrspace(8), i32, i32, i32 immarg)",
             "declare i32 @llvm.amdgcn.struct.ptr.buffer.load.i32(ptr addrspace(8), i32, i32, i32, "
             "i32 immarg)",
             "declare void @llvm.amdgcn.raw.ptr.buffer.store.i32(i32, ptr addrspace(8), i32, i32, "
             "i32 immarg)"]
    if store:
        params = ("ptr addrspace(8) %ra, ptr addrspace(1) noalias readonly %a,\n"
                  "    ptr addrspace(1) noalias readonly %b, i32 %s")
        tail = "call void @llvm.amdgcn.raw.ptr.buffer.store.i32(i32 %r, ptr addrspace(8) %ra, i32 %vo, i32 0, i32 0)"
    else:
        params = ("ptr addrspace(1) noalias %out, ptr addrspace(8) %ra,\n"
                  "    ptr addrspace(1) noalias readonly %b, i32 %s")
        tail = "%po = getelementptr i32, ptr addrspace(1) %out, i32 %i\n  store i32 %r, ptr addrspace(1) %po"
    pa = "%pa = getelementptr i32, ptr addrspace(1) %a, i32 %i\n  " if store else ""
    return f'''target datalayout = "{DL}"
target triple = "amdgcn-amd-amdhsa"

{chr(10).join(decls)}

define amdgpu_kernel void @{name}({params}) {{
entry:
  %i = call i32 @llvm.amdgcn.workitem.id.x()
  {pa}%pb = getelementptr i32, ptr addrspace(1) %b, i32 %i
  {pre}
  %y = load i32, ptr addrspace(1) %pb
  {body}
  {tail}
  ret void
}}
'''


def corpus():
    out = [(f"k_{n}", kernel_text(f"k_{n}", b)) for n, b in I32_OPS]
    out += [(f"k_{n}", kernel_text(f"k_{n}", b, ta, to)) for n, ta, to, b in MEM_OPS]
    out += [(f"k_{n}", buf_kernel_text(f"k_{n}", pre, b)) for n, pre, b in BUF_OPS]
    return out


# ---------------------------------------------------------------------------------------------
# Compiling

def run(cmd, cwd=None):
    p = subprocess.run(cmd, cwd=cwd, capture_output=True, text=True)
    if p.returncode != 0:
        raise RuntimeError(f"{' '.join(map(str, cmd))}: {p.stderr.strip()[:400]}")
    return p.stdout


def prepare_ir(work, name, text):
    d = work / name
    d.mkdir(parents=True, exist_ok=True)
    (d / "source.ll").write_text(text)
    run([BIN / "opt", *TGT, "-O3", "-S", "source.ll", "-o", "input.raw.ll"], cwd=d)
    run([sys.executable, str(ROOT / "scripts/strip_abi_hints.py"), "input.raw.ll", "input.ll"],
        cwd=d)
    return d


def compile_cfg(d, tag, flags):
    c = d / tag
    c.mkdir(exist_ok=True)
    run([BIN / "llc", *TGT, *flags, "-filetype=obj", str(d / "input.ll"), "-o", "kernel.o"], cwd=c)
    run([LLD, "-shared", "kernel.o", "-o", "kernel.hsaco"], cwd=c)
    dis = run([BIN / "llvm-objdump", "-d", "--mcpu=gfx1250", "kernel.hsaco"], cwd=c)
    (c / "kernel.dis").write_text(dis)
    return c


def body_of(hsaco):
    """The body words, the address of the first body word, or the reason there is none."""
    data = hsaco.read_bytes()
    loads, _notes, syms = gen_ew_launch.read_elf(data)
    kds = [s for s, _v, _ in syms if s.endswith(".kd")]
    if len(kds) != 1:
        return None, None, "not one kernel"
    kernel = kds[0][:-3]
    funcs = [(v, size) for s, v, size in syms if s == kernel]
    entry, size = funcs[0]
    words = list(struct.unpack_from(f"<{size // 4}I", data,
                                    gen_ew_launch.file_offset(loads, entry)))
    pro = gen_ew_launch.PROLOGUE
    if words[:len(pro)] != pro:
        return None, None, "prologue/end: the text does not start with the common prologue"
    if words[-1] != gen_ew_launch.ENDPGM:
        return None, None, "prologue/end: the text does not end with s_endpgm"
    return words[len(pro):-1], entry + 4 * len(pro), None


DIS_LINE = re.compile(r"^\s+(\S.*?)\s+//\s+([0-9A-Fa-f]+):")


def dis_at(dis, addr):
    for line in dis.splitlines():
        m = DIS_LINE.match(line)
        if m and int(m.group(2), 16) == addr:
            return m.group(1).strip()
    return "?"


def ir_insts(text, kernel):
    """The instruction lines of the kernel's entry block, without the terminator."""
    lines = text.splitlines()
    out, inside = [], False
    for ln in lines:
        if ln.startswith("define") and f"@{kernel}(" in ln:
            inside = True
            continue
        if not inside:
            continue
        s = ln.strip()
        if s == "}":
            break
        if not s or s.endswith(":") or s.startswith(";") or s.startswith("ret "):
            continue
        out.append(s)
    return out


def ir_category(inst):
    """A short category of an IR instruction: opcode, flags, operand kind."""
    rhs = inst.split("=", 1)[1].strip() if "=" in inst.split("(")[0] else inst
    toks = rhs.replace(",", " ").split()
    op = toks[0]
    if op in ("tail", "call"):
        m = re.search(r"@([\w.]+)", rhs)
        return f"call @{m.group(1) if m else '?'}"
    flags = [t for t in toks[1:] if t in ("nsw", "nuw", "exact", "disjoint", "nneg", "samesign")]
    cat = " ".join([op] + flags)
    if op in ("shl", "lshr", "ashr"):
        last = toks[-1]
        cat += " (constant)" if re.fullmatch(r"-?\d+", last) else " (register)"
    if op in ("udiv", "sdiv", "urem", "srem"):
        last = toks[-1]
        cat += " (constant)" if re.fullmatch(r"-?\d+", last) else " (register)"
    if op in ("icmp",):
        cat += f" {toks[1]}"
    if op in ("load", "store", "zext", "sext", "trunc", "select"):
        ty = next((t for t in toks[1:] if re.fullmatch(r"i\d+", t)), "")
        cat += f" {ty}"
    return cat


def mnemonic(text):
    return text.split()[0] if text and text != "?" else "?"


def scan_one(d, c, name):
    rec = {}
    body, base, why = body_of(c / "kernel.hsaco")
    args = [RJTV, "scan", "--source", str(d / "input.ll"), "--kernel", name]
    if body is not None:
        (c / "body.json").write_text(json.dumps(body))
        args += ["--body", str(c / "body.json")]
    out = run(args, cwd=ROOT)
    rec = json.loads(out)
    # the Lean texts of `rjtv scan` (for scripts/gen_seq_examples.py) are not part of the record
    rec.get("target", {}).pop("result", None)
    rec.get("sourceX", {}).pop("obls", None)
    rec.get("sourceCF", {}).pop("spec", None)
    if body is None:
        rec["target"] = {"ok": False, "reason": why, "index": None}
        rec["target_inst"] = "(prologue)"
        rec["target_cat"] = "prologue/end"
    else:
        t = rec["target"]
        if not t["ok"]:
            if t.get("index") is not None:
                txt = dis_at((c / "kernel.dis").read_text(), base + 4 * t["index"])
                rec["target_inst"] = txt
                kind = "operands" if t["reason"].startswith("abstract step") else "opcode"
                rec["target_cat"] = f"{mnemonic(txt)} ({kind})"
            else:
                rec["target_inst"] = ""
                rec["target_cat"] = t["reason"]
    insts = ir_insts((d / "input.ll").read_text(), name)
    for key in ("source", "sourceX"):
        s = rec.get(key)
        if s and not s["ok"]:
            if s.get("index") is not None and s["index"] < len(insts):
                rec[f"{key}_inst"] = insts[s["index"]]
                rec[f"{key}_cat"] = ir_category(insts[s["index"]])
            else:
                rec[f"{key}_inst"] = ""
                rec[f"{key}_cat"] = s["reason"]
    return rec


def accepted(rec):
    tv3 = rec["contract"]["ok"] and rec["target"]["ok"] and rec["join"]["ok"]
    if "sourceX" in rec:
        seq = rec["sourceX"]["ok"] and rec["target"]["ok"] and rec["joinX"]["ok"]
    else:
        seq = tv3
    return tv3, seq


def one_kernel(work, name, text, cfgs):
    try:
        d = prepare_ir(work, name, text)
    except RuntimeError as e:
        return [{"kernel": name, "config": f"{o}-{s}", "error": str(e)} for o, s, _ in cfgs]
    out = []
    for o, s, flags in cfgs:
        tag = f"{o}-{s}"
        try:
            c = compile_cfg(d, tag, flags)
            rec = scan_one(d, c, name)
        except RuntimeError as e:
            rec = {"kernel": name, "error": str(e)}
        rec["config"] = tag
        rec["kernel"] = name
        out.append(rec)
    return out


# ---------------------------------------------------------------------------------------------
# The report

CLASSES = ["straight", "obligations", "controlFlow"]


def summarize(recs):
    ok = [r for r in recs if "error" not in r]
    by_class = {c: {"n": 0, "level1": 0, "level2": 0} for c in CLASSES + ["none"]}
    lv_cfg = collections.OrderedDict()
    for r in ok:
        c = by_class[r.get("class") or "none"]
        c["n"] += 1
        c["level1"] += bool(r.get("level1"))
        c["level2"] += bool(r.get("level2"))
        v = lv_cfg.setdefault(r["config"], {"n": 0, "level1": 0, "level2": 0})
        v["n"] += 1
        v["level1"] += bool(r.get("level1"))
        v["level2"] += bool(r.get("level2"))
    lv1_causes = collections.Counter((r.get("level1_reason") or "")[:120].replace("|", "/")
                                     for r in ok
                                     if r.get("class") and not r.get("level1"))
    n = len(ok)
    tv3 = sum(accepted(r)[0] for r in ok)
    seq = sum(accepted(r)[1] for r in ok)
    per_cfg = collections.OrderedDict()
    for r in ok:
        c = per_cfg.setdefault(r["config"], [0, 0, 0])
        a = accepted(r)
        c[0] += 1
        c[1] += a[0]
        c[2] += a[1]
    src_key = "sourceX" if any("sourceX" in r for r in ok) else "source"
    src_ir = {}
    for r in ok:
        src_ir.setdefault(r["kernel"], r)
    src_causes = collections.Counter(r.get(f"{src_key}_cat") for r in src_ir.values()
                                     if not r[src_key]["ok"])
    src_plain = collections.Counter(r.get("source_cat") for r in src_ir.values()
                                    if not r["source"]["ok"])
    tgt_causes = collections.Counter(r.get("target_cat") for r in ok if not r["target"]["ok"])
    joink = "joinX" if src_key == "sourceX" else "join"
    join_fail = [r for r in ok if r[src_key]["ok"] and r["target"]["ok"] and not r[joink]["ok"]]
    con_ok = sum(1 for r in src_ir.values() if r["contract"]["ok"])
    return {
        "records": n,
        "errors": len(recs) - n,
        "kernels": len(src_ir),
        "accepted_tv3": tv3,
        "accepted_seq": seq,
        "per_config": {k: {"n": v[0], "tv3": v[1], "seq": v[2]} for k, v in per_cfg.items()},
        "contract_ok_kernels": con_ok,
        "source_ok_kernels": sum(1 for r in src_ir.values() if r["source"]["ok"]),
        "sourceX_ok_kernels": sum(1 for r in src_ir.values()
                                  if r.get("sourceX", r["source"])["ok"]),
        "target_ok": sum(1 for r in ok if r["target"]["ok"]),
        "source_causes": src_causes.most_common(),
        "source_causes_plain": src_plain.most_common(),
        "target_causes": tgt_causes.most_common(),
        "join_failures": [(r["kernel"], r["config"], r[joink]["reason"][:200]) for r in join_fail],
        "level1": sum(bool(r.get("level1")) for r in ok),
        "level2": sum(bool(r.get("level2")) for r in ok),
        "by_class": by_class,
        "levels_per_config": lv_cfg,
        "level1_causes": lv1_causes.most_common(15),
    }


def pct(a, b):
    return f"{a}/{b} ({100.0 * a / b:.0f}%)" if b else "0/0"


def markdown(summary, baseline=None):
    s = summary
    L = ["# Instruction coverage of the generated path", "",
         "Generated by `scripts/coverage.py` (do not edit). The corpus: "
         f"{s['kernels']} small elementwise kernels (`CORPUS` in the script: each IR operation "
         "of the plan alone and in small combinations), each compiled with the pinned LLVM in "
         "four configurations (`opt -O3`, then `llc -O3`/`-O0` with `-global-isel=0`/`1`): "
         f"{s['records']} code objects. `rjtv scan` runs the analyses on each.", "",
         "These counts measure analysis acceptance only. The scan does not issue or replay "
         "certificates.", "",
         "* **Plain join** (`accepted_tv3` in JSON): the contract, target analysis and plain "
         "join accept.",
         "* **Sequence**: the extended source analysis (`srcAnalyzeX`, with its definedness "
         "obligations), the target analysis and the join accept: the instruction-sequence "
         "theorem `RjLLVM.Gen.SeqTV.ew_seq_tv` applies (for the inputs that meet the "
         "obligations).", ""]
    L += ["## Acceptance", "", "| Measure | Now |" + (" Before |" if baseline else ""),
          "|---|---|" + ("---|" if baseline else "")]

    def row(label, key, total="records"):
        line = f"| {label} | {pct(s[key], s[total])} |"
        if baseline:
            line += f" {pct(baseline[key], baseline[total])} |"
        return line
    L.append(row("Accepted, plain join", "accepted_tv3"))
    L.append(row("Accepted, sequence", "accepted_seq"))
    L.append(row("Kernels with an accepted contract", "contract_ok_kernels", "kernels"))
    L.append(row("Kernels the plain source analysis accepts", "source_ok_kernels", "kernels"))
    L.append(row("Kernels the extended source analysis accepts", "sourceX_ok_kernels", "kernels"))
    L.append(row("Code objects the target analysis accepts", "target_ok"))
    L += ["", "| Configuration | Code objects | Plain join | Sequence |", "|---|---|---|---|"]
    for k, v in s["per_config"].items():
        L.append(f"| `{k}` | {v['n']} | {pct(v['tv3'], v['n'])} | {pct(v['seq'], v['n'])} |")
    if "by_class" in s:
        L += ["", "## Analysis acceptance by kernel class and profile", "",
              "`rjtv scan` (`class`, `level1`, `level2`): every check that the generated "
              "certificate of `checked-sync` (level 1) or `checked-async` (level 2) decides "
              "passes. Level 2 is not claimed for the control-flow class.", "",
              f"Level 1: {pct(s['level1'], s['records'])} of the code objects; level 2: "
              f"{pct(s['level2'], s['records'])}.", "",
              "| Class | Code objects | Level 1 | Level 2 |", "|---|---|---|---|"]
        for c in CLASSES + ["none"]:
            v = s["by_class"][c]
            L.append(f"| `{c}` | {v['n']} | {pct(v['level1'], v['n'])} | "
                     f"{pct(v['level2'], v['n'])} |")
        L += ["", "| Configuration | Code objects | Level 1 | Level 2 |", "|---|---|---|---|"]
        for k, v in s["levels_per_config"].items():
            L.append(f"| `{k}` | {v['n']} | {pct(v['level1'], v['n'])} | "
                     f"{pct(v['level2'], v['n'])} |")
        if s["level1_causes"]:
            L += ["", "Code objects of a class without level 1, by the first failed check:", "",
                  "| Cause | Code objects |", "|---|---|"]
            for c, n in s["level1_causes"]:
                L.append(f"| {c} | {n} |")
    L += ["", "## Source: the first IR form the analysis does not accept", "",
          "Per kernel (the IR is the same in the four configurations).", "",
          "| Cause | Kernels |", "|---|---|"]
    for c, n in s["source_causes"]:
        L.append(f"| `{c}` | {n} |")
    L += ["", "## Target: the first machine instruction the analysis does not accept", "",
          "Per code object. `(opcode)`: `classify` has no case for the instruction; "
          "`(operands)`: the abstract step does not accept its operands or values.", "",
          "| Cause | Code objects |", "|---|---|"]
    for c, n in s["target_causes"]:
        L.append(f"| `{c}` | {n} |")
    if s["join_failures"]:
        L += ["", "## Join failures", "", "Both analyses accept, the normal forms differ "
              "(UNKNOWN; `rjdiff` looks for a counterexample).", "",
              "| Kernel | Configuration |", "|---|---|"]
        for k, c, _ in s["join_failures"]:
            L.append(f"| `{k}` | `{c}` |")
    if baseline:
        L += ["", "## Before the extension", "", "| Cause (source) | Kernels |", "|---|---|"]
        for c, n in baseline["source_causes"]:
            L.append(f"| `{c}` | {n} |")
        L += ["", "| Cause (target) | Code objects |", "|---|---|"]
        for c, n in baseline["target_causes"]:
            L.append(f"| `{c}` | {n} |")
    return "\n".join(L) + "\n"


def main():
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    ap.add_argument("--work", default=os.environ.get("RJTV_COV_WORK", "/tmp/rjtv-coverage"))
    ap.add_argument("--jobs", type=int, default=8)
    ap.add_argument("--json", default=str(ROOT / "docs/coverage.json"))
    ap.add_argument("--md", default=str(ROOT / "docs/coverage.md"))
    ap.add_argument("--baseline", default=None)
    ap.add_argument("--only", default=None)
    a = ap.parse_args()
    work = pathlib.Path(a.work)
    work.mkdir(parents=True, exist_ok=True)
    ks = corpus()
    if a.only:
        sel = set(a.only.split(","))
        ks = [k for k in ks if k[0] in sel]
    recs = []
    with concurrent.futures.ThreadPoolExecutor(a.jobs) as ex:
        for out in ex.map(lambda k: one_kernel(work, k[0], k[1], CONFIGS), ks):
            recs.extend(out)
    recs.sort(key=lambda r: (r["kernel"], r["config"]))
    summary = summarize(recs)
    base = None
    if a.baseline:
        base = json.loads(pathlib.Path(a.baseline).read_text())["summary"]
    pathlib.Path(a.json).write_text(json.dumps({"summary": summary, "records": recs},
                                               indent=1, sort_keys=True) + "\n")
    pathlib.Path(a.md).write_text(markdown(summary, base))
    print(f"coverage: {summary['kernels']} kernels, {summary['records']} code objects, "
          f"errors {summary['errors']}; plain join {pct(summary['accepted_tv3'], summary['records'])}, "
          f"sequence {pct(summary['accepted_seq'], summary['records'])}, "
          f"level 1 {pct(summary['level1'], summary['records'])}, "
          f"level 2 {pct(summary['level2'], summary['records'])}")


if __name__ == "__main__":
    main()
