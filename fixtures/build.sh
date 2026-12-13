#!/usr/bin/env bash
# Build one fixture: source.ll -> input.ll (opt -O3, the IR the backend receives) -> kernel.o ->
# kernel.hsaco, plus kernel.s, kernel.dis and build.txt (tool versions, commands, SHA-256).
# Usage: fixtures/build.sh <fixture-dir>. LLVM_BIN and LLD override the tools. LLC_OPT sets the
# llc optimization level (default -O3). If the directory has a file `config`, it is sourced
# first: it can set LLC_OPT and INPUT_FROM (a fixture directory whose input.ll is copied, without
# running opt, so that two configurations compile the same IR).
set -euo pipefail
dir=$1
LLVM_BIN=${LLVM_BIN:-$HOME/llvm-project/build/bin}
LLD=${LLD:-/opt/rocm/llvm/bin/ld.lld}
TRIPLE=amdgcn-amd-amdhsa
CPU=gfx1250
ATTR=+wavefrontsize32
cd "$dir"
LLC_OPT=${LLC_OPT:-}
INPUT_FROM=${INPUT_FROM:-}
if [ -f config ]; then . ./config; fi
LLC_OPT=${LLC_OPT:--O3}
if [ -n "$INPUT_FROM" ]; then
  first="cp ../$INPUT_FROM/input.ll input.ll"
else
  first="$LLVM_BIN/opt -mtriple=$TRIPLE -mcpu=$CPU -mattr=$ATTR -O3 -S source.ll -o input.ll"
fi
cmds=(
  "$first"
  "$LLVM_BIN/llc -mtriple=$TRIPLE -mcpu=$CPU -mattr=$ATTR $LLC_OPT input.ll -o kernel.s"
  "$LLVM_BIN/llc -mtriple=$TRIPLE -mcpu=$CPU -mattr=$ATTR $LLC_OPT -filetype=obj input.ll -o kernel.o"
  "$LLD -shared kernel.o -o kernel.hsaco"
)
for c in "${cmds[@]}"; do eval "$c" 2> >(grep -v 'no subarch' >&2); done
"$LLVM_BIN/llvm-objdump" -d --mcpu=$CPU kernel.hsaco > kernel.dis
{
  echo "llvm: $("$LLVM_BIN/llc" --version | sed -n 's/.*LLVM version //p') ($(git -C "$LLVM_BIN/../.." rev-parse HEAD 2>/dev/null || echo unknown))"
  echo "lld: $("$LLD" --version)"
  echo "target: $TRIPLE cpu=$CPU attr=$ATTR"
  echo "commands:"; for c in "${cmds[@]}"; do echo "  ${c//$HOME/'~'}"; done
  echo "sha256:"; sha256sum $([ -f source.ll ] && echo source.ll) input.ll kernel.o kernel.hsaco | sed 's/^/  /'
} > build.txt
