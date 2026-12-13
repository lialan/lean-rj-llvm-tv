#!/usr/bin/env bash
# Build a fixture directory from its source.ll with the pinned toolchain (the recipe of the
# existing fixtures' build.txt): opt -O3 -> input.ll, llc -O3 -> kernel.s/kernel.o,
# ld.lld -> kernel.hsaco, llvm-objdump -> kernel.dis, and a build.txt with versions and hashes.
#
# Usage: scripts/mk_fixture.sh fixtures/NAME [OPT_LEVEL]   (OPT_LEVEL for llc, default 3)
# Tools: LLVM_BIN (default $HOME/llvm-project/build/bin), LLD (default /opt/rocm/llvm/bin/ld.lld).
set -euo pipefail
dir=$1
lvl=${2:-3}
bin=${LLVM_BIN:-$HOME/llvm-project/build/bin}
lld=${LLD:-/opt/rocm/llvm/bin/ld.lld}
tgt=(-mtriple=amdgcn-amd-amdhsa -mcpu=gfx1250 -mattr=+wavefrontsize32)
cd "$dir"
test -f source.ll
"$bin/opt" "${tgt[@]}" -O3 -S source.ll -o input.ll
"$bin/llc" "${tgt[@]}" -O$lvl input.ll -o kernel.s
"$bin/llc" "${tgt[@]}" -O$lvl -filetype=obj input.ll -o kernel.o
"$lld" -shared kernel.o -o kernel.hsaco
"$bin/llvm-objdump" -d --mcpu=gfx1250 kernel.hsaco > kernel.dis
{
  echo "llvm: $("$bin/llc" --version | sed -n 's/.*LLVM version //p') ($(git -C "$bin/../.." rev-parse HEAD 2>/dev/null || echo unknown))"
  echo "lld: $("$lld" --version)"
  echo "target: amdgcn-amd-amdhsa cpu=gfx1250 attr=+wavefrontsize32"
  echo "commands:"
  echo "  $bin/opt ${tgt[*]} -O3 -S source.ll -o input.ll"
  echo "  $bin/llc ${tgt[*]} -O$lvl input.ll -o kernel.s"
  echo "  $bin/llc ${tgt[*]} -O$lvl -filetype=obj input.ll -o kernel.o"
  echo "  $lld -shared kernel.o -o kernel.hsaco"
  echo "sha256:"
  sha256sum source.ll input.ll kernel.o kernel.hsaco | sed 's/^/  /'
} > build.txt
rm -f kernel.o
