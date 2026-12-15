#!/usr/bin/env bash
# Build a fixture directory with the pinned toolchain:
#   opt -O3 source.ll -> input.raw.ll (opt's output, kept unchanged)
#   strip_abi_hints.py -> input.ll (removes "amdgpu-no-*" hints that contradict the function's own
#     intrinsic calls; AMDGPUUsage defines that combination as UB; see
#     docs/investigations/amdgpu-no-workitem-id-x.md)
#   llc -> kernel.s/kernel.o, ld.lld -> kernel.hsaco, llvm-objdump -> kernel.dis
# and a build.txt with the tool revisions, the binary hashes and the hashes of every file.
#
# Usage: scripts/mk_fixture.sh fixtures/NAME [OPT_LEVEL [FROM_FIXTURE]]
#   OPT_LEVEL: for llc (default 3).
#   FROM_FIXTURE: take input.raw.ll from fixtures/FROM_FIXTURE instead of running opt on
#     source.ll (for a second llc configuration of the same IR).
#   LLC_FLAGS (environment): more llc options (for example -global-isel=1), recorded in
#     build.txt. LLC_EXTRA is the same (its options follow those of LLC_FLAGS).
# Tools: LLVM_BIN (default $HOME/llvm-project/build/bin), LLD (default /opt/rocm/llvm/bin/ld.lld).
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
dir=$1
lvl=${2:-3}
from=${3:-}
bin=${LLVM_BIN:-$HOME/llvm-project/build/bin}
lld=${LLD:-/opt/rocm/llvm/bin/ld.lld}
tgt=(-mtriple=amdgcn-amd-amdhsa -mcpu=gfx1250 -mattr=+wavefrontsize32)
read -r -a llcx <<< "${LLC_FLAGS:-} ${LLC_EXTRA:-}"
cd "$dir"
if [ -n "$from" ]; then
  cp "../$from/input.raw.ll" input.raw.ll
  rm -f source.ll
  optcmd="cp ../$from/input.raw.ll input.raw.ll"
else
  test -f source.ll
  "$bin/opt" "${tgt[@]}" -O3 -S source.ll -o input.raw.ll
  optcmd="$bin/opt ${tgt[*]} -O3 -S source.ll -o input.raw.ll"
fi
python3 "$here/strip_abi_hints.py" input.raw.ll input.ll 2> strip.log
"$bin/llc" "${tgt[@]}" -O$lvl ${llcx[@]+"${llcx[@]}"} input.ll -o kernel.s
"$bin/llc" "${tgt[@]}" -O$lvl ${llcx[@]+"${llcx[@]}"} -filetype=obj input.ll -o kernel.o
"$lld" -shared kernel.o -o kernel.hsaco
"$bin/llvm-objdump" -d --mcpu=gfx1250 kernel.hsaco > kernel.dis
# The revision the binaries were built from (not the checkout's current HEAD).
vcs="$bin/../include/llvm/Support/VCSRevision.h"
rev=$(sed -n 's/^#define LLVM_REVISION R"(\(.*\))"$/\1/p' "$vcs" 2>/dev/null || true)
{
  echo "llvm: $("$bin/llc" --version | sed -n 's/.*LLVM version //p') (built from ${rev:-unknown}, $vcs)"
  echo "lld: $("$lld" --version)"
  echo "target: amdgcn-amd-amdhsa cpu=gfx1250 attr=+wavefrontsize32"
  echo "tool binaries (sha256):"
  sha256sum "$bin/opt" "$bin/llc" "$bin/llvm-objdump" "$lld" | sed 's/^/  /'
  echo "commands:"
  echo "  $optcmd"
  echo "  python3 scripts/strip_abi_hints.py input.raw.ll input.ll"
  sed 's/^/    /' strip.log
  echo "  $bin/llc ${tgt[*]} -O$lvl${llcx[*]:+ ${llcx[*]}} input.ll -o kernel.s"
  echo "  $bin/llc ${tgt[*]} -O$lvl${llcx[*]:+ ${llcx[*]}} -filetype=obj input.ll -o kernel.o"
  echo "  $lld -shared kernel.o -o kernel.hsaco"
  echo "sha256:"
  sha256sum $( [ -f source.ll ] && echo source.ll ) input.raw.ll input.ll kernel.o kernel.hsaco | sed 's/^/  /'
} > build.txt
rm -f kernel.o strip.log
