#!/usr/bin/env bash
# SPDX-License-Identifier: MIT
#
# Build the library in memory tiers. `LEAN_NUM_THREADS` limits both the threads of one `lean`
# process and the number of modules that lake builds at the same time, so one value cannot suit
# every module:
#
#   heavy   the ELF-parse checks (`*/Parse.lean`): 42-63 GB each. Built RJTV_MEM_GB / 64 at a
#           time. They belong to the frozen ELF library `RjLLVMElf` (not a default target): only
#           with RJTV_ELF=1.
#   medium  the body-fact and instance modules (`Gen/Target/Examples`, `Gen/SeqExamples` (6 GB), the generated `Tgt`
#           modules; with RJTV_ELF=1 also `Refinement/Examples`): up to 25 GB each. Built
#           RJTV_MEM_GB / 26 at a time.
#   rest    every other module: below 4 GB each. Built with RJTV_THREADS (default 50).
#
# RJTV_MEM_GB is the memory that the build may use. The default is MemAvailable. On the CI
# runner, set it below the MemoryMax of the runner service.
#
# Usage: scripts/build_tiered.sh [extra lake targets...]
#   RJTV_ELF=1 also builds the frozen ELF library (`RjLLVMElf`, its parse checks first).
set -euo pipefail
cd "$(dirname "$0")/.."

avail=$(awk '/MemAvailable/ { print int($2 / 1048576) }' /proc/meminfo)
mem=${RJTV_MEM_GB:-$avail}
threads=${RJTV_THREADS:-50}
heavy_jobs=$(( mem / 64 )); (( heavy_jobs >= 1 )) || heavy_jobs=1
medium_jobs=$(( mem / 26 )); (( medium_jobs >= 1 )) || medium_jobs=1

mods() { sed 's/\.lean$//; s#/#.#g' | sort; }
elf=${RJTV_ELF:-0}
if [ "$elf" = 1 ]; then
  heavy=$(find RjLLVM -name Parse.lean | mods)
  medium=$( { echo RjLLVM/Gen/Target/Examples.lean; echo RjLLVM/Refinement/Examples.lean;
              echo RjLLVM/Gen/SeqExamples.lean;
              find RjLLVM/Gen/Kernels -name Tgt.lean; } | mods)
  # `lake build` without a target builds the default targets; name them next to RjLLVMElf.
  [ $# -gt 0 ] || set -- RjLLVM RjLLVMTest tvlint
  set -- "$@" RjLLVMElf
else
  heavy=""
  medium=$( { echo RjLLVM/Gen/Target/Examples.lean; echo RjLLVM/Gen/SeqExamples.lean; find RjLLVM/Gen/Kernels -name Tgt.lean; } | mods)
fi

stamp() { date +%s; }
t0=$(stamp)
echo "build_tiered: memory ${mem} GB; heavy ${heavy_jobs} at a time, medium ${medium_jobs}," \
  "rest ${threads} threads"
if [ -n "$heavy" ]; then
  # shellcheck disable=SC2086
  LEAN_NUM_THREADS=$heavy_jobs lake build $heavy
fi
t1=$(stamp)
# shellcheck disable=SC2086
LEAN_NUM_THREADS=$medium_jobs lake build $medium
t2=$(stamp)
LEAN_NUM_THREADS=$threads lake build "$@"
t3=$(stamp)
echo "build_tiered: heavy $((t1 - t0)) s, medium $((t2 - t1)) s, rest $((t3 - t2)) s," \
  "total $((t3 - t0)) s"
