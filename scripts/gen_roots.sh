#!/usr/bin/env bash
# Regenerate the library root modules `RjLLVM.lean` and `RjLLVMTest.lean`: one import per module
# file under `RjLLVM/` and `RjLLVMTest/`, sorted.
set -euo pipefail
cd "$(dirname "$0")/.."
for lib in RjLLVM RjLLVMTest; do
  find "$lib" -name '*.lean' | sed 's/\.lean$//; s#/#.#g' | LC_ALL=C sort | sed 's/^/import /' > "$lib.lean"
done
