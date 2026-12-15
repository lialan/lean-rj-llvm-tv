We used [lean-rj-llvm-tv](https://github.com/lialan/lean-rj-llvm-tv), a [Lean 4](https://lean-lang.org/) verifier based on [rocjitsu’s arithmetic semantics](https://github.com/ROCm/rocm-systems/tree/e74d2436033fa1b00b26d3fbff0d9a7fbd70b9d3/emulation/rocjitsu/lib/arith), to check [this PR’s AMDGPU FileCheck changes](https://github.com/llvm/llvm-project/compare/{base}...{head}).

We checked only `.ll` files without running `llc`. {scope}
Flags, memory effects, scheduling, whole functions and `.mir` files are outside the proof.
Model or extraction errors can lead to incorrect results.

**Here are the results**

Lean proved matching result bits for {summary}, counted per `RUN` configuration.{gaps}

**How to reproduce**

Run the [pinned verifier](https://github.com/lialan/lean-rj-llvm-tv/blob/{revision}/scripts/verify_amdgpu.py) in Bash with curl, Python 3.9+, Git and [elan](https://github.com/leanprover/elan).

```bash
(
  set -o pipefail
  curl -fsSL https://raw.githubusercontent.com/lialan/lean-rj-llvm-tv/{revision}/scripts/verify_amdgpu.py |
    python3 -I - --base {base} --head {head}
)
```

**Expected output** (final lines, exit status {exit_status})

```text
{output}
```

Only `PROVED` counts. `NATIVE` or `UNKNOWN` rows give exit status 1.
See `results.tsv`, `slices.diff` and `Check.lean` in the directory printed after `Results`.
