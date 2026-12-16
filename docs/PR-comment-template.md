We used [lean-rj-llvm-tv](https://github.com/lialan/lean-rj-llvm-tv), a [Lean 4](https://lean-lang.org/) verifier based on [rocjitsu’s arithmetic semantics](https://github.com/ROCm/rocm-systems/tree/e74d2436033fa1b00b26d3fbff0d9a7fbd70b9d3/emulation/rocjitsu/lib/arith), to check [this PR’s AMDGPU FileCheck changes](https://github.com/llvm/llvm-project/compare/{base}...{head}).

We checked only `.ll` files without running `llc`. {scope}
Other flags, memory effects, scheduling, whole functions and `.mir` files are outside the proof.
Model or extraction errors can lead to incorrect results.

**Here are the results**

Lean proved local properties for {summary}, counted per `RUN` configuration.{gaps}

**How to reproduce**

The [pinned verifier](https://github.com/lialan/lean-rj-llvm-tv/blob/{revision}/scripts/verify_amdgpu.py) requires Bash, curl, Python 3.9+, Git and network access.
Install Lean 4.36.0 with [elan](https://github.com/leanprover/elan) (`elan toolchain install leanprover/lean4:v4.36.0`) and make sure `lake` is on your `PATH` (usually via `$HOME/.elan/bin`).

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
