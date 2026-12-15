We used [lean-rj-llvm-tv](https://github.com/lialan/lean-rj-llvm-tv) to check the changes to the FileCheck expectations in [this PR’s AMDGPU tests](https://github.com/llvm/llvm-project/compare/{base}...{head}).
The verifier uses [Lean 4](https://lean-lang.org/) to check whether AMDGPU instructions preserve the behavior of the original LLVM IR.

This check uses [lean-rj-arith](https://github.com/lialan/lean-rj-arith/tree/{model}), a Lean model of [rocjitsu’s arithmetic semantics](https://github.com/ROCm/rocm-systems/tree/e74d2436033fa1b00b26d3fbff0d9a7fbd70b9d3/emulation/rocjitsu/lib/arith).
**The results can be wrong** if the model differs from hardware or the script extracts the wrong instructions or operands.

For this PR, we checked only `.ll` files under `llvm/test/CodeGen/AMDGPU/`. `.mir` files are outside the proof.

**Here are the results**

Lean proved that the result bits match in this model for {summary}, counted separately for each `RUN` configuration.{gaps}

**How to reproduce**

Run this in Bash with curl, Python 3.9+, Git and [elan](https://github.com/leanprover/elan) on your PATH. It downloads the pinned [verifier](https://github.com/lialan/lean-rj-llvm-tv/blob/{revision}/scripts/verify_amdgpu.py), LLVM test files and arithmetic model. No LLVM build or GitHub token is needed.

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

In the directory printed after `Results`, see `results.tsv` for each case, `slices.diff` for the instructions and `Check.lean` for the proofs. Only `PROVED` counts. Native evaluation (`NATIVE`) and unchecked items (`UNKNOWN`), including skipped files, cause a nonzero exit.

**Scope**

{scope}
The script does not run `llc`. Flags, memory effects, scheduling and whole-function behavior are outside the proof.
