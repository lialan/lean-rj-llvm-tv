We used [lean-rj-llvm-tv](https://github.com/lialan/lean-rj-llvm-tv) to check the changes to the FileCheck expectations in [this PR’s AMDGPU tests](https://github.com/llvm/llvm-project/compare/{base}...{head}).
It’s a [Lean 4](https://lean-lang.org/)-based verifier that checks whether AMDGPU instructions preserve the behavior of the original LLVM IR.

For this PR, we checked only `.ll` files under `llvm/test/CodeGen/AMDGPU/`. `.mir` files are outside the proof.

**Here are the results**

Lean proved that the result bits match for {summary}, counted separately for each `RUN` configuration.{gaps}

**How to reproduce**

Run this in Bash with curl, Python 3.9+, Git and [elan](https://github.com/leanprover/elan) on your PATH. It downloads the pinned [verifier](https://github.com/lialan/lean-rj-llvm-tv/blob/{revision}/scripts/verify_amdgpu.py), LLVM test files and [arithmetic model](https://github.com/lialan/lean-rj-arith/tree/{model}). No LLVM build or GitHub token is needed.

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
The extractor and operand mapping are trusted. The script does not run `llc`. Flags, memory effects, scheduling and whole-function behavior are outside the proof.
