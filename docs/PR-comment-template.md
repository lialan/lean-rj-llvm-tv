Lean verified the result bits for {summary} under the [rocjitsu arithmetic model](https://github.com/lialan/lean-rj-arith/tree/{model}).
I checked [FileCheck expectations](https://github.com/llvm/llvm-project/compare/{base}...{head}) per RUN configuration. Flags, memory effects, scheduling and whole-function behavior are outside the proof.{gaps}

<details>
<summary>Reproduce with Bash, curl, Python 3.9+, Git and elan</summary>

{scope}
The [extractor](https://github.com/lialan/lean-rj-llvm-tv/blob/{revision}/scripts/verify_amdgpu.py) and operand mapping are trusted. This check does not run `llc`.
Only proofs using standard Lean axioms count. The script exits with status 1 if any reported item is unproved or relies on native evaluation.
See `slices.diff`, `Check.lean` and `results.tsv` in the printed directory.

```bash
(
  set -o pipefail
  curl -fsSL https://raw.githubusercontent.com/lialan/lean-rj-llvm-tv/{revision}/scripts/verify_amdgpu.py |
    python3 -I - --base {base} --head {head}
)
```

</details>
