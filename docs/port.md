# lean-nano-llvm on Lean v4.37.0

The active dependency is [lialan/lean-nano-llvm](https://github.com/lialan/lean-nano-llvm)
at the immutable revision in `lake-manifest.json`. Its main branch descends from the
vendor commit `67c0bad` below. The port to Lean v4.37.0 keeps the IR semantics and
updates the web proof checker for per-declaration native computation axioms.

## Historical port to Lean v4.36.0

Upstream: `arco-compilers/lean-nano-llvm` at `ae86a936970000f40a1eb6c1b2be2b0f99462296` (Lean
v4.28.0). The compatibility branch is `vendor/lean-nano-llvm-v4.36` of this repository. Its
commits, oldest first:

| Commit | Kind | Content |
|---|---|---|
| `b3fd9df` | toolchain | `lean-toolchain` only |
| `d9575b7` | compatibility | proofs, tactic scripts and renamed core APIs; no statement changes |
| `e48adaa` | semantics | `SemanticsConfig.workItemId?` and `llvm.amdgcn.workitem.id.{x,y,z}` |
| `ba95e59` | semantics | the work-item intrinsics take no arguments and return `i32`; an ID outside `[0, 1024)` is a static error |
| `4950c7c` | semantics | the prefetch intrinsics (`llvm.prefetch.p1`, `llvm.amdgcn.global.prefetch`, `llvm.amdgcn.s.prefetch.data.p1`) as hints without effect (`evalPrefetch`) |
| `67c0bad` | semantics | `llvm.amdgcn.raw.ptr.buffer.load.i32` and `.store.i32` behind `SemanticsConfig.amdgpuBuffers` (default off); cherry-pick of `a4efe04` |

The commits after `ba95e59` are on branch `vendor/lean-nano-llvm-fork`. The last one
was the pin for the Lean v4.36.0 environment.

## Compatibility commit

* Definition bodies changed for removed APIs only:
  * `parseDataLayoutString`: `Std.Iter.count` is `Std.Iter.length` in v4.36 (same body in both
    toolchain sources).
  * `evalFCmp`: the final `match` of the `do` block is parenthesized with explicit `do` arms
    (same arms, same monad, nothing after it).
* Lean v4.36 checks implicit arguments and metavariable types at the current transparency.
  The project's goals mix `IntW w` and `PoisonOr (BitVec w)` (`IntW` is a `def`), so the
  project's tactics now run under `LeanNanoLlvm.withLegacyDefEq`
  (`backward.isDefEq.respectTransparency false` and `.types false`), and a dsimproc
  (`reduceMatcherInstances`) restores v4.28's reduction of `match` at instance transparency in
  the `simp_step`/`simp_llvm` sets. These are elaboration options: the kernel check is the
  same.
* No `sorry`, axiom, `native_decide`, `partial`, heartbeat or recursion-depth change.

## Baseline comparison (v4.28 against v4.36)

| Check | v4.28 | v4.36 |
|---|---|---|
| `lake build` (default targets) | pass | pass |
| `lake exe lean-nano-llvm` | pass | pass, same output |
| `scripts/run_ll_tests.sh` | 108 pass | 108 pass |
| `scripts/audit_axioms.lean` | pass (25858 constants) | pass (25088 constants) |
| `scripts/check_imports.sh`, `check_no_partial.sh` | pass | pass |
| `scripts/test_refine_script.py` | 12/12 | 12/12 (one more script now replays) |
| llubi lit suite, tactic coverage | not run | not run |

Signatures of the public declarations of `LeanNanoLlvm` (4549 against 4537):

* no kind change; one printed-type change (`instInhabitedAssocMap.default` binder names);
* only in v4.28: 15 `*.toCtorIdx` aliases Lean no longer generates (unused);
* only in v4.36: `withLegacyDefEq`, `reduceMatcherInstances`, `Eq.ndrec.congr_simp`.

Axioms: both use only `propext`, `Classical.choice`, `Quot.sound`. 193 declarations gained
`Classical.choice` or `Quot.sound` through Lean's own library proofs; 3 lost `Classical.choice`.

## Semantics commit

`workItemId? : Option (Nat × Nat × Nat) := none`. When it is `some (x, y, z)`, the intrinsics
`llvm.amdgcn.workitem.id.{x,y,z}` return that component as `i32`. When it is `none`, the
interpreter and the relation take the same path as before the commit. The call's return
attributes (`noundef range(i32 0, 1024)` in AMDGPU's declaration) apply as for any call.
