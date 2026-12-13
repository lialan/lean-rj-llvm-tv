# `"amdgpu-no-workitem-id-x"` on kernels that call `llvm.amdgcn.workitem.id.x`

Status: confirmed on the build machine (2026-12-13). The fixtures were rebuilt; the old inputs
are kept as regression cases.

## Finding

In the six kernel fixtures (`fill_i32`, `add3_i32`, `add3_i32_O0`, `xorsub_i32`, `shlor_i32`,
`madd_i32`), `opt -O3` wrote attribute group `#1` with `"amdgpu-no-workitem-id-x"` onto the
kernel, and the kernel calls `@llvm.amdgcn.workitem.id.x()`. `source.ll` has no attributes.
`add3_fn` does not call the intrinsic and is not affected.

## The compiler that built the fixtures

* `build.txt` said `dad0d102e174`. That was the checkout's HEAD when the script ran, not the
  source of the binaries. `build/bin/opt` and `build/bin/llc` are from 2026-10-28;
  `dad0d102` is from 2026-11-15.
* The binaries were built from `4991ea572754` (`build/include/llvm/Support/VCSRevision.h`,
  written 2026-10-28 19:11). This is upstream `main` plus two local AMDGPU commits
  (`bdd5acfa6c51` "Match negated inputs for cvt_rpi", `4991ea572754` "Preserve f32 rounding
  before floor"). They change `cvt_rpi` and `fsub`/`fadd` lowering and tests only; they do not
  touch `AMDGPUAttributor.cpp`, `AMDGPUAttributes.def` or `AMDGPUUsage.md`.
* `scripts/mk_fixture.sh` now records the revision from `VCSRevision.h` and the sha256 of the
  `opt`, `llc`, `llvm-objdump` and `ld.lld` binaries.

## Documentation and implementation of the same revision disagree

`llvm/docs/AMDGPUUsage.md` at `4991ea572754` (line 3287; `dad0d102`: line 3380; upstream
`91f4fb3e5914`: line 3449):

> Indicates the function does not depend on the value of the llvm.amdgcn.workitem.id.x
> intrinsic. If a function is marked with this attribute, or reached through a call site marked
> with this attribute, and that intrinsic is called, the behavior of the program is undefined.

`llvm/lib/Target/AMDGPU/AMDGPUAttributor.cpp` at `4991ea572754` (lines 65-67; the same at
`dad0d102` lines 59-61 and upstream `main`):

```cpp
// We do not need to note the x workitem or workgroup id because they are always
// initialized.
...
  case Intrinsic::amdgcn_workitem_id_x:
    NonKernelOnly = true;
    return WORKITEM_ID_X;
```

`NonKernelOnly` keeps the "no" bit assumed for entry functions, so the attributor adds the hint
to every kernel, also to a kernel that calls the intrinsic. `workgroup.id.x` has the same rule.
The reason in the comment is that kernels always receive the X work-item ID (VGPR0) and the X
workgroup ID; the backend does not read the hint for kernels.

No gfx1250-specific rule changes this: the attributor code path does not depend on the
subtarget, and the reproducer below gives the same result.

## Reproducer

```llvm
target triple = "amdgcn-amd-amdhsa"
declare i32 @llvm.amdgcn.workitem.id.x()
define amdgpu_kernel void @k(ptr addrspace(1) %out) {
  %i = call i32 @llvm.amdgcn.workitem.id.x()
  %p = getelementptr i32, ptr addrspace(1) %out, i32 %i
  store i32 %i, ptr addrspace(1) %p
  ret void
}
```

`opt -mtriple=amdgcn-amd-amdhsa -mcpu=gfx1250 -passes=amdgpu-attributor -S` adds
`"amdgpu-no-workitem-id-x"`, `-y` and `-z` to `@k`. In `opt -O3 -print-changed` on
`fixtures/add3_i32/source.ll` the first pass whose output has the hint is `AMDGPUAttributorPass`.
`opt -O3` today reproduces the old `input.ll` byte for byte (apart from `source_filename`).

## Effect on the two compilation steps

* `source.ll` → `input.ll` (`opt`): under the documented semantics the output has undefined
  behaviour for every input, while the input did not. This is the step with the problem.
* `input.ll` → `kernel.hsaco` (`llc`, `ld.lld`): with only the hint removed, `llc -O3` (and
  `-O0` for `add3_i32_O0`) gives byte-identical `kernel.s` and `kernel.hsaco` for all six
  fixtures. The backend does not use the hint for kernels.

So the old `kernel.hsaco` files are unchanged, and no backend miscompilation follows from this
finding.

## What changed in this repository

* `fixtures/*/input.raw.ll`: `opt`'s output, unchanged (the old `input.ll`).
* `fixtures/*/input.ll`: `scripts/strip_abi_hints.py input.raw.ll input.ll`, which removes from
  each `define` the `"amdgpu-no-*"` hints that its own intrinsic calls contradict, and logs each
  removal in `build.txt`.
* The Lean literals that embed the inputs are written from the files by
  `scripts/sync_src_texts.py` (`--check` in CI).
* `RjLLVM.SourceGate` finds the conflict in the raw text. `rjtv` (prove, gen, contract, replay)
  and `rjdiff` run it before anything else: a finding of undefined behaviour gives UNKNOWN
  (`sourceUndefined`). It never gives VERIFIED, and `rjdiff` reports no counterexample.
* The old inputs are regression cases: `scripts/test_rjtv.sh` (h) and
  `scripts/test_regress.sh` (`raw_*`).

## Hashes

The first 16 hex digits of the sha256; the full values are in each `fixtures/*/build.txt`.

| Fixture | `input.raw.ll` (old `input.ll`) | `input.ll` (new) | `kernel.hsaco` (unchanged) |
|---|---|---|---|
| `fill_i32` | `312370f0dc7ac650…` | `c9a8e0dc9090fee0…` | `161072bcb6b4974a…` |
| `add3_i32` | `5aefa91ace1f58fa…` | `15533dd1c0ed3ebd…` | `0dfee957cb331916…` |
| `add3_i32_O0` | `5aefa91ace1f58fa…` | `15533dd1c0ed3ebd…` | `85568f87c217dbea…` |
| `xorsub_i32` | `f01da93ff63d888c…` | `5311254755d7ab96…` | `43d91517adb7ef35…` |
| `shlor_i32` | `a79dd9cd5b80395c…` | `2555b9b4d50c0e9e…` | `c4ad8c1b7cc33bda…` |
| `madd_i32` | `e298e80e389bc7db…` | `3744af3c4ae3b778…` | `9a4d92361d8bd0c0…` |

## Open questions for LLVM

The documentation and the attributor disagree for X (work-item and workgroup ID) in entry
functions. Either the documentation should exempt entry functions for X, or the attributor
should not add the hint when the intrinsic is called. Until LLVM decides, the strict mode of
this repository follows the documentation.
