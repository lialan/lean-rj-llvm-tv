# Support matrix and trust boundary

A result holds relative to the pinned semantics: lean-nano-llvm (`docs/port.md`) for LLVM IR,
lean-rj-isa (which mirrors rocjitsu `e74d2436`) for gfx1250, and the assumptions below. Anything
outside the tables is `UNKNOWN`.

## Levels

| Level | Status |
|---|---|
| TV1 (function against region, register map) | ADD3 corpus, both code sequences |
| TV2 (region with memory) | not yet |
| TV3 (code object, launch to completion) | not yet |

## Source (LLVM IR)

| Construct | Status | Notes |
|---|---|---|
| integer `add` (no flags) | supported | modular |
| `ret` | supported | |
| `zext nneg`, `getelementptr` on `ptr addrspace(1)` | supported in the interpreter | proof use: `fill_i32` |
| `store i32` to `addrspace(1)` | supported in the interpreter | proof use: `fill_i32` |
| `llvm.amdgcn.workitem.id.{x,y,z}` | supported with `SemanticsConfig.workItemId?` | launch environment |
| other `llvm.amdgcn.*` | UNKNOWN | static error in the interpreter |

### Parser fidelity

The parser runs at elaboration time (`ll_def%`); the kernel does not re-check it (its loops are
`partial` in Lean core). It is part of the trusted base. Observed on the `fill_i32` fixture:

* kept: calling convention `amdgpu_kernel`, argument types and address spaces, `captures(none)`,
  the module DataLayout (address-space pointer widths), declaration `noundef range(...)`;
* dropped: argument `nofree writeonly`, function attributes (`memory(...)`, `mustprogress`,
  `amdgpu-no-*`, `target-cpu`). Each dropped attribute only adds undefined behaviour to the
  source, so the source we check is at least as defined as the real one: dropping them cannot
  make a wrong target pass. A source property that the target relies on and that comes from a
  dropped attribute is not available to the proof.

## Target (gfx1250, wave32)

| Item | Decode | Execute | Single-side proof |
|---|---|---|---|
| `v_add_nc_u32`, `v_add3_u32`, `s_delay_alu` | yes | yes | yes (`ProgOk`) |
| `s_setreg_imm32_b32` (MODE), `s_mov_b64` | yes | yes | no |
| `global_prefetch_b8`, `v_nop`, `s_clause` | yes | yes | yes (`instOk_empty`) |
| `s_load_b96`/`b256 ... nv`, `s_wait_kmcnt` | yes | yes | yes (MemLift) |
| `global_store_b32 ... scale_offset` | yes | yes | no |
| `global_load_b32` | yes | yes | no |
| `s_endpgm` | yes | yes | no |

## Assumptions of every result

* The machine is lean-rj-isa's model; behaviour it does not model is not covered.
* Launch: one workgroup of 32 work-items, one wave32, the device `DeviceConfig.mi455x`.
* The memory system completes every access (the launch's access script).
* No concurrent writer or observer of the buffers.
