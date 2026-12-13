-- SPDX-License-Identifier: MIT
import RjLLVM.Fill.Code

/-!
# `add3_i32`: the code words

The text of `fixtures/add3_i32/kernel.hsaco` from the kernel entry (`add3_i32`, ELF virtual
address `0x1600`) to `s_endpgm`, split into three regions. `kernel.dis` is the disassembly.

| Region | ELF vaddr | Words |
|---|---|---|
| `prologueCode` | `[0x1600, 0x161C)` | `s_setreg_imm32_b32 hwreg(MODE,25,1),1`; `s_mov_b64 s[64:65],0`; `v_nop`; `global_prefetch_b8 v0,s[64:65] scope:SCOPE_SE` |
| `bodyCode` | `[0x161C, 0x1668)` | `s_load_b256 s[4:11],s[0:1],0x0 nv`; `s_wait_kmcnt 0`; `s_clause 2`; `global_load_b32 v1,v0,s[6:7] scale_offset`; `global_load_b32 v2,v0,s[8:9] scale_offset`; `global_load_b32 v3,v0,s[10:11] scale_offset`; `s_wait_loadcnt 0`; `v_add3_u32 v1,v2,v1,v3`; `global_store_b32 v0,v1,s[4:5] scale_offset` |
| `endCode` | `[0x1668, 0x166C)` | `s_endpgm` |

`textCode` is the three regions in order (`textCode_eq`). `RjLLVM.Add3Kernel.file_words` checks
every word against the code object.

The prologue and the end are word for word those of `fill_i32` (`prologueCode_eq`,
`endCode_eq`), so the `fill_i32` proofs of these regions (`RjLLVM.Fill.prologue_reach`,
`RjLLVM.Fill.end_reach`) apply to them.
-/

namespace RjLLVM.Add3Kernel

def prologueCode : Array (BitVec 32) :=
  #[0xB9800641#32, 0x00000001#32, 0xBEC00180#32, 0x7E000000#32,
    0xEE174040#32, 0x00040000#32, 0x00000000#32]

def bodyCode : Array (BitVec 32) :=
  #[0xF4106100#32, 0xF8000000#32, 0xBFC70000#32, 0xBF850002#32,
    0xEE050006#32, 0x00010001#32, 0x00000000#32,
    0xEE050008#32, 0x00010002#32, 0x00000000#32,
    0xEE05000A#32, 0x00010003#32, 0x00000000#32,
    0xBFC00000#32, 0xD6550001#32, 0x040E0302#32,
    0xEE068004#32, 0x00810000#32, 0x00000000#32]

def endCode : Array (BitVec 32) := #[0xBFB00000#32]

def textCode : Array (BitVec 32) := prologueCode ++ bodyCode ++ endCode

/-- ELF virtual addresses of the region starts. -/
def entryVaddr : Nat := 0x1600
def bodyVaddr : Nat := 0x161C
def endVaddr : Nat := 0x1668

theorem textCode_eq : textCode = prologueCode ++ bodyCode ++ endCode := rfl

theorem textCode_size : textCode.size = 27 := rfl

theorem bodyVaddr_eq : bodyVaddr = entryVaddr + 4 * prologueCode.size := rfl
theorem endVaddr_eq : endVaddr = bodyVaddr + 4 * bodyCode.size := rfl

/-- The prologue is `fill_i32`'s. -/
theorem prologueCode_eq : prologueCode = RjLLVM.Fill.prologueCode := rfl

/-- The end is `fill_i32`'s. -/
theorem endCode_eq : endCode = RjLLVM.Fill.endCode := rfl

end RjLLVM.Add3Kernel
