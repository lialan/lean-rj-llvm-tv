-- SPDX-License-Identifier: MIT

/-!
# `fill_i32`: the code words

The text of `fixtures/fill_i32/kernel.hsaco` from the kernel entry (`fill_i32`, ELF virtual
address `0x1500`) to `s_endpgm`, split into the three regions the proofs use. `kernel.dis` is the
disassembly. Each region is stated for any placement `b` (its first PC).

| Region | ELF vaddr | Words |
|---|---|---|
| `prologueCode` | `[0x1500, 0x151C)` | `s_setreg_imm32_b32 hwreg(MODE,25,1),1`; `s_mov_b64 s[64:65],0`; `v_nop`; `global_prefetch_b8 v0,s[64:65] scope:SCOPE_SE` |
| `bodyCode` | `[0x151C, 0x1538)` | `s_load_b96 s[0:2],s[0:1],0x0 nv`; `s_wait_kmcnt 0`; `v_mov_b32_e32 v1,s2`; `global_store_b32 v0,v1,s[0:1] scale_offset` |
| `endCode` | `[0x1538, 0x153C)` | `s_endpgm` |

`textCode` is the three regions in order (`textCode_eq`).
-/

namespace RjLLVM.Fill

def prologueCode : Array (BitVec 32) :=
  #[0xB9800641#32, 0x00000001#32, 0xBEC00180#32, 0x7E000000#32,
    0xEE174040#32, 0x00040000#32, 0x00000000#32]

def bodyCode : Array (BitVec 32) :=
  #[0xF410A000#32, 0xF8000000#32, 0xBFC70000#32, 0x7E020202#32,
    0xEE068000#32, 0x00810000#32, 0x00000000#32]

def endCode : Array (BitVec 32) := #[0xBFB00000#32]

def textCode : Array (BitVec 32) := prologueCode ++ bodyCode ++ endCode

/-- ELF virtual addresses of the region starts. -/
def entryVaddr : Nat := 0x1500
def bodyVaddr : Nat := 0x151C
def endVaddr : Nat := 0x1538

theorem textCode_eq : textCode = prologueCode ++ bodyCode ++ endCode := rfl

theorem bodyVaddr_eq : bodyVaddr = entryVaddr + 4 * prologueCode.size := rfl
theorem endVaddr_eq : endVaddr = bodyVaddr + 4 * bodyCode.size := rfl

end RjLLVM.Fill
