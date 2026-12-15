-- SPDX-License-Identifier: MIT
import RjLLVM.Gen.Target.Prog
import RjLLVM.ISA.Add3O0Insts
import RjLLVM.Tactic

/-!
# Elementwise kernels, target side: the facts of the instructions

For each kind of `TI`, a lemma `*_ok` gives the fact `TI.Ok b code k i` from premises about the
decoded instruction at word `k`, which is `dOf cls code k n` (class `cls`, the `n` words at `k`).
For a given body every premise is closed by evaluation: `decide`, `rfl`, `kernel_rfl`
(the decode), or `body_rfl` (the VALU bodies), as the hand proofs of
`RjLLVM.ISA.Add3Insts` close them.

`tgt_facts` is the one tactic that proves `∀ b, BodyFacts b body 0 P` for a body and the list `P`
that `RjLLVM.Gen.Target.tgtAnalyze` returns: it splits `BodyFacts` into one `TI.Ok` per
instruction (`BodyFacts.cons`; `BodyFacts.nil` checks the end of the body) and closes each with
the lemma of its kind. A fact that does not hold (a decoded
field that differs from `P`'s) makes the tactic fail; nothing is assumed.

`smov_ok` is `RjLLVM.Add3KernelO0.movOk` for any SGPR pairs `s[D:D+1]`, `s[S:S+1]`.
-/

set_option maxRecDepth 100000

namespace RjLLVM.Gen.Target

open RjIsa RjIsa.Machine RjIsa.Exec RjIsa.Mem RjIsa.Logic RjIsa.Logic.Cdna5
  RjIsa.Logic.Examples.Cdna5 RjIsa.Logic.Cdna5.Auto
open RjIsa.Logic.Cdna5.MemLift hiding cfg
open RjLLVM.ISA
open RjIsa.Logic.Cdna5.Lift
open RjIsa.Operand (ownsVgpr)

attribute [local instance high] RjLLVM.ISA.fillRegs
set_option hygiene false in
local notation "cfg" => @WaveConfig.gfx1250R RjLLVM.ISA.fillRegs

/-- The decoded instruction of class `cls` whose `n` words are at word `k` of `code`. -/
abbrev dOf (cls : Nat) (code : Array (BitVec 32)) (k n : Nat) : Decode.Cdna5.DecodedInst :=
  { cls, words := code.extract k (k + n) }

/-- The decode of the window at word `k`. -/
abbrev DecAt (code : Array (BitVec 32)) (k : Nat) (d : Decode.Cdna5.DecodedInst) (n : Nat) :
    Prop :=
  Decode.Cdna5.decodeWindow Decode.Cdna5.gfx1250Features (code.extract k code.size) = .ok (d, n)

/-! ## Scalar loads, waits, no-ops -/

theorem sload_ok {b : BitVec 64} {code : Array (BitVec 32)} {k cls n D cnt S off : Nat}
    (hk : k < code.size)
    (hspec : ∃ (name : String) (mt : Mtype) (vt : Variant),
      DecAt code k (dOf cls code k n) n ∧ (dOf cls code k n).words.size = n ∧
      Machine.Cdna5.isMemClass (dOf cls code k n).cls = true ∧
      Table.forms5 (dOf cls code k n).cls =
        some (Mem.Cdna5.memForm name (Mem.Cdna5.Smem.load cnt 4 false)) ∧
      Mem.Cdna5.Issue.metaOf (Step.Cdna5.instOfDecoded (dOf cls code k n)) = some vt ∧
      kmTok vt.info.tokens = true ∧
      ∀ g, (ExceptT.run (Mem.Cdna5.Smem.load cnt 4 false cfg
          (Step.Cdna5.instOfDecoded (dOf cls code k n)))).run g =
        .ok { result := { writes := [] },
              req := some (.scalar (sloadReq D cnt mt (sA S (off : Int) g))) })
    (howns : RjIsa.Operand.ownsSgpr cfg D cnt = true) (hsmall : cnt ≤ 16)
    (hinb : ∀ i < cnt, (Cell.sgpr (D + i)).InBounds cfg) :
    TI.Ok b code k (.sload cls n D cnt S off) := by
  obtain ⟨name, mt, vt, h⟩ := hspec
  exact ⟨hk, ⟨_, name, mt, vt, h⟩, howns, hsmall, hinb, RjLLVM.Fill.sA_cells' S off⟩

theorem wait_ok {b : BitVec 64} {code : Array (BitVec 32)} {k cls n imm : Nat}
    (hp : PlainAlu cls = true) (hk : k < code.size) (hs : code.size < 2 ^ 32)
    (hd : DecAt code k (dOf cls code k n) n) (hsz : (dOf cls code k n).words.size = n)
    (hb : ∀ s : WaveState cfg, bodyRun (dOf cls code k n) s =
      .ok { writes := [], events := [.waitFor (waitT cls imm)] }) :
    TI.Ok b code k (.wait cls n imm) :=
  instOkW_wait hp hk hs hd hsz hb

theorem nop_ok {b : BitVec 64} {code : Array (BitVec 32)} {k cls n : Nat}
    (hp : PlainAlu cls = true) (hk : k < code.size) (hs : code.size < 2 ^ 32)
    (hd : DecAt code k (dOf cls code k n) n) (hsz : (dOf cls code k n).words.size = n)
    (hb : ∀ s : WaveState cfg, bodyRun (dOf cls code k n) s = .ok { writes := [] }) :
    TI.Ok b code k (.nop cls n) :=
  (instOk_empty hp hk hs hd hsz hb).w

/-! ## `s_mov_b64` -/

/-- The SALU operands of `s_mov_b64` (source, destination). -/
abbrev movOps (d : Decode.Cdna5.DecodedInst) : List Operand.Cdna5.Opnd :=
  [Cdna5.opnd (Step.Cdna5.instOfDecoded d).srcs 0, Cdna5.opnd (Step.Cdna5.instOfDecoded d).dsts 0]

theorem plainW_movW {D S : Nat} (hD : D + 1 ≤ 101) (s : WaveState cfg) : PlainW (movW D S s) :=
  plainW_cons (Auto.okWrite_sgpr (by omega) _) (plainW_cons (Auto.okWrite_sgpr hD _) plainW_nil)

/-- **`s_mov_b64 s[D:D+1], s[S:S+1]`** (class 2): `RjLLVM.Add3KernelO0.movOk` for any pairs. -/
theorem smov_ok {b : BitVec 64} {code : Array (BitVec 32)} {k D S : Nat}
    (hk : k < code.size) (hs : code.size < 2 ^ 32)
    (hd : DecAt code k (dOf 2 code k 1) 1) (hsz : (dOf 2 code k 1).words.size = 1)
    (hbody : RjLLVM.Fill.movBody cfg (Step.Cdna5.instOfDecoded (dOf 2 code k 1)) =
      Glue.Cdna5.Scalar.runForm cfg RjIsa.Exec.Gen.Cdna5.Salu.sMovB64Sop1 (movOps (dOf 2 code k 1)))
    (hcross : ((movOps (dOf 2 code k 1)).any
      fun o => RjIsa.Operand.scalarPairCrossesRegion cfg o.ev) = false)
    (hreads : ∀ g : Operand.Loc → BitVec 64,
      (Glue.Cdna5.Scalar.readIns cfg (movOps (dOf 2 code k 1))
        RjIsa.Exec.Gen.Cdna5.Salu.sMovB64Sop1.ins).run g =
        ([pack (cellOf g (.sgpr (S + 1))) (cellOf g (.sgpr S)), 0], []))
    (hwrites : ∀ (g : Operand.Loc → BitVec 64) (v : String → BitVec 64),
      (Glue.Cdna5.Scalar.writeOuts cfg (movOps (dOf 2 code k 1)) v
        RjIsa.Exec.Gen.Cdna5.Salu.sMovB64Sop1.outs).run g =
        [.word (.sgpr D) ((v "d").setWidth 32), .word (.sgpr (D + 1)) ((v "d" >>> 32).setWidth 32)])
    (hnoT : noTtmp (Step.Cdna5.instOfDecoded (dOf 2 code k 1)).dsts = true)
    (hub : RjIsa.Step.Cdna5.staticUb (RjIsa.Step.Cdna5.instOfDecoded (dOf 2 code k 1)) = [])
    (hD : D + 1 ≤ 101) :
    TI.Ok b code k (.smov D S) := by
  have hraw : ∀ s : WaveState cfg,
      (ExceptT.run (RjLLVM.Fill.movBody cfg (Step.Cdna5.instOfDecoded (dOf 2 code k 1)))).run
        (Operand.readLoc s) = .ok { writes := movW D S s } := by
    intro s
    rw [hbody]
    unfold Glue.Cdna5.Scalar.runForm
    rw [hcross]
    simp only [Bool.cond_false]
    rw [run_salu rfl rfl (hreads _) (RjLLVM.Add3KernelO0.mov_mirror _), hwrites,
      RjLLVM.Add3KernelO0.mov_out]
    simp only [cellOf_readLoc, RjLLVM.Add3KernelO0.pack_setWidth_lo,
      RjLLVM.Add3KernelO0.pack_shift_hi, movW]
  have hbr : ∀ s : WaveState cfg, bodyRun (dOf 2 code k 1) s = .ok { writes := movW D S s } :=
    fun s => Auto.bodyRun_of_noTtmp (d := dOf 2 code k 1) RjLLVM.Fill.forms5_mov
      RjLLVM.Fill.movForm_kernel hnoT (hraw s)
  have hok : InstOk b code k 1 (movW D S) := by
    refine ⟨hk, fun s hr hpc => ⟨plainW_movW hD s, ?_⟩⟩
    have h := RjIsa.Logic.Cdna5.Lift.step_body (b := b) (code := code) (d := dOf 2 code k 1) rfl
      rfl RjLLVM.Fill.forms5_mov rfl rfl rfl rfl RjLLVM.Fill.movForm_kernel hub hr
      (by rw [hpc]; exact Examples.V5.fetch_at b code k hk hs) hd hsz
      (BodyOk.of_run (hbr s) rfl rfl (plainW_movW hD s))
    rwa [Auto.writesOf_of_run (hbr s)] at h
  exact hok.w

/-! ## VALU -/

theorem vmov_ok {b : BitVec 64} {code : Array (BitVec 32)} {k n D : Nat} {a : SrcK}
    {f : Cdna5.Form} {bd : WaveConfig → Cdna5.Inst → Body} {name : String} {dst oa : Operand.Cdna5.Opnd}
    (hp : PlainAlu 292 = true) (hk : k < code.size) (hs : code.size < 2 ^ 32)
    (hd : DecAt code k (dOf 292 code k n) n) (hsz : (dOf 292 code k n).words.size = n)
    (hf : Table.forms5 (dOf 292 code k n).cls = some f) (hkern : f.kernel = .body bd)
    (hsalu : f.isSalu = false)
    (hbody : bd cfg (Step.Cdna5.instOfDecoded (dOf 292 code k n)) =
      Glue.Cdna5.executeUnary32 cfg name RjArith.Api.rj_arith_v_mov_b32_w32 (cfg).arithmeticFlags 0
        dst { o := oa } 0xF 0xF)
    (hdst : vgprOf? dst = some D) (ha : SrcIs oa a) :
    TI.Ok b code k (.vmov n D a) :=
  (instOk_unary hp hk hs hd hsz hf hkern hsalu mirrorU_mov hbody hdst ha).w

/-- **A one-source VALU instruction** (`instOk_unary`): the second source `c` of `TI.vbin` is not
read. -/
theorem vun_ok {b : BitVec 64} {code : Array (BitVec 32)} {k n D : Nat} {op : VUn} {a c : SrcK}
    {f : Cdna5.Form} {bd : WaveConfig → Cdna5.Inst → Body} {name : String} {dst oa : Operand.Cdna5.Opnd}
    (hp : PlainAlu op.cls = true) (hk : k < code.size) (hs : code.size < 2 ^ 32)
    (hd : DecAt code k (dOf op.cls code k n) n) (hsz : (dOf op.cls code k n).words.size = n)
    (hf : Table.forms5 (dOf op.cls code k n).cls = some f) (hkern : f.kernel = .body bd)
    (hsalu : f.isSalu = false)
    (hbody : bd cfg (Step.Cdna5.instOfDecoded (dOf op.cls code k n)) =
      Glue.Cdna5.executeUnary32 cfg name op.m (cfg).arithmeticFlags 0 dst { o := oa } 0xF 0xF)
    (hdst : vgprOf? dst = some D) (ha : SrcIs oa a) :
    TI.Ok b code k (.vbin (.un op) n D a c) :=
  (instOk_unary hp hk hs hd hsz hf hkern hsalu op.mirror hbody hdst ha).w

/-- **A SALU instruction** (`instOk_salu`): the value into `sD`, SCC when the shape writes it. -/
theorem salu_ok {b : BitVec 64} {code : Array (BitVec 32)} {k n D : Nat} {op : SOp}
    {a c : SrcK} {f : Cdna5.Form} {bd : WaveConfig → Cdna5.Inst → Body}
    {sp : Exec.Cdna5.Salu.Spec} {ops : List Operand.Cdna5.Opnd}
    (hp : PlainAlu op.cls = true) (hk : k < code.size) (hs : code.size < 2 ^ 32)
    (hd : DecAt code k (dOf op.cls code k n) n) (hsz : (dOf op.cls code k n).words.size = n)
    (hf : Table.forms5 (dOf op.cls code k n).cls = some f) (hkern : f.kernel = .body bd)
    (hbody : bd cfg (Step.Cdna5.instOfDecoded (dOf op.cls code k n)) =
      Glue.Cdna5.Scalar.runForm cfg sp ops)
    (hx : (ops.any fun o => RjIsa.Operand.scalarPairCrossesRegion cfg o.ev) = false)
    (hn : noTtmp (Step.Cdna5.instOfDecoded (dOf op.cls code k n)).dsts = true)
    (hsh : shapeOf sp = some op.sh) (hmir : sp.mirror = op.m)
    (ha : SSrc (Exec.Cdna5.Salu.opAt ops 0) a)
    (hc : op.sh.twoSrc = true → SSrc (Exec.Cdna5.Salu.opAt ops 1) c)
    (hdst : op.sh.dstOf ops = some D) :
    TI.Ok b code k (.vbin (.s op) n D a c) :=
  (instOk_salu (b := b) (K := op.K) hp hk hs hd hsz hf hkern hbody hx hn hsh hmir op.mirror ha hc
    hdst (by rw [op.hasD]; rfl)).w

theorem vbin_ok {b : BitVec 64} {code : Array (BitVec 32)} {k n D : Nat} {op : VBin}
    {a c : SrcK} {f : Cdna5.Form} {bd : WaveConfig → Cdna5.Inst → Body} {name : String}
    {dst oa oc : Operand.Cdna5.Opnd}
    (hp : PlainAlu op.cls = true) (hk : k < code.size) (hs : code.size < 2 ^ 32)
    (hd : DecAt code k (dOf op.cls code k n) n) (hsz : (dOf op.cls code k n).words.size = n)
    (hf : Table.forms5 (dOf op.cls code k n).cls = some f) (hkern : f.kernel = .body bd)
    (hsalu : f.isSalu = false)
    (hbody : bd cfg (Step.Cdna5.instOfDecoded (dOf op.cls code k n)) =
      Glue.Cdna5.executeBinary32 cfg name op.m (cfg).arithmeticFlags 0 dst { o := oa } { o := oc }
        0xF 0xF false)
    (hdst : vgprOf? dst = some D) (ha : SrcIs oa a) (hc : SrcIs oc c) :
    TI.Ok b code k (.vbin (.bin op) n D a c) :=
  (instOk_binary hp hk hs hd hsz hf hkern hsalu op.mirror hbody hdst ha hc).w

theorem vtern_ok {b : BitVec 64} {code : Array (BitVec 32)} {k n D : Nat} {op : VTern}
    {a c e : SrcK} {f : Cdna5.Form} {bd : WaveConfig → Cdna5.Inst → Body} {name : String}
    {dst oa oc oe : Operand.Cdna5.Opnd}
    (hp : PlainAlu op.cls = true) (hk : k < code.size) (hs : code.size < 2 ^ 32)
    (hd : DecAt code k (dOf op.cls code k n) n) (hsz : (dOf op.cls code k n).words.size = n)
    (hf : Table.forms5 (dOf op.cls code k n).cls = some f) (hkern : f.kernel = .body bd)
    (hsalu : f.isSalu = false)
    (hbody : bd cfg (Step.Cdna5.instOfDecoded (dOf op.cls code k n)) =
      Glue.Cdna5.executeTernary32 cfg name op.m (cfg).arithmeticFlags op.mv dst { o := oa }
        { o := oc } { o := oe } 0xF 0xF)
    (hdst : vgprOf? dst = some D) (ha : SrcIs oa a) (hc : SrcIs oc c) (he : SrcIs oe e) :
    TI.Ok b code k (.vtern op n D a c e) :=
  (instOk_ternary hp hk hs hd hsz hf hkern hsalu op.mirror hbody hdst ha hc he).w

/-! ## Per-lane loads and stores -/

theorem lload_ok {b : BitVec 64} {code : Array (BitVec 32)} {k n D S V : Nat} {name : String}
    (hk : k < code.size) (hd : DecAt code k (dOf 1539 code k n) n)
    (hsz : (dOf 1539 code k n).words.size = n)
    (hm : Machine.Cdna5.isMemClass (dOf 1539 code k n).cls = true)
    (hform : Table.forms5 (dOf 1539 code k n).cls =
      some (Mem.Cdna5.memForm name ((gloadSpec name).body {})))
    (hmeta : (Mem.Cdna5.Issue.metaOf (Step.Cdna5.instOfDecoded (dOf 1539 code k n))).map
      (fun v => (v.addressing, v.info.tokens)) = some (.global, [.loadcnt]))
    (hF : SaddrOkL (Mem.Cdna5.Flat.Fields.ofWords (dOf 1539 code k n).words))
    (hoV : ownsVgpr cfg (Mem.Cdna5.Flat.Fields.ofWords (dOf 1539 code k n).words).vaddr 1 = true)
    (hoD : ownsVgpr cfg (Mem.Cdna5.Flat.Fields.ofWords (dOf 1539 code k n).words).vdst 1 = true)
    (hD : (Mem.Cdna5.Flat.Fields.ofWords (dOf 1539 code k n).words).vdst = D) (hD' : D < 1024)
    (hS : (Mem.Cdna5.Flat.Fields.ofWords (dOf 1539 code k n).words).saddr = S)
    (hV : (Mem.Cdna5.Flat.Fields.ofWords (dOf 1539 code k n).words).vaddr = V)
    (hsc : scaleOf (Mem.Cdna5.Flat.Fields.ofWords (dOf 1539 code k n).words) 1 = 4)
    (hI : Mem.Cdna5.Flat.signedIoffset (Mem.Cdna5.Flat.Fields.ofWords (dOf 1539 code k n).words) =
      0) :
    TI.Ok b code k (.lload n D S V) :=
  lloadAt_of hk hd hsz hm hform hmeta hF hoV hoD hD hD' hS hV hsc hI

theorem lstore_ok {b : BitVec 64} {code : Array (BitVec 32)} {k n S V R : Nat} {name : String}
    (hk : k < code.size) (hd : DecAt code k (dOf 1545 code k n) n)
    (hsz : (dOf 1545 code k n).words.size = n)
    (hm : Machine.Cdna5.isMemClass (dOf 1545 code k n).cls = true)
    (hform : Table.forms5 (dOf 1545 code k n).cls =
      some (Mem.Cdna5.memForm name ((gstoreSpec name 1).body {})))
    (hmeta : (Mem.Cdna5.Issue.metaOf (Step.Cdna5.instOfDecoded (dOf 1545 code k n))).map
      (fun v => (v.addressing, v.info.tokens)) = some (.global, [.storecnt]))
    (hF : SaddrOkL (Mem.Cdna5.Flat.Fields.ofWords (dOf 1545 code k n).words))
    (hoV : ownsVgpr cfg (Mem.Cdna5.Flat.Fields.ofWords (dOf 1545 code k n).words).vaddr 1 = true)
    (hoR : ownsVgpr cfg (Mem.Cdna5.Flat.Fields.ofWords (dOf 1545 code k n).words).vsrc 1 = true)
    (hS : (Mem.Cdna5.Flat.Fields.ofWords (dOf 1545 code k n).words).saddr = S)
    (hV : (Mem.Cdna5.Flat.Fields.ofWords (dOf 1545 code k n).words).vaddr = V)
    (hR : (Mem.Cdna5.Flat.Fields.ofWords (dOf 1545 code k n).words).vsrc = R)
    (hsc : scaleOf (Mem.Cdna5.Flat.Fields.ofWords (dOf 1545 code k n).words) 1 = 4)
    (hI : Mem.Cdna5.Flat.signedIoffset (Mem.Cdna5.Flat.Fields.ofWords (dOf 1545 code k n).words) =
      0) :
    TI.Ok b code k (.lstore n S V R) :=
  lstoreAt_of hk hd hsz hm hform hmeta (.inl rfl) hF hoV hoR hS hV hR hsc hI

/-! ## Buffer loads and stores -/

/-- The fields of `Vbuffer.Fields.ofInst` of the decoded instruction `dOf cls code k n`. -/
abbrev bfOf (cls : Nat) (code : Array (BitVec 32)) (k n : Nat) : Mem.Cdna5.Vbuffer.Fields :=
  Mem.Cdna5.Vbuffer.Fields.ofInst (Step.Cdna5.instOfDecoded (dOf cls code k n))

theorem bload_ok {b : BitVec 64} {code : Array (BitVec 32)} {k n D V R c : Nat} {name : String}
    (hk : k < code.size) (hd : DecAt code k (dOf 1393 code k n) n)
    (hsz : (dOf 1393 code k n).words.size = n)
    (hm : Machine.Cdna5.isMemClass (dOf 1393 code k n).cls = true)
    (hform : Table.forms5 (dOf 1393 code k n).cls =
      some (Mem.Cdna5.memForm name (Mem.Cdna5.Vbuffer.load 4 1 id)))
    (hmeta : (Mem.Cdna5.Issue.metaOf (Step.Cdna5.instOfDecoded (dOf 1393 code k n))).map
      (fun v => (v.addressing, v.info.tokens)) = some (.buffer, [.loadcnt]))
    (hF : Buf.FieldsOk (bfOf 1393 code k n))
    (hoD : ownsVgpr cfg (bfOf 1393 code k n).vdata 1 = true)
    (hD : (bfOf 1393 code k n).vdata = D) (hD' : D < 1024)
    (hV : (bfOf 1393 code k n).vaddr = V) (hR : (bfOf 1393 code k n).rsrc = R)
    (hc : (bfOf 1393 code k n).ioffset = c) (hc' : c < 2 ^ 23) :
    TI.Ok b code k (.bload n D V R c) :=
  Buf.bloadAt_of hk hd hsz hm hform hmeta hF hoD hD hD' hV hR hc hc'

theorem bstore_ok {b : BitVec 64} {code : Array (BitVec 32)} {k n V R S c : Nat} {name : String}
    (hk : k < code.size) (hd : DecAt code k (dOf 1399 code k n) n)
    (hsz : (dOf 1399 code k n).words.size = n)
    (hm : Machine.Cdna5.isMemClass (dOf 1399 code k n).cls = true)
    (hform : Table.forms5 (dOf 1399 code k n).cls =
      some (Mem.Cdna5.memForm name (Mem.Cdna5.Vbuffer.store 4 1)))
    (hmeta : (Mem.Cdna5.Issue.metaOf (Step.Cdna5.instOfDecoded (dOf 1399 code k n))).map
      (fun v => (v.addressing, v.info.tokens)) = some (.buffer, [.storecnt]))
    (hF : Buf.FieldsOk (bfOf 1399 code k n))
    (hoS : ownsVgpr cfg (bfOf 1399 code k n).vdata 1 = true)
    (hV : (bfOf 1399 code k n).vaddr = V) (hR : (bfOf 1399 code k n).rsrc = R)
    (hS : (bfOf 1399 code k n).vdata = S)
    (hc : (bfOf 1399 code k n).ioffset = c) (hc' : c < 2 ^ 23) :
    TI.Ok b code k (.bstore n V R S c) :=
  Buf.bstoreAt_of hk hd hsz hm hform hmeta hF hoS hV hR hS hc hc'

/-! ## The tactic -/

/-- `srcIs_reg` at the launch's register counts (`fillRegs`). -/
theorem src_reg {o : Operand.Cdna5.Opnd} {k : SrcK} (h : srcK? o = some k) : SrcIs o k :=
  srcIs_reg h

/-- `srcIs_const` at the launch's register counts (`fillRegs`). -/
theorem src_const {o : Operand.Cdna5.Opnd} {v : BitVec 32}
    (h : ∀ l (g : RjIsa.Operand.Loc → BitVec 64), (Operand.Cdna5.readLane32P cfg o l).run g = (v, [])) :
    SrcIs o (.const v) :=
  srcIs_const h

/-- A source operand of a VALU instruction: a register (`srcK?`), or an inline constant. -/
macro "tgt_src" : tactic => `(tactic| first
  | (refine src_reg ?_; decide +kernel)
  | (refine src_const ?_; intro _ _; rfl))

/-- The decode of the window at word `k`, by evaluation in the kernel. -/
macro "tgt_dec" : tactic => `(tactic| (show _ = _; kernel_rfl))

/-! Each `tgt_fact_*` applies the lemma of its kind with `refine` (the goal fixes `code`, `k`
and the fields of the instruction before any premise is elaborated), then closes the premises
in order: each premise's evaluation fixes the decoded form, body and operands that the next
premises mention. -/

/-- The fact of one `s_load`. -/
macro "tgt_fact_sload" : tactic => `(tactic| (
  refine sload_ok ?hk ⟨?name, ?mt, ?vt, ?hd, ?hsz, ?hm, ?hf, ?hmeta, ?htok, ?hrun⟩ ?howns
    ?hsmall ?hinb
  case hk => decide
  case hd => tgt_dec
  case hsz => rfl
  case hm => rfl
  case hf => rfl
  case hmeta => rfl
  case htok => rfl
  case hrun => (intro _; rfl)
  case howns => decide
  case hsmall => decide
  case hinb => decide))

/-- The fact of one wait. -/
macro "tgt_fact_wait" : tactic => `(tactic| (
  refine wait_ok ?hp ?hk ?hs ?hd ?hsz ?hb
  case hp => decide
  case hk => decide
  case hs => decide
  case hd => tgt_dec
  case hsz => rfl
  case hb => (intro _; rfl)))

/-- The fact of one instruction without writes. -/
macro "tgt_fact_nop" : tactic => `(tactic| (
  refine nop_ok ?hp ?hk ?hs ?hd ?hsz ?hb
  case hp => decide
  case hk => decide
  case hs => decide
  case hd => tgt_dec
  case hsz => rfl
  case hb => (intro _; rfl)))

/-- The fact of one `s_mov_b64`. -/
macro "tgt_fact_smov" : tactic => `(tactic| (
  refine smov_ok ?hk ?hs ?hd ?hsz ?hbody ?hcross ?hreads ?hwrites ?hnoT ?hub ?hD
  case hk => decide
  case hs => decide
  case hd => tgt_dec
  case hsz => rfl
  case hbody => kernel_rfl
  case hcross => kernel_rfl
  case hreads => (intro _; rfl)
  case hwrites => (intro _ _; rfl)
  case hnoT => kernel_rfl
  case hub => kernel_rfl
  case hD => decide))

/-- The fact of one `v_mov_b32`. -/
macro "tgt_fact_vmov" : tactic => `(tactic| (
  refine vmov_ok (f := ?f) (bd := ?bd) (name := ?name) (dst := ?dst) (oa := ?oa) ?hp ?hk ?hs ?hd
    ?hsz ?hf ?hkern ?hsalu ?hbody ?hdst ?ha
  case hp => decide
  case hk => decide
  case hs => decide
  case hd => tgt_dec
  case hsz => rfl
  case hf => rfl
  case hkern => rfl
  case hsalu => rfl
  case hbody => body_rfl
  case hdst => rfl
  case ha => tgt_src))

/-- The fact of one one-source VALU instruction. -/
macro "tgt_fact_vun" : tactic => `(tactic| (
  refine vun_ok (f := ?f) (bd := ?bd) (name := ?name) (dst := ?dst) (oa := ?oa) ?hp ?hk ?hs ?hd
    ?hsz ?hf ?hkern ?hsalu ?hbody ?hdst ?ha
  case hp => decide
  case hk => decide
  case hs => decide
  case hd => tgt_dec
  case hsz => rfl
  case hf => rfl
  case hkern => rfl
  case hsalu => rfl
  case hbody => body_rfl
  case hdst => rfl
  case ha => tgt_src))

/-- `sSrc_sgpr` at the launch's register counts (`fillRegs`). -/
theorem ssrc_sgpr {o : Operand.Cdna5.Opnd} {k : Nat} (h : ssrcOf? o = some k) : SSrc o (.sgpr k) :=
  sSrc_sgpr h

/-- `sSrc_const` at the launch's register counts (`fillRegs`): an inline constant or a 32-bit
literal. -/
theorem ssrc_const {o : Operand.Cdna5.Opnd} {v : BitVec 32}
    (h : ∀ g : RjIsa.Operand.Loc → BitVec 64, (Operand.Cdna5.readScalar32P cfg o).run g = (v, [])) :
    SSrc o (.const v) :=
  sSrc_const h

/-- A source operand of a SALU instruction: an SGPR (`ssrcOf?`), or a constant. The lemmas are
the `fillRegs` forms: the macro expands outside this file, where `fillRegs` is not the instance. -/
macro "tgt_ssrc" : tactic => `(tactic| first
  | (refine ssrc_sgpr ?_; decide +kernel)
  | (refine ssrc_const ?_; intro _; rfl))

/-- The fact of one SALU instruction. -/
macro "tgt_fact_salu" : tactic => `(tactic| (
  refine salu_ok (f := ?f) (bd := ?bd) (sp := ?sp) (ops := ?ops) ?hp ?hk ?hs ?hd ?hsz ?hf ?hkern
    ?hbody ?hx ?hn ?hsh ?hmir ?ha ?hc ?hdst
  case hp => decide
  case hk => decide
  case hs => decide
  case hd => tgt_dec
  case hsz => rfl
  case hf => rfl
  case hkern => rfl
  case hbody => rfl
  case hx => decide
  case hn => decide
  case hsh => decide
  case hmir => rfl
  case ha => tgt_ssrc
  case hc => first | (intro _; tgt_ssrc) | (intro h; exact absurd h (by decide))
  case hdst => decide))

/-- The fact of one two-source VALU instruction. -/
macro "tgt_fact_vbin" : tactic => `(tactic| (
  refine vbin_ok (f := ?f) (bd := ?bd) (name := ?name) (dst := ?dst) (oa := ?oa) (oc := ?oc)
    ?hp ?hk ?hs ?hd ?hsz ?hf ?hkern ?hsalu ?hbody ?hdst ?ha ?hc
  case hp => decide
  case hk => decide
  case hs => decide
  case hd => tgt_dec
  case hsz => rfl
  case hf => rfl
  case hkern => rfl
  case hsalu => rfl
  case hbody => body_rfl
  case hdst => rfl
  case ha => tgt_src
  case hc => tgt_src))

/-- The fact of one three-source VALU instruction. -/
macro "tgt_fact_vtern" : tactic => `(tactic| (
  refine vtern_ok (f := ?f) (bd := ?bd) (name := ?name) (dst := ?dst) (oa := ?oa) (oc := ?oc)
    (oe := ?oe) ?hp ?hk ?hs ?hd ?hsz ?hf ?hkern ?hsalu ?hbody ?hdst ?ha ?hc ?he
  case hp => decide
  case hk => decide
  case hs => decide
  case hd => tgt_dec
  case hsz => rfl
  case hf => rfl
  case hkern => rfl
  case hsalu => rfl
  case hbody => body_rfl
  case hdst => rfl
  case ha => tgt_src
  case hc => tgt_src
  case he => tgt_src))

/-- The fact of one per-lane load. -/
macro "tgt_fact_lload" : tactic => `(tactic| (
  refine lload_ok (name := ?name) ?hk ?hd ?hsz ?hm ?hform ?hmeta ?hF ?hoV ?hoD
    ?hD ?hD' ?hS ?hV ?hsc ?hI
  case hk => decide
  case hd => tgt_dec
  case hsz => rfl
  case hm => rfl
  case hform => rfl
  case hmeta => rfl
  case hF => (refine @SaddrOkL.mk RjLLVM.ISA.fillRegs _ ?_ ?_ ?_ ?_ <;>
    first | decide +kernel | kernel_rfl)
  case hoV => decide
  case hoD => decide
  case hD => rfl
  case hD' => decide
  case hS => rfl
  case hV => rfl
  case hsc => rfl
  case hI => rfl))

/-- The fact of one per-lane store. -/
macro "tgt_fact_lstore" : tactic => `(tactic| (
  refine lstore_ok (name := ?name) ?hk ?hd ?hsz ?hm ?hform ?hmeta ?hF ?hoV ?hoR
    ?hS ?hV ?hR ?hsc ?hI
  case hk => decide
  case hd => tgt_dec
  case hsz => rfl
  case hm => rfl
  case hform => rfl
  case hmeta => rfl
  case hF => (refine @SaddrOkL.mk RjLLVM.ISA.fillRegs _ ?_ ?_ ?_ ?_ <;>
    first | decide +kernel | kernel_rfl)
  case hoV => decide
  case hoR => decide
  case hS => rfl
  case hV => rfl
  case hR => rfl
  case hsc => rfl
  case hI => rfl))

/-- The fields of a buffer access: SOFFSET `null`, `offen`, no `idxen`, the V# SGPRs and the VGPR
offset owned. -/
macro "tgt_bfields" : tactic => `(tactic| (
  refine @Buf.FieldsOk.mk RjLLVM.ISA.fillRegs _ ?_ ?_ ?_
    (@Buf.RsrcOk.mk RjLLVM.ISA.fillRegs _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_) ?_ <;>
  first | decide +kernel | kernel_rfl))

/-- The fact of one buffer load. -/
macro "tgt_fact_bload" : tactic => `(tactic| (
  refine bload_ok (name := ?name) ?hk ?hd ?hsz ?hm ?hform ?hmeta ?hF ?hoD ?hD ?hD' ?hV ?hR ?hc
    ?hc'
  case hk => decide
  case hd => tgt_dec
  case hsz => rfl
  case hm => rfl
  case hform => rfl
  case hmeta => rfl
  case hF => tgt_bfields
  case hoD => decide
  case hD => rfl
  case hD' => decide
  case hV => rfl
  case hR => rfl
  case hc => rfl
  case hc' => decide))

/-- The fact of one buffer store. -/
macro "tgt_fact_bstore" : tactic => `(tactic| (
  refine bstore_ok (name := ?name) ?hk ?hd ?hsz ?hm ?hform ?hmeta ?hF ?hoS ?hV ?hR ?hS ?hc ?hc'
  case hk => decide
  case hd => tgt_dec
  case hsz => rfl
  case hm => rfl
  case hform => rfl
  case hmeta => rfl
  case hF => tgt_bfields
  case hoS => decide
  case hV => rfl
  case hR => rfl
  case hS => rfl
  case hc => rfl
  case hc' => decide))

open Lean Elab Tactic in
/-- The fact of one instruction `TI.Ok b code k i`: the lemma of the kind of `i` (its head
constructor). Other goals fail. -/
elab "tgt_fact" : tactic => do
  let t ← instantiateMVars (← getMainTarget)
  let args := t.getAppArgs
  unless t.isAppOfArity ``TI.Ok 4 do throwError "tgt_fact: the goal is not `TI.Ok b code k i`"
  match args[3]!.getAppFn.constName? with
  | some ``TI.sload => evalTactic (← `(tactic| tgt_fact_sload))
  | some ``TI.wait => evalTactic (← `(tactic| tgt_fact_wait))
  | some ``TI.nop => evalTactic (← `(tactic| tgt_fact_nop))
  | some ``TI.smov => evalTactic (← `(tactic| tgt_fact_smov))
  | some ``TI.vmov => evalTactic (← `(tactic| tgt_fact_vmov))
  | some ``TI.vbin =>
    -- The operation (`VOp`) selects the lemma.
    let op ← Lean.Meta.whnf args[3]!.getAppArgs[0]!
    match op.getAppFn.constName? with
    | some ``VOp.bin => evalTactic (← `(tactic| tgt_fact_vbin))
    | some ``VOp.un => evalTactic (← `(tactic| tgt_fact_vun))
    | some ``VOp.s => evalTactic (← `(tactic| tgt_fact_salu))
    | _ => throwError "tgt_fact: the operation of `TI.vbin` is not a constructor of `VOp`"
  | some ``TI.vtern => evalTactic (← `(tactic| tgt_fact_vtern))
  | some ``TI.lload => evalTactic (← `(tactic| tgt_fact_lload))
  | some ``TI.lstore => evalTactic (← `(tactic| tgt_fact_lstore))
  | some ``TI.bload => evalTactic (← `(tactic| tgt_fact_bload))
  | some ``TI.bstore => evalTactic (← `(tactic| tgt_fact_bstore))
  | _ => throwError "tgt_fact: the instruction is not a constructor of `TI`"

open Lean Elab Tactic in
/-- **The facts of a body**: `∀ b, BodyFacts b body 0 P` for a concrete body and list `P`. The
tactic splits `BodyFacts` (`BodyFacts.cons`, `BodyFacts.nil`: the list ends at the end of the
body), then proves each instruction's `TI.Ok` by `tgt_fact`, each with its own heartbeat budget of
2000000 (`maxHeartbeats` units; the budget applies per instruction, not to the whole body) and a
recursion limit of 100000. Before `tgt_fact`, the word index of each fact is reduced to a literal. -/
elab "tgt_facts" : tactic => do
  evalTactic (← `(tactic| intro b))
  evalTactic (← `(tactic| repeat' first | apply BodyFacts.cons | exact BodyFacts.nil))
  let gs ← getGoals
  for g in gs do
    unless ← g.isAssigned do
      withTheReader Core.Context
          (fun c => { c.setOptions (maxRecDepth.set (maxHeartbeats.set c.options 2000000) 100000)
            with maxRecDepth := 100000, maxHeartbeats := 2000000 * 1000 }) <|
        withCurrHeartbeats do
          -- the word index as a literal: `k` is `0 + i₁.size + ...` after `BodyFacts.cons`
          let t ← instantiateMVars (← g.getType)
          let g ← if t.isAppOfArity ``TI.Ok 4 then
              let k ← Meta.reduce t.getAppArgs[2]!
              g.replaceTargetDefEq (mkAppN t.getAppFn #[t.getAppArgs[0]!, t.getAppArgs[1]!, k,
                t.getAppArgs[3]!])
            else pure g
          setGoals [g]
          evalTactic (← `(tactic| tgt_fact))
          unless (← getUnsolvedGoals).isEmpty do throwError "tgt_facts: a fact is not closed"
  setGoals []

end RjLLVM.Gen.Target
