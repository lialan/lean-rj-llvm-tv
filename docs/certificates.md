# Certificates: the `rjtv` tool

`rjtv` makes, replays and revalidates kernel certificates (plan §5.1, §9). A certificate binds
three inputs (the LLVM IR source, the machine code of the kernel and the contract) to one closed
Lean theorem of the type `RjLLVM.Strict.StrictAsm`. The type holds the source text, the
**instruction words** of the kernel, the entry, the contract, the profile and the model version,
so the claim is fixed by the type, not by a theorem name.

The proof covers LLVM IR to the instruction sequence. The ELF encoding, the loader and the
kernel descriptor are assumed correct: the machine state at the kernel entry is the trusted
**entry assumption** `RjLLVM.Gen.AbiEntry` (below). The ELF path (`StrictTV3`, certificate
format 2) is frozen (section "The frozen ELF path").

```
lake exe rjtv prove --source input.ll --asm kernel.s --kernel fill_i32 \
  --contract contracts/fill32.json --out build/fill32 --profile checked-sync
lake exe rjtv replay --strict --certificate build/fill32 --source input.ll --asm kernel.s
lake exe rjtv revalidate --certificate build/fill32 --source input.ll --asm kernel.s [--out DIR]
```

The machine code is one of:

* `--asm kernel.s`: the assembly file of the kernel (`llc` output). `scripts/asm_words.py`
  assembles it with the pinned `llvm-mc` (`-triple=amdgcn-amd-amdhsa -mcpu=gfx1250
  -mattr=+wavefrontsize32 -filetype=obj`) and reads the bytes of the kernel's function symbol.
  The assembler is a **trusted component**: the certificate is about the words it gives. It must
  be built from the LLVM revision in `scripts/llvm-mc.pin` (the toolchain of the fixtures); the
  script finds it at `$RJTV_LLVM_MC`, `$LLVM_BIN/llvm-mc` or
  `$HOME/llvm-project/build/bin/llvm-mc`. `result.json` records its path, version line, revision
  and sha256.
* `--target kernel.hsaco`: a code object. `scripts/asm_words.py` reads the bytes of the kernel
  symbol from its section. This extraction is **trusted** (read without proof); no theorem
  relates the words to the ELF file.

`replay` and `revalidate` take the same option as the `prove` run of the certificate.

Options for every command:

* `--root <dir>`: the repository root. The default is the current directory.
* `--timeout <seconds>`: the time limit for each Lean run. The default is 1200.

Other commands:

* `rjtv contract --source input.ll --kernel K`: print the canonical contract of `K` (the
  contract a generated certificate is proved for).
* `rjtv gen --source input.ll (--asm kernel.s | --target kernel.hsaco) --kernel K --out DIR
  [--profile P]`: write the modules of the generated certificate (below) without the Lean run.

`rjtv` writes Lean files and runs `lean` on them with the repository's `LEAN_PATH`
(`lake env`), with the toolchain of `lean-toolchain`. It does not build the library. Build it
first (`scripts/build_tiered.sh`, or `lake build`: the default targets).

## The entry assumption `RjLLVM.Gen.AbiEntry` (trusted)

`RjLLVM/Gen/Entry.lean`. For the instruction words `code` (the common prologue, the body,
`s_endpgm`: `RjLLVM.Gen.ewText body`), the parameter list `ps`, the input (`bases bufs args`),
the code address `b` and the single-wave gfx1250 state `st`:

```lean
structure AbiEntry (code : Array (BitVec 32)) (ps : List Param) (bases : Nat → Nat)
    (bufs : Nat → Fin 32 → BitVec 32) (args : Nat → BitVec 32) (b : Nat)
    (st : Isa.cdna5.State cfg) : Prop where
  codeIn : ewCodeBase ≤ b ∧ b + 4 * code.size ≤ ewCodeEnd
  pc : st.slot.wave.pc = BitVec.ofNat 64 b
  loaded : RjIsa.Logic.Cdna5.Loaded (BitVec.ofNat 64 b) code st
  s0 : st.slot.wave.readCell (.sgpr 0) = BitVec.ofNat 32 ewKargAddr
  s1 : st.slot.wave.readCell (.sgpr 1) = 0
  v0 : ∀ l, l < 32 → st.slot.wave.readCell (.vgpr 0 l) = BitVec.ofNat 32 l
  exec : st.slot.wave.exec = 0xFFFFFFFF#64
  mode : st.slot.wave.mode = 0xF0#32
  wait : st.slot.wave.wait = {}
  ready : ReadyOn st.slot.wave
  idle : RjIsa.Logic.Cdna5.Idle st
  scripted : Scripted st.cu.mem.vm
  kernarg : ∀ i, i < 4096 →
    st.cu.mem.vm.mem.get (ewKargAddr + i) = BitVec.ofNat 8 (byteAt (kargBytesOf ps bases args) i)
  kargPtr : ...   -- each pointer argument at its kernarg offset, little-endian
  kargI32 : ...   -- each i32 argument at its kernarg offset, little-endian
  buf : ∀ k, isPtrAt ps k = true → ∀ i (hi : i < 128),
    st.cu.mem.vm.mem.get (bases k + i) =
      BitVec.ofNat 8 ((bufs k ⟨i / 4, by omega⟩).toNat >>> (8 * (i % 4)))
  kargOk : ∀ i, i < 4096 → DataOk st.cu.mem.vm.layout .read (ewKargAddr + i)
  bufOk : ∀ k, isPtrAt ps k = true → ∀ i, i < 128 →
    DataOk st.cu.mem.vm.layout .read (bases k + i) ∧ DataOk st.cu.mem.vm.layout .write (bases k + i)
```

These are the facts that the launch theorem of the ELF path gives (`EWLaunched`, `ew_launch`),
without the code object. The address layout of the buffers (aligned, not null, off the code
window and the kernarg page, pairwise apart) is the contract `EWLaunchContract`, part of the
contract predicate `ewC`. Two theorems make the assumption safe to use:

* **satisfiable**: `RjLLVM.Gen.abiEntry_sat`: for every code of at most 16352 words, every
  parameter list with at most 4096 kernarg bytes and every input of the contract, some state
  meets `AbiEntry` (the claim states it as `EntrySat`), so the claim is not vacuous;
* **the ELF path is a special case**: `RjLLVM.Gen.abiEntry_of_launched` (`EWLaunched` implies
  `AbiEntry` for the text of the code object) and `RjLLVM.Gen.ew_launch_abiEntry`;
  `RjLLVM.Strict.StrictAsm.launched` applies a `StrictAsm` certificate to the launched states of
  a code object with `ObjFacts`.

That the loader, the ELF encoding and the kernel descriptor of a real code object give a state
that meets `AbiEntry` is not proved: it is a trusted component, listed in `trusted` of every
`result.json` of format 3.

## The certificate type `StrictAsm`

`RjLLVM/Refinement/StrictAsm.lean` (the indices `Source`, `ContractDesc`, `Profile`,
`ModelVersion` and `Bound` are the ones of `StrictTV3`, `RjLLVM/Refinement/StrictModel.lean`):

```lean
def EntryOn (code : Array (BitVec 32)) (sp : EWSpec) (eb : EWIn → Nat)
    (init : EWIn → Isa.cdna5.State cfg) : Prop :=
  ∀ i, ewC sp i → AbiEntry code sp.params i.bases i.bufs i.args (eb i) (init i)

def EntrySat (code : Array (BitVec 32)) (sp : EWSpec) : Prop :=
  ∀ i, ewC sp i → ∃ b st, AbiEntry code sp.params i.bases i.bufs i.args b st

structure AsmSync (D dl sp body eb init Full) : Prop where
  checked : EWCheckedSyncAt D dl sp body eb init Full
  log : ∀ i, ewC sp i → ∀ inp : Inputs, NoExternalReleases inp →
    ∃ v, Reach (mstep cfg Table.forms5 inp) noExit (init i) (.halt v) ∧
      (∀ o, Reach (mstep cfg Table.forms5 inp) noExit (init i) o → o.Done → o = .halt v) ∧
      ∃ es : List RjIsa.Mem.Access,
        v.cu.mem.vm.log = (init i).cu.mem.vm.log ++ es.toArray ∧
        v.cu.mem.vm.faults = (init i).cu.mem.vm.faults ∧
        ∀ e ∈ es, EntryPermitted sp.params i.bases sp.out (key e)

structure AsmSyncEvidence (D dl sp body eb init) : Prop where
  projected : AsmSync D dl sp body eb init (ewSrcAt D dl sp init).beh
  lane : LaneFidelity D dl sp
  fidelity : ∀ fns decls, (envOk : envOk fns decls = true) → ∀ Lf, (layoutsWf : LayoutsWf sp Lf) →
    SourceFidelity (ewC sp) (ewSrcAt D dl sp init).beh (ewFullAt fns decls D dl sp init Lf)
  full : ∀ fns decls, (envOk : envOk fns decls = true) → ∀ Lf, (layoutsWf : LayoutsWf sp Lf) →
    AsmSync D dl sp body eb init (ewFullAt fns decls D dl sp init Lf)
  layout_exists : ∃ Lf, LayoutsWf sp Lf

structure AsmAsyncEvidence (D dl sp body eb init) : Prop where
  projected : ∃ P k0, Async.EWCheckedAsyncAt D dl sp body eb init (ewSrcAt D dl sp init).beh P k0
  full : ∀ fns decls, (envOk : envOk fns decls = true) → ∀ Lf, (layoutsWf : LayoutsWf sp Lf) →
    ∃ P k0, Async.EWCheckedAsyncAt D dl sp body eb init (ewFullAt fns decls D dl sp init Lf) P k0

def AsmClaimEW (src : Source) (code : Array (BitVec 32)) (entry : String) (c : ContractDesc) :
    Profile → Prop
  | .legacySync => ∃ sp, Bound src entry c sp ∧ ∃ body, code = ewText body ∧
      EntrySat code sp ∧ EWTV3E src.defn src.dl sp body
  | .checkedSync => ∃ sp, Bound src entry c sp ∧ ModuleEnv src entry ∧
      ∃ body, code = ewText body ∧ EntrySat code sp ∧ ∀ eb init, EntryOn code sp eb init →
        AsmSyncEvidence src.defn src.dl sp body eb init
  | .checkedAsync => ∃ sp, Bound src entry c sp ∧ ModuleEnv src entry ∧
      ∃ body, code = ewText body ∧ EntrySat code sp ∧ ∀ eb init, EntryOn code sp eb init →
        AsmSyncEvidence src.defn src.dl sp body eb init ∧
          AsmAsyncEvidence src.defn src.dl sp body eb init

-- claim version 4: three kernel classes (RjLLVM/Refinement/StrictClass.lean)
def AsmClaim (src : Source) (code : Array (BitVec 32)) (entry : String) (c : ContractDesc)
    (p : Profile) : Prop :=
  AsmClaimEW src code entry c p ∨ AsmClaimCF src code entry c p ∨ AsmClaimObl src code entry c p

structure StrictAsm (src : Source) (code : Array (BitVec 32)) (entry : String)
    (contract : ContractDesc) (profile : Profile) (model : ModelVersion) : Prop where
  model_current : model = ModelVersion.current
  claim : AsmClaim src code entry contract profile
  log : ContractLog code contract
```

Claim version 5 adds `ContractLog` for all three classes. For every input in
`contract.domain` and every synchronous execution from `AbiEntry` to halt under
`NoExternalReleases`, faults stay unchanged. Every new log entry must respect the
descriptor. Writes stay inside the writable output. Reads stay inside the kernarg
segment or a buffer with read permission, even if the loaded value is discarded.
The constructors use `contract.permits` on the target analysis load list to prove
this property. Regenerate version 4 certificates to obtain this guarantee.

Claim version 6 adds the vector class: the certificate type `StrictAsmV` (the
contract `VContractDesc` with `size_bytes`, `align` and `stride` of every buffer) with the
claim `AsmClaimV` (`RjLLVM/Gen/Vec/TV.lean`; `docs/support.md`, "The vector class"). Its
level-1 claim is about the full module, like `AsmClaim`: `VRefines` holds for every table
that `envOk` accepts and every well-formed layout of the buffers. `envOk` now also covers
the vector min/max intrinsics (`CheckedModule.vecMMNames`). The class has no level-2 claim.

Both `StrictAsm.checkedSync_module` and `StrictAsm.checkedAsync_module` expose
`C = contract.domain`. The domain combines the launch constraints for the parameter
kinds with `OblsHold` for the descriptor's preconditions on all 32 work-items.

### The kernel classes (since claim version 4)

`AsmClaim` is the disjunction of the claims of three kernel classes. The checked module
(`RjLLVM.CheckedModule.check`) gives the class of a kernel: the first analysis that accepts the
definition (`docs/support.md`, "Kernel classes of `rjtv prove`").

* `AsmClaimEW`: the straight-line class (`srcAnalyze`); the claim of each profile is described
  in the next section. Constructors `StrictAsm.sync_of_checks`, `async_of_checks`.
* `AsmClaimObl`: the class with definedness obligations (`srcAnalyzeX defn dl = some (sp, obls)`,
  `obls ≠ []`). `BoundObl` requires the contract descriptor to be `ContractDesc.ofSpecX`: the
  canonical descriptor of `sp` with `pre := obls`. The contract of the class is `oblC sp obls`
  (the launch contract and `OblsHold obls`, every obligation in every work-item), and the
  certificate checks `oblsSatB obls = true`, so the contract has an input
  (`ClassSync.contract_sat`). `checkedSync`: `ClassEvidence` and the per-instruction access trace
  `OblAccess`; `checkedAsync`: also `ClassAsyncEvidence`. `legacySync`: `False`. Constructors
  `StrictAsm.obl_sync_of_checks`, `obl_async_of_checks` (the checks of
  `RjLLVM.Gen.SeqTV.ew_seq_tv` and `sat : oblsSatB obls = true`).
* `AsmClaimCF`: the control-flow class (`cfSrcAnalyze`, `cfTgtAnalyze` with the per-item facts
  `CFacts`, `joinOk`). `BoundCF` requires the descriptor of `cfSrcAccesses`. `checkedSync`:
  `ClassEvidence` against the projected source and the full module `ewFullAt` on the launch
  contract `cfC sp`. `checkedAsync` and `legacySync`: `False` (`AsmClaimCF.not_async`): there is
  no level-2 claim, because the timing model of level 2 (`RjLLVM.Timing.Async`, `asyncOkB`) is
  about a straight-line instruction list (`List TI`), and the body of the class has
  `s_cbranch_execz` and EXEC masks (`List CI`). `rjtv prove --profile checked-async` gives
  UNKNOWN (`openObligation`, "no level-2 claim") for the class, before any Lean run.
  Constructor `StrictAsm.cf_sync_of_checks`.

`StrictAsm.checkedSync_module` and `StrictAsm.checkedAsync_module` give the end-to-end statement
of every class against the full module of its source. A certificate type of claim version 3 has
no proof (`RjLLVMTest/StrictAsm.lean`, `no_claim_3`).

### The full module

`ModuleEnv src entry` (checked-sync and checked-async) is the full module of the source, checked
by the kernel (`ModuleTables`; `ModuleEnv.of_checks` from `moduleOkB top dl = true` by
`decide +kernel` and `moduleDef top dl entry = some defn` by `kernel_rfl`, both well under a
second): `initModuleExec` of the parsed module `src.top` (configuration `.modern`, DataLayout
`src.dl`, the module that `rjdiff` loads) gives a memory `mem` and the tables `fns`, `decls`;
`envOk fns decls = true`; the definition of the entry in `fns` is `src.defn`; no object of `mem`
is inaccessible.

`ewFullAt fns decls D dl sp init Lf` (`RjLLVM/Refinement/FullModule.lean`) is the kernel-level
behaviour of the full module at the entry states `init`. It has the structure of the projected
source `ewSrcAt D dl sp init`: the 32 work-items in every order (any permutation of
`List.range 32`), one after another on one shared memory, each the call
`callE fns decls (Lf bases) …` with the module's tables and the layout `Lf bases` of the module's
memory (buffer `k` at the allocation `ι k + 1`), and the observation of `ewSrcAt` read through
the layout (`srcObsL`; `srcObsL_memL`: it agrees with `srcObs` of `memD`), with the bytes of
`init i` outside the buffers. (`ewFull … F Lf` of the ELF path is the same with the launch image
of a code object.) `ewFullAt_fidelity` proves
`SourceFidelity (ewC sp) (ewSrcAt D dl sp init).beh (ewFullAt …)` from
`srcAnalyze D dl = some sp`, `envOk fns decls = true` and `LayoutsWf sp Lf` (with
`full_source_defined` and `seqRunE_detPath`); `ewFullAt_equiv`: the two behaviours are equal on
the contract.

### The claim of each profile (straight-line class)

So the claim of `checked-sync` is `ModuleEnv src entry` and, for every input of the contract and
every machine state that meets the entry assumption for the words (a family `init` of states,
one per input, with code addresses `eb`), `AsmSyncEvidence` with five parts:

* `projected`: `AsmSync` against the projected source `ewSrcAt D dl sp init`. `AsmSync` is
  `EWCheckedSyncAt` (`RjLLVM.Refinement.CheckedSync`: the contract is satisfiable, `Strict` (the
  source is defined, a target run exists, every target run completes, `Refines` over the common
  observation), the access permissions of every instruction, and the environment model
  `NoExternalReleases`) and the access log (`log`, `TV3At.log_permitted`: every entry the
  machine logs from the entry to the halt is `EntryPermitted` and the faults do not change).
* `lane : LaneFidelity`: the theorems of PR 03 for this source, per work-item:
  `projection_refines_full` and `full_source_defined`, for every module table with
  `envOk fns decls = true` and every family of layouts `Lf` with `layoutsWf : LayoutsWf sp Lf`.
* `fidelity`: `SourceFidelity` of `ewFullAt fns decls … Lf` for the same tables and layouts
  (`ewFullAt_fidelity`).
* `full`: `AsmSync` against `ewFullAt fns decls src.defn src.dl sp init Lf`, for every
  `fns decls` with `envOk` and every `Lf` with `LayoutsWf`. No hypothesis is left open: there is
  no `SourceFidelity` hypothesis in the claim.
* `layout_exists : ∃ Lf, LayoutsWf sp Lf`: the quantifier over layouts is not empty
  (`moduleLayout`, the layout of `rjdiff` with `rjdiffIds`, over the memory with no object).

`StrictAsm.checkedSync_module` puts `ModuleEnv` and `full` together: the module's own tables, the
layout of the module's own memory (`moduleLayout mem …`, well-formed by
`ModuleTables.layoutsWf`), and, for every family of entry states that meets the entry
assumption, `AsmSync` against `ewFullAt` of them.

`checked-async` adds `AsmAsyncEvidence`: `EWCheckedAsyncAt` (`RjLLVM.Refinement.Async`, PR 06)
against the projected source and against `ewFullAt fns decls … Lf` for every `fns decls` with
`envOk` and every `Lf` with `LayoutsWf` (`StrictAsm.checkedAsync_module` for the module's own
tables and layout). `EWCheckedAsyncAt` relates the asynchronous machine `RjLLVM.Timing.Async` to
the asynchronous mode of lean-rj-isa (`RjIsa.Machine.AsyncMode`): every reachable state of the
mode projects onto a reachable state of the machine (`isaProject`). So A-ASYNC, A-WAIT0 and A-END
are theorems about the mode (`isaCovered`); A-CAPTURE, A-STORE-VIS and A-PREFETCH stay model
assumptions (`isaAssumptions`; the mode's own assumptions are R-CAPTURE and R-DATA); `Fair` is
the hypothesis of completion only.

Every profile also states `Bound` (the source analysis gives `sp` and the contract is its
canonical descriptor), `code = ewText body` (the words are the common prologue, a body and
`s_endpgm`) and `EntrySat`.

The indices:

| Index | Content |
|---|---|
| `src` | `ll_source% userSource "K"`: the user's text, and the definition, the DataLayout and the parsed module (`TopLevel`) that the parser of lean-nano-llvm gives for it. `ll_source%` runs the source gate (`RjLLVM.SourceGate`) and the checked module (`RjLLVM.CheckedModule.check`) at elaboration time and stops with an error if either rejects the text. |
| `code` | the instruction words (`userCode`), word for word the words of `kernel.s` (assembled) or of the kernel symbol of `kernel.hsaco`. |
| `entry` | the kernel symbol. |
| `contract` | `ContractDesc`: the kernel name and, for each parameter, its kind and access permission, read from the user's contract JSON, and `pre`, the definedness obligations of the class with obligations (the contract's field `pre`, next table; `[]` for the other classes). `Bound` (`BoundObl`, `BoundCF`) requires it to be the canonical descriptor of the source. The fixed part of the contract (gfx1250, mi455x, one wave32, 128-byte buffers, no overlap) is `EWLaunchContract`. |
| `profile` | `.checkedSync` or `.checkedAsync` (next section). `.legacySync` exists in the type; `rjtv prove` does not issue it. |
| `model` | `ModelVersion`: the version of the claim (`claim`, `RjLLVM.Strict.claimVersion`; 3 since `StrictAsm` has `ModuleEnv` and the full module `ewFullAt`, 4 since `AsmClaim` has the three kernel classes and `ContractDesc` the precondition `pre`, 5 since `StrictAsm` checks target load permissions), the timing table version, the ids of its assumptions, the environment assumptions, the Lean toolchain and the dependency pins. It must be `ModelVersion.current`, so a certificate of another model or of an older claim does not check. |

The constructors `StrictAsm.legacy_of_checks`, `sync_of_checks` and `async_of_checks` take the
per-kernel checks (the source analysis, the body analysis and its per-instruction facts, the
join), the contract and model equations, `code = ewText body` and the size bounds of
`abiEntry_sat`; `sync_of_checks` and `async_of_checks` also take the two module checks
(`moduleOkB`, `moduleDef`), as `StrictTV3.sync_of_checks` does. They are the theorems of the ELF path without the launch step: `ew_tv3_entry`
(`ew_tv3` from the entry assumption), `EWCheckedSyncAt.of_tv3At` (`ew_checked_sync`),
`ew_checked_async_at` (`ew_checked_async`), `TV3At.log_permitted` (`EWTV3.log_permitted`),
`ewFullAt_fidelity` (`ewFull_fidelity`). The
ELF-path theorems are now corollaries of these at the launched states. The registry theorems
(`RjLLVM.Refinement.AsmExamples`) and the generated certificates use the constructors.

## Profiles

| Profile | Shown as | Claim |
|---|---|---|
| `checked-sync` | `SYNC_MODEL` | `ModuleEnv` and `AsmSyncEvidence`: `EWCheckedSyncAt` and the access log against the projected source and against the full module `ewFullAt`, PR 03 per work-item, `ewFullAt_fidelity`, `layout_exists`. Synchronous memory model only. |
| `checked-async` (default) | `ASYNC_MODEL` | `ModuleEnv`, `AsmSyncEvidence` and `AsmAsyncEvidence` (`EWCheckedAsyncAt` against the projected source and `ewFullAt`): the asynchronous wave machine of PR 06; A-ASYNC, A-WAIT0, A-END are theorems about the lean-rj-isa async mode (`isaProject`, `isaCovered`); the model assumptions A-CAPTURE, A-STORE-VIS, A-PREFETCH stay (`isaAssumptions`); completion for `Fair` runs. |
| `legacy-sync` | `MODEL_ONLY` | `EWTV3E`. `rjtv prove` refuses it (INVALID INPUT); `replay` and `revalidate` accept it for old certificates. |

`rjtv prove --profile P` issues exactly profile `P`, or gives UNKNOWN (`openObligation`) and
lists the open obligations. It never issues a weaker profile in place of the requested one. For
example, a generated `checked-async` certificate whose timing check `asyncOkB` fails is UNKNOWN
"profile checked-async: timing check …". A kernel that loads from its output buffer has no
`checked-sync` or `checked-async` theorem (the access proof needs every loaded buffer to be
another buffer than the output).

## The proof flow has no manual or agentic step

Every step from the three inputs to the verdict is fixed code:

1. `rjtv` checks the inputs (UTF-8, the contract) and runs the source gate.
2. `scripts/asm_words.py` gives the words (assembled or extracted).
3. If a registry entry binds the source text and the words, `rjtv` uses its `StrictAsm`
   theorem of the profile. Otherwise it **generates** the certificate (next section).
4. `rjtv` writes `Cert.lean` (below) and runs Lean on it. The verdict comes from the exit code,
   the error text and the `#print axioms` report (`Verdict rules`).

A generator writes text from templates and from the results of compiled analyses; it does not
search for proofs. A wrong generator or a wrong analysis gives a failed check (UNKNOWN), never a
wrong VERIFIED: the theorems the kernel checks (`ew_tv3_entry`, `EWCheckedSyncAt.of_tv3At`,
`ew_checked_async_at`, `TV3At.log_permitted`) are proved once for every kernel of the class, and
their premises are facts about the source text and the words that the kernel evaluates.

## Obligations in the contract

For a kernel of the class with obligations, `rjtv contract` writes the obligations in the field
`pre` of the contract JSON, one entry per obligation, in the order of `srcAnalyzeX`:

```json
"pre": [
  { "text": "add nsw of b[l] and a[l] is not poison in every work-item l (no signed overflow)",
    "lean": "(.bin (.add false true) (.buf 2) (.buf 1))" }
]
```

`text` is for a person (the parameter names of the source; `l` is the work-item ID). `lean` is
the obligation as a term of type `RjLLVM.Gen.Source.Obl` (`RjLLVMCli.Obl`, `Obl.toLean`); `rjtv`
reads back only the canonical text that it prints (other text: INVALID INPUT `malformed`). A
kernel without obligations has no field `pre` (or `[]`). `rjtv prove` requires the contract to
state exactly the canonical obligations of the source, in order: an obligation dropped, added or
changed gives INVALID INPUT (`mismatch`, "the definedness obligations of the source …"). The
obligations go into the `ContractDesc` literal of the certificate type (`pre := [...]`), and
`result.json` shows them in `contract.pre` and in the claim text; `kernel_class` names the
class (`straight`, `obligations`, `controlFlow`). An obligation is never dropped. If `oblsSatB`
fails (no input satisfies the obligations), the verdict is UNKNOWN (`openObligation`) with the
reason.

## Generated certificates

For a kernel of the straight-line class (`docs/support.md`, "Generated certificates"), `rjtv prove`
writes and builds these modules under `--out`. There is no ELF module (no `Hsaco`, `Parse`,
`Note` or `Launch`).

| Module | Written by | What the kernel checks |
|---|---|---|
| `gen/RjTV/Gen/Src.lean` | `rjtv` (`RjLLVMCli.Gen.srcText`) | `srcAnalyze defn dl = some spec` |
| `gen/RjTV/Gen/Code.lean` | `rjtv` (`RjLLVMCli.codeText`, `RjLLVMCli/Asm.lean`) | the words `code`, the body `body`, the parameters |
| `gen/RjTV/Gen/Tgt.lean` | `rjtv` (`tgtAsmText`) | `tgtAnalyze params body = some result`, one fact per instruction |
| `gen/RjTV/Gen/Join.lean` | `rjtv` (`joinText`) | the join checks, `code = ewText body`, the size bounds of `abiEntry_sat`; `tv3 : EWTV3E ...` from `ew_tv3_entry` |
| `gen/RjTV/Gen/Strict.lean` | `rjtv` (`strictAsmText`) | `top` (`ll_top_of% src`); `strict : StrictAsm ⟨src, defn, dl, top⟩ Code.code "K" <descriptor> <profile> ModelVersion.current`, with the module checks `moduleOkB` (`decide +kernel`) and `moduleDef` (`kernel_rfl`) |
| `Cert.lean` | `rjtv` (`certTextAsm`) | the user's source and words equal the constants; `cert : StrictAsm …`; `#print axioms` |

The `.olean` files go to `--out/build`. The order of the steps:

1. `srcAnalyze` (compiled) on the source gives the specification `spec`. None: UNKNOWN
   `unsupportedSource`. The contract must be the canonical contract of `spec`
   (`rjtv contract`).
2. The words must be the common prologue, a body and `s_endpgm` (`RjLLVMCli.splitText`).
   Otherwise: UNKNOWN `unsupportedTarget`.
3. `tgtAnalyze` (compiled) on the body words gives `result`. None: UNKNOWN `unsupportedTarget`.
4. The join checks of `ew_tv3_entry` (`RjLLVMCli.Gen.joinCheck`): the same ring normal form
   (`rnormE`) of the source and machine expressions, the same output parameter, the bounds. A
   failure: UNKNOWN `openObligation`. For `checked-sync` and `checked-async`: no load from the
   output buffer. For `checked-async`: the timing check `asyncOkB` of the kernel text.
5. After a failure in step 2, 3 or 4, with `--target`, `rjdiff` runs on the code object
   (`Counterexamples`). With `--asm` there is no code object to run: the verdict stays UNKNOWN.
6. `lean` builds the five modules in order, then checks `Cert.lean`.

The other classes have the same five modules, with these contents:

| Module | Class with obligations | Control-flow class |
|---|---|---|
| `Src` | `srcAnalyzeX defn dl = some (spec, obls)` (`RjLLVMCli.srcOblText`) | `cfSrcAnalyze defn dl = some spec`, `spec : CFSpec` printed as Lean, and `acc_ok`: the source accesses give the contract descriptor (`cfSrcAccesses`), both by one `decide +kernel` (`src_and_acc`; `RjLLVMCli.srcCFText`, `RjLLVMCli/CFG.lean`) |
| `Tgt` | as for the straight-line class | `cfTgtAnalyze params body = some result` (`CTgtResult`) and `∀ b, CFacts b body 0 result.prog` by one Boolean check of every item (`cfg_check`) (`tgtCFText`) |
| `Join` | the join checks of `ew_seq_tv`, `code = ewText body`, the size bounds, `sat : oblsSatB obls = true` by `decide +kernel` (`joinOblText`) | `joinOk spec.val result.val = true`, the output, the bounds, `code = ewText body`, the size bounds (`joinCFText`) |
| `Strict` | `StrictAsm.obl_sync_of_checks` / `obl_async_of_checks`; the descriptor has `pre := obls` (`strictAsmTextOf`) | `StrictAsm.cf_sync_of_checks` with `acc_ok` of `Src` (checked-sync only) |

The ELF path (no `--asm`, no `--target`) generates only the straight-line class; the other
classes give UNKNOWN ("use --asm or --target").

Resources (`xorsub_i32`, 28 words, measured on the assembly path): `checked-sync` about 64 s and
5.8 GB peak; the strict replay the same. The ELF path took about 4 minutes and 25 GB.

## Registry

`RjLLVMCli/Registry.lean` lists the hand-written fixtures. A kernel can have more than one
entry: one for each compile configuration. Each entry gives the kernel name, the `StrictAsm`
theorem of each profile (`asmTheorems`), the constant of its words (`asmCodeConst`), the source
constant, the fixture files and the canonical contract. (The `StrictTV3` fields of an entry
belong to the frozen ELF path.)

| Kernel | Fixture | `StrictAsm` theorems (`RjLLVM.Strict.AsmExamples.*`) | Contract |
|---|---|---|---|
| `fill_i32` | `fixtures/fill_i32` (`-O3`) | `FillI32.sync`, `.async` | `contracts/fill32.json` |
| `add3_i32` | `fixtures/add3_i32` (`-O3`) | `Add3I32.sync`, `.async` | `contracts/add3_32.json` |
| `add3_i32` | `fixtures/add3_i32_O0` (`-O0`) | `Add3I32O0.sync`, `.async` | `contracts/add3_32.json` |

`--kernel` gives the kernel symbol. If the kernel has more than one entry, `rjtv` selects the
entry whose fixture source is byte for byte the source and whose fixture words (the words of its
`kernel.hsaco`) are the words. The `-O3` and `-O0` words of `add3_i32` have separate theorems,
each about its own words (`RjLLVMTest.StrictAsm.add3_O0_O3_code_differ`). If no entry binds the
source and the words, `rjtv` generates the certificate.

## The frozen ELF path

Certificates of format 2 have the type `RjLLVM.Strict.StrictTV3` (`RjLLVM/Refinement/StrictTV3.lean`):
the claim is about the code object bytes, and the kernel checks the ELF parse, the metadata note
and the launch (`ObjFacts`, `ew_launch`). This path is **frozen**: the modules that only it
needs (the registry `RjLLVM/Gen/Kernels/*`, `RjLLVM/Fill/{Hsaco,Parse,Object,Launch,Inputs,
KernelISA}`, `RjLLVM/Add3Kernel*/`, `RjLLVM/Certificates/*`, `RjLLVM.Refinement.{Examples,
StrictExamples,AsyncExamples}` and their tests) are in the library `RjLLVMElf` (`RjLLVMElf.lean`),
which is not a default target and not built by CI. `lake build RjLLVMElf` or
`RJTV_ELF=1 scripts/build_tiered.sh` builds it (25 to 63 GB for each ELF parse check). `rjtv
prove` does not use it; `rjtv replay` and `revalidate` of a format-2 certificate need it built.
`RjLLVMCli/Gen.lean` (`generate`, `gen_ew_launch.py`) stays for those replays.

## Certificate layout

`prove` writes these files in the `--out` directory:

| File | Content |
|---|---|
| `input.ll`, `kernel.s` or `kernel.hsaco`, `contract.json` | copies of the inputs |
| `code.json` | the words (`words`), the origin (`asm` or `hsaco`) and the identity of the assembler or of the extraction (`tool`: kind, pinned LLVM revision, arguments) |
| `Cert.lean` | the theorem `RjTV.Cert.cert : StrictAsm …` |
| `gen/`, `build/` | the generated modules and their `.olean` files (generated path) |
| `rjdiff/` | the `rjdiff` run: `input.json` (the witness) and `result.json` (`--target` only) |
| `result.json` | the verdict and the data of the run |

`Cert.lean` (format 3):

```lean
import RjLLVM.Refinement.StrictAsm
import <library module>

namespace RjTV.Cert
open RjLLVM.Strict

def userCode : Array (BitVec 32) := #[0xB9800641#32, ...]   -- the words of the kernel
def userSource : String := "..."                             -- the user's source text

theorem code_bound : userCode = <code constant> := rfl
theorem source_bound : userSource = <source constant> := rfl

theorem cert : StrictAsm (ll_source% userSource "fill_i32") userCode "fill_i32"
    { kernel := "fill_i32",
      args := [{ kind := .ptr, access := some .write }, { kind := .i32, access := none }] }
    .checkedSync
    { timingTable := "...", timingAssumptions := [...], environment := [...],
      toolchain := "leanprover/lean4:v4.37.0", deps := [...] } := by
  rw [code_bound, source_bound]
  exact <library theorem>

end RjTV.Cert

#print axioms RjTV.Cert.cert
```

The type of `cert` depends only on the inputs, the profile and the model of the checkout
(`RjLLVMCli.asmTheoremType`). The kernel checks the library theorem against this type.

`result.json` has these fields:

* `verdict` with `level` (`tv2`) for VERIFIED or `reason` (`kind` and `detail`) otherwise
* `format` (3), `certificate_type` (`StrictAsm`) and `entry_assumption` (`AbiEntry`)
* `command`, `kernel`, `profile`, `guarantee` (`SYNC_MODEL`, `ASYNC_MODEL`, only for VERIFIED),
  `claim`;
* `theorem` (`RjTV.Cert.cert`), `theorem_type` (the full `StrictAsm` text),
  `library_theorem`, `certificate_module`;
* `inputs`: the path and the sha256 of the source, the machine-code file (`target`: `kernel.s`
  or `kernel.hsaco`), the contract and `Cert.lean`;
* `code`: `origin` (`asm` or `hsaco`), `input` (the copy), the number of `words`, `file`
  (`code.json`) and its `sha256`, and `tool`: for `asm` the assembler's path, version line, LLVM
  revision, sha256 and arguments; for `hsaco` the extraction rule;
* `counterexample`: for a COUNTEREXAMPLE, the witness `rjdiff/input.json`, its sha256, the
  `rjdiff/result.json` sha256, the difference and `replayed: true`;
* `environment`: `toolchain`, `lean_version` (`lean --version`), `dependencies` (the packages of
  `lake-manifest.json`), `lakefile_pins` (the `rev` of each `[[require]]`), `model` (the
  `ModelVersion` of the checkout); also `dependencies` and `toolchain` at the top level;
* `axioms`, `allowed_axioms`;
* `replay`: the strict replay command; `lean_wall_ms`, `lean_exit_code`; `source_gate`;
* the report (`RjLLVMCli.Report`), for every verdict:
  * `source_fidelity`: the level `parser-trusted` and the boundaries of the source side
    (`RjLLVMCli.Profile.fidelityBoundaries`: the parser, the LLVM semantics); the full-module
    fidelity, `envOk` and the layouts are proved;
  * `timing_model`: synchronous, the table version and the A-* assumptions; for
    `checked-async` the asynchronous machine, `model_assumptions` (A-CAPTURE, A-STORE-VIS,
    A-PREFETCH, `Fair (completion only)`), `theorems_in_lean_rj_isa_mode` (A-ASYNC, A-WAIT0,
    A-END: theorems about the async mode of lean-rj-isa, `isaProject`, `isaCovered`) and its
    boundary;
  * `environment_assumptions`: `NoExternalReleases`, `single-wave`, `contract`,
    `no-concurrent-writer`;
  * `trusted`: **the entry assumption `RjLLVM.Gen.AbiEntry`** (the ELF encoding, the loader and
    the kernel descriptor), **the assembler `llvm-mc` or the extraction of the words**, the Lean
    kernel and toolchain, the nano parser, the raw-text manifest scanner (source gate, checked
    module), the lean-rj-isa model, `rjtv`, `rjdiff` (counterexamples only), the LLVM tools
    (fixtures only);
  * `open_obligations`: what the result does not prove. The access log is a field of the claim
    (`AsmSync.log`), so it is not listed;
* `not_trusted`, `unmodeled`.

The text output repeats the verdict line, the theorem and the report.

## Verdict rules

`prove` does the checks in this order. The first check that fails gives the verdict.

| Check | Verdict | Reason |
|---|---|---|
| A command line error (unknown option, both or neither of `--asm` and `--target`) | INVALID INPUT | |
| A file is missing or cannot be read | INVALID INPUT | `malformed` |
| The source or the contract is not UTF-8, or the contract is not JSON | INVALID INPUT | `malformed` |
| The contract is not an object, or a field has the wrong form (see `RjLLVMCli/Contract.lean`) | INVALID INPUT | `malformed` |
| The contract is empty or has no satisfying launch | INVALID INPUT | `contractUnsat` |
| `--kernel` is not the kernel of the contract | INVALID INPUT | `mismatch` |
| The source gate finds undefined behaviour (for example `amdgpu-no-workitem-id-x` with a call of `llvm.amdgcn.workitem.id.x`) | UNKNOWN | `sourceUndefined` |
| `llvm-mc` is not the pinned one or rejects `kernel.s`; the file has no function symbol `<kernel>`; a relocation applies to its bytes; `kernel.hsaco` is not an ELF64 file | UNKNOWN | `unsupportedTarget` |
| The checked module rejects the source | UNKNOWN or INVALID INPUT | `unsupportedSource`, `malformed` |
| The contract is not the canonical contract | UNKNOWN | `unsupportedSource` |
| No theorem of the requested profile (registry), or a profile check fails (generated) | UNKNOWN | `openObligation` |

Then `prove` writes the certificate and runs Lean:

| Lean result | Verdict | Reason |
|---|---|---|
| The time limit stops Lean | UNKNOWN | `resourceLimit` |
| Lean fails with a recursion, heartbeat or memory limit | UNKNOWN | `resourceLimit` |
| Lean fails because a module or a constant is unknown | UNKNOWN | `openObligation` |
| Lean fails for another reason | UNKNOWN | `proofFailed` |
| The output has `error` or `sorry` | UNKNOWN | `proofFailed` |
| The axioms of `cert` are not reported, or one is not in `allowed_axioms` | UNKNOWN | `proofFailed` |
| Otherwise | VERIFIED, level tv2 for `StrictAsm`, with `AbiEntry` and the profile guarantee | |

The allowed axioms are `propext`, `Classical.choice` and `Quot.sound` (`RjLLVM.allowedAxioms`).

## `replay` and `replay --strict`

`replay` reads `result.json` and the copies in the certificate directory. It always checks:

* the machine-code option (`--asm` or `--target`) is the one of the certificate (`code.origin`);
* the given source and machine-code file are byte for byte equal to the copies;
* the sha256 of each copy, of `Cert.lean`, of `code.json` and of the witness files equals the
  one in `result.json`;
* the recorded `theorem_type` is the `StrictAsm` text of the copies, the recorded profile and
  the current model;
* `code.json` (the words that `llvm-mc` or the extraction gives now), `Cert.lean` and the
  generated modules are byte for byte the text that `rjtv` writes now for the copies, the
  profile and the model.

A failure of one of these checks is INVALID INPUT (`certificateMismatch`). Then `replay` runs
Lean on `Cert.lean` (the kernel elaborates the `StrictAsm` type and checks the library theorem
against it) and applies the verdict rules, including the axiom check. It does not change the
certificate files (it works in `replay/`).

`replay --strict` also:

* checks the recorded `certificate_type` and `entry_assumption` for format 3
* compares the recorded `environment` with the current one: the toolchain, `lean --version`,
  the revision of each dependency in `lake-manifest.json`, the lakefile pins and the model
  (claim version, timing table, its assumptions, environment assumptions, toolchain and pins).
  A difference is INVALID INPUT (`certificateMismatch`) with the list of differences. Without
  `--strict`, the differences are warnings;
* requires the replayed verdict to be the recorded verdict; a different verdict is UNKNOWN
  (`proofFailed`) with both verdicts;
* rejects a certificate of format 1 (before `StrictTV3`) with UNKNOWN (`openObligation`).

A certificate of format 2 (`StrictTV3`, `--target` only) is replayed on the frozen ELF path; it
needs the library `RjLLVMElf` built.

## `revalidate`

`rjtv revalidate` checks a certificate in the current environment, for example after a
dependency update. It does the byte and hash checks of `replay`, then derives the verdict again
for the copies with the certificate's profile and the current model (a certificate of format 1
is `legacy-sync`; format 2 uses the frozen ELF path, format 3 the assembly path). It never
changes the profile: an old certificate is not upgraded. It writes `--out` (default
`<certificate>/revalidate`) with the copies, the new `Cert.lean` and `revalidation.json`: the
verdict, the recorded verdict and whether they match, the new theorem type,
`certificate_environment`, `current_environment`, `environment_differences`, the axioms and the
report. The original certificate is not changed.

## Counterexamples

A COUNTEREXAMPLE needs a witness. After a failed analysis or join of a `--target` request,
`rjtv` runs `rjdiff` on the code object. If `rjdiff` reports a difference, `rjtv` runs
`rjdiff --input rjdiff/input.json` again on the witness and requires the same difference (the
kind, the end of the target run, the first differing byte, the stray writes and the input). Only
then is the verdict COUNTEREXAMPLE, and `result.json` records the witness, its sha256 and the
difference. A non-zero exit code of `rjdiff` alone is not evidence: without a witness, or if the
witness does not show the same difference, the verdict is UNKNOWN (`proofFailed`). A `--asm`
request has no code object for `rjdiff`: a failed analysis or join is UNKNOWN.

`replay` of a COUNTEREXAMPLE checks the sha256 of the witness and runs `rjdiff --input` on the
recorded witness. A different difference gives UNKNOWN (`proofFailed`).

## Exit codes

| Code | Verdict |
|---|---|
| 0 | VERIFIED |
| 1 | COUNTEREXAMPLE |
| 2 | UNKNOWN |
| 3 | INVALID INPUT |

A command line error (unknown command, missing option, unknown profile) also gives 3.

## Tests

`scripts/test_rjtv.sh` runs the tool on bad inputs, on the machine-code input (both or neither
option, an assembly file without `s_endpgm`, one that `llvm-mc` rejects, the same words from
`kernel.s` and `kernel.hsaco`), on the source gate, on the profiles, on the strict checks and on
the registry and generated fixtures. The strict cases use a counterexample certificate (no Lean
run): a changed code object (INVALID INPUT), a changed copy (INVALID INPUT), the other
machine-code option (INVALID INPUT), a weakened `theorem_type` or profile in `result.json`
(INVALID INPUT), changed words in `code.json` and a weakened type in `Cert.lean` (INVALID INPUT,
proof mode), a dependency revision mismatch (`--strict`: INVALID INPUT; without `--strict`: a
warning; `revalidate`: both environments recorded), a tampered witness (INVALID INPUT; with its
sha256 updated: UNKNOWN), and a format-1 certificate under `--strict` (UNKNOWN).
`RJTV_TEST_NO_PROOF=1` skips the Lean runs. Without the pinned `llvm-mc` the cases that
assemble are skipped, and the proof cases fail.

`scripts/test_regress.sh` runs `rjtv prove --target` on every code object mutant: a wrong
mutant gives COUNTEREXAMPLE or UNKNOWN; the equivalent mutant `swap_ok` is VERIFIED by a
generated certificate. It runs `rjtv prove --asm` on mutated assembly files (a store offset, a
kernarg offset, no store, no `s_endpgm`, a wrong value register, swapped `v_add3_u32` operands):
each is UNKNOWN, never VERIFIED; the equivalent `asm_swap_ok` is VERIFIED
(`RJTV_REGRESS_NO_PROOF=1` skips the two proofs).

`scripts/matrix.sh` is the regression matrix (`docs/matrix.md`): for each of the 20 fixtures,
each profile and each of `input.ll` and `input.raw.ll`, `rjtv prove --asm kernel.s` and then
`rjtv replay --strict`. A row passes only if prove is VERIFIED with the `StrictAsm` type of the
profile, the scope is TV2 with `AbiEntry` and strict replay gives the same verdict. Unsupported items, UNKNOWN and skipped rows
count as not passed. `RJTV_MATRIX_NO_PROOF=1` runs only the rows without a Lean run.

## `rjdiff`: concrete differential tests

`rjdiff` gives the verdict COUNTEREXAMPLE of plan §9. It runs the source and the target on
concrete inputs that meet the contract and compares the buffers. It never gives VERIFIED: if no
input shows a difference, the verdict is UNKNOWN (`openObligation`, "no counterexample in N
trials; a test is not a proof").

```
lake exe rjdiff --source input.ll --target kernel.hsaco --kernel fill_i32 \
  --contract contracts/fill32.json --out build/diff [--trials 16] [--seed 1] [--fuel 2000] \
  [--source-fuel 100000] [--input build/diff/input.json]
```

`rjdiff` checks the contract preconditions against the source, then evaluates them for every
work-item before comparison. Each recorded argument must occur exactly once. It parses the
source at run time
(`LeanNanoLlvm.AST.Parser.parseLlvmModule`) and runs the interpreter (`execStep`) for each
work-item. It runs the target with `RjIsa.Launch.launch` and `Isa.cdna5.run`. The exit codes are
the codes of `rjtv`. `DIR/result.json` has the verdict, the outcome of each trial and, for a
counterexample, the input, the first differing byte, the writes outside the buffers and the replay
command. `DIR/input.json` is the input of the counterexample; `--input` runs that one input
again. See `docs/regression.md` for the rules and the regression suite.
