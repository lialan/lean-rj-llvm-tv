-- SPDX-License-Identifier: MIT
/-!
# The frozen ELF library (`RjLLVMElf`)

The ELF part of the verification is frozen (docs/certificates.md, "The ELF path"): the proof of
a certificate covers LLVM IR to the instruction words (`RjLLVM.Strict.StrictAsm`), and the ELF
encoding, the loader and the kernel descriptor are assumed (the entry assumption
`RjLLVM.Gen.AbiEntry`). This root imports the modules that only the ELF path needs: the code
object parses and launches of the registry kernels (`RjLLVM.Gen.Kernels.*`, `RjLLVM.Fill.*`,
`RjLLVM.Add3Kernel*.*`), the hand-written certificates (`RjLLVM.Certificates.*`), the
`StrictTV3` registry theorems (`RjLLVM.Refinement.StrictExamples`, `Examples`,
`AsyncExamples`) and their tests. The library `RjLLVMElf` is not a default target and CI does
not build it; `lake build RjLLVMElf` builds it (25 to 63 GB per ELF parse check).
-/
import RjLLVM.Add3Kernel.Hsaco
import RjLLVM.Add3Kernel.Inputs
import RjLLVM.Add3Kernel.KernelISA
import RjLLVM.Add3Kernel.Launch
import RjLLVM.Add3Kernel.Object
import RjLLVM.Add3Kernel.Parse
import RjLLVM.Add3KernelO0.Hsaco
import RjLLVM.Add3KernelO0.Inputs
import RjLLVM.Add3KernelO0.KernelISA
import RjLLVM.Add3KernelO0.Launch
import RjLLVM.Add3KernelO0.Object
import RjLLVM.Add3KernelO0.Parse
import RjLLVM.Fill.Inputs
import RjLLVM.Fill.Launch
import RjLLVM.Fill.KernelISA
import RjLLVM.Certificates.Fill
import RjLLVM.Fill.Object
import RjLLVM.Fill.Parse
import RjLLVM.Gen.Kernels.Add3I32.Hsaco
import RjLLVM.Gen.Kernels.Add3I32.Parse
import RjLLVM.Gen.Kernels.Add3I32.Note
import RjLLVM.Gen.Kernels.Add3I32.Launch
import RjLLVM.Gen.Kernels.Add3I32O0.Hsaco
import RjLLVM.Gen.Kernels.Add3I32O0.Parse
import RjLLVM.Gen.Kernels.Add3I32O0.Note
import RjLLVM.Gen.Kernels.Add3I32O0.Launch
import RjLLVM.Gen.Kernels.FillI32.Hsaco
import RjLLVM.Gen.Kernels.FillI32.Parse
import RjLLVM.Gen.Kernels.FillI32.Note
import RjLLVM.Gen.Kernels.FillI32.Launch
import RjLLVM.Gen.Kernels.MaddI32.Hsaco
import RjLLVM.Gen.Kernels.MaddI32.Parse
import RjLLVM.Gen.Kernels.MaddI32.Note
import RjLLVM.Gen.Kernels.MaddI32.Launch
import RjLLVM.Gen.Kernels.ShlorI32.Hsaco
import RjLLVM.Gen.Kernels.ShlorI32.Parse
import RjLLVM.Gen.Kernels.ShlorI32.Note
import RjLLVM.Gen.Kernels.ShlorI32.Launch
import RjLLVM.Gen.Kernels.XorsubI32.Hsaco
import RjLLVM.Gen.Kernels.XorsubI32.Parse
import RjLLVM.Gen.Kernels.XorsubI32.Note
import RjLLVM.Gen.Kernels.XorsubI32.Launch
import RjLLVM.Refinement.Examples
import RjLLVM.Refinement.StrictExamples
import RjLLVM.Refinement.AsyncExamples
import RjLLVM.Certificates.Add3Kernel
import RjLLVM.Certificates.Add3KernelO0
import RjLLVMTest.Async
import RjLLVMTest.CheckedSync
import RjLLVMTest.StrictTV3
