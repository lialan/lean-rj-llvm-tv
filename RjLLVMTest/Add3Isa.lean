import RjLLVM.ISA.RegionSummary
import RjIsa.Logic.Export.Cdna5.Auto.Corpus_add3_fold

open RjIsa RjIsa.Logic RjIsa.Logic.Cdna5 RjIsa.Logic.Examples.Cdna5 RjIsa.Logic.Cdna5.Auto
open RjIsa.Logic.Export.Cdna5.Auto.Corpus_add3_fold
open RjIsa.Logic.Export.Cdna5.Auto.Gen.Corpus_add3_fold (oldCode newCode)
open RjLLVM.ISA

set_option maxHeartbeats 4000000

example (b : BitVec 64) (s : WaveState cfg) (l : Nat) (hl : l < 32) :
    (runW newProg (entry b newCode s)).readCell (.vgpr 0 l) =
      if (execOf s).getLsbD l then
        s.readCell (.vgpr 0 l) + s.readCell (.vgpr 1 l) + s.readCell (.vgpr 2 l)
      else s.readCell (.vgpr 0 l) := by
  simp only [newProg, entry]
  lane_simp

example (b : BitVec 64) (s : WaveState cfg) (x : Cell) (h0 : ∀ r l, x ≠ .vgpr r l)
    (h1 : x ≠ .pcLo) (h2 : x ≠ .pcHi) :
    (runW newProg (entry b newCode s)).readCell x = s.readCell x := by
  simp only [newProg, entry]
  lane_simp

example (b : BitVec 64) (s : WaveState cfg) (r l : Nat) (hr : r ≠ 0) :
    (runW newProg (entry b newCode s)).readCell (.vgpr r l) = s.readCell (.vgpr r l) := by
  simp only [newProg, entry]
  lane_simp
  exact fun h => absurd h.symm hr

example (b : BitVec 64) (s : WaveState cfg) (l : Nat) (hl : l < 32) :
    (runW oldProg (entry b oldCode s)).readCell (.vgpr 0 l) =
      if (execOf s).getLsbD l then
        s.readCell (.vgpr 0 l) + s.readCell (.vgpr 1 l) + s.readCell (.vgpr 2 l)
      else s.readCell (.vgpr 0 l) := by
  simp only [oldProg, entry]
  lane_simp
