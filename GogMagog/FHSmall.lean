import GogMagog.FHDeletion
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import GogMagog.FoldComparison
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-! The unrestricted Fischer–Höngesberg identity at one, two, and three
spectral coordinates. Both sides use the definitions for arbitrary width. -/
namespace GogMagog.FH
open Finset Reflection ConcreteKernels TowerReduction IOTZProof
noncomputable section
variable {K : Type*} [Field K] {n : ℕ}

open private pairs from GogMagog.ConcreteKernels

def pfSide (x : Fin n → K) :=
  GogFold.pair x S / (∏ i, (1-x i)) *
  Schur.recursivePf (initialEdge x 0) ((n+1)/2) (range (2*((n+1)/2)))

end
end GogMagog.FH
