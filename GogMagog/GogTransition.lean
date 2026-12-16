import GogMagog.ReflectionAlgebra
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! Local cancellations in the Gog one-row transition (2). -/
namespace GogMagog.GogTransition
open GogMagog.Reflection Finset

variable {K : Type*} [Field K]

def firstWave (P z : K) := z^2/(1-P*(1-z))

theorem pair_right_flip (u z : K) : D u (1-z)*E u (1-z) = D u z*E u z := by
  unfold D E
  ring

end GogMagog.GogTransition
