import Mathlib.RingTheory.LaurentSeries
import Mathlib.RingTheory.Derivation.Basic

/-! The coefficient of degree −1 of a Laurent series kills a derivative. -/
namespace GogMagog.LaurentTower
open scoped LaurentSeries
universe u
variable (K : Type u) [Field K]

variable {V : Type u} [AddCommGroup V] [Module K V]

/-- The coefficient of the differential in the outer variable. -/
def res : LaurentSeries V →ₗ[K] V where
  toFun f := f.coeff (-1)
  map_add' f g := by simp [HahnSeries.coeff_add]
  map_smul' a f := by simp

theorem res_derivative (f : LaurentSeries V) :
    res K (LaurentSeries.derivative K f) = 0 := by
  change (LaurentSeries.hasseDeriv K 1 f).coeff (-1) = 0
  rw [LaurentSeries.hasseDeriv_coeff]
  norm_num

end GogMagog.LaurentTower
