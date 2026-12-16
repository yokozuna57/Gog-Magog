import GogMagog.OrbitInitial
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.CharZero.Infinite
import GogMagog.SimplePole

/-! The mixed double pole after the initial Vandermonde has been divided out.
Divisibility of the concrete three-determinant numerator implies regularity
of the rational function in the third coordinate at each point where the
remaining denominator is a unit. -/
namespace GogMagog.MixedPole
open Polynomial GogMagog.OrbitRows
noncomputable section
variable {K : Type*} [Field K]

private theorem regular_fraction (t : K) (p q : Polynomial K) (hq : q.eval t ≠ 0) :
    Residue.atPoint t (algebraMap _ (RatFunc K) p / algebraMap _ (RatFunc K) q) = 0 := by
  have h := Residue.simple_pole t ((X-C t)*p) q hq
  simp only [map_mul,map_sub,RatFunc.algebraMap_X,RatFunc.algebraMap_C] at h
  have ht : (RatFunc.X - RatFunc.C t : RatFunc K) ≠ 0 := by
    have e := (IsFractionRing.injective (Polynomial K) (RatFunc K)).ne (Polynomial.X_sub_C_ne_zero t)
    simpa [map_sub] using e
  rw [mul_div_assoc, mul_div_cancel_left₀ _ ht] at h
  simpa using h

end
end GogMagog.MixedPole
