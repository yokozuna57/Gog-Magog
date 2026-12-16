import GogMagog.ParameterCoefficient
import GogMagog.SimplePole
import Mathlib.RingTheory.Localization.Away.Basic

/-! A marked Taylor coefficient commutes with specialization at a generic
simple spectral pole. The outer polynomial variable is the marking increment,
and its coefficients are polynomials in the spectral coordinate. -/
namespace GogMagog.GogPoleInterchange
open Polynomial ParameterCoefficient RationalResidueDerivative
noncomputable section
universe u

/-- Read a marked polynomial in the rational function field of its marker. -/
def marked {A K : Type*} [CommRing A] [Field K] (f : A →+* K) (p : A[X]) : RatFunc K :=
  algebraMap K[X] (RatFunc K) (p.map f)

/-- A solution of the normalized Taylor equation in a coefficient ring
produces the actual Taylor coefficients after specialization to a field. -/
private theorem read_jet {A K : Type*} [CommRing A] [Field K] (f : A →+* K)
    (N D : A[X]) (H : PowerSeries A) (eqn : (D : PowerSeries A)*H=N)
    (unit : f (D.coeff 0) ≠ 0) (b : ℕ) :
    atCoeff (0:K) (b:ℤ) (marked f N / marked f D) = f (PowerSeries.coeff A b H) := by
  let send := (HahnSeries.ofPowerSeries ℤ K).comp (PowerSeries.map f)
  have poly (p : A[X]) : expand 0 (marked f p) = send (p : PowerSeries A) := by
    change ((RatFunc.laurent 0 (algebraMap K[X] (RatFunc K) (p.map f)) : RatFunc K) : LaurentSeries K) =
      HahnSeries.ofPowerSeries ℤ K (PowerSeries.map f (p:PowerSeries A))
    rw [RatFunc.laurent_algebraMap, Polynomial.taylor_zero, ← Polynomial.polynomial_map_coe]
    exact (RatFunc.coe_coe _).symm
  have nz : D.map f ≠ 0 := by
    intro h
    apply unit
    simpa only [Polynomial.coeff_map,Polynomial.coeff_zero] using congrArg (fun p : K[X] => p.coeff 0) h
  have hn : send (D : PowerSeries A) ≠ 0 := by
    rw [←poly]
    exact (_root_.map_ne_zero _).mpr (RatFunc.algebraMap_ne_zero nz)
  have ex : expand 0 (marked f N / marked f D) = send H := by
    rw [map_div₀,poly,poly,div_eq_iff hn,←map_mul,mul_comm H,eqn]
  change (expand 0 _).coeff (b:ℤ) = _
  rw [ex]
  change ((PowerSeries.map f H : PowerSeries K) : LaurentSeries K).coeff (b:ℤ) = _
  rw [LaurentSeries.coeff_coe_powerSeries,PowerSeries.coeff_map]

end
end GogMagog.GogPoleInterchange
