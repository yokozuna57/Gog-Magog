import GogMagog.ParameterCoefficient

/-! Recenter the inner parameter Q at 1 while keeping the outer
parameter P-1 and all spectral coefficients fixed. -/
namespace GogMagog.GogRecenterMarks
open ParameterCoefficient
noncomputable section
variable {K : Type*} [Field K]

/-- Translation of any rational function, including a function with poles. -/
theorem recenter (c : K) (j : ℤ) (f : RatFunc K) :
    atCoeff c j f = atCoeff 0 j (RatFunc.laurent c f) := by
  change ((RatFunc.laurent c f : RatFunc K) : LaurentSeries K).coeff j =
    ((RatFunc.laurent 0 (RatFunc.laurent c f) : RatFunc K) : LaurentSeries K).coeff j
  rw [RatFunc.laurent_at_zero]

/-- The original inner mark at 1 and its translated variable at 0 give the
same joint coefficient after the outer marking coefficient has been taken. -/
theorem exchange (a b : ℕ) (F : RatFunc (RatFunc K)) :
    atCoeff (1:K) (b:ℤ) (atCoeff 0 (a:ℤ) F) =
    atCoeff (0:K) (b:ℤ) (atCoeff 0 (a:ℤ)
      (TowerReflection.lift (RatFunc.laurent (1:K)).toRingHom F)) := by
  let f := (RatFunc.laurent (1:K)).toRingHom
  have H := atCoeff_lift f 0 (a:ℤ) F
  rw [map_zero] at H
  rw [H]
  exact recenter 1 b _

end
end GogMagog.GogRecenterMarks
