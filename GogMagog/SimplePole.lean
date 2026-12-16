import GogMagog.Residue

namespace GogMagog.Residue
noncomputable section
variable {K : Type*} [Field K]
open scoped PowerSeries LaurentSeries

/-- Actual residue of p(x)/((x-a)q(x)), also when the numerator vanishes. -/
theorem simple_pole (a : K) (p q : Polynomial K) (hq : q.eval a ≠ 0) :
    atPoint a ((algebraMap _ (RatFunc K) p / algebraMap _ (RatFunc K) q) /
              (RatFunc.X - RatFunc.C a)) = p.eval a / q.eval a := by
  let P : PowerSeries K := (Polynomial.taylor a p : Polynomial K)
  let Q : PowerSeries K := (Polynomial.taylor a q : Polynomial K)
  let u := Units.mk0 (q.eval a) hq
  let inc := HahnSeries.ofPowerSeries ℤ K
  have constP : PowerSeries.constantCoeff K P = p.eval a := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, Polynomial.coeff_coe,
      Polynomial.taylor_coeff_zero]
  have constQ : PowerSeries.constantCoeff K Q = u := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, Polynomial.coeff_coe,
      Polynomial.taylor_coeff_zero]; rfl
  have hInv : inc (Q.invOfUnit u) = (inc Q)⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    rw [← map_mul, PowerSeries.invOfUnit_mul Q u constQ, map_one]
  change ((RatFunc.laurent a _ : RatFunc K) : LaurentSeries K).coeff (-1) = _
  rw [map_div₀, map_div₀, map_sub, RatFunc.laurent_X, RatFunc.laurent_C,
    add_sub_cancel_right, RatFunc.laurent_algebraMap, RatFunc.laurent_algebraMap,
    RatFunc.coe_div,RatFunc.coe_div, RatFunc.coe_X]
  change (((Polynomial.taylor a p : RatFunc K) : LaurentSeries K) /
      ((Polynomial.taylor a q : RatFunc K) : LaurentSeries K) /
      HahnSeries.single 1 1).coeff (-1) = _
  rw [← RatFunc.coe_coe, ← RatFunc.coe_coe]
  change (inc P / inc Q / HahnSeries.single 1 1).coeff (-1) = _
  rw [div_eq_mul_inv (inc P), ← hInv, ← map_mul, div_eq_mul_inv,
    ← RatFunc.single_inv 1 (one_ne_zero : (1:K) ≠ 0), inv_one, mul_comm]
  change (HahnSeries.single (-1:ℤ) 1 * inc _).coeff (0+(-1:ℤ)) = _
  rw [HahnSeries.coeff_single_mul_add, one_mul]
  change (inc _).coeff (↑(0:Nat)) = _
  rw [HahnSeries.ofPowerSeries_apply_coeff, PowerSeries.coeff_zero_eq_constantCoeff_apply,
    map_mul, constP, PowerSeries.constantCoeff_invOfUnit]
  simp [u, div_eq_mul_inv]
end
end GogMagog.Residue
