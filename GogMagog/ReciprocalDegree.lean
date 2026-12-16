import GogMagog.GlobalResidue

/-! The residue at infinity is zero for a rational function whose denominator
degree exceeds the numerator degree by at least two. -/
namespace GogMagog.Residue
open Polynomial
noncomputable section
variable {K : Type*} [Field K]
open private reciprocal_coeff reciprocal_polynomial infinity_injective from GogMagog.Residue

theorem order_reciprocalPoly (p : K[X]) (hp : p≠0) :
    (reciprocalPoly p).order= -(p.natDegree:ℤ) := by
  have h0 : reciprocalPoly p≠0 := fun h => hp (infinity_injective (h.trans (map_zero _).symm))
  apply le_antisymm
  · apply HahnSeries.order_le_of_coeff_ne_zero
    rw [reciprocal_coeff,coeff_natDegree];exact leadingCoeff_ne_zero.mpr hp
  · by_contra! lt
    let n:=(-(reciprocalPoly p).order).toNat
    have en : (reciprocalPoly p).order= -(n:ℤ) := by dsimp [n];omega
    have H:=HahnSeries.coeff_order_ne_zero h0
    rw [en,reciprocal_coeff] at H
    exact H (coeff_eq_zero_of_natDegree_lt (by omega))

theorem infinity_of_degree_gap (p q : K[X]) (deg : p.natDegree+2≤q.natDegree) :
    atInfinity (algebraMap K[X] (RatFunc K) p/algebraMap K[X] (RatFunc K) q)=0 := by
  by_cases hp : p=0
  · simp [hp]
  by_cases hq : q=0
  · simp [hq]
  let P:=reciprocalPoly p
  let Q:=reciprocalPoly q
  have p0 : P≠0 := fun h => hp (infinity_injective (h.trans (map_zero _).symm))
  have q0 : Q≠0 := fun h => hq (infinity_injective (h.trans (map_zero _).symm))
  have e:= congrArg HahnSeries.order (div_mul_cancel₀ P q0)
  rw [HahnSeries.order_mul (div_ne_zero p0 q0) q0] at e
  change (P/Q).order+(reciprocalPoly q).order=(reciprocalPoly p).order at e
  rw [order_reciprocalPoly p hp,order_reciprocalPoly q hq] at e
  change -(reciprocal _).coeff 1=0
  rw [map_div₀,reciprocal_polynomial,reciprocal_polynomial]
  exact neg_eq_zero.mpr (HahnSeries.coeff_eq_zero_of_lt_order (by change 1<(P/Q).order;omega))

end
end GogMagog.Residue
