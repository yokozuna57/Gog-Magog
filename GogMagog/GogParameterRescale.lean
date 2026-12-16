import GogMagog.ParameterCoefficient
import GogMagog.SimplePole

/-! Taylor coefficients of a regular rational function under the parameter
substitution Q=1+eD. The result is valid over arbitrary coefficient fields,
including the field of rational functions of the endpoint coordinate. -/
namespace GogMagog.GogParameterRescale
open Polynomial ParameterCoefficient RationalResidueDerivative
noncomputable section
variable {K : Type*} [Field K]

theorem polynomial_expansion (c : K) (p : K[X]) :
    expand c (algebraMap K[X] (RatFunc K) p) =
      ((taylor c p : PowerSeries K) : LaurentSeries K) := by
  change ((RatFunc.laurent c _ : RatFunc K) : LaurentSeries K) = _
  rw [RatFunc.laurent_algebraMap]
  exact (RatFunc.coe_coe (taylor c p)).symm

/-- The ordinary Taylor series S satisfies S·q(c+D)=p(c+D). -/
theorem fraction_series (c : K) (p q : K[X]) (hq : q.eval c ≠ 0) :
    ∃ s : PowerSeries K,
      expand c (algebraMap K[X] (RatFunc K) p / algebraMap K[X] (RatFunc K) q) =
        (s : LaurentSeries K) ∧
      s*(taylor c q : PowerSeries K)=(taylor c p : PowerSeries K) := by
  let Q : PowerSeries K := taylor c q
  let P : PowerSeries K := taylor c p
  let u := Units.mk0 (q.eval c) hq
  have h0 : PowerSeries.constantCoeff K Q = u := by
    rw [←PowerSeries.coeff_zero_eq_constantCoeff_apply, Polynomial.coeff_coe,
      taylor_coeff_zero]
    rfl
  have hinv := PowerSeries.invOfUnit_mul Q u h0
  refine ⟨P*Q.invOfUnit u,?_,?_⟩
  · rw [map_div₀,polynomial_expansion,polynomial_expansion,div_eq_mul_inv,PowerSeries.coe_mul]
    congr 1
    symm
    apply eq_inv_of_mul_eq_one_left
    change HahnSeries.ofPowerSeries ℤ K (Q.invOfUnit u) * HahnSeries.ofPowerSeries ℤ K Q = 1
    rw [←map_mul,hinv,map_one]
  · change P*Q.invOfUnit u*Q=P
    rw [mul_assoc,hinv,mul_one]

private theorem scale_C (e a : K) :
    PowerSeries.rescale e (PowerSeries.C K a)=PowerSeries.C K a := by
  ext n
  by_cases h : n=0 <;> simp [PowerSeries.coeff_C,h]

private theorem scale_taylor (e : K) (p : K[X]) :
    PowerSeries.rescale e (taylor 1 p : PowerSeries K) =
      ((p.comp (1+C e*X) : K[X]) : PowerSeries K) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [add_comp,hp,hq]
  | monomial n a =>
    simp only [taylor_monomial,monomial_comp,Polynomial.coe_mul,Polynomial.coe_pow,
      Polynomial.coe_add,Polynomial.coe_C,Polynomial.coe_X,Polynomial.coe_one,map_add,
      map_mul,map_pow,scale_C,PowerSeries.rescale_X,map_one]
    ring

/-- Coefficients for the affine parameter change. -/
theorem coeff_rescale (e : K) (p q : K[X]) (hq : q.eval 1 ≠ 0) (b : ℕ) :
    atCoeff 0 (b:ℤ)
      (algebraMap K[X] (RatFunc K) (p.comp (1+C e*X)) /
       algebraMap K[X] (RatFunc K) (q.comp (1+C e*X))) =
      e^b*atCoeff 1 (b:ℤ)
        (algebraMap K[X] (RatFunc K) p / algebraMap K[X] (RatFunc K) q) := by
  obtain ⟨s,hs,eq⟩ := fraction_series 1 p q hq
  let z : K[X] := 1+C e*X
  have hqz : (q.comp z).eval 0 ≠ 0 := by simpa [eval_comp,z] using hq
  obtain ⟨s',hs',eq'⟩ := fraction_series 0 (p.comp z) (q.comp z) hqz
  rw [taylor_zero,taylor_zero] at eq'
  have product := congrArg (PowerSeries.rescale e) eq
  simp only [map_mul,scale_taylor] at product
  have nz : (↑(q.comp z) : PowerSeries K) ≠ 0 := by
    intro eq0
    have H := congrArg (PowerSeries.coeff K 0) eq0
    simp only [Polynomial.coeff_coe,map_zero,Polynomial.coeff_zero_eq_eval_zero] at H
    exact hqz H
  have hseries : s'=PowerSeries.rescale e s :=
    mul_right_cancel₀ nz (eq'.trans product.symm)
  change (expand (0:K) _).coeff (b:ℤ)=e^b*(expand (1:K) _).coeff (b:ℤ)
  rw [hs',hs,hseries,LaurentSeries.coeff_coe_powerSeries,
    LaurentSeries.coeff_coe_powerSeries,PowerSeries.coeff_rescale]

/-- Undo the normalization D=(Q−1)/e. The coefficient on the original
Q scale equals the coefficient on D divided by exactly e^b. -/
theorem undo_rescale (e : K) (he : e≠0) (p q : K[X]) (hq : q.eval 0≠0) (b : ℕ) :
    atCoeff 1 (b:ℤ)
      (algebraMap K[X] (RatFunc K) (p.comp ((X-1)*C e⁻¹)) /
       algebraMap K[X] (RatFunc K) (q.comp ((X-1)*C e⁻¹))) =
        (e⁻¹)^b*atCoeff 0 (b:ℤ)
          (algebraMap K[X] (RatFunc K) p / algebraMap K[X] (RatFunc K) q) := by
  let z : K[X] := (X-1)*C e⁻¹
  have comp : z.comp (1+C e*X)=X := by
    simp only [z,mul_comp,sub_comp,X_comp,one_comp,C_comp,add_sub_cancel_left]
    rw [mul_right_comm,←map_mul,mul_inv_cancel₀ he,map_one,one_mul]
  have hn : (q.comp z).eval 1≠0 := by simpa [z,eval_comp] using hq
  have H := coeff_rescale e (p.comp z) (q.comp z) hn b
  rw [comp_assoc,comp_assoc,comp,comp_X,comp_X] at H
  rw [H,←mul_assoc,←mul_pow,inv_mul_cancel₀ he,one_pow,one_mul]

end
end GogMagog.GogParameterRescale
