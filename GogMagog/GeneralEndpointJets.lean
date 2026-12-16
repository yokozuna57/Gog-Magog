import GogMagog.GeneralEndpointPolynomial

/-! Uniform unscaled double-jet order for the polynomial fraction on the
moving-edge chart. -/
namespace GogMagog.GeneralEndpointPolynomial
open Polynomial Finset GeneralMovingEndpoint GogTwoMovingPoles GeneralEndpointScalars
open GogUnscaleRegular GogPoleInterchange ParameterCoefficient
noncomputable section
variable {K : Type*} [Field K] [CharZero K]

private def origin : Chart K →+* K := (evalRingHom (0:K)).comp
  ((evalRingHom (0:K[X])).comp (evalRingHom (0:K[X][X])))

theorem denom_regular (c : Curve) (n m h : ℕ) (z : ℕ → K)
    (nz : ∀ i<n, z i≠0) (ns : ∀ i<n, 1-z i≠0)
    (nn : ∀ i : Fin n, ∀ j ∈ Ioi i, cross (z i) (z j)≠0) :
    (((denom c n m h z).coeff 0).coeff 0).eval 0≠0 := by
  let φ := MvPowerSeries.constantCoeff (Fin 3) K
  have h0 := (unit_origin c n m h z nz ns nn).map φ
  rw [chartDen_map (R:=MvPowerSeries (Fin 3) K) (S:=K) φ] at h0
  simp only [φ,map_add,map_one,MvPowerSeries.constantCoeff_X,add_zero,
    Function.comp_def,MvPowerSeries.constantCoeff_C] at h0
  rw [coeff_zero_eq_eval_zero,coeff_zero_eq_eval_zero]
  change origin (denom c n m h z)≠0
  have val := (evaluate (S:=K) origin c n m h z).2
  rw [val]
  simpa [origin,mkP,ep,mkD,base] using h0.ne_zero

/-- For every η order a and δ order b≤h the unscaled coefficient has a
numerator divisible by ε^(h−b) and a denominator nonzero at ε=0. -/
theorem chart_jet (c : Curve) (n m h a b : ℕ) (z : ℕ → K) (hb : b≤h)
    (nz : ∀ i<n, z i≠0) (ns : ∀ i<n, 1-z i≠0)
    (nn : ∀ i : Fin n, ∀ j ∈ Ioi i, cross (z i) (z j)≠0) :
    let N := numer c n m z
    let D := denom c n m h z
    ∃ (r d : K[X]), d.eval 0≠0 ∧
      atCoeff (1:RatFunc K) (b:ℤ) (atCoeff (0:RatFunc (RatFunc K)) (a:ℤ)
        (RatFunc.C (RatFunc.C ((RatFunc.X:RatFunc K)^h)) * (marked shift N / marked shift D))) =
        algebraMap K[X] (RatFunc K) (X^(h-b)*r) / algebraMap K[X] (RatFunc K) d := by
  intro N D
  have hd := denom_regular c n m h z nz ns nn
  obtain ⟨r,l,H⟩ := endpoint_fraction N D h a b hb hd
  exact ⟨r,((D.coeff 0).coeff 0)^l,by rw [eval_pow]; exact pow_ne_zero l hd,H⟩

end
end GogMagog.GeneralEndpointPolynomial
