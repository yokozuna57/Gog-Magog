import GogMagog.MagogRationalRows

/-! A Laurent series with a bounded principal part acts on every ordinary
test series by a finite Fourier coefficient pairing. -/
namespace GogMagog.LaurentPair
open Finset
open private expand_Z from GogMagog.MagogRationalRows
noncomputable section
variable {F : Type*} [Field F]

theorem translate (f : LaurentSeries F) (j k : ℤ) :
    (HahnSeries.single j 1 * f).coeff k = f.coeff (k-j) := by
  conv_lhs =>
    rw [show k = (k-j)+j by omega,HahnSeries.coeff_single_mul_add,one_mul]

theorem finite (B : ℕ) (f : LaurentSeries F)
    (hz : ∀ d : ℕ, B≤d → f.coeff (-(d:ℤ))=0) (s : PowerSeries F) :
    (f*(s:LaurentSeries F)).coeff 0 =
    ∑ d ∈ range B, f.coeff (-(d:ℤ)) * PowerSeries.coeff F d s := by
  let g := PowerSeries.mk (fun i => f.coeff ((i:ℤ)-B))
  have eg : HahnSeries.single (B:ℤ) 1 * f = (g:LaurentSeries F) := by
    ext k
    rw [translate]
    cases k with
    | ofNat k => simp [g,LaurentSeries.coeff_coe_powerSeries]
    | negSucc k =>
      rw [PowerSeries.coeff_coe,if_pos (Int.negSucc_lt_zero _)]
      exact (show Int.negSucc k - (B:ℤ) = -((k+1+B:ℕ):ℤ) by omega) ▸ hz _ (by omega)
  have et := translate (f*(s:LaurentSeries F)) (B:ℤ) B
  rw [sub_self,←mul_assoc,eg,←PowerSeries.coe_mul,LaurentSeries.coeff_coe_powerSeries] at et
  rw [←et,mul_comm g s,PowerSeries.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => PowerSeries.coeff F i s * PowerSeries.coeff F j g)]
  have hterm (i : ℕ) (hi : i∈range (B+1)) : PowerSeries.coeff F (B-i) g =
      f.coeff (-(i:ℤ)) := by
    have := mem_range.mp hi
    simp only [g,PowerSeries.coeff_mk]
    congr 1; omega
  rw [sum_congr rfl (fun i hi => (congrArg (fun a => PowerSeries.coeff F i s*a) (hterm i hi)).trans (mul_comm _ _)),
    sum_range_succ, hz B le_rfl,zero_mul,add_zero]

/-- In the sign convention for the explicit rational row, its -d Laurent
coefficient is exactly its d-th CT moment. -/
theorem moment (f : RatFunc F) (d : ℕ) :
    ParameterCoefficient.atCoeff 0 0 (f*RatFunc.X^d) =
      (RationalResidueDerivative.expand 0 f).coeff (-(d:ℤ)) := by
  change (RationalResidueDerivative.expand 0 (f*RatFunc.X^d)).coeff 0 = _
  rw [mul_comm,map_mul,map_pow,expand_Z,← RatFunc.single_one_eq_pow,translate,zero_sub]

end
end GogMagog.LaurentPair
