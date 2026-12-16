import GogMagog.GogJointTaylor
import GogMagog.GogParameterRescale
import GogMagog.MagogFloorJet
import GogMagog.MixedPoleRegular

/-! Endpoint residue of the unscaled double Taylor coefficient. In the
inner rational function field, the original right mark is centered at 1
and the normalized variable is (Q-1)/e. -/
namespace GogMagog.GogUnscaleRegular
open Polynomial ParameterCoefficient GogPoleInterchange GogJointTaylor
open private regular_fraction from GogMagog.MixedPoleRegular
noncomputable section
universe u
variable {K : Type u} [Field K]

/-- Substitute d=(Q-1)/e in a polynomial over endpoint polynomials. -/
def shift : K[X][X] →+* RatFunc (RatFunc K) :=
  eval₂RingHom (RatFunc.C.comp (algebraMap K[X] (RatFunc K)))
    ((RatFunc.X-1)/RatFunc.C (RatFunc.X : RatFunc K))

theorem shift_polynomial (p : K[X][X]) :
    shift p = algebraMap (RatFunc K)[X] (RatFunc (RatFunc K))
      ((p.map (algebraMap K[X] (RatFunc K))).comp ((X-1)*C (RatFunc.X : RatFunc K)⁻¹)) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add,Polynomial.map_add,add_comp,hp,hq]
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial]
    simp [shift,mul_comp,pow_comp,sub_comp,div_eq_mul_inv]

theorem shift_ne (U : K[X][X]) (hu : U.coeff 0 ≠ 0) : shift U ≠ 0 := by
  rw [shift_polynomial]
  apply RatFunc.algebraMap_ne_zero
  intro h
  apply RatFunc.algebraMap_ne_zero hu
  have hh := congrArg (Polynomial.eval (1 : RatFunc K)) h
  simpa only [eval_comp,eval_mul,eval_sub,eval_X,eval_one,sub_self,zero_mul,
    ←coeff_zero_eq_eval_zero,coeff_map,coeff_zero,eval_zero] using hh

/-- The entire unscaled double jet admits a global polynomial fraction.
Its numerator is divisible by e^(h-b), and its only possible finite poles
are at the roots of the denominator on the joint marking center. -/
theorem endpoint_fraction (N D : K[X][X][X]) (h a b : ℕ) (hb : b≤h)
    (regular : ((D.coeff 0).coeff 0).eval 0≠0) :
    ∃ (r : K[X]) (l : ℕ),
      atCoeff (1:RatFunc K) (b:ℤ) (atCoeff (0:RatFunc (RatFunc K)) (a:ℤ)
        (RatFunc.C (RatFunc.C ((RatFunc.X:RatFunc K)^h)) * (marked shift N / marked shift D))) =
      algebraMap K[X] (RatFunc K) (X^(h-b)*r) /
        algebraMap K[X] (RatFunc K) (((D.coeff 0).coeff 0)^l) := by
  let e := (RatFunc.X : RatFunc K)
  let j := algebraMap K[X] (RatFunc K)
  have he : e ≠ 0 := RatFunc.X_ne_zero
  have hd : (D.coeff 0).coeff 0 ≠ 0 := by
    intro z; exact regular (by rw [z,eval_zero])
  obtain ⟨p,k,J⟩ := jet_fraction.{u,u} N D a
  let q := (D.coeff 0)^k
  have first : atCoeff (0:RatFunc (RatFunc K)) (a:ℤ) (marked shift N / marked shift D) =
      shift p / shift q := by simpa only [q,map_pow] using J shift (shift_ne _ hd)
  have q0 : q.coeff 0 = ((D.coeff 0).coeff 0)^k := by
    simp only [q,coeff_zero_eq_eval_zero,eval_pow]
  have hq : j (q.coeff 0) ≠ 0 := by rw [q0,map_pow]; exact pow_ne_zero _ (RatFunc.algebraMap_ne_zero hd)
  have qnz : (q.map j).eval 0 ≠ 0 := by rw [←coeff_zero_eq_eval_zero,coeff_map]; exact hq
  obtain ⟨r,l,T⟩ := jet_fraction.{u,u} p q b
  have second := T j hq
  refine ⟨r,k*l,?_⟩
  rw [MagogFloorJet.atCoeff_C_mul,first,MagogFloorJet.atCoeff_C_mul,shift_polynomial,shift_polynomial]
  rw [GogParameterRescale.undo_rescale e he (p.map j) (q.map j) qnz b]
  change e^h*(e⁻¹^b * atCoeff (0:RatFunc K) (b:ℤ) (marked j p / marked j q)) = _
  rw [second,←mul_assoc,inv_pow,←pow_sub₀ e he hb,←mul_div_assoc]
  simp only [q0,map_mul,map_pow,pow_mul,RatFunc.algebraMap_X,e,j]

end
end GogMagog.GogUnscaleRegular
