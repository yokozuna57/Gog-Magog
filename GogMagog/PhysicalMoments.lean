import GogMagog.ConcreteKernels
import GogMagog.MagogFiniteCT

/-! Direct comparison between the finite constant term for the Magog paths
and the two Taylor coefficient extractions used by the residue proof. -/
namespace GogMagog.PhysicalMoments
open Polynomial ParameterCoefficient ConcreteWeight TowerReduction
noncomputable section

theorem atCoeff_polynomial {F : Type*} [Field F] (c : F) (a : ℕ) (p : Polynomial F) :
    atCoeff c (a:ℤ) (algebraMap (Polynomial F) (RatFunc F) p) = (taylor c p).coeff a := by
  change ((RatFunc.laurent c (algebraMap (Polynomial F) (RatFunc F) p) : RatFunc F) :
    LaurentSeries F).coeff (a:ℤ) = _
  rw [RatFunc.laurent_algebraMap]
  change (((taylor c p : Polynomial F) : RatFunc F) : LaurentSeries F).coeff (a:ℤ) = _
  rw [← RatFunc.coe_coe, LaurentSeries.coeff_coe_powerSeries, Polynomial.coeff_coe]

private theorem monomial_at_one {F : Type*} [Field F] (c : F) (d a : ℕ) :
    atCoeff (1:F) (a:ℤ) (RatFunc.C c*RatFunc.X^d) = (d.choose a:F)*c := by
  have e : RatFunc.C c*RatFunc.X^d = algebraMap (Polynomial F) (RatFunc F) (monomial d c) := by
    rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, RatFunc.algebraMap_X, RatFunc.algebraMap_C]
  rw [e, atCoeff_polynomial, taylor_coeff, hasseDeriv_monomial]
  simp

private theorem taylor_mono {A : Type*} [CommRing A] (c : A) (d j : ℕ) :
    (taylor 1 (monomial d c)).coeff j = (d.choose j:A)*c := by
  rw [taylor_coeff, hasseDeriv_monomial]
  simp

/-- Agreement of the two extraction orders on every bivariate integer polynomial. -/
theorem extract_eval (f : Polynomial (Polynomial ℤ)) (a b : ℕ) :
    extract 0 a b (MagogFiniteCT.eval (P 0) (Q 0) f) =
      (((taylor (1:ℤ) ((taylor (1:Polynomial ℤ) f).coeff b)).coeff a : ℤ) : ℚ) := by
  induction f using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, coeff_add, Int.cast_add, hp, hq]
  | monomial t c =>
    induction c using Polynomial.induction_on' with
    | add p q hp hq => simp only [map_add, coeff_add, Int.cast_add, hp, hq]
    | monomial s n =>
      have eval : MagogFiniteCT.eval (P 0) (Q 0) (monomial t (monomial s n)) =
          RatFunc.C ((n:RatFunc ℚ)*RatFunc.X^t)*RatFunc.X^s := by
        simp only [MagogFiniteCT.eval, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_monomial,
          P, Q, Int.coe_castRingHom, map_mul, map_pow, map_intCast]
        ring_nf
        rfl
      rw [eval]
      change atCoeff (1:ℚ) (b:ℤ)
        (atCoeff (1:RatFunc ℚ) (a:ℤ) (RatFunc.C _ * RatFunc.X^s)) = _
      rw [monomial_at_one]
      have e : (s.choose a:RatFunc ℚ) * ((n:RatFunc ℚ)*RatFunc.X^t) =
          RatFunc.C ((s.choose a:ℚ)*(n:ℚ))*RatFunc.X^t := by
        simp only [map_mul,map_natCast,map_intCast]
        ring
      have cm : (t.choose b : Polynomial ℤ) * monomial s n = monomial s ((t.choose b:ℤ)*n) := by
        simp only [← nsmul_eq_mul, map_nsmul]
      rw [e,monomial_at_one,taylor_mono, cm, taylor_mono]
      push_cast
      ring

/-- Counting-side input to the rational comparison for k≥2. The marked
parameters are independent indeterminates throughout this finite CT. -/
def finiteMagog (m w h : ℕ) : Marked 0 :=
  Andreief.ct (Marked 0) (w+1)
    (MagogFiniteCT.integrand m w h (P 0) (Q 0)) / ((w+1).factorial : Marked 0)

theorem extract_finiteMagog (m w h a b : ℕ) (hw : 0<w) :
    extract 0 a b (finiteMagog m w h) = (markedCoeff .magog m w h a b : ℚ) := by
  unfold finiteMagog
  rw [MagogFiniteCT.series _ _ _ hw]
  have hn : ((w+1).factorial : Marked 0) ≠ 0 := by
    change ((w+1).factorial : RatFunc (RatFunc ℚ)) ≠ 0
    let inc : ℚ →+* RatFunc (RatFunc ℚ) := RatFunc.C.comp RatFunc.C
    simpa only [map_natCast,map_zero] using inc.injective.ne
      (Nat.cast_ne_zero (R:=ℚ).mpr (Nat.factorial_ne_zero (w+1)))
  rw [mul_div_cancel_left₀ _ hn]
  exact extract_eval _ a b

def finiteMoment (m w h a b : ℕ) : ℚ := extract 0 a b (finiteMagog m w h)

open ConcreteKernels RationalTowerResidue in

end
end GogMagog.PhysicalMoments
