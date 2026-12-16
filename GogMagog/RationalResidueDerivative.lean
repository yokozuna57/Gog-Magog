import GogMagog.LaurentTower
import GogMagog.RationalPrimitive

/-! Differentiation commutes with the actual expansion of a rational function
at every finite center. The proof only needs the Laurent product rule for
polynomial multipliers. There is no splitting or characteristic hypothesis. -/

namespace GogMagog.RationalResidueDerivative
noncomputable section
variable {K : Type*} [Field K]

/-- Expand a rational function in the local coordinate at a finite point. -/
def expand (a : K) : RatFunc K →+* LaurentSeries K :=
  (RatFunc.coeAlgHom K).toRingHom.comp (RatFunc.laurent a).toRingHom

private theorem deriv_coeff (s : LaurentSeries K) (k : ℤ) :
    (LaurentSeries.derivative K s).coeff k = ((k : K) + 1) * s.coeff (k+1) := by
  simp [LaurentSeries.derivative, Ring.choose_one_right, zsmul_eq_mul]

private theorem single_one_coeff (s : LaurentSeries K) (k : ℤ) :
    (HahnSeries.single 1 (1 : K) * s).coeff k = s.coeff (k-1) := by
  have h := HahnSeries.coeff_single_mul_add (r := (1 : K)) (x := s) (a := k-1) (b := 1)
  simpa using h

private theorem deriv_x_mul (s : LaurentSeries K) :
    LaurentSeries.derivative K (HahnSeries.single 1 1 * s) =
      s + HahnSeries.single 1 1 * LaurentSeries.derivative K s := by
  ext k
  rw [HahnSeries.coeff_add, deriv_coeff, single_one_coeff, single_one_coeff, deriv_coeff]
  simp
  ring

private theorem deriv_one : LaurentSeries.derivative K (1 : LaurentSeries K) = 0 := by
  change LaurentSeries.hasseDeriv K 1 (HahnSeries.single 0 1) = 0
  rw [LaurentSeries.hasseDeriv_single, Ring.choose_one_right, zero_smul, map_zero]

/-- A product rule for multiplication by the expansion of a rational function.
Its second rational argument is uniquely determined by the first. -/
private def ProductRule (a : K) (f df : RatFunc K) : Prop :=
  ∀ s : LaurentSeries K, LaurentSeries.derivative K (expand a f * s) =
    expand a df * s + expand a f * LaurentSeries.derivative K s

variable (a : K)

private theorem rule_const (c : K) : ProductRule a (RatFunc.C c) 0 := by
  intro s
  have hc : expand a (RatFunc.C c) = HahnSeries.single 0 c := by
    change ((RatFunc.laurent a (RatFunc.C c) : RatFunc K) : LaurentSeries K) = _
    rw [RatFunc.laurent_C, RatFunc.coe_C, HahnSeries.C_apply]
  rw [map_zero, zero_mul, zero_add, hc]
  simp [HahnSeries.single_zero_mul_eq_smul]

private theorem rule_x : ProductRule a RatFunc.X 1 := by
  intro s
  have hx : expand a RatFunc.X = HahnSeries.single 1 1 + HahnSeries.single 0 a := by
    change ((RatFunc.laurent a RatFunc.X : RatFunc K) : LaurentSeries K) = _
    rw [RatFunc.laurent_X, RatFunc.coe_add, RatFunc.coe_X, RatFunc.coe_C, HahnSeries.C_apply]
  rw [hx, (expand a).map_one, one_mul, add_mul, add_mul, map_add, deriv_x_mul]
  simp [HahnSeries.single_zero_mul_eq_smul, add_assoc]

private theorem rule_add {f g df dg : RatFunc K}
    (hf : ProductRule a f df) (hg : ProductRule a g dg) : ProductRule a (f+g) (df+dg) := by
  intro s
  simp only [map_add, add_mul]
  rw [hf, hg]
  ring

private theorem rule_mul {f g df dg : RatFunc K}
    (hf : ProductRule a f df) (hg : ProductRule a g dg) : ProductRule a (f*g) (f*dg+g*df) := by
  intro s
  rw [(expand a).map_mul, mul_assoc, hf, hg]
  simp only [map_add, map_mul]
  ring

private theorem rule_inv {f df : RatFunc K} (hf : ProductRule a f df) (h : f ≠ 0) :
    ProductRule a f⁻¹ (-f⁻¹^2*df) := by
  intro s
  have hn : expand a f ≠ 0 := (map_ne_zero _).2 h
  have hprod := hf (expand a f⁻¹ * s)
  rw [map_inv₀, ← mul_assoc, mul_inv_cancel₀ hn, one_mul] at hprod
  simp only [map_inv₀, map_mul, map_neg, map_pow]
  field_simp [hn] at hprod ⊢
  linear_combination -(expand a f) * hprod

private abbrev poly (p : Polynomial K) := algebraMap _ (RatFunc K) p

private theorem rule_poly (p : Polynomial K) :
    ProductRule a (poly p) (poly p.derivative) := by
  induction p using Polynomial.induction_on with
  | C c => simpa [poly] using rule_const a c
  | add p q hp hq => simpa [poly] using rule_add a hp hq
  | monomial n c h =>
    rw [pow_succ, ← mul_assoc, Polynomial.derivative_mul]
    convert rule_mul a h (rule_x a) using 1 <;>
      simp only [poly, map_mul, RatFunc.algebraMap_X, Polynomial.derivative_X, map_add, map_one, mul_one]
    ring

/-- The usual quotient-rule derivative, evaluated on the canonical numerator
and denominator. The formula is independent of the center of expansion. -/
def rationalDerivative (f : RatFunc K) : RatFunc K :=
  let p := poly f.num
  let q := poly f.denom
  p * (-q⁻¹^2 * poly f.denom.derivative) + q⁻¹ * poly f.num.derivative

private theorem rule_derivative (f : RatFunc K) : ProductRule a f (rationalDerivative f) := by
  have hn : poly f.denom ≠ 0 := RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero f)
  have h := rule_mul a (rule_poly a f.num) (rule_inv a (rule_poly a f.denom) hn)
  have eq : poly f.num * (poly f.denom)⁻¹ = f := by
    rw [← div_eq_mul_inv]; exact RatFunc.num_div_denom f
  rwa [eq] at h

private theorem rule_unique {f d e : RatFunc K} (hd : ProductRule a f d)
    (he : ProductRule a f e) : d = e := by
  have h := (hd 1).symm.trans (he 1)
  simp only [deriv_one, mul_zero, add_zero, mul_one] at h
  exact (expand a).injective h

/-- The normalized coordinate derivation d/dX on the rational function field. -/
def derivation (K : Type*) [Field K] : Derivation K (RatFunc K) (RatFunc K) where
  toFun := rationalDerivative
  map_add' f g := rule_unique 0 (rule_derivative 0 _)
    (rule_add 0 (rule_derivative 0 f) (rule_derivative 0 g))
  map_smul' c f := by
    rw [RingHom.id_apply, RatFunc.smul_eq_C_mul, RatFunc.smul_eq_C_mul]
    apply rule_unique 0 (rule_derivative 0 _)
    simpa using rule_mul 0 (rule_const 0 c) (rule_derivative 0 f)
  map_one_eq_zero' := by
    apply rule_unique 0 (rule_derivative 0 _)
    simpa using (rule_const (0:K) 1)
  leibniz' f g := by
    simp only [smul_eq_mul]
    exact rule_unique 0 (rule_derivative 0 _) (rule_mul 0 (rule_derivative 0 f) (rule_derivative 0 g))

theorem derivation_X : derivation K RatFunc.X = 1 :=
  rule_unique 0 (rule_derivative 0 _) (rule_x 0)

private theorem derivation_unique_on (D : Derivation K (RatFunc K) (RatFunc K))
    (hX : D RatFunc.X = 1) (f : RatFunc K) : D f = derivation K f := by
  have hp (p : Polynomial K) : D (poly p) = derivation K (poly p) := by
    induction p using Polynomial.induction_on with
    | C c => exact (D.map_algebraMap c).trans ((derivation K).map_algebraMap c).symm
    | add p q hp hq => simp only [poly, map_add] at *; rw [hp, hq]
    | monomial n c h =>
      rw [pow_succ, ← mul_assoc]
      change D ((algebraMap _ _) (_ * _)) = derivation K ((algebraMap _ _) (_ * _))
      rw [map_mul (algebraMap _ _), D.leibniz, (derivation K).leibniz, RatFunc.algebraMap_X,
        hX, derivation_X]
      change _ + _ • D (poly _) = _ + _ • derivation K (poly _)
      rw [h]
  induction f using RatFunc.induction_on with
  | f p q _ =>
    rw [D.leibniz_div, (derivation K).leibniz_div, hp, hp]

/-- Laurent expansion intertwines the normalized rational derivation with
the formal series derivative, with any finite center and any denominator. -/
theorem expand_derivative (D : Derivation K (RatFunc K) (RatFunc K))
    (a : K) (hX : D RatFunc.X = 1) (f : RatFunc K) :
    expand a (D f) = LaurentSeries.derivative K (expand a f) := by
  rw [derivation_unique_on D hX]
  exact (by simpa only [mul_one, deriv_one, mul_zero, add_zero] using (rule_derivative a f 1).symm)

/-- A rational derivative has residue zero at every finite point. -/
theorem residue_derivative (D : Derivation K (RatFunc K) (RatFunc K))
    (a : K) (hX : D RatFunc.X = 1) (f : RatFunc K) :
    Residue.atPoint a (D f) = 0 := by
  change (expand a (D f)).coeff (-1) = 0
  rw [expand_derivative D a hX]
  exact LaurentTower.res_derivative K _

end
end GogMagog.RationalResidueDerivative
