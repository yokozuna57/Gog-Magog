import Mathlib.FieldTheory.Laurent
import Mathlib.RingTheory.LaurentSeries
import Mathlib.Tactic.Ring

/-! A residue is the coefficient of X^(-1) in the actual Laurent expansion
at a center, with coefficients in any field (which may itself be a field of
rational functions). This permits successive residues in a fixed order. -/
namespace GogMagog.Residue
noncomputable section
variable {K : Type*} [Field K]
open scoped LaurentSeries PowerSeries

/-- Coefficient of the differential dx at a finite center. -/
def atPoint (a : K) : RatFunc K →+ K where
  toFun f := ((RatFunc.laurent a f : RatFunc K) : LaurentSeries K).coeff (-1)
  map_zero' := by simp
  map_add' f g := by simp [HahnSeries.coeff_add]

/-- A polynomial has zero residue at every finite center. -/
theorem polynomial (a : K) (p : Polynomial K) :
    atPoint a (algebraMap (Polynomial K) (RatFunc K) p) = 0 := by
  change ((RatFunc.laurent a _ : RatFunc K) : LaurentSeries K).coeff (-1) = 0
  rw [RatFunc.laurent_algebraMap]
  change (((Polynomial.taylor a p : RatFunc K) : LaurentSeries K)).coeff (-1) = 0
  rw [← RatFunc.coe_coe, PowerSeries.coeff_coe]
  rfl

private theorem regular_inverse (a : K) (ha : a ≠ 0) :
    ∃ q : PowerSeries K, (q : LaurentSeries K) =
      ((RatFunc.X + RatFunc.C a : RatFunc K) : LaurentSeries K)⁻¹ := by
  let p : PowerSeries K := PowerSeries.X + PowerSeries.C K a
  let u := Units.mk0 a ha
  have hu : PowerSeries.constantCoeff K p = u := by simp [p, u]
  refine ⟨p.invOfUnit u, eq_inv_of_mul_eq_one_left ?_⟩
  have hp : (p : LaurentSeries K) =
      ((RatFunc.X + RatFunc.C a : RatFunc K) : LaurentSeries K) := by
    simp [p, PowerSeries.coe_add, PowerSeries.coe_X, PowerSeries.coe_C]
  rw [← hp]
  change HahnSeries.ofPowerSeries ℤ K _ * HahnSeries.ofPowerSeries ℤ K _ = 1
  rw [← map_mul, PowerSeries.invOfUnit_mul p u hu, map_one]

/-- Rational partial fraction c/(x-b)^j; j=0 is also allowed. -/
def part (b c : K) (j : ℕ) : RatFunc K :=
  RatFunc.C c / (RatFunc.X - RatFunc.C b)^j

private theorem shift_part (a b c : K) (j : ℕ) :
    RatFunc.laurent a (part b c j) =
      RatFunc.C c / (RatFunc.X + RatFunc.C (a-b))^j := by
  simp [part, map_sub, add_sub_assoc]

/-- Off-center partial fractions are regular, independently of pole order. -/
theorem part_away {a b : K} (h : a ≠ b) (c : K) (j : ℕ) :
    atPoint a (part b c j) = 0 := by
  change ((RatFunc.laurent a _ : RatFunc K) : LaurentSeries K).coeff (-1) = 0
  rw [shift_part, RatFunc.coe_div, RatFunc.coe_C, RatFunc.coe_pow, div_eq_mul_inv, ← inv_pow]
  obtain ⟨q, hq⟩ := regular_inverse (a-b) (sub_ne_zero.mpr h)
  rw [← hq, ← PowerSeries.coe_C]
  change (HahnSeries.ofPowerSeries ℤ K _ * HahnSeries.ofPowerSeries ℤ K _ ^ j).coeff (-1) = 0
  rw [← map_pow, ← map_mul]
  exact (PowerSeries.coeff_coe _ (-1)).trans (by rfl)

/-- Only a simple pole contributes to the residue at its center. -/
theorem part_same (a c : K) (j : ℕ) :
    atPoint a (part a c j) = if j = 1 then c else 0 := by
  change ((RatFunc.laurent a _ : RatFunc K) : LaurentSeries K).coeff (-1) = _
  rw [shift_part]
  simp only [sub_self, map_zero, add_zero]
  rw [RatFunc.coe_div, RatFunc.coe_C, RatFunc.coe_pow, RatFunc.coe_X, div_eq_mul_inv,
    ← RatFunc.single_one_eq_pow]
  rw [← RatFunc.single_inv (j : ℤ) (one_ne_zero : (1:K) ≠ 0)]
  simp [HahnSeries.C_apply, HahnSeries.single_mul_single, HahnSeries.coeff_single]
  split <;> split <;> first | rfl | omega

theorem residue_part (a b c : K) (j : ℕ) [DecidableEq K] :
    atPoint a (part b c j) = if a = b ∧ j = 1 then c else 0 := by
  by_cases h : a = b
  · subst b; simp [part_same]
  · simp [h, part_away h]

/-- Substitution x=1/t in a polynomial, inside the Laurent series field in t. -/
def reciprocalPoly : Polynomial K →+* LaurentSeries K :=
  Polynomial.eval₂RingHom (HahnSeries.C : K →+* LaurentSeries K) (HahnSeries.single (-1) 1)

private theorem reciprocal_monomial (n : Nat) (c : K) :
    reciprocalPoly (Polynomial.monomial n c) = HahnSeries.single (-(n:Int)) c := by
  simp [reciprocalPoly, Polynomial.eval₂_monomial, HahnSeries.C_apply,
    HahnSeries.single_pow, HahnSeries.single_mul_single]

private theorem reciprocal_coeff (p : Polynomial K) (n : Nat) :
    (reciprocalPoly p).coeff (-(n:Int)) = p.coeff n := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [map_add, HahnSeries.coeff_add, hp, hq]
  | monomial d c =>
    rw [reciprocal_monomial, HahnSeries.coeff_single, Polynomial.coeff_monomial]
    simp [eq_comm]

private theorem infinity_injective : Function.Injective (reciprocalPoly (K:=K)) := by
  intro p q he
  apply Polynomial.ext
  intro n
  rw [← reciprocal_coeff p n, ← reciprocal_coeff q n, he]

open scoped nonZeroDivisors

/-- The Laurent expansion of a rational function after substituting x=1/t. -/
def reciprocal : RatFunc K →+* LaurentSeries K :=
  RatFunc.liftRingHom reciprocalPoly (fun _ hp =>
    mem_nonZeroDivisors_iff_ne_zero.mpr fun e =>
      nonZeroDivisors.ne_zero hp (infinity_injective (e.trans (map_zero _).symm)))

private theorem reciprocal_polynomial (p : Polynomial K) :
    reciprocal (algebraMap _ (RatFunc K) p) = reciprocalPoly p := by
  have h := RatFunc.liftRingHom_apply_div reciprocalPoly
    (fun _ hp => mem_nonZeroDivisors_iff_ne_zero.mpr fun e =>
      nonZeroDivisors.ne_zero hp (infinity_injective (e.trans (map_zero _).symm))) p 1
  simpa [reciprocal] using h

private theorem reciprocal_X : reciprocal (RatFunc.X : RatFunc K) = HahnSeries.single (-1) 1 := by
  rw [← RatFunc.algebraMap_X, reciprocal_polynomial]
  simp [reciprocalPoly]

private theorem reciprocal_C (c : K) : reciprocal (RatFunc.C c) = HahnSeries.C c := by
  rw [← RatFunc.algebraMap_C, reciprocal_polynomial]
  simp [reciprocalPoly]

/-- Residue of f(x) dx at infinity. The substitution contributes −dt/t². -/
def atInfinity : RatFunc K →+ K where
  toFun f := -(reciprocal f).coeff 1
  map_zero' := by simp
  map_add' f g := by simp [HahnSeries.coeff_add, add_comm]

theorem polynomial_infinity (p : Polynomial K) :
    atInfinity (algebraMap _ (RatFunc K) p) = 0 := by
  change -(reciprocal _).coeff 1 = 0
  rw [reciprocal_polynomial]
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp_all [HahnSeries.coeff_add]
  | monomial d c => rw [reciprocal_monomial, HahnSeries.coeff_single_of_ne (by omega), neg_zero]

set_option maxHeartbeats 800000 in
theorem part_infinity (b c : K) (j : Nat) :
    atInfinity (part b c j) = -(if j = 1 then c else 0) := by
  let D : PowerSeries K := 1 - PowerSeries.C K b * PowerSeries.X
  let q := D.invOfUnit 1
  let inc := HahnSeries.ofPowerSeries ℤ K
  let Y : LaurentSeries K := HahnSeries.single 1 1
  let Z : LaurentSeries K := HahnSeries.single (-1) 1
  have yz : Z * Y = 1 := by simp [Z, Y, HahnSeries.single_mul_single]
  have hd : (Z - HahnSeries.C b) * Y = inc D := by
    rw [sub_mul, yz]
    simp [inc, D, Y]
  have inv : (Z - HahnSeries.C b)⁻¹ = inc (PowerSeries.X * q) := by
    symm
    apply eq_inv_of_mul_eq_one_right
    rw [map_mul]
    rw [show inc PowerSeries.X = Y from HahnSeries.ofPowerSeries_X]
    rw [← mul_assoc, hd, ← map_mul]
    simp [q, PowerSeries.mul_invOfUnit D 1 (by simp [D])]
  change -(reciprocal (part b c j)).coeff 1 = _
  rw [part, map_div₀, map_pow, map_sub, reciprocal_C, reciprocal_X, reciprocal_C,
    div_eq_mul_inv, ← inv_pow, inv]
  rw [← HahnSeries.ofPowerSeries_C (Γ:=ℤ)]
  change -(inc (PowerSeries.C K c) * inc _ ^ j).coeff 1 = _
  rw [← map_pow, ← map_mul]
  change -((HahnSeries.ofPowerSeries ℤ K _).coeff (↑(1:Nat))) = _
  rw [HahnSeries.ofPowerSeries_apply_coeff, mul_pow, mul_comm (PowerSeries.X ^ j),
    ← mul_assoc, PowerSeries.coeff_mul_X_pow']
  cases j with
  | zero => simp [PowerSeries.coeff_C]
  | succ j =>
    cases j with
    | zero => simp [q, PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.constantCoeff_invOfUnit]
    | succ j => simp

end
end GogMagog.Residue
