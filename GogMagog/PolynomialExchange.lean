import GogMagog.MarkedOrder

/-! Exchange the independent Taylor variables of a bivariate polynomial. -/
namespace GogMagog.PhysicalMoments
open MarkedOrder ParameterCoefficient ConcreteWeight TowerReduction
noncomputable section

private theorem polynomial_sep {F : Type*} [Field F] (f : Polynomial (Polynomial ℤ)) :
    let X := (RatFunc.X : RatFunc F)
    Separated (MagogFiniteCT.eval (outer X) (inner X) f) (MagogFiniteCT.eval (inner X) (outer X) f) := by
  intro X
  induction f using Polynomial.induction_on' with
  | add f g ih1 ih2 => simpa only [map_add] using ih1.add ih2
  | monomial t c =>
    induction c using Polynomial.induction_on' with
    | add c d ih1 ih2 => simpa only [map_add] using ih1.add ih2
    | monomial s n =>
      have h := Separated.product ((n:RatFunc F)*X^s) (X^t)
      simp only [MagogFiniteCT.eval,Polynomial.coe_eval₂RingHom,Polynomial.eval₂_monomial,
        Int.coe_castRingHom,map_mul,map_pow,map_intCast] at h ⊢
      convert h using 1
      ring

theorem eval_swap (f : Polynomial (Polynomial ℤ)) (a b : ℕ) :
    atCoeff (1:ℚ) (a:ℤ) (atCoeff (1:RatFunc ℚ) (b:ℤ)
      (MagogFiniteCT.eval (RatFunc.C (RatFunc.X:RatFunc ℚ)) RatFunc.X f)) =
      extract 0 a b (MagogFiniteCT.eval (P 0) (Q 0) f) := by
  have h := (polynomial_sep (F:=ℚ) f).exchange (a:ℤ) (b:ℤ)
  simp only [outer,inner,TowerReflection.lift_X] at h
  exact h.symm
end
end GogMagog.PhysicalMoments
