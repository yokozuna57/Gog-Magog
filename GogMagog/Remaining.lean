import GogMagog.MagogAllOrders

/-! The Magog representation hypothesis of the global comparison is discharged
from the actual physical polynomial, at every shape k≥2 and all Taylor degrees. -/
namespace GogMagog
open ConcreteWeight ConcreteKernels TowerReduction RationalTowerResidue

/-- Equation (R1) for the two genuinely marked Magog statistics. The spectral
residues are taken after the Taylor coefficients in P−1 and Q−1. -/
theorem magog_residue_formula (m w h a b : ℕ) (hw : 0<w) :
    moment (w+1) a b (weight m w h * kernel .magog (w+1)) =
      residueScale w * (markedCoeff .magog m w h a b : ℚ) := by
  have e := MagogAllOrders.magog m w h a b hw
  rw [magog_density,PhysicalMoments.finiteMoment,PhysicalMoments.extract_finiteMagog _ _ _ _ _ hw] at e
  let f := moment (w+1) a b
  let u := weight m w h * kernel .magog (w+1)
  have sign (d : ℕ) : f ((-1:Marked (w+1))^d*u) = (-1:ℚ)^d * f u := by
    induction d with
    | zero => simp
    | succ d ih => simpa only [pow_succ,mul_neg_one,neg_mul,map_neg] using congrArg Neg.neg ih
  rw [sign, Nat.choose_two_right,Nat.add_sub_cancel,Nat.mul_comm (w+1) w] at e
  let c := (-1:ℚ)^(w*(w+1)/2)
  have sq : c*c=1 := by dsimp [c]; rw [← mul_pow];simp
  have e' := congrArg (c*·) e
  change c*(c*_) = c*(_*_) at e'
  rwa [←mul_assoc,sq,one_mul,←mul_assoc] at e'

end GogMagog
