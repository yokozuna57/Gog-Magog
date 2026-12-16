import GogMagog.GogTwoMovingPoles

/-! First Laurent residues of the complete rank-two density on its three
mixed divisors, with the marked parameters independent of both coordinates. -/
namespace GogMagog.GogTwoMovingPoles
open Polynomial GogTwoOrbitZeros Reflection

open private slope remaining from GogMagog.GogTwoMovingPoles
noncomputable section
variable {K L : Type*} [Field K] [Field L]

private theorem variable_not_constant (a : K) : (RatFunc.X:RatFunc K)≠RatFunc.C a := by
  have e:= (IsFractionRing.injective K[X] (RatFunc K)).ne (Polynomial.X_sub_C_ne_zero a)
  intro z;apply e;simp [z]

end
end GogMagog.GogTwoMovingPoles
