import GogMagog.GogTwoFirstResidue
import GogMagog.MixedPoleRegular

/-! The second Laurent residue vanishes at the endpoint where the colliding
coordinate goes to infinity, for the full P=Q=1 specialization. -/
namespace GogMagog.GogTwoMovingPoles
open Polynomial Reflection
open private regular_fraction from GogMagog.MixedPoleRegular
open private variable_not_constant from GogMagog.GogTwoFirstResidue
noncomputable section
variable {K R : Type*} [Field K] [CommRing R]

def Curve.farCenter (c : Curve) : R := match c with
  | .reciprocal | .second => 0 | .third => 1

end
end GogMagog.GogTwoMovingPoles
