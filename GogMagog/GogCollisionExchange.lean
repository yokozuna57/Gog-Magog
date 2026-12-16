import GogMagog.GogTwoUnmarkedCollision

/-! Exchange of the two coordinates on a width-two moving divisor, with its
Jacobian. The unmarked differential also has zero residue in a chart at
the partner's point at infinity. -/
namespace GogMagog.GogCollisionExchange
open GogTwoMovingPoles Polynomial Reflection

open private variable_not_constant from GogMagog.GogTwoFirstResidue
noncomputable section
variable {K : Type*} [Field K]

def reverse : Curve → Curve
  | .reciprocal => .reciprocal | .second => .third | .third => .second

def jacobian (c : Curve) (y : K) : K := match c with
  | .reciprocal => -(y⁻¹^2)
  | .second => y⁻¹^2
  | .third => (1-y)⁻¹^2

end
end GogMagog.GogCollisionExchange
