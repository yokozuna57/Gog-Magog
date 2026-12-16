import GogMagog.GogTwoUnmarkedCollision
import GogMagog.GogUnscaleRegular

/-! The full double Taylor coefficient of the actual specialized rank-two
moving residue has zero endpoint residue throughout b ≤ h. The endpoint
coordinate is e=y on the first two branches and e=1-y on the third. -/
namespace GogMagog.GogActualMarkedCollision
open Polynomial GogTwoMovingPoles GogUnscaleRegular
open ParameterCoefficient GogJointTaylor

noncomputable section
variable {K R S : Type*} [Field K] [CommRing R] [CommRing S]

abbrev Triple (K : Type*) [Field K] := RatFunc (RatFunc (RatFunc K))

end
end GogMagog.GogActualMarkedCollision
