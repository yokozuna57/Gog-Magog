import GogMagog.GogActualMarkedCollision
import GogMagog.CenterComparison

/-! Transfer the marked endpoint vanishing to the original partner variable
y. On the third branch the local chart is e=1-y, reversing the residue sign. -/
namespace GogMagog.GogEndpointChart
open GogTwoMovingPoles GogActualMarkedCollision
open ParameterCoefficient TowerReflection Polynomial Reflection
open private outer_X from GogMagog.TowerReflection

noncomputable section
variable {K L : Type*} [Field K] [Field L]

def chart (c : Curve) : RatFunc K →+* RatFunc K := match c with
  | .reciprocal | .second => RingHom.id _
  | .third => outer K

def chartLift (c : Curve) : Triple K →+* Triple K :=
  lift (lift (chart c))

theorem map_point (f : K →+* L) (c : Curve) (y : K) :
    f (c.point y)=c.point (f y) := by cases c <;> simp [Curve.point]

/-- Both marking coefficients commute with the endpoint chart. -/
theorem chart_jets (c : Curve) (W : Triple K) (a b : ℤ) :
    atCoeff (1:RatFunc K) b (atCoeff (0:RatFunc (RatFunc K)) a (chartLift c W)) =
      chart c (atCoeff (1:RatFunc K) b (atCoeff (0:RatFunc (RatFunc K)) a W)) := by
  have hp := atCoeff_lift (lift (chart (K:=K) c)) 0 a W
  rw [map_zero] at hp
  have hq := atCoeff_lift (chart (K:=K) c) 1 b (atCoeff 0 a W)
  rw [map_one] at hq
  exact (congrArg (atCoeff (1:RatFunc K) b) hp).trans hq

end
end GogMagog.GogEndpointChart
