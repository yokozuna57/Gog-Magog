import GogMagog.GogMarkedReflection

/-! Taylor extraction of an arbitrary accumulated left-wall path weight
and the exact marked first-coordinate wave. -/
namespace GogMagog.GogPathJet
open Finset MagogFloorJet ParameterCoefficient RationalResidueDerivative
open private exp_shift monomial_at_one from GogMagog.MagogFloorJet GogMagog.PhysicalMoments
noncomputable section
variable {F : Type*} [Field F]
local notation "X" => (RatFunc.X : RatFunc F)

def resolvent (d : F) : RatFunc F := (1-(X-1)*RatFunc.C d)⁻¹

theorem firstWave (u : F) (hu : u≠0) :
    GogTransition.firstWave X (RatFunc.C u)=RatFunc.C u*resolvent (u⁻¹-1) := by
  have e : 1-X*(1-RatFunc.C u) = RatFunc.C u*(1-(X-1)*RatFunc.C (u⁻¹-1)) := by
    simp only [map_sub,map_one,map_inv₀]
    field_simp [(map_ne_zero RatFunc.C).mpr hu]
    ring
  rw [GogTransition.firstWave,e,div_eq_mul_inv,mul_inv_rev,resolvent]
  generalize (1-(X-1)*RatFunc.C (u⁻¹-1))⁻¹=v
  linear_combination (RatFunc.C u*v)*mul_inv_cancel₀ ((map_ne_zero RatFunc.C).mpr hu)

end
end GogMagog.GogPathJet
