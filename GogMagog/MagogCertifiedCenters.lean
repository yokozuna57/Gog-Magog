import GogMagog.MagogCenterAssembly
import GogMagog.MagogAssignmentCenters

/-! The signed residue of the full original marked Magog integrand is unchanged
at every mixed choice of centers in the required range. -/
namespace GogMagog
open Finset CenterComparison TowerReduction Projection ConcreteWeight ConcreteKernels
  RationalTowerResidue
noncomputable section

theorem magog_signed_center (m w h a b : ℕ) (hb : b≤h) (ε : Mask (w+1)) :
    signedCenter (w+1) a b (weight m w h * kernel .magog (w+1)) ε =
      moment (w+1) a b (weight m w h * kernel .magog (w+1)) := by
  apply MagogCollision.center_of_assignments
  intro d σ
  exact MagogMatchingResidue.assignment_centers m w h b hb d σ ε

end
end GogMagog
