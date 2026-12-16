import GogMagog.GogGeneralSymmetry
import GogMagog.GogPairedResidues
import GogMagog.GogEndpointChart
import GogMagog.GogCollisionExchange
import GogMagog.GogPathJet
import GogMagog.MagogCertifiedCenters
import GogMagog.GogRecenterMarks
import GogMagog.GogInversionResidue
import Mathlib.Data.List.Range
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Tactic.NormNum
import GogMagog.GogFacePermutation

/-! Reduction of all signed spectral centers to a single outer-coordinate
exactness criterion in each positive rank. -/
namespace GogMagog.GogGeneralCenters
open Finset ConcreteWeight ConcreteKernels CenterComparison TowerReduction GogSpectralSwap
  RationalTowerResidue TowerReflection Projection ExactMovingPole
open private project_word indices from GogMagog.TowerReduction
noncomputable section
variable {K : Type} [Field K] {k : ℕ}

/-- A coordinate relabeling transports the rational primitives by the same
permutation as the differential directions. -/
theorem exact_permute (π : Equiv.Perm (Fin k)) {f : (tower K k).carrier}
    (hf : Exact (coordinate K k) f) : Exact (coordinate K k) (perm π f) := by
  obtain ⟨u,hu⟩:=hf
  refine ⟨fun j => perm π (u (π.symm j)),?_⟩
  rw [←hu,map_sum]
  calc
    _ = ∑ i, coordinate K k (π i) (perm π (u (π.symm (π i)))) :=
      (Equiv.sum_comp π (fun j => coordinate K k j (perm π (u (π.symm j))))).symm
    _ = _ := by simp only [Equiv.symm_apply_apply,GogSpectralSwap.chain]

/-- For a symmetric rational function, the exactness of one defect suffices
for every coordinate, with no restriction on the number of coordinates. -/
theorem all_defects (j : Fin k) {f : (tower K k).carrier}
    (symm : ∀ π : Equiv.Perm (Fin k),perm π f=f)
    (one : Exact (coordinate K k) (f-reflect K k j f)) :
    ∀ i, Exact (coordinate K k) (f-reflect K k i f) := by
  intro i
  have hi := exact_permute (Equiv.swap j i) one
  rwa [map_sub,GogSpectralSwap.conjugate,symm,Equiv.swap_apply_left] at hi

/-- Each signed center of the original two-mark Gog density equals the
physical moment as soon as the outer defect has a rational primitive tuple. -/
theorem signed_center (m w h a b : ℕ)
    (one : let G:=weight m w h*kernel .gog (w+1)
           let W:=extract (w+1) a b G
           Exact (coordinate ℚ (w+1)) (W-reflect ℚ (w+1) 0 W))
    (ε : Mask (w+1)) :
    let G:=weight m w h*kernel .gog (w+1)
    signedCenter (w+1) a b G ε=moment (w+1) a b G := by
  intro G
  have both := all_defects (K:=ℚ) (k:=w+1) 0 (GogGeneralSymmetry.extracted m w h a b) one
  rw [←mask_residue]
  simp only [moment,AddMonoidHom.comp_apply,maskAction,project_word _ (extract_reflect (w+1) a b)]
  exact (TowerReflection.residue_word ℚ (w+1) (fun _ => 0) (extract (w+1) a b G) both (indices ε)).symm

/-- A local presentation for the closed-under-reflection set of poles.
The sum of the paired residues may use every lower-rank direction. -/
structure PairedData (n : ℕ) (W : RatFunc (tower K n).carrier) where
  support : Finset (tower K n).carrier
  stable : ∀ t∈support,1-t∈support
  numerator : Polynomial (tower K n).carrier
  order : (tower K n).carrier → ℕ
  presentation : W=algebraMap (Polynomial (tower K n).carrier) _ numerator /
    ∏ t∈support,(RatFunc.X-RatFunc.C t)^order t
  localExact : ∀ t∈support, Exact (coordinate K n)
    (Residue.atPoint t W + Residue.atPoint (1-t) W)

end
end GogMagog.GogGeneralCenters
