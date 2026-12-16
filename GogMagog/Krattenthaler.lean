import GogMagog.GogMixed10Physical
import GogMagog.TW10FirstPartner
import GogMagog.GogResidue10Statement

/-! The two unaveraged physical moments agree after summing over the
reflections. All positive widths above one use the same comparison. -/
namespace GogMagog

open CenterComparison ConcreteKernels ConcreteWeight ExactMovingPole RationalTowerResidue
  TowerReduction

/-- Every oriented center of the Gog density gives the original physical
moment. Integrate the first partner pole and transport to each coordinate. -/
private theorem gog_center (m n h a b : ℕ) (hb : b ≤ h) (ε : Projection.Mask (n+2)) :
    signedCenter (n+2) a b (weight m (n+1) h * kernel .gog (n+2)) ε =
      moment (n+2) a b (weight m (n+1) h * kernel .gog (n+2)) := by
  apply GogGeneralCenters.signed_center
  have moving := TW10FirstPartner.moving_of_first m n h a b (fun c => by
    obtain ⟨u, hu⟩ := GogResidue10Primitive.primitive_of_support n m h a b c hb
      (GogMixed10Physical.support n m h a b c)
    exact hu ▸ exact_deriv (coordinate ℚ (n+1)) (0 : Fin (n+1)) u)
  obtain ⟨d⟩ := GogPhysicalPolePresentation.paired_of_local m (n+1) h a b
    (GogSeparatedRegular.extracted ..) (GogInfinityPhysical.local_of_moving _ _ _ _ _ moving)
  exact GogPairedResidues.outer_defect d.support d.stable _ d.numerator d.order
    d.presentation d.localExact

/-- The two boundary-statistic enumerators agree for every physical shape. -/
theorem krattenthaler : KrattenthalerConjecture := by
  apply CenterComparison.conjecture_of_centers
  · intro m w h a b hw _ _
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hw)
    exact TW10Conclusion.gog_R1 m n h a b
  · intro side m w h a b hw _ hb ε
    cases side with
    | magog => exact magog_signed_center m w h a b hb ε
    | gog =>
      obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hw)
      exact gog_center m n h a b hb ε
  · intro w hw
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hw)
    exact GogFacePermutation.folded_of_first_face (n+1) (GogInitialAllWidths.frozen n)

/-- The finite sets of physical arrays with the prescribed statistics s,t
have equal cardinalities, in the original parameters 1 ≤ k ≤ n. -/
theorem gog_magog_card (m n k s t : ℕ) (hk : 1 ≤ k) (hn : k ≤ n) :
    Nat.card (PhysicalCard.Fibre .gog m (k-1) (n-k) s t) =
      Nat.card (PhysicalCard.Fibre .magog m (k-1) (n-k) s t) :=
  GogResidue10Statement.original_card krattenthaler m n k s t hk hn

end GogMagog
