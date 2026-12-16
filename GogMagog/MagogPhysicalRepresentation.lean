import GogMagog.MagogQCount
import GogMagog.MagogRowOrder
import GogMagog.PolynomialExchange

/-! Unconditional Magog-side comparison for both independent marked
statistics in the exact spectral tower used by the residue reduction. -/
namespace GogMagog.MagogPhysicalRepresentation
open RationalTowerResidue ParameterCoefficient MagogFloorJet
noncomputable section

private theorem same_row {F : Type*} [Field F] (m w h b : ℕ) (i : Fin (w+1)) (p x : F) :
    MagogQRows.row m w h b i p x = WallMomentExchange.row m w h b i p x :=
  (WallMomentExchange.row_eq m w h b i p x).symm

/-- The physical Magog polynomial satisfies the full closed spectral moment
identity, including the highest floor degree h+1. -/
theorem closed_full (m w h a b : ℕ) (hw : 0<w) (hb : b<h+2) :
    Andreief.ct ℚ (w+1)
      (LittlewoodSeries.product (variableAt ℚ (w+1)) * MagogSpectralCT.rowMoment m w h a b) =
      ((w+1).factorial:ℚ)*PhysicalMoments.finiteMoment m w h a b := by
  let B := m+2*w+h+(h+2)
  let r := fun i : Fin (w+1) => MagogQRows.row m w h b i
    (RatFunc.X : RatFunc (RatFunc ℚ)) (RatFunc.C RatFunc.X)
  let s := MagogQCount.one m w h b (RatFunc.X:RatFunc ℚ)
  have hr (i) : MarkedAndreief.regular 1 (r i) := by
    intro l hl
    dsimp only [r]
    rw [same_row]
    exact WallMomentExchange.row_regular m w h b i l hl
  have hs (i d) : MarkedAndreief.regular 1 (s i d) := by
    intro l hl
    dsimp only [s,MagogQCount.one]
    rw [same_row]
    exact WallMomentExchange.row_moment_regular m w h b d i l hl
  have hrow (i j d) (_ : j≤a) : atCoeff 1 (j:ℤ) (s i d) =
      atCoeff 0 0 (atCoeff 1 (j:ℤ) (r i) * RatFunc.X^d) := by
    dsimp only [r,s,MagogQCount.one]
    simp only [same_row]
    exact WallMomentExchange.row_exchange m w h b d i (j:ℤ)
  letI : CharZero (RatFunc ℚ) :=
    (RingHom.charZero_iff (RatFunc.C : ℚ →+* RatFunc ℚ).injective).1 inferInstance
  rw [MagogQRows.rowMoment m w h a b hb]
  have swapOrder := MarkedAndreief.exchange B (w+1) a r s hr hs
    (fun i d hd => MagogQCount.tail m w h b hb RatFunc.X i d hd) hrow
  rw [swapOrder,atCoeff_C_mul]
  congr 1
  change atCoeff 1 (a:ℤ) (EndpointCollapse.minors _ _ (MagogQCount.one m w h b _)) = _
  rw [←MagogQCount.eval_Q m w h b hw hb,PhysicalMoments.eval_swap,PhysicalMoments.extract_eval,
    PhysicalMoments.finiteMoment,PhysicalMoments.extract_finiteMagog m w h a b hw]
  rfl

end
end GogMagog.MagogPhysicalRepresentation
