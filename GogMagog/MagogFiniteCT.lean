import GogMagog.MagogRationalRows
import GogMagog.WeightedBranches

/-! A finite, rational constant-term expression for the full physical
Magog generating polynomial with both refinements. -/
namespace GogMagog.MagogFiniteCT
open Finset
noncomputable section
variable {K : Type*} [Field K]

/-- The determinant of the explicit two-branch rational rows, multiplied by
the finite free-endpoint alternant. -/
def integrand (m w h : ℕ) (p q : K) : (RationalTowerResidue.tower K (w+1)).carrier :=
  (Matrix.of (fun i j : Fin (w+1) => Andreief.embed K (w+1) j
    (MagogRationalRows.row m w h p q i.val))).det *
    Andreief.endpointSum K (w+1) (m+2*w+h+(h+2))

/-- Finite form of the Magog constant-term identity, for all m,h and positive
width w. The factorial multiplication is valid over every field. -/
theorem weighted (m w h : ℕ) (hw : 0<w) (p q : K) :
    Andreief.ct K (w+1) (integrand m w h p q) =
      ((w+1).factorial:K) * ∑ s : Fin (w+h+2), ∑ t : Fin (h+2),
        (GogMagog.count .magog m w h s.val t.val:K)*(p^s.val*q^t.val) := by
  rw [integrand,Andreief.ct_endpointSum,
    StripCoefficients.magog_weighted_eq_branch_minors m w h hw p q]
  simp_rw [MagogRationalRows.row_moment]

/-- Evaluate the original bivariate integer polynomial at arbitrary elements
p,q, equivalently at independent indeterminates of a rational function field. -/
def eval (p q : K) : Polynomial (Polynomial ℤ) →+* K :=
  Polynomial.eval₂RingHom (Polynomial.eval₂RingHom (Int.castRingHom K) p) q

theorem series (m w h : ℕ) (hw : 0<w) (p q : K) :
    Andreief.ct K (w+1) (integrand m w h p q) =
      ((w+1).factorial:K) * eval p q (GogMagog.series .magog m w h) := by
  rw [weighted m w h hw]
  congr 1
  rw [GogMagog.series]
  simp only [eval,map_sum,Polynomial.coe_eval₂RingHom,Polynomial.eval₂_monomial,
    Polynomial.eval₂_finset_sum,Int.coe_castRingHom, Int.cast_natCast]
  rw [sum_comm]
  simp_rw [← Fin.sum_univ_eq_sum_range]
  apply sum_congr rfl
  intro t _
  apply sum_congr rfl
  intro s _
  ring

open private no_more_columns from GogMagog.EndpointCollapse

/-- Endpoint columns outside the proved uniform bound vanish individually. -/
theorem zero_column (m w h : ℕ) (p q : K) (i : Fin (w+1)) (d : ℕ)
    (hd : m+2*w+h+(h+2)≤d) :
    StripCoefficients.branchEntry m w h p q i.val d = 0 := by
  simp only [StripCoefficients.branchEntry]
  split
  · rw [MagogWallWalk.coeffZ_neg _ _ (by omega),MagogWallWalk.coeffZ_neg _ _ (by omega),add_zero]
  · apply sum_eq_zero
    intro j hj
    have := mem_range.mp hj
    rw [MagogWallWalk.floorTerm,MagogWallWalk.coeffZ_neg _ _ (by omega),
      MagogWallWalk.coeffZ_neg _ _ (by omega),add_zero,mul_zero]

end
end GogMagog.MagogFiniteCT
