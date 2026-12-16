import GogMagog.PolynomialStatement

/-! Original shape parameters and the finite sets of physical trapezoids
in Krattenthaler's Conjecture 5. -/
namespace GogMagog.GogResidue10Statement

open Coordinates PhysicalEnumeration PhysicalCard

/-- Physical cardinality form of Conjecture 5, indexed by the paper's
`m,n,k` and the two simultaneous refinement parameters `s,t`. -/
theorem original_card (H : KrattenthalerConjecture) (m n k s t : ℕ)
    (hk : 1 ≤ k) (hn : k ≤ n) :
    Nat.card (Fibre .gog m (k-1) (n-k) s t) =
      Nat.card (Fibre .magog m (k-1) (n-k) s t) := by
  have eq := congrArg
    (fun p : Polynomial (Polynomial ℤ) => (p.coeff t).coeff s) (H m n k hk hn)
  simpa only [coeff_series_eq_card, Int.ofNat_inj] using eq

end GogMagog.GogResidue10Statement
