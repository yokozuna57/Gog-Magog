import GogMagog.Reduction
import GogMagog.WidthOneCount
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Finset.Prod
import Mathlib.Algebra.Polynomial.BigOperators

/-! The literal two-variable polynomial whose coefficients are the physical
trapezoid counts. The inner variable is P and the outer variable is Q. -/
namespace GogMagog
open scoped BigOperators

private theorem sum_list_zeros {α : Type*} (l : List α) (f : α → Nat)
    (zero : ∀ x ∈ l, f x = 0) : (l.map f).sum = 0 := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp [zero x (by simp), ih (fun y hy => zero y (by simp [hy]))]

private theorem complete_left_bound (side : Side) (w : Nat) (wall : List Nat)
    (s r i seen : Nat) (prev : List Nat) (over : seen + r < s) :
    completeRows side w wall s r i seen prev = 0 := by
  induction r generalizing i seen prev with
  | zero => simp [completeRows, show seen ≠ s by omega]
  | succ r ih =>
    apply sum_list_zeros
    intro row _
    apply ih
    split <;> omega

theorem count_above_left (side : Side) (m w h s t : Nat) (over : w+h+1 < s) :
    count side m w h s t = 0 := by
  have all (xs : List Nat) : interior side w h s xs = 0 :=
    complete_left_bound side w xs s (w+h+1) 0 0 [] (by omega)
  simp [count, all, sumWalls_zero]

/-- Krattenthaler's generating polynomial, with P in the coefficient ring. -/
noncomputable def series (side : Side) (m w h : Nat) : Polynomial (Polynomial ℤ) :=
  ∑ t ∈ Finset.range (h+2), Polynomial.monomial t
    (∑ s ∈ Finset.range (w+h+2), Polynomial.monomial s (count side m w h s t : ℤ))

theorem coeff_series (side : Side) (m w h s t : Nat) :
    ((series side m w h).coeff t).coeff s = (count side m w h s t : ℤ) := by
  classical
  by_cases ht : t < h+2
  · by_cases hs : s < w+h+2
    · simp [series, Polynomial.finset_sum_coeff, Polynomial.coeff_monomial, ht, hs, eq_comm]
    · have z := count_above_left side m w h s t (by omega)
      simp [series, Polynomial.finset_sum_coeff, Polynomial.coeff_monomial, ht, hs, eq_comm, z]
  · have z := count_above side m w h s t (by omega)
    simp [series, Polynomial.finset_sum_coeff, Polynomial.coeff_monomial, ht, eq_comm, z]

/-- Original m,n,k indexing, k positive and at most n. -/
def KrattenthalerConjecture : Prop :=
  ∀ m n k : Nat, 1 ≤ k → k ≤ n →
    series .gog m (k-1) (n-k) = series .magog m (k-1) (n-k)

theorem krattenthaler_iff_counts : KrattenthalerConjecture ↔ GeneralizedGogMagog := by
  constructor
  · intro e m w h s t
    have a := e m (w+h+1) (w+1) (by omega) (by omega)
    have hn : w+h+1-(w+1) = h := by omega
    simp only [Nat.add_sub_cancel, hn] at a
    have b := congrArg (fun p : Polynomial (Polynomial ℤ) => (p.coeff t).coeff s) a
    simpa only [coeff_series, Int.ofNat_inj] using b
  · intro e m n k _ _
    apply Polynomial.ext
    intro t
    apply Polynomial.ext
    intro s
    rw [coeff_series, coeff_series, e]

theorem krattenthaler_iff_lower_moments : KrattenthalerConjecture ↔ LowerMoments :=
  krattenthaler_iff_counts.trans generalized_iff_lower_moments

theorem width_one (m h : Nat) : series .gog m 0 h = series .magog m 0 h := by
  apply Polynomial.ext; intro t; apply Polynomial.ext; intro s
  rw [coeff_series, coeff_series, WidthOneCount.widthOneCount]

end GogMagog
