import GogMagog.Residue
import Mathlib.Algebra.Polynomial.PartialFractions
import Mathlib.Algebra.Polynomial.RingDivision

namespace GogMagog.Residue
open Polynomial
noncomputable section
variable {K : Type} [Field K]

/-- Sum of all residues over a finite set of centers, together with infinity. -/
def net (S : Finset K) : RatFunc K →+ K := (∑ a ∈ S, atPoint a) + atInfinity

private theorem net_poly (S : Finset K) (p : Polynomial K) :
    net S (algebraMap _ (RatFunc K) p) = 0 := by
  simp [net, AddMonoidHom.finset_sum_apply, polynomial, polynomial_infinity]

private theorem net_part (S : Finset K) {a : K} (ha : a ∈ S) (c : K) (j : Nat) :
    net S (part a c j) = 0 := by
  classical
  by_cases h : j = 1 <;>
    simp [net, AddMonoidHom.finset_sum_apply, residue_part, part_infinity,h,ha]

private theorem net_shifted_monomial (S : Finset K) {a : K} (ha : a ∈ S)
    (c : K) (i j : ℕ) :
    net S (RatFunc.C c * (RatFunc.X-RatFunc.C a)^i / (RatFunc.X-RatFunc.C a)^j) = 0 := by
  let t : RatFunc K := RatFunc.X - RatFunc.C a
  have ht : t ≠ 0 := by
    have ne := (IsFractionRing.injective (Polynomial K) (RatFunc K)).ne (Polynomial.X_sub_C_ne_zero a)
    simpa [t, map_sub] using ne
  change net S (RatFunc.C c * t^i / t^j) = 0
  by_cases h : i ≤ j
  · have e : j = i+(j-i) := by omega
    rw [show RatFunc.C c * t^i / t^j = part a c (j-i) by
      unfold part
      change RatFunc.C c * t^i / t^j = RatFunc.C c / t^(j-i)
      conv_lhs => rw [e, pow_add]
      field_simp; ring]
    exact net_part S ha c _
  · have e : i = (i-j)+j := by omega
    have eq : RatFunc.C c * t^i / t^j =
        algebraMap _ (RatFunc K) (Polynomial.C c * (Polynomial.X-Polynomial.C a)^(i-j)) := by
      conv_lhs => rw [e,pow_add]
      simp [map_sub, t, ← mul_assoc, ht]
    rw [eq, net_poly]

private theorem net_one_point (S : Finset K) {a : K} (ha : a ∈ S) (j : ℕ) (p : Polynomial K) :
    net S (algebraMap _ (RatFunc K) p / (RatFunc.X-RatFunc.C a)^j) = 0 := by
  have claim (q : Polynomial K) :
      net S (algebraMap _ (RatFunc K) (q.comp (Polynomial.X-Polynomial.C a)) /
        (RatFunc.X-RatFunc.C a)^j) = 0 := by
    induction q using Polynomial.induction_on' with
    | add p q hp hq => simp [Polynomial.add_comp, add_div, hp, hq]
    | monomial i c =>
      simpa [Polynomial.monomial_comp, map_sub] using net_shifted_monomial S ha c i j
  simpa [Polynomial.taylor_apply, Polynomial.comp_assoc, Polynomial.add_comp,
    Polynomial.X_comp, Polynomial.C_comp] using claim (Polynomial.taylor a p)

/-- The algebraic global residue theorem for arbitrary split denominators,
    including collisions represented by any pole multiplicity. -/
theorem split_denominator (S : Finset K) (j : K → Nat) (p : Polynomial K) :
    net S (algebraMap _ (RatFunc K) p /
      ∏ a ∈ S, (RatFunc.X - RatFunc.C a)^j a) = 0 := by
  classical
  let g (a : K) := (Polynomial.X-Polynomial.C a)^j a
  have monic (a : K) (_ : a ∈ S) : (g a).Monic := (Polynomial.monic_X_sub_C a).pow _
  have cop : Set.Pairwise (↑S : Set K) (fun a b => IsCoprime (g a) (g b)) := by
    intro a _ b _ hab
    exact (Polynomial.isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr hab).isUnit).pow
  obtain ⟨q, r, _, eq⟩ := div_eq_quo_add_sum_rem_div K (RatFunc K) p monic cop
  simp only [g, map_pow, map_sub, RatFunc.algebraMap_X, RatFunc.algebraMap_C] at eq
  rw [eq, map_add, net_poly, zero_add, map_sum]
  exact Finset.sum_eq_zero (fun a ha => net_one_point S ha (j a) (r a))

end
end GogMagog.Residue
