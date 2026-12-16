import GogMagog.Statement
import GogMagog.PhysicalCard
import GogMagog.FreeEndpoints
import Mathlib.Algebra.Polynomial.Taylor

/-! The coefficient statements using mathlib polynomials, binomial coefficients,
and cardinalities of the finite, original physical fibres. -/
namespace GogMagog
open Polynomial

theorem coeff_series_eq_card (side : Side) (m w h s t : Nat) :
    ((series side m w h).coeff t).coeff s =
      (Nat.card (PhysicalCard.Fibre side m w h s t) : ℤ) := by
  rw [coeff_series, PhysicalCard.count_eq_card]

private theorem binom_choose (n b : Nat) : Taylor.binom n b = (n.choose b : ℤ) := by
  induction n generalizing b with
  | zero => cases b <;> simp [Taylor.binom]
  | succ n ih => cases b <;> simp [Taylor.binom, Nat.choose_succ_succ, ih]

private theorem total_range (d : Nat) (f : Nat → ℤ) :
    Taylor.total d f = ∑ i ∈ Finset.range (d+1), f i := by
  induction d with
  | zero => simp [Taylor.total]
  | succ d ih => rw [Taylor.total, ih, Finset.sum_range_succ (n := d+1)]

/-- Coefficient of P^s Y^b after substituting Q = 1 + Y. -/
theorem coeff_shift_series (side : Side) (m w h s b : Nat) :
    ((taylor 1 (series side m w h)).coeff b).coeff s =
      Taylor.moment (coeffs side m w h s) (h+1) b := by
  classical
  unfold series Taylor.moment
  rw [total_range]
  simp only [map_sum, taylor_monomial, C_1, finset_sum_coeff, coeff_C_mul,
    coeff_X_add_one_pow, ← C_eq_natCast, coeff_mul_C, binom_choose, coeffs]
  apply Finset.sum_congr rfl
  intro t ht
  by_cases hs : s < w+h+2
  · simp [finset_sum_coeff, coeff_monomial, hs, mul_comm, eq_comm]
  · have z := count_above_left side m w h s t (by omega)
    simp [finset_sum_coeff, coeff_monomial, hs,z, eq_comm]

/-- Sufficient and necessary polynomial identities for the whole conjecture. -/
theorem krattenthaler_iff_taylor_coefficients : KrattenthalerConjecture ↔
    ∀ m w h b : Nat, b ≤ h →
      (taylor 1 (series .gog m w h)).coeff b = (taylor 1 (series .magog m w h)).coeff b := by
  rw [krattenthaler_iff_lower_moments]
  constructor
  · intro H m w h b hb
    apply Polynomial.ext
    intro s
    simpa only [coeff_shift_series] using H m w h s b hb
  · intro H m w h s b hb
    simpa only [coeff_shift_series] using
      congrArg (fun p : Polynomial ℤ => p.coeff s) (H m w h b hb)

end GogMagog
