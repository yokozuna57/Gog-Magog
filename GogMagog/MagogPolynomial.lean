import GogMagog.Remaining

/-! Finite reconstruction of the Magog polynomial from unreflected residues. -/
namespace GogMagog
open Polynomial TowerReduction ConcreteWeight ConcreteKernels
noncomputable section

private theorem degree_marked_row (side : Side) (m w h b : ℕ) :
    ((taylor 1 (series side m w h)).coeff b).natDegree ≤ w+h+1 := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro s hs
  rw [coeff_shift_series]
  unfold Taylor.moment coeffs
  simp only [count_above_left _ _ _ _ _ _ hs, Nat.cast_zero, Int.mul_zero]
  induction h+1 with
  | zero => rfl
  | succ d ih => simp [Taylor.total,ih]

end
end GogMagog
