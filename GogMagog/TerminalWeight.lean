import GogMagog.TerminalCompletion
import Mathlib.RingTheory.PowerSeries.WellKnown
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.MvPowerSeries.Substitution
import Mathlib.Tactic.Ring
import Mathlib.Order.Interval.Finset.Fin

/-! Terminal weights counted directly on the cells of each completed triangle. -/
namespace GogMagog.TerminalCompletion
open Finset PowerSeries
noncomputable section
variable {k : ℕ} {p : ℕ → ℤ}

/-- The number of lower left-edge cells with entry one. -/
def leftOnes (B : Completion k p) : ℕ :=
  (univ.filter (fun i : Fin k => 0 < i.val ∧ B.val i.val 0 = 1)).card

theorem leftOnes_eq_radius (hk : 0<k) (hp : p 0=1) (B : Completion k p) :
    leftOnes B = (radius hk hp B).val := by
  let z : Fin k := ⟨0,hk⟩
  have e : univ.filter (fun i : Fin k => 0 < i.val ∧ B.val i.val 0 = 1) =
      Ioc z (radius hk hp B) := by
    ext i
    simp only [mem_filter,mem_univ,true_and,mem_Ioc,radius_spec hk hp B i.val i.isLt]
    rfl
  rw [leftOnes,e,Fin.card_Ioc]
  exact Nat.sub_zero _

variable (R : Type*) [CommRing R]
local notation "S" => PowerSeries R
local notation "X" => (PowerSeries.X : S)

/-- When the first entry of the prescribed top row exceeds one, the whole
first column exceeds one by interlacing. -/
theorem leftOnes_zero_of_one_lt (hp : 1<p 0) (B : Completion k p) : leftOnes B = 0 := by
  have hi (i : ℕ) (h : i<k) : 1<B.val i 0 := by
    induction i with
    | zero => rwa [B.property.2.1 0 h]
    | succ i ih => exact lt_of_lt_of_le (ih (by omega)) (B.property.1.2.1 i 0 (by omega))
  rw [leftOnes,Finset.card_eq_zero,Finset.filter_eq_empty_iff]
  intro i _ h
  exact (hi i.val i.isLt).ne' h.2

end
end GogMagog.TerminalCompletion
