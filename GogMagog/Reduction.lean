import GogMagog.Counts
import GogMagog.Taylor

namespace GogMagog

private theorem sumN_add (l : Nat) (f g : Nat → Nat) :
    sumN l (fun j => f j + g j) = sumN l f + sumN l g := by
  induction l with
  | zero => rfl
  | succ l ih => simp only [sumN, ih]; omega

private theorem sumN_swap (l r : Nat) (f : Nat → Nat → Nat) :
    sumN l (fun i => sumN r (f i)) = sumN r (fun j => sumN l (fun i => f i j)) := by
  induction l with
  | zero => simp [sumN, sumN_zero]
  | succ l ih => simp only [sumN_succ, ih, sumN_add]

private theorem sumN_walls (l cap r : Nat) (f : Nat → List Nat → Nat) :
    sumN l (fun i => sumWalls cap r (f i)) = sumWalls cap r (fun xs => sumN l (fun i => f i xs)) := by
  induction r generalizing cap f with
  | zero => rfl
  | succ r ih =>
    simp only [sumWalls]
    rw [sumN_swap]
    apply sumN_congr
    intro j _
    exact ih (cap+1) (fun i xs => f i (j::xs))

private theorem sumWalls_congr (cap r : Nat) (f g : List Nat → Nat)
    (H : ∀ xs, xs.length = r → f xs = g xs) : sumWalls cap r f = sumWalls cap r g := by
  induction r generalizing cap f g with
  | zero => exact H [] rfl
  | succ r ih =>
    apply sumN_congr
    intro j _
    exact ih (cap+1) _ _ (fun xs h => H (j::xs) (by simp [h]))

private theorem hits_le_length (cap : Nat) (xs : List Nat) : hits cap xs ≤ xs.length := by
  induction xs generalizing cap with
  | nil => simp [hits]
  | cons x xs ih =>
    simp only [hits, List.length_cons]
    specialize ih (cap+1)
    split <;> omega

private theorem sumN_bin (r t a : Nat) :
    sumN r (fun j => if t = j then a else 0) = if t < r then a else 0 := by
  induction r with
  | zero => simp [sumN]
  | succ r ih =>
    simp only [sumN, ih]
    split <;> split <;> split <;> omega

/-- The zeroth moment sums exactly the two-statistic fibres with a fixed s. -/
theorem marginal_eq_sum (side : Side) (m w h s : Nat) :
    sumN (h+2) (count side m w h s) = marginal side m w h s := by
  unfold count marginal
  rw [sumN_walls]
  apply sumWalls_congr
  intro xs hx
  have bound := hits_le_length m xs
  rw [sumN_bin, if_pos (by omega)]

theorem count_above (side : Side) (m w h s t : Nat) (ht : h+1 < t) :
    count side m w h s t = 0 := by
  unfold count
  rw [← sumWalls_zero m (h+1)]
  apply sumWalls_congr
  intro xs hx
  have bound := hits_le_length m xs
  simp [show hits m xs ≠ t by omega, sumWalls_zero]

/-- The count vector over the integers, for use in the Taylor transform. -/
def coeffs (side : Side) (m w h s : Nat) (t : Nat) : Int := count side m w h s t

private theorem total_nat (d : Nat) (f : Nat → Nat) :
    Taylor.total d (fun i => (f i : Int)) = (sumN (d+1) f : Int) := by
  induction d with
  | zero => simp [Taylor.total, sumN]
  | succ d ih => simp [Taylor.total, sumN_succ, ih]

theorem moment_zero (side : Side) (m w h s : Nat) :
    Taylor.moment (coeffs side m w h s) (h+1) 0 = (marginal side m w h s : Int) := by
  simp only [Taylor.moment, Taylor.binom, Int.one_mul, coeffs]
  rw [total_nat, marginal_eq_sum]

/-- Equality of the coefficients of P^s (Q-1)^b in the original arrays for
    0 ≤ b ≤ n-k. -/
def LowerMoments : Prop :=
  ∀ m w h s b : Nat, b ≤ h →
    Taylor.moment (coeffs .gog m w h s) (h+1) b =
    Taylor.moment (coeffs .magog m w h s) (h+1) b

/-- Recover each original count from the lower moments and the two
    combinatorial boundary specializations. -/
theorem generalized_of_lower_moments (lower : LowerMoments) : GeneralizedGogMagog := by
  intro m w h s t
  by_cases small : t ≤ h+1
  · have base : coeffs .gog m w h s 0 = coeffs .magog m w h s 0 := by
      cases m with
      | zero => simp [coeffs, at_zero_initial]
      | succ m =>
        simp only [coeffs, at_zero_succ]
        simpa only [moment_zero] using lower m w h s 0 (Nat.zero_le h)
    have e := Taylor.recover_lower_and_constant base (lower m w h s) t small
    exact Int.ofNat_inj.mp e
  · have big : h+1 < t := by omega
    rw [count_above _ _ _ _ _ _ big, count_above _ _ _ _ _ _ big]

theorem generalized_iff_lower_moments : GeneralizedGogMagog ↔ LowerMoments := by
  refine ⟨?_, generalized_of_lower_moments⟩
  intro allCounts m w h s b _
  have eq : coeffs .gog m w h s = coeffs .magog m w h s := by
    funext t
    exact congrArg Int.ofNat (allCounts m w h s t)
  rw [eq]

end GogMagog
