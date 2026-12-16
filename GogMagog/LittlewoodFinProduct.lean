import GogMagog.LittlewoodRecurrence
import GogMagog.LittlewoodFinite
import Mathlib.Order.Interval.Finset.Fin

namespace GogMagog.LittlewoodFinProduct
open Finset
noncomputable section
variable {K : Type*} [Field K]
private def edge {n : ℕ} (z : Fin n → K) (i j : Fin n) : K :=
  if i<j then (z j-z i)/(1-z i*z j) else 1

/-- The ordered Littlewood product, in the same finite indexing as the
endpoint determinant recurrence. -/
def product {n : ℕ} (z : Fin n → K) : K :=
  (∏ i, (1-z i)⁻¹)*(∏ i, ∏ j, edge z i j)

private theorem erase_prod {M : Type*} [CommMonoid M] {n : ℕ} (j : Fin (n+1))
    (f : Fin (n+1) → M) : ∏ i ∈ univ.erase j, f i = ∏ l, f (j.succAbove l) := by
  rw [Fin.univ_succAbove n j, Finset.erase_cons,Finset.prod_map]
  rfl

private theorem sign_prod {n : ℕ} (j : Fin (n+1)) :
    (∏ i : Fin n, if j.succAbove i<j then (-1:K) else 1) = (-1)^j.val := by
  rw [←erase_prod j (fun i => if i<j then (-1:K) else 1)]
  have he : (∏ i ∈ univ.erase j, if i<j then (-1:K) else 1) =
      ∏ i, if i<j then (-1:K) else 1 := by
    rw [←mul_prod_erase univ (fun i => if i<j then (-1:K) else 1) (mem_univ j)]
    simp
  rw [he,←prod_filter]
  have e : univ.filter (fun i => i<j) = Iio j := by ext l; simp
  rw [e,prod_const,Fin.card_Iio]

private theorem pair_delete {n : ℕ} (z : Fin (n+1) → K) (j : Fin (n+1)) :
    (∏ i, ∏ l, edge z i l) =
      (∏ i, edge z j (j.succAbove i)*edge z (j.succAbove i) j) *
      (∏ i, ∏ l, edge (fun v => z (j.succAbove v)) i l) := by
  have hrow (i) := Fin.prod_univ_succAbove (fun l => edge z i l) j
  rw [Fin.prod_univ_succAbove (fun i => ∏ l, edge z i l) j,hrow j]
  simp_rw [hrow (j.succAbove _)]
  have ed (i l : Fin n) : edge z (j.succAbove i) (j.succAbove l) =
      edge (fun v => z (j.succAbove v)) i l := by simp [edge,Fin.succAbove_lt_succAbove_iff]
  simp_rw [ed]
  rw [prod_mul_distrib,prod_mul_distrib]
  simp [edge,mul_assoc]

private theorem cancel {n : ℕ} (z : Fin (n+1) → K) (j : Fin (n+1))
    (hd : Function.Injective z) (h1 : ∀ i, 1-z i≠0)
    (h2 : ∀ i l, i≠l → 1-z i*z l ≠ 0) :
    product z * ((1-z j)*∏ i : Fin n, (1-z (j.succAbove i)*z j)/(z (j.succAbove i)-z j)) =
      (-1)^j.val * product (fun l => z (j.succAbove l)) := by
  have loc (i : Fin n) :
      (edge z j (j.succAbove i) * edge z (j.succAbove i) j) *
        ((1-z (j.succAbove i)*z j)/(z (j.succAbove i)-z j)) =
        if j.succAbove i<j then (-1:K) else 1 := by
    have ne := Fin.succAbove_ne j i
    have hz := sub_ne_zero.mpr (fun he => ne (hd he))
    have hp := h2 _ _ ne
    by_cases h : j.succAbove i<j
    · have no : ¬j<j.succAbove i := not_lt.mpr h.le
      simp only [edge,if_neg no,if_pos h,one_mul]
      field_simp [hp,hz]
    · have yes := lt_of_le_of_ne (le_of_not_gt h) ne.symm
      simp only [edge,if_neg h,if_pos yes,mul_one]
      rw [mul_comm (z j) (z (j.succAbove i))]
      field_simp [hp,hz]
  have pair := prod_congr (s₁:=univ) rfl (fun i _ => loc i)
  rw [prod_mul_distrib,sign_prod] at pair
  rw [product,Fin.prod_univ_succAbove (fun i => (1-z i)⁻¹) j,pair_delete z j,←pair,product]
  conv_rhs =>
    rw [←one_mul (_*_)]
    lhs
    rw [← inv_mul_cancel₀ (h1 j)]
  ac_rfl

theorem recurrence {n : ℕ} (z : Fin (n+1) → K) (hd : Function.Injective z)
    (h1 : ∀ i, 1-z i ≠ 0) (hn : ∀ i, 1+z i ≠ 0)
    (h2 : ∀ i j, i≠j → 1-z i*z j ≠ 0) :
    (1-∏ i, z i)*product z =
      ∑ j : Fin (n+1), (-1:K)^j.val*(∏ l, z (j.succAbove l))*product (fun l => z (j.succAbove l)) := by
  rw [LittlewoodRecurrence.interpolation univ z hd.injOn (fun i _ => hn i),sum_mul]
  apply sum_congr rfl
  intro j _
  rw [erase_prod]
  simp_rw [mul_div_assoc,prod_mul_distrib]
  linear_combination (∏ l, z (j.succAbove l)) * cancel z j hd h1 h2

end
end GogMagog.LittlewoodFinProduct
