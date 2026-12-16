import GogMagog.LittlewoodFinProduct
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.MvPowerSeries.Order
import Mathlib.RingTheory.MvPowerSeries.NoZeroDivisors
import Mathlib.RingTheory.MvPowerSeries.Inverse

/-! Littlewood's free-endpoint sum, in the ring of multivariate formal
power series. The comparison is one coefficient at a time. -/
namespace GogMagog.LittlewoodSeries
open Finset MvPowerSeries
open private edge from GogMagog.LittlewoodFinProduct
noncomputable section
variable {R : Type*} [CommRing R]

/-- Closed Littlewood product with unit denominators in a commutative ring. -/
def product {n : ℕ} (z : Fin n → R) : R :=
  (∏ i, Ring.inverse (1-z i))*
    (∏ i, ∏ j, if i<j then (z j-z i)*Ring.inverse (1-z i*z j) else 1)

private theorem product_zero (z : Fin 0 → R) : product z = 1 := by simp [product]

private theorem alt_zero (z : Fin 0 → R) (N : ℕ) : LittlewoodFinite.alt z N = 1 := by
  classical
  letI : Unique (EndpointCollapse.Labels 0 N) :=
    ⟨⟨⟨Fin.elim0, fun i => Fin.elim0 i⟩⟩, fun _ => Subsingleton.elim _ _⟩
  simp [LittlewoodFinite.alt]

private theorem map_product {F : Type*} [Field F] (φ : R →+* F) {n : ℕ}
    (z : Fin n → R) (h1 : ∀ i, IsUnit (1-z i))
    (h2 : ∀ i j, i≠j → IsUnit (1-z i*z j)) :
    φ (product z) = LittlewoodFinProduct.product (φ ∘ z) := by
  have invm (a : R) (hu : IsUnit a) : φ (Ring.inverse a) = (φ a)⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    rw [←map_mul,Ring.inverse_mul_cancel _ hu,map_one]
  simp only [product,LittlewoodFinProduct.product,map_mul,map_prod,Function.comp_apply]
  congr 1
  · apply prod_congr rfl
    intro i _
    rw [invm _ (h1 i),map_sub,map_one]
  · apply prod_congr rfl
    intro i _
    apply prod_congr rfl
    intro j _
    by_cases h : i<j
    · simp only [edge,if_pos h,map_mul,map_sub,Function.comp_apply]
      rw [invm _ (h2 i j h.ne),map_sub,map_one,map_mul,div_eq_mul_inv]
    · simp [h,edge]

private theorem recurrence [IsDomain R] {n : ℕ} (z : Fin (n+1) → R)
    (hd : Function.Injective z) (h1 : ∀ i, IsUnit (1-z i))
    (hn : ∀ i, 1+z i≠0) (h2 : ∀ i j, i≠j → IsUnit (1-z i*z j)) :
    (1-∏ i, z i)*product z =
      ∑ j : Fin (n+1), (-1:R)^j.val * (∏ l, z (j.succAbove l)) *
        product (fun l => z (j.succAbove l)) := by
  let φ := algebraMap R (FractionRing R)
  have inj : Function.Injective φ := IsFractionRing.injective R (FractionRing R)
  have nz (a : R) (ha : a≠0) : φ a ≠ 0 := by rwa [←map_zero φ,inj.ne_iff]
  have sub (j : Fin (n+1)) := map_product φ (fun l => z (j.succAbove l))
    (fun l => h1 _) (fun a b hab => h2 _ _ (fun eq => hab ((Fin.strictMono_succAbove j).injective eq)))
  apply inj
  simp only [map_mul,map_sum,map_sub,map_prod,map_one,map_pow,map_neg,sub,map_product φ z h1 h2]
  apply LittlewoodFinProduct.recurrence (φ ∘ z) (inj.comp hd)
  · intro i; simpa using nz _ (h1 i).ne_zero
  · intro i; simpa using nz _ (hn i)
  · intro i j hij; simpa using nz _ (h2 i j hij).ne_zero

variable {K σ : Type*} [Field K]
local notation "S" => MvPowerSeries σ K

private theorem positive_order (f : S) (hf : constantCoeff σ K f = 0) :
    1 ≤ f.order := by
  apply nat_le_order (n:=1)
  intro d hd
  have e := (Finsupp.degree_eq_zero_iff d).mp (Nat.eq_zero_of_le_zero (by omega : Finsupp.degree d ≤ 0))
  simpa [e,coeff_zero_eq_constantCoeff_apply] using hf

private theorem boost (N : ℕ) (s r : S) (hs : constantCoeff σ K s = 0)
    (hr : (N:ℕ∞)≤r.order) : ((N+1:ℕ):ℕ∞)≤(s*r).order := by
  calc
    _ = 1+(N:ℕ∞) := by simp [add_comm]
    _ ≤ s.order + r.order := add_le_add (positive_order s hs) hr
    _ ≤ _ := le_order_mul

private theorem sum_order {ι : Type*} (s : Finset ι) (f : ι → S) (N : ℕ)
    (hf : ∀ i ∈ s, (N:ℕ∞)≤(f i).order) : (N:ℕ∞)≤(∑ i ∈ s, f i).order := by
  classical
  induction s using Finset.induction with
  | empty => simp [order_zero]
  | insert a t ha ih =>
    rw [sum_insert ha]
    apply (le_min (hf _ (mem_insert_self ..))
      (ih (fun i hi => hf i (mem_insert_of_mem hi)))).trans min_order_le_add

/-- The endpoint truncation agrees with the closed product in every total
degree below N. The variables may be arbitrary distinct series without
constant terms, so in particular they may be the independent coordinates. -/
theorem approximation (N : ℕ) {n : ℕ} (z : Fin n → S) (hd : Function.Injective z)
    (hz : ∀ i, constantCoeff σ K (z i)=0) :
    (N:ℕ∞) ≤ (LittlewoodFinite.alt z N - product z).order := by
  induction N generalizing n with
  | zero => simp
  | succ N ih =>
    cases n with
    | zero => simp [alt_zero,product_zero,order_zero]
    | succ k =>
      have reg (i) : IsUnit (1-z i) := by
        rw [isUnit_iff_constantCoeff]; simp [hz]
      have pos (i) : 1+z i ≠ 0 := by
        intro h; have eq := congrArg (constantCoeff σ K) h; simp [hz] at eq
      have pair (i j) (_ : i≠j) : IsUnit (1-z i*z j) := by
        rw [isUnit_iff_constantCoeff]; simp [hz]
      letI : IsDomain S := NoZeroDivisors.to_isDomain _
      have hrec := recurrence z hd reg pos pair
      have delta :
          LittlewoodFinite.alt z (N+1)-product z =
          (∏ i, z i)*(LittlewoodFinite.alt z N-product z) +
          ∑ j : Fin (k+1), ((-1:S)^j.val * (∏ l, z (j.succAbove l))) *
            (LittlewoodFinite.alt (fun l => z (j.succAbove l)) N -
              product (fun l => z (j.succAbove l))) := by
        rw [LittlewoodFinite.recurrence]
        simp_rw [mul_sub]
        rw [sum_sub_distrib]
        linear_combination -hrec
      rw [delta]
      apply (le_min ?_ ?_).trans min_order_le_add
      · apply boost N _ _ _ (ih z hd hz)
        simp [map_prod,hz]
      · apply sum_order
        intro j _
        cases k with
        | zero => simp [alt_zero,product_zero,order_zero]
        | succ k =>
          apply boost N
          · simp [map_prod,hz]
          · exact ih _ (hd.comp (Fin.strictMono_succAbove j).injective) (fun l => hz _)

/-- Littlewood's identity coefficient by coefficient, with the explicit
finite cutoff N > total degree. -/
theorem coefficient {n : ℕ} (d : Fin n →₀ ℕ) (N : ℕ) (hN : Finsupp.degree d < N) :
    coeff K d (LittlewoodFinite.alt (fun i => (X i : MvPowerSeries (Fin n) K)) N) =
    coeff K d (product (fun i => (X i : MvPowerSeries (Fin n) K))) := by
  have h := approximation N (fun i => (X i : MvPowerSeries (Fin n) K))
    (fun _ _ e => X_inj.mp e) constantCoeff_X
  have lt : ((Finsupp.degree d : ℕ):ℕ∞)<(N:ℕ∞) := by exact_mod_cast hN
  have v := coeff_of_lt_order (d:=d) (lt.trans_le h)
  exact sub_eq_zero.mp (by simpa only [map_sub] using v)

end
end GogMagog.LittlewoodSeries
