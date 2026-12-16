import GogMagog.TowerLittlewood
import GogMagog.MagogFloorJet

/-! Taylor extraction from a determinant of regular rational functions,
and its free-endpoint constant-term consequence. -/
namespace GogMagog.MarkedAndreief
open Finset Matrix ParameterCoefficient RationalResidueDerivative RationalTowerResidue
noncomputable section
variable {F : Type*} [Field F]

def regular (c : F) (r : RatFunc F) : Prop :=
  ∀ l : ℤ, l<0 → atCoeff c l r=0

private theorem power_expansion {c : F} {r : RatFunc F} (h : regular c r) :
    ∃ s : PowerSeries F, expand c r = (s:LaurentSeries F) := by
  refine ⟨PowerSeries.mk (fun n => atCoeff c (n:ℤ) r), ?_⟩
  ext k
  cases k with
  | ofNat k => rw [Int.ofNat_eq_coe,LaurentSeries.coeff_coe_powerSeries,PowerSeries.coeff_mk]; rfl
  | negSucc k => rw [PowerSeries.coeff_coe,if_pos (Int.negSucc_lt_zero _)]; exact h _ (by omega)

theorem regular_lift {L : Type*} [Field L] (φ : F →+* L) (c : F) {r : RatFunc F}
    (h : regular c r) : regular (φ c) (TowerReflection.lift φ r) := by
  intro l hl
  rw [atCoeff_lift,h l hl,map_zero]

private theorem sign_extract (s : ℤˣ) (c : F) (a : ℤ) (r : RatFunc F) :
    atCoeff c a ((s:ℤ)*r) = (s:ℤ)*atCoeff c a r := by
  rcases Int.units_eq_one_or s with h|h <;> rw [h] <;> simp

/-- Extract a Taylor coefficient by distributing its degree among the rows,
with no factorial or multinomial normalizations. -/
theorem det_coeff {n : ℕ} (c : F) (a : ℕ) (M : Matrix (Fin n) (Fin n) (RatFunc F))
    (hm : ∀ i j, regular c (M i j)) :
    atCoeff c (a:ℤ) M.det =
      ∑ t ∈ finsuppAntidiag (univ : Finset (Fin n)) a,
        (Matrix.of (fun i j => atCoeff c (t i:ℤ) (M i j))).det := by
  classical
  choose S hS using fun i j => power_expansion (hm i j)
  have cf (i j) (b : ℕ) : atCoeff c (b:ℤ) (M i j) = PowerSeries.coeff F b (S i j) := by
    change (expand c (M i j)).coeff (b:ℤ) = _
    rw [hS,LaurentSeries.coeff_coe_powerSeries]
  have prod (σ : Equiv.Perm (Fin n)) : atCoeff c (a:ℤ) (∏ i, M i (σ i)) =
      ∑ t ∈ finsuppAntidiag (univ : Finset (Fin n)) a, ∏ i, atCoeff c (t i:ℤ) (M i (σ i)) := by
    change (expand c (∏ i, M i (σ i))).coeff (a:ℤ) = _
    rw [map_prod]
    simp_rw [hS,cf]
    change (∏ i, (HahnSeries.ofPowerSeries ℤ F) (S i (σ i))).coeff (a:ℤ) = _
    rw [←map_prod,LaurentSeries.coeff_coe_powerSeries,PowerSeries.coeff_prod]
  rw [←Matrix.det_transpose M,Matrix.det_apply',map_sum]
  simp_rw [← Matrix.det_transpose (Matrix.of _),Matrix.det_apply']
  simp only [Matrix.transpose_apply,Matrix.of_apply,sign_extract,prod,mul_sum]
  rw [sum_comm]

open private no_more_columns from GogMagog.EndpointCollapse

/-- The closed CT is exactly n! times the finite moment-minor sum at the
individual cutoff B, for any separated rational row family. -/
theorem closed_minors (B n : ℕ) (f : Fin n → RatFunc F)
    (hf : ∀ i d, B≤d → atCoeff 0 0 (f i*RatFunc.X^d)=0) :
    Andreief.ct F n (LittlewoodSeries.product (variableAt F n) *
      (Matrix.of (fun i j => Andreief.embed F n j (f i))).det) =
      (n.factorial:F)*EndpointCollapse.minors n B (fun i d => atCoeff 0 0 (f i*RatFunc.X^d)) := by
  rw [mul_comm,←TowerLittlewood.field_product,
    TowerLittlewood.closed_eq_finite B n (B+(n*B+1)) _ hf (by omega),Andreief.ct_endpointSum,
    no_more_columns _ hf]

/-- The all-rank assembly for interchanging one Taylor parameter with all
spectral constant terms. The compatibility and regularity tests are
univariate row moments, independent of the rank. -/
theorem exchange (B n a : ℕ) (r : Fin n → RatFunc (RatFunc F))
    (s : Fin n → ℕ → RatFunc F)
    (hr : ∀ i, regular 1 (r i)) (hs : ∀ i d, regular 1 (s i d))
    (hz : ∀ i d, B≤d → s i d=0)
    (hrow : ∀ i j d, j≤a → atCoeff 1 (j:ℤ) (s i d) =
      atCoeff 0 0 (atCoeff 1 (j:ℤ) (r i) * RatFunc.X^d)) :
    Andreief.ct F n (LittlewoodSeries.product (variableAt F n) *
      atCoeff 1 (a:ℤ) ((Matrix.of (fun i j => TowerReflection.lift
        (Andreief.embed F n j) (r i))).det)) =
      atCoeff 1 (a:ℤ) (RatFunc.C (n.factorial:F)*EndpointCollapse.minors n B s) := by
  classical
  let U : Finset (Fin n →₀ ℕ) := finsuppAntidiag univ a
  have bound (t) (ht : t∈U) (i : Fin n) : t i≤a := by
    have ht' := (mem_finsuppAntidiag.mp ht).1
    rw [← ht']
    exact single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ i)
  have liftR (i j : Fin n) : regular 1 (TowerReflection.lift (Andreief.embed F n j) (r i)) := by
    simpa only [map_one] using regular_lift (Andreief.embed F n j) 1 (hr i)
  have liftC (i j : Fin n) (l : ℕ) : atCoeff 1 (l:ℤ)
      (TowerReflection.lift (Andreief.embed F n j) (r i)) = Andreief.embed F n j (atCoeff 1 (l:ℤ) (r i)) := by
    simpa only [map_one] using atCoeff_lift (Andreief.embed F n j) 1 (l:ℤ) (r i)
  rw [det_coeff 1 a (Matrix.of (fun i j => TowerReflection.lift (Andreief.embed F n j) (r i))) liftR, Finset.mul_sum,map_sum,MagogFloorJet.atCoeff_C_mul,
    EndpointCollapse.minors,map_sum]
  simp only [Matrix.of_apply]
  simp_rw [liftC]
  have term (t : Fin n →₀ ℕ) (ht : t∈U) :
      Andreief.ct F n (LittlewoodSeries.product (variableAt F n) *
          (Matrix.of (fun i j => Andreief.embed F n j (atCoeff 1 (t i:ℤ) (r i)))).det) =
        (n.factorial:F)*EndpointCollapse.minors n B (fun i d => atCoeff 1 (t i:ℤ) (s i d)) := by
    rw [closed_minors B n]
    · congr 2
      funext i d
      exact (hrow i (t i) d (bound t ht i)).symm
    · intro i d hd
      rw [←hrow i (t i) d (bound t ht i),hz i d hd,map_zero]
  rw [sum_congr rfl term,←mul_sum]
  congr 1
  have minor (v : EndpointCollapse.Labels n B) := det_coeff 1 a
    (Matrix.of (fun i j : Fin n => s i (v.val j).val)) (fun i j => hs i (v.val j).val)
  simp_rw [minor]
  rw [sum_comm]
  rfl

end
end GogMagog.MarkedAndreief
