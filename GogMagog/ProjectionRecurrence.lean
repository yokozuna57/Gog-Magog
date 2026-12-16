import GogMagog.ParentProjection

/-! The endpoint determinant and every one-row spectral projection have
the same first-coordinate cofactor kernel. -/
namespace GogMagog.ConfluentCauchy
open Equiv Finset Matrix RowBranching OrbitRows
open private choose chooseEquiv choose_sign choose_zero choose_succ from GogMagog.ConfluentCauchy
noncomputable section
variable {K : Type*} [Field K]

/-- Prepend the nonnegative wall 0 to the fixed child row. -/
def prependZero (p : ℕ → ℤ) : ℕ → ℤ
  | 0 => 0
  | j+1 => p j

/-- Scattering terms involving the chosen first coordinate. -/
def firstFactor {n : ℕ} (z : Fin (n+1) → K) (i : Fin (n+1)) :=
  (-1:K)^i.val * ∏ j : Fin n, Reflection.D (z i) (z (i.succAbove j))

private theorem coords_choose {n : ℕ} (x : Fin (n+1) → Kˣ) (i : Fin (n+1)) (σ : Perm (Fin n)) :
    shift (coords (choose i σ) x) = coords σ (x ∘ i.succAbove) := by
  funext j
  by_cases h : j<n
  · have h' : j+1 < n+1 := by omega
    simp only [shift,coords,dif_pos h,dif_pos h',Function.comp_apply]
    change x (choose i σ (⟨j,h⟩ : Fin n).succ) = _
    rw [choose_succ]
  · simp [shift,coords,h,show ¬j+1<n+1 by omega]

theorem psi_prependZero {n : ℕ} (x : Fin (n+1) → Kˣ) (p : ℕ → ℤ) :
    psi x (prependZero p) = ∑ i, firstFactor (fun j => (x j:K)) i * psi (x ∘ i.succAbove) p := by
  simp only [psi,weightedAlt,AddMonoidHom.coe_mk,ZeroHom.coe_mk]
  rw [←Equiv.sum_comp (chooseEquiv n),Fintype.sum_prod_type]
  apply sum_congr rfl; intro i _
  rw [mul_sum]; apply sum_congr rfl; intro σ _
  let X := coords (choose i σ) x
  let Y := coords σ (x ∘ i.succAbove)
  have zero : X 0=x i := by
    change coords (choose i σ) x 0=_
    simp only [coords,Nat.zero_lt_succ,dif_pos]; exact congrArg x (choose_zero i σ)
  have tail : shift X=Y := coords_choose x i σ
  have w : RowBranching.weight (n+1) (prependZero p) X = RowBranching.weight n p Y := by
    have e : RowBranching.weight (n+1) (prependZero p) X =
      (X 0:K)^prependZero p 0 * RowBranching.weight n p (shift X) := monomial_cons _ _ _
    simpa only [prependZero,zpow_zero,one_mul,tail] using e
  have sc : scatter (n+1) X =
      (∏ j : Fin n, Reflection.D (x i:K) (x (i.succAbove j):K)) * scatter n Y := by
    change (∏ j ∈ range n, Reflection.D (X 0:K) (↑(shift X j):K)) * scatter n (shift X) = _
    rw [zero,tail,←Fin.prod_univ_eq_prod_range]
    simp only [Y,coords,Fin.is_lt,dif_pos,Fin.eta,Function.comp_apply]
    rw [Equiv.prod_comp σ (fun j => Reflection.D (x i:K) (x (i.succAbove j):K))]
  change ((↑(Perm.sign (choose i σ)):ℤ):K)*scatter (n+1) X * RowBranching.weight (n+1) _ X =
    firstFactor _ i * (((↑(Perm.sign σ):ℤ):K)*scatter n Y*RowBranching.weight n p Y)
  rw [w,sc,choose_sign]; unfold firstFactor; ring

/-- The recurrence of det[g_j(z_i)], with the same deletion factors as
the projection for each fixed lower row. -/
theorem endpoint_recurrence {n : ℕ} (z : Fin (n+1) → K) (hz : ∀ i, 1-z i≠0) :
    (∏ i, (1-z i)) * (of (fun (i j : Fin (n+1)) => g (z i) j.val)).det =
      ∑ i, firstFactor z i * (of (fun (r j : Fin n) => g (z (i.succAbove r)) j.val)).det := by
  rw [endpoint_antisym z hz,←Equiv.sum_comp (chooseEquiv n),Fintype.sum_prod_type,mul_sum]
  apply sum_congr rfl; intro i _
  rw [show (of (fun (r j : Fin n) => g (z (i.succAbove r)) j.val)).det =
    ∑ σ : Perm (Fin n), ((↑(Perm.sign σ):ℤ):K) * orderedD n ((z ∘ i.succAbove) ∘ σ) *
      ∏ j : Fin n, ((1-z (i.succAbove (σ j)))⁻¹)^(j.val+1)
      from endpoint_antisym (z ∘ i.succAbove) (fun j => hz _) ,mul_sum,mul_sum]
  apply sum_congr rfl; intro σ _
  let τ := choose i σ
  let y := (z ∘ i.succAbove) ∘ σ
  have factor : orderedD (n+1) (z ∘ τ) =
      (∏ j : Fin n, Reflection.D (z i) (z (i.succAbove j))) * orderedD n y := by
    simp only [τ,orderedD,Function.comp_apply,choose_zero,choose_succ,y,Function.comp_def]
    rw [Equiv.prod_comp σ (fun j => Reflection.D (z i) (z (i.succAbove j)))]
  have geo : (∏ j : Fin (n+1), (1-z j)) *
      (∏ j : Fin (n+1), (1-z (τ j))⁻¹^(j.val+1)) =
      ∏ j : Fin n, ((1-z (i.succAbove (σ j)))⁻¹)^(j.val+1) := by
    rw [←Equiv.prod_comp τ (fun j => 1-z j),←prod_mul_distrib]
    have e (j : Fin (n+1)) : (1-z (τ j))*(1-z (τ j))⁻¹^(j.val+1) = (1-z (τ j))⁻¹^j.val := by
      rw [pow_succ',←mul_assoc,mul_inv_cancel₀ (hz _),one_mul]
    simp only [e,Fin.prod_univ_succ,Fin.val_zero,pow_zero,one_mul,Fin.val_succ,τ,choose_succ]
  change _ * (((↑(Perm.sign τ):ℤ):K) * orderedD (n+1) (z ∘ τ) * ∏ j : Fin (n+1), (1-z (τ j))⁻¹^(j.val+1)) =
    firstFactor z i * (((↑(Perm.sign σ):ℤ):K) * orderedD n y * _)
  rw [factor,←geo,show ((↑(Perm.sign τ):ℤ):K)=_ from choose_sign i σ]
  unfold firstFactor; ring

end
end GogMagog.ConfluentCauchy
