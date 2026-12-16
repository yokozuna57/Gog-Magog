import GogMagog.ConcreteWeight

/-! Exact rational-function factorization of the Magog residue integrand (R1). -/
namespace GogMagog.MagogDensity
open ConcreteWeight MagogDeterminant TowerReduction RationalTowerResidue
noncomputable section
variable {K : Type*} [Field K] {k w : ℕ}

theorem boundary_factor (Q t : K) : boundary Q (v t) = (1-Q*t)*(1-Q*(1-t)) := by
  unfold boundary v
  ring

private theorem v_branch (t : K) (b : Bool) : v (branch t b) = v t := by
  cases b <;> simp [branch, v, mul_comm]

private theorem split_one (P Q t : K) (e : ℤ)
    (ht : t ≠ 0) (hQ : 1-Q*t ≠ 0) (hB : 1-Q*(1-t) ≠ 0) :
    (1-P*t)*(1-t)*t^(e+1)/(1-Q+Q*t) =
      v t / boundary Q (v t) * oneBody P Q e t := by
  rw [boundary_factor, show 1-Q+Q*t = 1-Q*(1-t) by ring,
    zpow_add₀ ht, zpow_one]
  unfold oneBody v
  field_simp
  ring

theorem det_common_factor (x : Fin (w+1) → K) (P Q : K) (d : ℤ)
    (hz : ∀ j b, branch (x j) b ≠ 0)
    (hq : ∀ j b, 1-Q+Q*branch (x j) b ≠ 0) :
    (magogMatrix x P Q d).det =
      ((-1:K)^((w+1).choose 2) * ∏ j, lambda (x j)^(w+1)/(1-2*x j)) *
        (∏ j, v (x j)/boundary Q (v (x j))) * altDet x (oneBody P Q (d-w)) := by
  rw [magog_reflection_det _ _ _ _ hz hq, altDet_expansion, mul_assoc ((-1:K)^((w+1).choose 2) * _)]
  congr 1
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro f _
  let t := fun j => branch (x j) (f j)
  have unitQ (j : Fin (w+1)) (b : Bool) : 1-Q*(branch (x j) b) ≠ 0 := by
    cases b
    · convert hq j true using 1
      simp only [branch]
      ring
    · convert hq j false using 1
      simp only [branch]
      ring
  have hb (j) : 1-Q*(1-t j) ≠ 0 := by
    cases hf : f j <;> simp [t,hf,branch] <;> first | exact unitQ j true | exact unitQ j false
  have col (j) : (1-P*t j)*(1-t j)*(t j)^(d+1-w)/(1-Q+Q*t j) =
      v (x j)/boundary Q (v (x j)) * oneBody P Q (d-w) (t j) := by
    rw [show d+1-w = d-w+1 by ring, split_one _ _ _ _ (hz _ _) (unitQ _ _) (hb j),
      show v (t j) = _ from v_branch _ (f j)]
  change (∏ j, (sign (f j):K)) * delta t *
      (∏ j, (1-P*t j)*(1-t j)*(t j)^(d+1-w)/(1-Q+Q*t j)) = _
  simp_rw [col]
  rw [Finset.prod_mul_distrib]
  ring

def pairE (x : Fin k → K) := ∏ i, ∏ j ∈ Finset.Ioi i, (1-x i*x j)
def magogKernel (x : Fin k → K) (P : K) :=
  delta x / pairE x * ∏ j, (x j*(1-P*x j)*(1-x j)^2)⁻¹

/-- Dividing the constant-term integrand (M) by all coordinates changes
the extraction to iterated residues of this density. -/
def density (x : Fin (w+1) → K) (P Q : K) (d : ℤ) (h : ℕ) :=
  (∏ j, lambda (x j))^h * (magogMatrix x P Q d).det * (delta x / pairE x) *
    ∏ j, (x j * amp P (x j) * (1-x j))⁻¹

theorem density_factor (x : Fin (w+1) → K) (P Q : K) (d : ℤ) (h : ℕ)
    (hz : ∀ j b, branch (x j) b ≠ 0)
    (hq : ∀ j b, 1-Q+Q*branch (x j) b ≠ 0)
    (hf : ∀ j, 1-2*x j ≠ 0) :
    density x P Q d h = (-1:K)^((w+1).choose 2) *
      (common x P Q (d-w) (w+h) * magogKernel x P) := by
  have col (t : K) (ht : t≠0) (hu : 1-t≠0) (hc : 1-2*t≠0) :
      lambda t^(w+1)/(1-2*t) * (v t/boundary Q (v t)) *
        (t*amp P t*(1-t))⁻¹ =
      lambda t^w * (boundary Q (v t))⁻¹ * (t*(1-P*t)*(1-t)^2)⁻¹ := by
    rw [pow_succ]
    have hv : lambda t * v t = 1 := inv_mul_cancel₀ (mul_ne_zero ht hu)
    have c : (1-2*t) * (t*amp P t*(1-t)) = t*(1-P*t)*(1-t)^2 := by
      unfold amp
      field_simp
      ring
    rw [← c]
    simp only [div_eq_mul_inv, mul_inv_rev]
    calc
      _ = (lambda t*v t) * (lambda t^w * (boundary Q (v t))⁻¹ *
          ((t*amp P t*(1-t))⁻¹*(1-2*t)⁻¹)) := by simp only [mul_inv_rev]; ring
      _ = _ := by rw [hv,one_mul]; simp only [mul_inv_rev]
  unfold density common magogKernel
  rw [det_common_factor x P Q d hz hq, pow_add, div_eq_mul_inv (_ * _)]
  have cp := Finset.prod_congr (s₁:=Finset.univ) rfl (fun j _ =>
    col (x j) (hz j false) (hz j true) (hf j))
  simp only [Finset.prod_mul_distrib, Finset.prod_pow, Finset.prod_inv_distrib] at cp ⊢
  linear_combination (norm := ring_nf)
    (-1:K)^((w+1).choose 2) * ((∏ j, lambda (x j))^h) * (delta x/pairE x) *
      altDet x (oneBody P Q (d-w)) * cp
end
end GogMagog.MagogDensity
