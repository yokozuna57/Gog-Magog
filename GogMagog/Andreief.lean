import Mathlib.Data.Fintype.Perm
import GogMagog.ParameterCoefficient
import GogMagog.FloorBranches

/-! Finite Andréief identity for genuine, iterated rational constant terms. -/
namespace GogMagog.Andreief
open RationalTowerResidue ParameterCoefficient Finset Matrix
noncomputable section
variable (K : Type*) [Field K]

/-- A univariate rational function evaluated in the i-th spectral variable. -/
def embed : (n : ℕ) → Fin n → RatFunc K →+* (tower K n).carrier
  | 0, i => Fin.elim0 i
  | n+1, i => Fin.cases (TowerReflection.lift (ground K n))
      (fun j => RatFunc.C.comp (embed n j)) i

/-- Iterated constant term at the origin, in outer-to-inner variable order. -/
def ct : (n : ℕ) → (tower K n).carrier →+ K
  | 0 => AddMonoidHom.id _
  | n+1 => (ct n).comp (atCoeff 0 0)

variable {K}

private theorem coeff_const_mul {F : Type*} [Field F] (c : F) (f : RatFunc F) (j : ℤ) :
    atCoeff 0 j (RatFunc.C c * f) = c * atCoeff 0 j f := by
  change (RationalResidueDerivative.expand 0 (RatFunc.C c * f)).coeff j = _
  rw [map_mul]
  have eq : RationalResidueDerivative.expand 0 (RatFunc.C c) = HahnSeries.single 0 c := by
    change ((RatFunc.laurent 0 (RatFunc.C c) : RatFunc F) : LaurentSeries F) = _
    rw [RatFunc.laurent_C, RatFunc.coe_C, HahnSeries.C_apply]
  rw [eq,HahnSeries.coeff_single_zero_mul]
  rfl

/-- Separation of the individual variables works even for rational functions
with poles at the origin. -/
theorem ct_product (n : ℕ) (f : Fin n → RatFunc K) (a : K) :
    ct K n (ground K n a * ∏ j, embed K n j (f j)) =
      a * ∏ j, atCoeff 0 0 (f j) := by
  induction n generalizing a with
  | zero => simp [ground,ct]; rfl
  | succ n ih =>
    rw [Fin.prod_univ_succ,Fin.prod_univ_succ (f := fun j => atCoeff 0 0 (f j))]
    let z := ∏ j : Fin n, embed K n j (f j.succ)
    change ct K n (atCoeff 0 0 (RatFunc.C (ground K n a) *
      (TowerReflection.lift (ground K n) (f 0) *
      ∏ j : Fin n, RatFunc.C (embed K n j (f j.succ))))) = _
    rw [← map_prod]
    change ct K n (atCoeff 0 0 (RatFunc.C (ground K n a) *
      (TowerReflection.lift (ground K n) (f 0) * RatFunc.C z))) = _
    rw [mul_comm _ (RatFunc.C z),←mul_assoc,←map_mul,coeff_const_mul]
    have hc := atCoeff_lift (ground K n) 0 0 (f 0)
    rw [map_zero] at hc
    rw [hc,show ground K n a*z * ground K n (atCoeff 0 0 (f 0)) =
      ground K n (a * atCoeff 0 0 (f 0)) * z by rw [map_mul]; ring]
    exact (ih (fun j => f j.succ) _).trans (mul_assoc _ _ _)

private theorem ct_sign (n : ℕ) (s : ℤˣ) (v : (tower K n).carrier) :
    ct K n ((s:ℤ)*v) = (s:ℤ)*ct K n v := by
  rcases Int.units_eq_one_or s with hs | hs <;> rw [hs] <;> simp

/-- Determinant pairing a family of separated rows with a Slater determinant. -/
theorem ct_det_product (n : ℕ) (f g : Fin n → RatFunc K) :
    ct K n ((∏ j, embed K n j (f j)) *
      (Matrix.of (fun i j => embed K n j (g i))).det) =
      (Matrix.of (fun i j => atCoeff 0 0 (f j*g i))).det := by
  classical
  rw [Matrix.det_apply', Matrix.det_apply', Finset.mul_sum, map_sum]
  apply sum_congr rfl
  intro σ _
  simp only [Matrix.of_apply]
  rw [mul_left_comm, ct_sign]
  congr 1
  rw [← Finset.prod_mul_distrib]
  simp_rw [← map_mul]
  simpa using ct_product n (fun j => f j*g (σ j)) (1:K)

/-- Andréief's identity. The factorial accounts for the independent
permutations in the two determinants; no division by it is required. -/
theorem andreief (n : ℕ) (f g : Fin n → RatFunc K) :
    ct K n ((Matrix.of (fun i j => embed K n j (f i))).det *
      (Matrix.of (fun i j => embed K n j (g i))).det) =
      (n.factorial:K) * (Matrix.of (fun i j => atCoeff 0 0 (f i*g j))).det := by
  classical
  let A : Matrix (Fin n) (Fin n) K := Matrix.of (fun i j => atCoeff 0 0 (f i*g j))
  rw [Matrix.det_apply',Finset.sum_mul,map_sum]
  have term (σ : Equiv.Perm (Fin n)) :
      ct K n (((Equiv.Perm.sign σ:ℤ) *
        ∏ j, embed K n j (f (σ j))) * (Matrix.of (fun i j => embed K n j (g i))).det) = A.det := by
    rw [mul_assoc,ct_sign,ct_det_product n (fun j => f (σ j)) g]
    change _ * ((A.submatrix σ id)ᵀ).det = A.det
    rw [Matrix.det_transpose,Matrix.det_permute,←mul_assoc]
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs <;> rw [hs] <;> simp
  simp only [Matrix.of_apply] at *
  simp_rw [term]
  simp [A, Fintype.card_perm]

/-- The finite Littlewood endpoint sum, with the exponents in increasing order. -/
def endpointSum (K : Type*) [Field K] (n N : ℕ) : (tower K n).carrier :=
  ∑ a : EndpointCollapse.Labels n N,
    (Matrix.of (fun i j : Fin n => embed K n j (RatFunc.X ^ (a.val i).val))).det

theorem ct_endpointSum (n N : ℕ) (f : Fin n → RatFunc K) :
    ct K n ((Matrix.of (fun i j => embed K n j (f i))).det * endpointSum K n N) =
      (n.factorial:K) * EndpointCollapse.minors n N
        (fun i d => atCoeff 0 0 (f i * RatFunc.X ^ d)) := by
  classical
  rw [endpointSum,Finset.mul_sum,map_sum,EndpointCollapse.minors,Finset.mul_sum]
  apply sum_congr rfl
  intro a _
  exact andreief n f (fun i => RatFunc.X^(a.val i).val)

end
end GogMagog.Andreief
