import GogMagog.GogScatteringSpecialization
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.RingTheory.PowerSeries.Basic

/-! A division-free partial-fraction identity for the suffix of a scattering
block. Laplace expansion avoids both contour deformation and division by
differences of spectral variables. -/
namespace GogMagog.GogTerminalPartial
open Finset Matrix
noncomputable section
variable {R : Type*} [CommRing R]

private def changed {n : ℕ} (z : Fin (n+1) → R) (T : R) : Matrix (Fin (n+1)) (Fin (n+1)) R :=
  Matrix.of fun i j => if j = Fin.last n then (z i)^n else (1+T*z i)*(z i)^j.val

private theorem changed_det {n : ℕ} (z : Fin (n+1) → R) (T : R) :
    (changed z T).det = (vandermonde z).det := by
  classical
  let B : Matrix (Fin (n+1)) (Fin (n+1)) R := Matrix.of fun i j =>
    (if i=j then 1 else 0) + (if i.val=j.val+1 then T else 0)
  have tri : B.BlockTriangular OrderDual.toDual := by
    intro i j hi
    change i<j at hi
    have hj : i.val≠j.val+1 := by omega
    simp [B,hi.ne,hj]
  have bd : B.det=1 := by
    rw [det_of_lowerTriangular _ tri]
    simp [B]
  have fac : changed z T=vandermonde z * B := by
    ext i j
    simp only [changed,of_apply,mul_apply,B,vandermonde_apply,mul_add,
      sum_add_distrib,mul_ite,mul_one,mul_zero,sum_ite_eq',mem_univ,if_true]
    induction j using Fin.lastCases with
    | last =>
      simp only [Fin.val_last,if_pos rfl]
      have h (k : Fin (n+1)) : k.val≠n+1 := by omega
      simp [h]
    | cast j =>
      have h (k : Fin (n+1)) : (k.val=j.val+1) ↔ k=j.succ := by
        exact (Fin.ext_iff (a:=k) (b:=j.succ)).symm
      simp only [Fin.castSucc_ne_last,if_false,Fin.coe_castSucc,h,sum_ite_eq',mem_univ,if_true,
        Fin.val_succ,pow_succ]
      ring
  rw [fac,det_mul,bd,mul_one]

def cofactor {n : ℕ} (z : Fin (n+1) → R) (i : Fin (n+1)) :=
  (-1:R)^(i.val+n) * (vandermonde (z ∘ i.succAbove)).det

/-- Cleared partial fractions. Both sides are polynomials, even for
repeated nodes and over a ring with zero divisors. -/
theorem cleared {n : ℕ} (z : Fin (n+1) → R) (T : R) :
    (vandermonde z).det = ∑ i, cofactor z i*(z i)^n*
      ∏ j : Fin n, (1+T*z (i.succAbove j)) := by
  rw [←changed_det z T,det_succ_column _ (Fin.last n)]
  apply sum_congr rfl;intro i _
  have he : (changed z T).submatrix i.succAbove (Fin.last n).succAbove =
      Matrix.of (fun (a b : Fin n) => (1+T*z (i.succAbove a))*
        (vandermonde (z ∘ i.succAbove) a b)) := by
    ext a b
    simp [changed,Fin.succAbove_last,vandermonde]
  rw [he,det_mul_column]
  simp only [changed,of_apply,if_true,cofactor,Fin.val_last]
  ring

open PowerSeries
local notation "Cₛ" => PowerSeries.C R
local notation "Xₛ" => (PowerSeries.X : PowerSeries R)

/-- The denominator D(z,X) of a suffix inversion. -/
def lower (c z : R) : PowerSeries R := 1+(Cₛ c*Xₛ-1)*Cₛ z

/-- Expansion of the reciprocal of the lower factor, with u=(1-z)⁻¹. -/
def reciprocal (c z u : R) : PowerSeries R :=
  PowerSeries.mk fun b => u * (z*(-c*u))^b

theorem reciprocal_spec (c z u : R) (hu : (1-z)*u=1) :
    lower c z * reciprocal c z u = 1 := by
  have eq : lower c z = Cₛ (1-z) + Cₛ (c*z)*Xₛ := by
    simp only [lower,map_sub,map_one,map_mul];ring
  rw [eq,add_mul]
  apply PowerSeries.ext; intro d
  cases d with
  | zero =>
    rw [map_add,coeff_C_mul,mul_assoc,coeff_C_mul]
    simp [reciprocal,hu,coeff_zero_eq_constantCoeff]
  | succ d =>
    rw [map_add,coeff_C_mul,mul_assoc,coeff_C_mul,coeff_succ_X_mul]
    simp only [reciprocal,coeff_mk,pow_succ,coeff_one,Nat.succ_ne_zero,if_false]
    linear_combination (z * (-c*u))^d * (z * (-c*u)) * hu

private theorem map_cofactor {S : Type*} [CommRing S] (φ : R →+* S)
    {n : ℕ} (z : Fin (n+1) → R) (i : Fin (n+1)) :
    φ (cofactor z i) = cofactor (φ ∘ z) i := by
  simp only [cofactor, Matrix.det_vandermonde, map_mul,map_neg,map_one,map_pow,map_prod,map_sub,Function.comp_apply]

private theorem map_vand {S : Type*} [CommRing S] (φ : R →+* S) {n : ℕ} (z : Fin n → R) :
    φ (vandermonde z).det = (vandermonde (φ ∘ z)).det := by
  simp only [Matrix.det_vandermonde,map_prod,map_sub,Function.comp_apply]

theorem resolvents {n : ℕ} (c : R) (z u : Fin (n+1) → R)
    (hu : ∀ i, (1-z i)*u i=1) :
    Cₛ (vandermonde z).det * (∏ i, reciprocal c (z i) (u i)) =
      ∑ i, Cₛ (cofactor z i*(z i)^n)*reciprocal c (z i) (u i) := by
  have h := cleared (Cₛ ∘ z) (Cₛ c * Xₛ - 1)
  rw [←map_vand] at h
  rw [h,sum_mul]
  apply sum_congr rfl;intro i _
  rw [Fin.prod_univ_succAbove (fun j => reciprocal c (z j) (u j)) i,←map_cofactor,map_mul,map_pow]
  let g := fun j : Fin n => lower c (z (i.succAbove j))
  let f := fun j : Fin n => reciprocal c (z (i.succAbove j)) (u (i.succAbove j))
  have cancel : (∏ j, g j)*(∏ j, f j)=1 := by
    rw [←prod_mul_distrib];simp [g,f,reciprocal_spec,hu]
  change _ * _ * (∏ j, g j) * (_ * ∏ j, f j) = _
  calc
    _ = Cₛ (cofactor z i)*(Cₛ (z i))^n * reciprocal c (z i) (u i) * ((∏ j,g j)*(∏ j,f j)) := by
      simp only [Function.comp_apply];ring
    _ = _ := by rw [cancel,mul_one]

/-- The numerator of the product of all the suffix scattering ratios is
a polynomial in the removed particle's variable X of degree at most its size. -/
def upper {n : ℕ} (c : R) (z : Fin n → R) : Polynomial R :=
  ∏ i, (1 - Polynomial.C (1-c*z i)*Polynomial.X)

theorem upper_degree {n : ℕ} (c : R) (z : Fin n → R) : (upper c z).natDegree≤n := by
  refine (Polynomial.natDegree_prod_le _ _).trans ?_
  calc
    _ ≤ ∑ _i : Fin n, 1 := by
      apply sum_le_sum;intro i _
      refine (Polynomial.natDegree_sub_le _ _).trans (max_le (by simp) ?_)
      exact (Polynomial.natDegree_mul_le).trans (by rw [Polynomial.natDegree_C];simp [Polynomial.natDegree_X_le])
    _ = _ := by simp

private theorem node_divides {n d : ℕ} (c z u : R) (P : Polynomial R) (hd : P.natDegree≤n+1):
    z^d ∣ z^n*coeff R (d+1) ((P:PowerSeries R)*reciprocal c z u) := by
  rw [coeff_mul,mul_sum]
  apply dvd_sum;intro a ha
  have add := Finset.mem_antidiagonal.mp ha
  rw [Polynomial.coeff_coe]
  by_cases small : a.1 ≤ n+1
  · have enough : d ≤ n+a.2 := by omega
    have dv := pow_dvd_pow z enough
    apply dv.trans
    simp only [reciprocal,coeff_mk,mul_pow]
    exact ⟨P.coeff a.1*u*(-c*u)^a.2,by rw [pow_add];ring⟩
  · simp [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hd (lt_of_not_ge small))]

/-- For every d≥0, the coefficient of X^(d+1) of the actual suffix scattering
product times its Vandermonde is a sum of terms divisible by the d-th power
of the corresponding spectator. No disjointness assumption on the nodes. -/
theorem positive_coefficient {n : ℕ} (c : R) (z u : Fin (n+1) → R)
    (hu : ∀ i, (1-z i)*u i=1) (d : ℕ) :
    ∃ B : Fin (n+1) → R,
      coeff R (d+1) (Cₛ (vandermonde z).det *
        ((upper c z : Polynomial R) : PowerSeries R) * ∏ i, reciprocal c (z i) (u i)) =
          ∑ i, (z i)^d*B i := by
  let p := upper c z
  have split : Cₛ (vandermonde z).det*(p:PowerSeries R)*(∏ i, reciprocal c (z i) (u i)) =
      ∑ i, Cₛ (cofactor z i*(z i)^n)*((p:PowerSeries R)*reciprocal c (z i) (u i)) := by
    calc
      _ = (p:PowerSeries R)*(Cₛ (vandermonde z).det * ∏ i, reciprocal c (z i) (u i)) := by ring
      _ = _ := by rw [resolvents c z u hu,mul_sum];apply sum_congr rfl;intro i _;ring
  rw [split,map_sum]
  simp only [coeff_C_mul]
  have H (i) : z i^d ∣ z i^n*coeff R (d+1) ((p:PowerSeries R)*reciprocal c (z i) (u i)) :=
    node_divides c _ _ _ (upper_degree c z)
  choose v hv using H
  refine ⟨fun i => cofactor z i*v i,?_⟩
  apply sum_congr rfl;intro i _
  rw [mul_assoc,hv];ring

end
end GogMagog.GogTerminalPartial
