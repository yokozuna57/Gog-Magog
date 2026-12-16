import GogMagog.BranchingSpecialization
import Mathlib.Topology.Algebra.Field
import Mathlib.Topology.Algebra.Ring.Basic
import Mathlib.Topology.Algebra.Constructions
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.BigOperators

/-! Polynomial regularity of the normalized alternant, via division by the
monic nodal polynomial. This uses no division by a coordinate difference. -/
namespace GogMagog.RowBranching
open Finset Equiv Matrix Polynomial
noncomputable section

private theorem det_dvd_alternant {R : Type*} [CommRing R] [Nontrivial R]
    {n : ℕ} (x : Fin n → R) (m : Fin n → ℕ) :
    (vandermonde x).det ∣ (Matrix.of (fun i j => x i ^ m j)).det := by
  cases n with
  | zero => simp
  | succ n =>
    let N : R[X] := ∏ i : Fin (n+1), (X-C (x i))
    have mon : N.Monic := monic_prod_of_monic _ _ (fun i _ => monic_X_sub_C _)
    have deg : N.natDegree = n+1 := by simp [N]
    have ne1 : N≠1 := by intro e; rw [e,natDegree_one] at deg; omega
    let f (j : Fin (n+1)) := X^(m j) %ₘ N
    let A := Matrix.of (fun (i j : Fin (n+1)) => (f j).coeff i.val)
    have hprod : Matrix.of (fun i j => x i ^ m j) = vandermonde x * A := by
      ext i j
      have root : N.eval (x i) = 0 := by
        simp only [N,eval_prod,eval_sub,eval_X,eval_C]
        exact prod_eq_zero (mem_univ i) (sub_self _)
      have h := Polynomial.eval₂_modByMonic_eq_self_of_root (p:=X^(m j)) (f:=RingHom.id R) mon root
      change (f j).eval (x i) = (X^(m j)).eval (x i) at h
      rw [eval_pow,eval_X] at h
      have hb : (f j).natDegree < n+1 := deg ▸ natDegree_modByMonic_lt _ mon ne1
      rw [Matrix.of_apply,←h,eval_eq_sum_range' hb,←Fin.sum_univ_eq_sum_range,Matrix.mul_apply]
      apply sum_congr rfl; intro k _
      simp [A,vandermonde,mul_comm]
    exact ⟨A.det,by rw [hprod,Matrix.det_mul]⟩

private def polyAlt {R : Type*} [CommRing R] {n : ℕ} (x : Fin n → R)
    (P : MvPolynomial (Fin n) ℤ) : R :=
  ∑ σ : Perm (Fin n), ((↑(Perm.sign σ):ℤ):R)*
    MvPolynomial.eval₂Hom (Int.castRingHom R) (fun j => x (σ j)) P

/-- Every polynomial alternant has its Vandermonde factor already over the
coefficient ring. The tuple may have repeated coordinates. -/
theorem vand_dvd_polyAlt {R : Type*} [CommRing R] [Nontrivial R] {n : ℕ}
    (x : Fin n → R) (P : MvPolynomial (Fin n) ℤ) :
    (vandermonde x).det ∣ polyAlt x P := by
  classical
  let M (s : Fin n →₀ ℕ) := Matrix.of (fun i j => x i ^ s j)
  have e : polyAlt x P = ∑ s ∈ P.support, ((P.coeff s : ℤ) : R) * (M s).det := by
    unfold polyAlt
    conv_lhs => arg 2; intro σ; arg 2; arg 2; rw [P.as_sum]
    simp only [map_sum, Finset.mul_sum,MvPolynomial.eval₂Hom_monomial]
    rw [sum_comm]
    apply sum_congr rfl; intro s _
    rw [Matrix.det_apply',mul_sum]
    apply sum_congr rfl; intro σ _
    rw [Finsupp.prod_fintype _ _ (by simp)]
    change ((↑(Perm.sign σ):ℤ):R)*(((P.coeff s:ℤ):R)*_) = ((P.coeff s:ℤ):R)*(((↑(Perm.sign σ):ℤ):R)*_)
    simp [M,mul_left_comm]
  rw [e]
  apply dvd_sum; intro s _
  exact dvd_mul_of_dvd_right (det_dvd_alternant x fun j => s j) _

variable {K : Type*} [Field K]

end
end GogMagog.RowBranching
