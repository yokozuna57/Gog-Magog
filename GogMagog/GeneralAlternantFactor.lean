import GogMagog.GeneralCollisionKernel
import GogMagog.GogTwoOrbitZeros

/-! Polynomial Vandermonde quotients of the actual Z and H determinants.
Division is only by a monic polynomial in an auxiliary indeterminate, so
the cofactors remain defined when arbitrarily many spectral nodes coincide. -/
namespace GogMagog.GeneralAlternantFactor
open Matrix Polynomial Finset
noncomputable section
variable {R K : Type*} [CommRing R] [Nontrivial R] [Field K] {k : ℕ}

private def nodes (u : Fin k → R) : R[X] := ∏ i, (X-C (u i))

def cofactor (u : Fin k → R) (f : Fin k → R[X]) : R :=
  (Matrix.of fun i j : Fin k => ((f j) %ₘ nodes u).coeff i).det

/-- A polynomial quotient for every evaluation determinant, including repeated nodes. -/
theorem factor (u : Fin k → R) (f : Fin k → R[X]) :
    (Matrix.of fun i j => (f j).eval (u i)).det = (vandermonde u).det * cofactor u f := by
  have mon : (nodes u).Monic := monic_prod_of_monic _ _ (fun i _ => monic_X_sub_C (u i))
  have deg : (nodes u).degree = k := by
    rw [degree_eq_natDegree mon.ne_zero]
    simp [nodes]
  have root (i : Fin k) : (nodes u).eval (u i) = 0 := by
    simp only [nodes,eval_prod,eval_sub,eval_X,eval_C]
    exact prod_eq_zero (mem_univ i) (sub_self _)
  have mat_eq : (Matrix.of fun i j => (f j).eval (u i)) =
      vandermonde u * Matrix.of (fun i j : Fin k => ((f j)%ₘ nodes u).coeff i) := by
    ext i j
    let p := (f j)%ₘ nodes u
    have degp : p.degree < k := deg ▸ degree_modByMonic_lt (f j) mon
    have ev : p.eval (u i) = (f j).eval (u i) := by
      dsimp [p]
      rw [modByMonic_eq_sub_mul_div _ mon,eval_sub,eval_mul,root,zero_mul,sub_zero]
    rw [of_apply, ←ev,mul_apply]
    simp only [vandermonde,of_apply]
    have val := Polynomial.sum_fin (fun j (c:R) => c*(u i)^j) (by simp) degp
    simpa only [p,eval,eval₂,RingHom.id_apply,mul_comm] using val.symm
  rw [mat_eq,det_mul]
  rfl

/-- The entire power-cleared Z_l has the reflection factors and all diagonal
factors simultaneously, with a cofactor computed by polynomial operations. -/
theorem Z_factor (p q : K) (m : ℕ) (z : Fin k → K)
    (hz : ∀ i, z i≠0) (hb : ∀ i, 1-z i≠0) :
    (∏ i, (ConcreteWeight.v (z i))^m) *
      ConcreteWeight.altDet z (ConcreteWeight.oneBody p q (-(m:ℤ))) =
    (∏ i, (z i-(1-z i))) * (vandermonde (fun i => ConcreteWeight.v (z i))).det *
      cofactor (fun i => ConcreteWeight.v (z i)) (fun j => GogTwoOrbitZeros.row p q m j.val) := by
  let u := fun i => ConcreteWeight.v (z i)
  let f := fun j : Fin k => GogTwoOrbitZeros.row p q m j.val
  let g := ConcreteWeight.oneBody p q (-(m:ℤ))
  let A : Matrix (Fin k) (Fin k) K := of fun i j =>
    g (z i)*(z i)^j.val-g (1-z i)*(1-z i)^j.val
  have trans : ConcreteWeight.altDet z g = A.det := det_transpose A
  have rows : (of (fun i j => (u i)^m*A i j)) =
      (of (fun i j => (z i-(1-z i)) * (f j).eval (u i))) := by
    ext i j
    exact GogTwoOrbitZeros.row_clear p q (z i) m j.val (hz i) (hb i)
  rw [trans, ←det_mul_column (fun i => (u i)^m) A]
  change (of _).det = _
  rw [rows, show (of (fun i j => (z i-(1-z i)) * (f j).eval (u i))).det =
      _ from det_mul_column _ (of (fun i j => (f j).eval (u i))),factor]
  ring

/-- The cleared H determinant has a polynomial Vandermonde quotient in every
width; no distinctness, smoothness or genericity of the nodes is required. -/
theorem cleared_H_factor (t : R) (u : Fin k → R) :
    (of (fun i j : Fin k => OrbitInitial.clearH k j.val t (u i))).det =
      (vandermonde u).det * cofactor u
        (fun j => OrbitInitial.clearH k j.val (C t) (X:R[X])) := by
  let f := fun j : Fin k => OrbitInitial.clearH k j.val (C t) (X:R[X])
  have eval (i j : Fin k) : (f j).eval (u i) = OrbitInitial.clearH k j.val t (u i) := by
    by_cases h : j.val < k/2 <;> simp [f,OrbitInitial.clearH,h]
  simpa only [eval] using factor u f

end
end GogMagog.GeneralAlternantFactor
