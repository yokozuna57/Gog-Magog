import GogMagog.GeneralAlternantFactor
import GogMagog.GeneralCollisionCoordinates

/-! A mixed-denominator-free representative of the actual initial Pfaffian. -/
namespace GogMagog.GeneralCollision
open Matrix Polynomial Finset GeneralAlternantFactor IOTZProof
noncomputable section
variable {K : Type*} [Field K]
open private clearH_eq from GogMagog.OrbitInitial

def regularInitial (k : ℕ) (p : K) (u : ℕ → K) :=
  (-1:K)^((k/2)*(k/2-1)/2) *
    cofactor (fun i : Fin k => u i) (fun j =>
      OrbitInitial.clearH k j.val (C (p*(p-1))) (X:K[X])) /
    (∏ i ∈ range k, ((u i)^(k+2)*Reflection.boundary p (u i)))

private theorem H_clearing (k : ℕ) (t : K) (u : ℕ → K) (nz : ∀ i<k,u i≠0) :
    (∏ i ∈ range k, u i ^ (2*k)) * H k t u =
      EvenDeterminants.vand k u *
        cofactor (fun i : Fin k => u i) (fun j =>
          OrbitInitial.clearH k j.val (C t) (X:K[X])) := by
  let A := Matrix.of fun (i j : Fin k) =>
    if j.val<k/2 then (1-t*(u i)^2)*EvenDeterminants.J (u i)^j.val
    else u i*EvenDeterminants.J (u i)^(j.val-k/2)
  have rows : of (fun i j : Fin k => u i ^ (2*k)*A i j) =
      of (fun i j : Fin k => OrbitInitial.clearH k j.val t (u i)) := by
    ext i j
    rw [of_apply,of_apply,clearH_eq k j.val j.isLt t (u i) (nz _ i.isLt)]
    by_cases h : j.val<k/2
    · simp only [A,of_apply,h,if_true,OrbitInitial.ℓ]
      change _ = _ * ((1-t*(u i)^2)/(u i) * EvenDeterminants.J (u i)^_)
      field_simp [nz _ i.isLt]
      ring
    · simp only [A,of_apply,h,if_false]
      change _ = _ * EvenDeterminants.J (u i)^_
      ring
  rw [←Fin.prod_univ_eq_prod_range]
  change (∏ i : Fin k,u i^(2*k)) * A.det = _
  rw [←det_mul_column]
  rw [rows,cleared_H_factor,det_vandermonde,EvenDeterminants.vand,pair_fin]

/-- Cancels the entire invariant Vandermonde from the normalized determinant.
The result on the right has only one-variable denominator factors. -/
theorem regularInitial_eq (k : ℕ) (p : K) (u : ℕ → K) (nz : ∀ i<k,u i≠0)
    (vd : EvenDeterminants.vand k u≠0) :
    initial k p u = regularInitial k p u := by
  let W := ∏ i ∈ range k, u i
  let B := ∏ i ∈ range k, Reflection.boundary p (u i)
  let V := EvenDeterminants.vand k u
  let N := cofactor (fun i : Fin k => u i) (fun j =>
    OrbitInitial.clearH k j.val (C (p*(p-1))) (X:K[X]))
  let s := (-1:K)^((k/2)*(k/2-1)/2)
  have wn : W≠0 := prod_ne_zero_iff.mpr (fun i hi => nz i (mem_range.mp hi))
  have hc := H_clearing k (p*(p-1)) u nz
  rw [prod_pow] at hc
  change W^(2*k)*H k (p*(p-1)) u=V*N at hc
  have phase : W^((k:ℤ)-2) = W^(2*k)/W^(k+2) := by
    rw [←zpow_natCast,←zpow_natCast,←zpow_sub₀ wn]
    congr 1; omega
  simp only [initial,regularInitial,rowWeight,prod_div_distrib,prod_zpow,prod_mul_distrib,prod_pow]
  change s*(W^((k:ℤ)-2)/B)*H k (p*(p-1)) u/V=s*N/(W^(k+2)*B)
  rw [phase]
  calc
    _ = (s/(W^(k+2)*B))*(W^(2*k)*H k (p*(p-1)) u)/V := by ring
    _ = (s*N/(W^(k+2)*B))*(V/V) := by rw [hc]; ring
    _ = _ := by rw [div_self vd,mul_one]

/-- The original marked Pfaffian itself, over the independent-coordinate
field, has the explicit mixed-denominator-free representative above. -/
theorem physical_regularInitial (k : ℕ) (hk : 0<k) :
    ConcreteKernels.initialFactor (ConcreteWeight.z k) (ConcreteWeight.P k) =
      regularInitial k (ConcreteWeight.P k) (fun i => Reflection.v (node k i)) := by
  rw [←initial_coordinates k hk]
  apply regularInitial_eq _ _ _ (fun i hi => nonzero_node i hi)
  rw [EvenDeterminants.vand,pair_fin]
  apply prod_ne_zero_iff.mpr; intro i _
  apply prod_ne_zero_iff.mpr; intro j hj
  rw [node_of_lt i.isLt,node_of_lt j.isLt]
  exact sub_ne_zero.mpr ((two_nodes i j (mem_Ioi.mp hj).ne).1).symm

end
end GogMagog.GeneralCollision
