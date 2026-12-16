import GogMagog.GogFrozenOrbit

/-! The right hand side of (A8) transforms by the sign under every
permutation of its independent spectral coordinates. -/
namespace GogMagog.GogTargetPermutation
open Finset Matrix GogFold TowerReduction ConcreteWeight IOTZProof EvenDeterminants
open private vand_coords dv_ne_zero from GogMagog.FoldComparison
noncomputable section

private def y (k : ℕ) (i : ℕ) := Reflection.v (node k i)
private def U (k : ℕ) := ∏ i∈range k,y k i
private def rsign {k : ℕ} (π : Equiv.Perm (Fin k)) : Marked k := ((Equiv.Perm.sign π : ℤ):Marked k)
private def evenDet (r : ℕ) := H r 0 (y (2*r))
private def oddDet (r : ℕ) := oddUnmarked r (fun j => y (2*r+1) (oddIndex r j))

private theorem yn {k : ℕ} (i : Fin k) : y k i=Reflection.v (z k i) := by
  rw [y,node_of_lt i.isLt]

private theorem ymap {k : ℕ} (π : Equiv.Perm (Fin k)) (φ : Marked k →+* Marked k)
    (xvar : ∀ i,φ (z k i)=z k (π i)) (i : Fin k) : φ (y k i)=y k (π i) := by
  rw [yn,yn];simp only [Reflection.v,Reflection.bar,map_mul,map_sub,map_one,xvar]

private theorem umap {k : ℕ} (π : Equiv.Perm (Fin k)) (φ : Marked k →+* Marked k)
    (xvar : ∀ i,φ (z k i)=z k (π i)) : φ (U k)=U k := by
  simp only [U,←Fin.prod_univ_eq_prod_range,map_prod,ymap π φ xvar]
  exact Equiv.prod_comp π (fun i : Fin k => y k i)

private theorem signmap {k : ℕ} (π : Equiv.Perm (Fin k)) (φ : Marked k →+* Marked k)
    (xvar : ∀ i,φ (z k i)=z k (π i)) : φ (signs k)=signs k := by
  simp only [signs,map_prod,map_sub,map_mul,map_one,map_ofNat,xvar]
  exact Equiv.prod_comp π (fun i => 2*z k i-1)

private theorem even_map (r : ℕ) (π : Equiv.Perm (Fin (2*r))) (φ : Marked (2*r) →+* Marked (2*r))
    (xvar : ∀ i,φ (z _ i)=z _ (π i)) : φ (evenDet r)=rsign π*evenDet r := by
  unfold evenDet H EvenDeterminants.alternant rsign
  rw [RingHom.map_det,←det_permute π]
  apply congrArg det;ext i j
  simp only [RingHom.mapMatrix_apply,Matrix.map_apply,apply_ite φ,map_mul,map_pow,map_sub,map_one,
    map_zero,J,map_div₀,ymap π φ xvar,submatrix_apply,id_eq]

private theorem odd_map (r : ℕ) (π : Equiv.Perm (Fin (2*r+1))) (φ : Marked (2*r+1) →+* Marked (2*r+1))
    (xvar : ∀ i,φ (z _ i)=z _ (π i)) : φ (oddDet r)=rsign π*oddDet r := by
  let τ := (oddIndex r).symm.permCongr π
  have s : Equiv.Perm.sign τ=Equiv.Perm.sign π := Equiv.Perm.sign_permCongr _ _
  have atτ (i : OddCol r) : oddIndex r (τ i)=π (oddIndex r i) := by simp [τ,Equiv.permCongr_apply]
  unfold oddDet oddUnmarked rsign
  rw [RingHom.map_det,←s,←det_permute τ]
  apply congrArg det;ext i j
  rcases j with j|j <;> simp only [RingHom.mapMatrix_apply,Matrix.map_apply,Matrix.of_apply,
    submatrix_apply,id_eq,Sum.elim_inl,Sum.elim_inr,J,map_mul,map_pow,map_div₀,map_sub,map_one,ymap π φ xvar,atτ]

private theorem even_form (r : ℕ) (hr : 0<r) :
    target (2*r)=(-1:Marked (2*r))^((2*r).choose 2)*
      ((-1)^(r*(r-1)/2)*(U (2*r))^(2*r-2)*evenDet r)*signs (2*r) := by
  rw [target,A3_zero_coordinates _ hr,vand_coords]
  change _*dV _*(_*(U _)^_ / dV _ *evenDet r)*_=_
  rw [div_eq_mul_inv]
  have d:=mul_inv_cancel₀ (dv_ne_zero (2*r))
  linear_combination (-1:Marked (2*r))^((2*r).choose 2)*(-1)^(r*(r-1)/2)*
    U (2*r)^(2*r-2)*evenDet r*signs (2*r)*d

private theorem odd_form (r : ℕ) :
    target (2*r+1)=(-1:Marked (2*r+1))^((2*r+1).choose 2)*
      ((-1)^(r*(r-1)/2)*(U (2*r+1))^(2*r)/U (2*r+1)*oddDet r)*signs (2*r+1) := by
  rw [target,A3_zero_odd_coordinates,vand_coords]
  change _*dV _*(_*(U _)^_ / (U _*dV _) *oddDet r)*_=_
  simp only [div_eq_mul_inv,_root_.mul_inv_rev]
  have d:=mul_inv_cancel₀ (dv_ne_zero (2*r+1))
  linear_combination (-1:Marked (2*r+1))^((2*r+1).choose 2)*(-1)^(r*(r-1)/2)*
    U (2*r+1)^(2*r)*(U (2*r+1))⁻¹*oddDet r*signs (2*r+1)*d

theorem target_map {k : ℕ} (hk : 0<k) (π : Equiv.Perm (Fin k)) (φ : Marked k →+* Marked k)
    (xvar : ∀ i,φ (z k i)=z k (π i)) :
    φ (target k)=((Equiv.Perm.sign π:ℤ):Marked k)*target k := by
  change _=rsign π*_
  rcases Nat.even_or_odd k with ⟨r,e⟩|⟨r,e⟩
  · obtain rfl : k=2*r := by omega
    rw [even_form r (by omega)]
    simp only [map_mul,map_pow,map_neg,map_one,umap π φ xvar,even_map r π φ xvar,signmap π φ xvar]
    ring
  · obtain rfl : k=2*r+1 := by omega
    rw [odd_form r]
    simp only [map_mul,map_pow,map_neg,map_one,map_div₀,umap π φ xvar,odd_map r π φ xvar,signmap π φ xvar]
    ring

end
end GogMagog.GogTargetPermutation
