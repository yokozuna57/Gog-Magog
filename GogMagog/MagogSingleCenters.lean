import GogMagog.MagogEdgeCenters

/-! Fixed-center balance for every separated Magog Laurent monomial. -/
namespace GogMagog.MagogCollision
open Polynomial Finset Residue
noncomputable section
variable {F : Type} [Field F]
open private split_pow from GogMagog.MagogDoubleResidue
open private one_sub_X from GogMagog.MagogCollisionResidue

theorem mono_centers (T v : ℤ) (decay : T≤ -2) :
    atPoint (0:F) (mono T v RatFunc.X)+atPoint 1 (mono T v RatFunc.X)=0 := by
  classical
  let e:=T-v
  let n:=(-v).toNat
  let l:=(-e).toNat
  let p : F[X]:=C ((-1:F)^l)*(X^v.toNat*(1-X)^e.toNat)
  let q : F[X]:=X^n*(X-1)^l
  let g : F → ℕ := fun t => if t=0 then n else l
  have f : mono T v RatFunc.X = algebraMap F[X] (RatFunc F) p/algebraMap _ _ q := by
    have sign : ((1-(RatFunc.X:RatFunc F))^l)⁻¹=(-1)^l*((RatFunc.X-1)^l)⁻¹ := by
      rw [show (1-(RatFunc.X:RatFunc F))=(-1)*(RatFunc.X-1) by ring,mul_pow,mul_inv_rev]
      simp only [←inv_pow,inv_neg,inv_one,mul_comm]
    unfold mono
    rw [split_pow v RatFunc.X RatFunc.X_ne_zero,split_pow (T-v) (1-RatFunc.X) one_sub_X]
    dsimp only [p,q]
    simp only [div_eq_mul_inv,map_mul,map_pow,map_sub,map_one,RatFunc.algebraMap_C,RatFunc.algebraMap_X,map_neg,mul_inv_rev]
    change _ * (_ * ((1-RatFunc.X)^l)⁻¹) = _
    rw [sign];ring
  have nz : (X-1 : F[X])≠0 := by simpa using X_sub_C_ne_zero (1:F)
  have degq : q.natDegree=n+l := by
    simp [q,natDegree_mul,Polynomial.X_ne_zero,nz,pow_ne_zero,
      show (X-1 : F[X]).natDegree=1 by simpa using natDegree_X_sub_C (1:F)]
  have n1 : (1-X:F[X]).natDegree ≤ 1 := (natDegree_sub_le ..).trans (by simp)
  have r : ((1-X:F[X])^e.toNat).natDegree≤e.toNat := by
    rw [natDegree_pow];simpa using Nat.mul_le_mul_left e.toNat n1
  have degp : p.natDegree≤v.toNat+e.toNat := (natDegree_C_mul_le ..).trans
        (natDegree_mul_le.trans (Nat.add_le_add (natDegree_X_pow_le _) r))
  have inf:=infinity_of_degree_gap p q (by rw [degq];dsimp [e,n,l] at *;omega)
  have bal:=split_denominator ({0,1}:Finset F) g p
  have denom : (∏ z∈({0,1}:Finset F),(RatFunc.X-RatFunc.C z)^(g z))=algebraMap F[X] (RatFunc F) q := by
    simp [q,g]
  unfold net at bal
  simp only [AddMonoidHom.add_apply,AddMonoidHom.finset_sum_apply,denom,inf,add_zero] at bal
  simpa [←f] using bal

theorem single_row_centers (m w h a b : ℕ) (i : Fin (w+1)) :
    let R:=jet m w h b a i (RatFunc.X : RatFunc F)
    atPoint 0 R = -atPoint 1 R := by
  dsimp only
  have hu:=jet_mem m w h b a i (RatFunc.X : RatFunc F) RatFunc.X_ne_zero one_sub_X
  generalize jet m w h b a i (RatFunc.X : RatFunc F)=p at hu ⊢
  apply eq_neg_of_add_eq_zero_left
  induction hu using AddSubgroup.closure_induction with
  | mem x hx => obtain ⟨e,_,rfl⟩:=hx;exact mono_centers _ _ (by omega)
  | one => simp
  | mul x z _ _ hx hz =>simp only [map_add];linear_combination hx+hz
  | inv x _ hx =>simp only [map_neg];linear_combination -hx

end
end GogMagog.MagogCollision
