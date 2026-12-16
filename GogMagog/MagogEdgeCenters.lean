import GogMagog.MagogDoubleResidue
import GogMagog.ReciprocalDegree

/-! The inner center can be reflected on each actual Magog Schur edge.
The outer center is arbitrary, with no avoidance condition at a collision. -/
namespace GogMagog.MagogCollision
open Polynomial Residue Finset
noncomputable section
variable {F : Type} [Field F]
open private split_pow numerator from GogMagog.MagogDoubleResidue
open private one_sub_X from GogMagog.MagogCollisionResidue

private theorem three_poles (T u : ℤ) (hT : T≤ -2) (y : F) (hy : y≠0) (h1 : y⁻¹≠1) :
    let f:=mono T u RatFunc.X * schurEdge y
    atPoint 0 f + atPoint 1 f + atPoint y⁻¹ f=0 := by
  classical
  let v:=T-u
  let a:=y⁻¹
  have ha1 : a≠1 := h1
  have h0 : a≠0 := inv_ne_zero hy
  let n:=(-u).toNat
  let l:=(-v).toNat
  let W:F:=(-y)⁻¹*(-1)^l
  let p:=C W*(X^u.toNat*(1-X)^v.toNat)*(C y-X)
  let q:F[X]:=X^n*(X-1)^l*(X-C a)
  let g : F → ℕ:=fun t => if t=0 then n else if t=1 then l else 1
  have f : mono T u RatFunc.X * schurEdge y =
      algebraMap F[X] (RatFunc F) p/algebraMap _ _ q := by
    have nz : RatFunc.C y≠0 := by simpa only [map_zero] using RatFunc.C.injective.ne hy
    have wall : 1-RatFunc.X*RatFunc.C y=RatFunc.C (-y)*(RatFunc.X-RatFunc.C a) := by
      dsimp [a];rw [map_neg,map_inv₀];field_simp [nz];ring
    have e : ((1-(RatFunc.X:RatFunc F))^l)⁻¹=(-1)^l*((RatFunc.X-1)^l)⁻¹ := by
      rw [show (1-(RatFunc.X:RatFunc F))=(-1)*(RatFunc.X-1) by ring,mul_pow,mul_inv_rev]
      simp only [←inv_pow,inv_neg,inv_one,mul_comm]
    unfold mono schurEdge
    rw [wall,split_pow u RatFunc.X RatFunc.X_ne_zero,split_pow (T-u) (1-RatFunc.X) one_sub_X]
    dsimp only [p,q,W]
    simp only [div_eq_mul_inv,map_mul,map_inv₀,map_pow,map_sub,map_one,RatFunc.algebraMap_C,RatFunc.algebraMap_X,map_neg,mul_inv_rev]
    change _ * (_ * ((1-RatFunc.X)^l)⁻¹) * _ = _
    rw [e];ring
  have degq : q.natDegree=n+l+1 := by
    let a0:F[X]:=X
    have nz : (X-1 : F[X])≠0 := by simpa using X_sub_C_ne_zero (1:F)
    simp [q,natDegree_mul,Polynomial.X_ne_zero,nz,pow_ne_zero,mul_ne_zero,X_sub_C_ne_zero,
      show (X-1 : F[X]).natDegree=1 by simpa using natDegree_X_sub_C (1:F)]
  have degp : p.natDegree≤u.toNat+v.toNat+1 := by
    have n1 : (1-X:F[X]).natDegree ≤ 1 := (natDegree_sub_le ..).trans (by simp)
    have n2 : (C y-X).natDegree ≤ 1 := (natDegree_sub_le ..).trans (by simp)
    have r : ((1-X:F[X])^v.toNat).natDegree≤v.toNat := by
      rw [natDegree_pow];simpa using Nat.mul_le_mul_left v.toNat n1
    exact (natDegree_mul_le (p:=C W*(X^u.toNat*(1-X)^v.toNat)) (q:=C y-X)).trans
      (Nat.add_le_add ((natDegree_C_mul_le ..).trans (natDegree_mul_le.trans
        (Nat.add_le_add (natDegree_X_pow_le _) r))) n2)
  have zero := infinity_of_degree_gap p q (by rw [degq];dsimp [v,n,l] at *;omega)
  let S : Finset F:={0,1,a}
  have de : (∏ z ∈ S,(RatFunc.X-RatFunc.C z)^(g z))=algebraMap F[X] (RatFunc F) q := by
    simp [S,g,q,h0,ha1,h0.symm,ha1.symm,mul_assoc]
  have bal:=split_denominator S g p
  unfold net at bal
  simp only [AddMonoidHom.add_apply,AddMonoidHom.finset_sum_apply,de,zero,add_zero] at bal
  rw [←f] at bal
  dsimp only
  simpa [S,h0,ha1,h0.symm,ha1.symm,add_assoc] using bal

private theorem row_poles (m w h b a : ℕ) (i : Fin (w+1)) (y : F) (hy : y≠0) (h1 : y⁻¹≠1) :
    let R:=jet m w h b a i (RatFunc.X : RatFunc F)*schurEdge y
    atPoint 0 R+ atPoint 1 R + atPoint y⁻¹ R=0 := by
  dsimp only
  have hu:=jet_mem m w h b a i (RatFunc.X : RatFunc F) RatFunc.X_ne_zero one_sub_X
  generalize jet m w h b a i (RatFunc.X : RatFunc F)=p at hu ⊢
  induction hu using AddSubgroup.closure_induction with
  | mem x hx =>
    obtain ⟨e,_,rfl⟩:=hx
    exact three_poles _ _ (by omega) _ hy h1
  | one => simp
  | mul x z _ _ hx hz =>simp only [add_mul,map_add];linear_combination hx+hz
  | inv x _ hx => simp only [neg_mul,map_neg];linear_combination -hx

/-- The oriented contributions from x=0 and x=1 agree after taking the
partner residue at *any* finite c, also for c=1 where the moving pole collides. -/
theorem edge_center_change (m w h a₁ a₂ b₁ b₂ : ℕ) (i j : Fin (w+1))
    (hb₁ : b₁≤h) (hb₂ : b₂≤h) (c : F) :
    let Y:RatFunc F:=RatFunc.X
    let W:=jet m w h b₁ a₁ i RatFunc.X*schurEdge Y
    let H:=jet m w h b₂ a₂ j Y
    atPoint c (atPoint 0 W * H) = -atPoint c (atPoint 1 W * H) := by
  dsimp only
  have hn : (RatFunc.X : RatFunc F)⁻¹ ≠1 := fun eq => one_sub_X (sub_eq_zero.mpr (inv_eq_one.mp eq).symm)
  have r:=row_poles m w h b₁ a₁ i (RatFunc.X:RatFunc F) RatFunc.X_ne_zero hn
  have e:=congrArg (fun v => atPoint c (v*jet m w h b₂ a₂ j (RatFunc.X : RatFunc F))) r
  simp only [add_mul,map_add,zero_mul,map_zero,iterated_edge_zero _ _ _ _ _ _ _ _ _ hb₁ hb₂ c,add_zero] at e
  exact eq_neg_of_add_eq_zero_left e

end
end GogMagog.MagogCollision
