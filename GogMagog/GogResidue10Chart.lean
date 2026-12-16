import GogMagog.GogResidue10Normalization
import GogMagog.GeneralPhysicalEndpointJets

/-! Rewrite the collision normalizer with the two designated variables last,
matching the normalized endpoint expression. -/
namespace GogMagog.GogResidue10Chart
open Finset Matrix ConcreteWeight GogResidue10Normalization GeneralCollision
  GogTwoMovingPoles GeneralMovingEndpoint GeneralEndpointScalars
open private nodes from GogMagog.GeneralAlternantFactor
open private sign_sq from GogMagog.GogGeneralSymmetry
noncomputable section
variable {F : Type*} [Field F] {k : ℕ}

/-- Move the outer coordinate and its partner to the last two slots while
keeping the original order of all spectator coordinates. -/
private def reorder (n : ℕ) : Equiv.Perm (Fin (n+2)) :=
  ((finAddFlip (m:=n) (n:=2)).trans (finCongr (by omega))).trans (Equiv.swap 0 1)

omit [Field F] in
private theorem reordered (n : ℕ) (x y : F) (w : Fin n → F) :
    (Fin.cons x (Fin.cons y w) ∘ reorder n)=Fin.snoc (Fin.snoc w y) x := by
  funext i
  obtain ⟨j,hj⟩:=i
  by_cases h : j<n
  · have key : reorder n ⟨j,hj⟩=Fin.succ (Fin.succ (⟨j,h⟩:Fin n)) := by
      have a : (⟨2+j,by omega⟩:Fin (n+2))≠0 := by
        intro e
        have h := congrArg Fin.val e
        simp at h
      have b : (⟨2+j,by omega⟩:Fin (n+2))≠1 := by
        intro e
        have h := congrArg Fin.val e
        simp at h
        omega
      simp only [reorder,Equiv.trans_apply,finAddFlip_apply_mk_left h,finCongr_apply,Fin.cast_mk,
        Equiv.swap_apply_of_ne_of_ne a b]
      apply Fin.ext;dsimp only [Fin.val_succ];omega
    simp only [Function.comp_apply,key,Fin.cons_succ]
    change w ⟨j,h⟩ = _
    simp [Fin.snoc,h,show j<n+1 by omega]
  · by_cases jn : j=n
    · subst j
      have flip : reorder n ⟨n,hj⟩=1 := by
        simp only [reorder,Equiv.trans_apply,finAddFlip_apply_mk_right le_rfl hj,
          finCongr_apply,Fin.cast_mk,Nat.sub_self]
        change Equiv.swap (0:Fin (n+2)) 1 0=1
        rw [Equiv.swap_apply_left]
      simp [Function.comp_apply,flip,Fin.snoc,show n<n+1 by omega]
    · have jn1 : j=n+1 := by omega
      subst j
      have flip : reorder n ⟨n+1,hj⟩=0 := by
        simp only [reorder,Equiv.trans_apply,finAddFlip_apply_mk_right (show n≤n+1 by omega) hj,
          finCongr_apply,Fin.cast_mk,Nat.add_sub_cancel_left]
        change Equiv.swap (0:Fin (n+2)) 1 1=0
        rw [Equiv.swap_apply_right]
      simp [Function.comp_apply,flip,Fin.snoc]

private theorem core_perm (m h : ℕ) (p q : F) (z : Fin k → F) (π : Equiv.Perm (Fin k)) :
    core m h p q (z ∘ π)=core m h p q z := by
  let U (w : Fin k → F) (i : ℕ) := if hi : i<k then Reflection.v (w ⟨i,hi⟩) else 0
  have uf (w : Fin k → F) (i : Fin k) : U w i=Reflection.v (w i) := by simp [U,i.isLt]
  have ini : regularInitial k p (U (z ∘ π))=regularInitial k p (U z) := by
    unfold regularInitial GeneralAlternantFactor.cofactor
    have nodeE : nodes (fun i : Fin k => U (z ∘ π) i)=nodes (fun i : Fin k=>U z i) := by
      unfold nodes;simp only [uf,Function.comp_apply]
      exact Equiv.prod_comp π (fun i=>Polynomial.X-Polynomial.C (Reflection.v (z i)))
    rw [nodeE,←Fin.prod_univ_eq_prod_range,←Fin.prod_univ_eq_prod_range]
    simp only [uf,Function.comp_apply]
    rw [Equiv.prod_comp π (fun i=>(Reflection.v (z i))^(k+2)*Reflection.boundary p (Reflection.v (z i)))]
  let d : F:=((Equiv.Perm.sign π:ℤ):F)
  have sq : d*d=1 := sign_sq π
  let g:=oneBody p q (-(m:ℤ))
  have a : altDet (z ∘ π) g=d*altDet z g :=
    det_permute' π (Matrix.of (fun i j : Fin k=>g (z j)*(z j)^i.val-g (1-z j)*(1-z j)^i.val))
  let A (v : Fin k → F) := Matrix.of (fun i j : Fin k => OrbitRows.g (v i) j.val)
  have b : (A (z ∘ π)).det=d*(A z).det := det_permute π (A z)
  let f (w : F) := (Reflection.v w)^(h+1)*(1-q*w)
  have den : (∏i,f ((z∘π) i))=∏i,f (z i) := Equiv.prod_comp π (fun i => f (z i))
  change regularInitial k p (U (z∘π))*altDet (z∘π) g*(A (z∘π)).det/(∏i,f ((z∘π) i))=_
  rw [ini,a,b,den]
  change _=regularInitial k p (U z)*altDet z g*(A z).det/(∏i,f (z i))
  linear_combination (regularInitial k p (U z)*altDet z g*(A z).det/(∏i,f (z i)))*sq

/-- Connection between the two elementary ordered tuples in the actual residue
and the endpoint formula in the final two slots. -/
theorem core_to_chart (c : Curve) (n m h : ℕ) (p q : F) (z : ℕ → F)
    (nz : ∀i<n+2,Reflection.v (z i)≠0)
    (vd : EvenDeterminants.vand (n+2) (fun i=>Reflection.v (z i))≠0) :
    let x:=z (n+1)
    let y:=z n
    let w:=fun i : Fin n => z i
    core m h p q (Fin.cons x (Fin.cons y w)) * self c y /
      (GogFold.pair w cross * (∏i,cross y (w i)) * (∏i,cross x (w i))) = afterEdge c n m h p q z := by
  intro x y w
  let f : F → F := fun t=>(Reflection.v t)^(h+1)*(1-q*t)
  let Z := fun i : Fin (n+2)=>z i
  have Zs : Fin.snoc (Fin.snoc w y) x=Z := by
    funext j
    induction j using Fin.lastCases with
    | last => simp [x,Z]
    | cast j =>
      induction j using Fin.lastCases with
      | last => simp [Z,y]
      | cast j => simp [Z,w]
  have re := core_perm m h p q (Fin.cons x (Fin.cons y w)) (reorder n)
  rw [reordered,Zs] at re
  rw [←re]
  let u:=fun i=>Reflection.v (z i)
  let U:=fun j : ℕ => if hi : j<n+2 then Reflection.v (Z ⟨j,hi⟩) else 0
  have ini : regularInitial (n+2) p U=initial (n+2) p u := by
    rw [regularInitial_eq _ _ _ nz vd]
    unfold regularInitial
    have hu (i : Fin (n+2)) : U i=u i := by simp [U,u,Z,i.isLt]
    simp only [hu,←Fin.prod_univ_eq_prod_range];rfl
  have prodZ : (∏j,f (Z j)) = (∏i,f (w i))*f y*f x := by
    rw [←Zs,Fin.prod_univ_castSucc,Fin.prod_univ_castSucc];simp
  let A:=initial (n+2) p u*altDet Z (oneBody p q (-(m:ℤ))) *
    (of fun i j : Fin (n+2) => OrbitRows.g (Z i) j.val).det
  have coreEq : core m h p q Z=A/((∏i,f (w i))*f y*f x) := by
    change regularInitial (n+2) p U*_*_/(∏j,f (Z j))=_
    rw [ini,prodZ]
  rw [coreEq]
  change _=A*(((Reflection.v x*Reflection.v y)⁻¹)^(h+1) *
      (self c y/((1-q*x)*(1-q*y)))/(∏i,(cross x (w i)*cross y (w i))))/
      ((∏i,f (w i))*GogFold.pair w cross)
  simp only [f,prod_mul_distrib,div_eq_mul_inv,_root_.mul_inv_rev,mul_pow,inv_pow]
  ring

end
end GogMagog.GogResidue10Chart
