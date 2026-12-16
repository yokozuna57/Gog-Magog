import GogMagog.GogMixed10Regular

namespace GogMagog.GogMixed10Spectators
open Finset GeneralCollision GogTaylorSubring GogSpectralEndpointRing
open GeneralMovingEndpoint GeneralEndpointScalars TowerReduction RationalTowerResidue
open private specNum_map from GogMagog.GeneralEndpointPolynomial
open private spec_generic from GogMagog.GeneralPhysicalEndpointJets
noncomputable section
variable {F : Type*} [Field F]

private theorem initial_base (B : Subring F) (n : ℕ) (p : F) (hp : p∈B) (u : ℕ → F)
    (hu : ∀i<n,u i∈B ∧ (u i)⁻¹∈B ∧ u i≠0 ∧ (Reflection.boundary p (u i))⁻¹∈B)
    (vd : EvenDeterminants.vand n u≠0) : initial n p u∈B := by
  rw [regularInitial_eq n p u (fun i hi=>(hu i hi).2.2.1) vd]
  let U : ℕ→B := fun i=>if hi:i<n then ⟨u i,(hu i hi).1⟩ else 0
  have sub (i : Fin n) : B.subtype (U i)=u i := by simp [U,i.isLt]
  have num : spectatorNum n p u∈B := by
    have eq := specNum_map B.subtype n (⟨p,hp⟩:B) U
    have e : spectatorNum n (B.subtype ⟨p,hp⟩) (B.subtype ∘ U)=spectatorNum n p u := by
      unfold spectatorNum;simp only [Function.comp_apply,sub];rfl
    exact (eq.trans e) ▸ (spectatorNum n (⟨p,hp⟩:B) U).property
  change spectatorNum n p u/spectatorDen n p u∈B
  rw [div_eq_mul_inv,spectatorDen,←prod_inv_distrib]
  apply B.mul_mem num (B.prod_mem ?_)
  intro i hi
  rw [_root_.mul_inv_rev,←inv_pow]
  exact B.mul_mem (hu i (mem_range.mp hi)).2.2.2 (B.pow_mem (hu i (mem_range.mp hi)).2.1 _)

abbrev Base (n : ℕ) := reg (reg (A n))
private def lift (n : ℕ) : Spectral n →+* Marked (n+1) := (MarkedRegularity.embed (n+1)).comp RatFunc.C

private theorem const_mem (n : ℕ) (r : Spectral n) : lift n r ∈ Base n :=
  C_mem _ (C_mem _ (scalar _ r))

theorem initial_mem (n : ℕ) (z : ℕ → Marked (n+1)) (hz : ∀i : Fin n,z i=ConcreteWeight.z (n+1) i.succ)
    (hp : ∀i : Fin n, (Reflection.boundary (ConcreteWeight.P (n+1)) (Reflection.v (z i)))⁻¹∈Base n) :
    initial n (ConcreteWeight.P (n+1)) (fun i=>Reflection.v (z i))∈Base n := by
  let u:=fun i=>Reflection.v (z i)
  let v:=fun i=>Reflection.v (GeneralPhysicalEndpointJets.spectator n i)
  have uv (i : ℕ) (hi : i<n) : u i=lift n (v i) := by
    have e:=hz ⟨i,hi⟩
    change z i=lift n (variableAt ℚ n ⟨i,hi⟩) at e
    simp only [u,v,Reflection.v,Reflection.bar,map_mul,map_sub,map_one,e,GeneralPhysicalEndpointJets.spectator,hi,dif_pos]
  have g:=spec_generic n
  apply initial_base (Base n) n _ (X_mem _) u
  · intro i hi
    refine ⟨uv i hi ▸ const_mem n _,?_,?_,hp ⟨i,hi⟩⟩
    · rw [uv i hi,←map_inv₀];exact const_mem n _
    · rw [uv i hi];exact (_root_.map_ne_zero _).mpr (mul_ne_zero (g.1 i hi) (g.2.1 i hi))
  · rw [EvenDeterminants.vand,IOTZProof.pair_fin]
    apply prod_ne_zero_iff.mpr;intro i _
    apply prod_ne_zero_iff.mpr;intro j hj
    apply sub_ne_zero.mpr;rw [uv j j.isLt,uv i i.isLt]
    exact (lift n).injective.ne (g.2.2.2 i i.isLt j j.isLt (show i<j from mem_Ioi.mp hj)).symm

theorem den_mem (n h : ℕ) (z : ℕ → Marked (n+1)) (hz : ∀i : Fin n,z i=ConcreteWeight.z (n+1) i.succ)
    (hq : ∀i : Fin n, (1-ConcreteWeight.Q (n+1)*z i)⁻¹∈Base n) :
    (fixedDen n h (ConcreteWeight.Q (n+1)) (fun i=>z i))⁻¹∈Base n := by
  let B:=Base n
  let v:=variableAt ℚ n
  have spec (i : Fin n) : z i=lift n (v i) := hz i
  have body (i : Fin n) : (z i*(1-z i))⁻¹∈B := by
    rw [spec,←map_one (lift n),←map_sub,←map_mul,←map_inv₀]
    exact const_mem n _
  have body2 (i j : Fin n) : (cross (z i) (z j))⁻¹∈B := by
    have e : cross (z i) (z j)=lift n (cross (v i) (v j)) := by
      simp only [spec,cross,Reflection.E,Reflection.D,map_mul,map_sub,map_add,map_one]
    rw [e,←map_inv₀];exact const_mem n _
  simp only [fixedDen,_root_.mul_inv_rev,←prod_inv_distrib,←inv_pow]
  exact B.mul_mem (B.prod_mem (fun i _=>B.prod_mem (fun j _=>body2 i j)))
    (B.prod_mem (fun i _=>B.mul_mem (hq i) (B.pow_mem (show (1-z i)⁻¹*(z i)⁻¹ ∈ B by simpa only [_root_.mul_inv_rev] using body i) _)))

end
end GogMagog.GogMixed10Spectators
