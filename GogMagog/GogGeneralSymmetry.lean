import GogMagog.GogFrozenPermutation
import GogMagog.GogTargetPermutation
import GogMagog.GogSpectralSwap

/-! Permutation symmetry of the marked Gog integrand and both of its marking
coefficients at arbitrary positive rank, before any spectral residue. -/
namespace GogMagog.GogGeneralSymmetry
open Finset Matrix GogFold ConcreteWeight ConcreteKernels TowerReduction IOTZProof EvenDeterminants
open private y U ymap umap from GogMagog.GogTargetPermutation
open private vand_coords from GogMagog.FoldComparison
open private boundary_ne_zero from GogMagog.EvenReflection
open private pair_list from GogMagog.GogFrozenPermutation
open private pairs_perm from GogMagog.GogWaveFactors
open private gog_map from GogMagog.ConcreteAlternation
noncomputable section
variable {F : Type*} [Field F] {k : ℕ}

private abbrev sign (F : Type*) [Field F] {n : ℕ} (π : Equiv.Perm (Fin n)) : F :=
  ((Equiv.Perm.sign π : ℤ) : F)

private theorem sign_sq (π : Equiv.Perm (Fin k)) : sign F π * sign F π=1 := by
  rw [←Int.cast_mul,←Units.val_mul,Int.units_mul_self]
  simp

private theorem vand_map (π : Equiv.Perm (Fin k)) (φ : Marked k →+* Marked k)
    (hz : ∀ i,φ (z k i)=z k (π i)) :
    φ (vand k (y k))=sign _ π*vand k (y k) := by
  change φ (vand k (fun i => Reflection.v (node k i)))=_*vand k (fun i => Reflection.v (node k i))
  rw [vand_coords]
  rw [dV, show MagogDeterminant.delta (Reflection.v ∘ z k)=(vandermonde (Reflection.v ∘ z k)).det from (det_vandermonde _).symm]
  rw [RingHom.map_det,←det_permute π]
  apply congrArg det;ext i j
  simp [vandermonde,Reflection.v,Reflection.bar,hz]

private theorem even_det (r : ℕ) (π : Equiv.Perm (Fin (2*r))) (φ : Marked (2*r) →+* Marked (2*r))
    (hz : ∀ i,φ (z _ i)=z _ (π i)) (t : Marked (2*r)) (ht : φ t=t) :
    φ (H r t (y _))=sign _ π*H r t (y _) := by
  unfold H EvenDeterminants.alternant sign
  rw [RingHom.map_det,←det_permute π]
  apply congrArg det;ext i j
  simp only [RingHom.mapMatrix_apply,Matrix.map_apply,apply_ite φ,map_mul,map_pow,map_sub,map_one,
    ht,J,map_div₀,ymap π φ hz,submatrix_apply,id_eq]

private theorem odd_det (r : ℕ) (π : Equiv.Perm (Fin (2*r+1))) (φ : Marked (2*r+1) →+* Marked (2*r+1))
    (hz : ∀ i,φ (z _ i)=z _ (π i)) (t : Marked (2*r+1)) (ht : φ t=t) :
    φ (OddSpecialization.oddH r t (y _))=sign _ π*OddSpecialization.oddH r t (y _) := by
  unfold OddSpecialization.oddH sign
  rw [RingHom.map_det,←det_permute π]
  apply congrArg det;ext i j
  simp only [RingHom.mapMatrix_apply,Matrix.map_apply,Matrix.of_apply,apply_ite φ,map_mul,map_pow,map_sub,map_one,
    ht,J,map_div₀,ymap π φ hz,submatrix_apply,id_eq]

private theorem cancel_sign (π : Equiv.Perm (Fin k)) (a b c : F) :
    a/(sign F π*b)*(sign F π*c)=a/b*c := by
  have h : sign F π≠0 := by
    intro e
    have h := sign_sq (F:=F) π
    rw [e,zero_mul] at h
    exact zero_ne_one h
  rw [div_eq_mul_inv,div_eq_mul_inv,_root_.mul_inv_rev]
  calc _ = a*b⁻¹*(sign F π)⁻¹*(sign F π)*c := by ring
       _ = _ := by rw [mul_assoc (a*b⁻¹),inv_mul_cancel₀ h,mul_one]

theorem initial_symmetric (hk : 0<k) (π : Equiv.Perm (Fin k)) (φ : Marked k →+* Marked k)
    (hz : ∀ i,φ (z k i)=z k (π i)) (hp : φ (P k)=P k) :
    φ (initialFactor (z k) (P k))=initialFactor (z k) (P k) := by
  let t := P k*(P k-1)
  have ht : φ t=t := by simp [t,hp]
  have hn : φ (initialNumerator (z k) (P k))=initialNumerator (z k) (P k) := by
    rcases Nat.even_or_odd k with ⟨r,e⟩|⟨r,e⟩
    · obtain rfl : k=2*r := by omega
      have form := A3_marked_coordinates r (by omega)
      change initialNumerator _ _=(-1:Marked _)^_*(U _)^_/vand _ (y _)*H r t (y _) at form
      rw [form]
      simp only [map_mul,map_div₀,map_pow,map_neg,map_one,umap π φ hz,vand_map π φ hz,even_det r π φ hz t ht]
      exact cancel_sign π _ _ _
    · obtain rfl : k=2*r+1 := by omega
      have form := A3_marked_odd_coordinates r
      change initialNumerator _ _=(-1:Marked _)^_*(U _)^_/(U _*vand _ (y _))*OddSpecialization.oddH r t (y _) at form
      rw [form]
      simp only [map_mul,map_div₀,map_pow,map_neg,map_one,umap π φ hz,vand_map π φ hz,odd_det r π φ hz t ht]
      rw [mul_left_comm (U _) (sign _ π)]
      exact cancel_sign π _ _ _
  let B := ∏ j : Fin k,Reflection.boundary (P k) (Reflection.v (z k j))
  have hb : φ B=B := by
    simp only [B,map_prod,Reflection.boundary,Reflection.v,Reflection.bar,map_mul,map_add,map_sub,map_one,map_pow,hp,hz]
    exact Equiv.prod_comp π (fun j => Reflection.boundary (P k) (Reflection.v (z k j)))
  have nz : B≠0 := prod_ne_zero_iff.mpr (fun i _ => boundary_ne_zero i)
  change φ (initialFactor _ _*B)=initialFactor _ _*B at hn
  rwa [map_mul,hb,mul_left_inj' nz] at hn

private theorem common_perm (π : Equiv.Perm (Fin k)) (x : Fin k → F) (p q : F) (e : ℤ) (s : ℕ) :
    common (x ∘ π) p q e s=sign _ π*common x p q e s := by
  have d : altDet (x ∘ π) (oneBody p q e)=sign _ π*altDet x (oneBody p q e) := det_permute' π (Matrix.of (fun i j : Fin k => oneBody p q e (x j)*(x j)^i.val-oneBody p q e (1-x j)*(1-x j)^i.val))
  unfold common
  rw [d,show (∏ j, MagogDeterminant.lambda ((x ∘ π) j))=∏ j, MagogDeterminant.lambda (x j) from Equiv.prod_comp π (fun j => MagogDeterminant.lambda (x j)),
    show (∏ j, ConcreteWeight.boundary q (ConcreteWeight.v ((x ∘ π) j)))=∏ j,ConcreteWeight.boundary q (ConcreteWeight.v (x j)) from Equiv.prod_comp π (fun j => ConcreteWeight.boundary q (ConcreteWeight.v (x j)))]
  ring

private theorem gog_perm (π : Equiv.Perm (Fin k)) (x : Fin k → F) (q : F) :
    gogKernel (x ∘ π) q=sign _ π*gogKernel x q := by
  let f := fun a b : F => Reflection.E a b*Reflection.D a b*Reflection.D b a
  have dp : GogFold.pair (x ∘ π) f=GogFold.pair x f := by
    rw [pair_list,pair_list]
    exact pairs_perm (fun a b => by unfold f Reflection.E;ring) (π.ofFn_comp_perm x)
  let A (u : Fin k → F) := Matrix.of (fun i j : Fin k => OrbitRows.g (u i) j.val)
  have d : (A (x ∘ π)).det=sign _ π*(A x).det := det_permute π (A x)
  let V (u : Fin k → F) := ∏ i,ConcreteWeight.v (u i)^((k:ℤ)-2)*(1-q*(1-u i))
  have hV : V (x ∘ π)=V x := Equiv.prod_comp π (fun i => ConcreteWeight.v (x i)^((k:ℤ)-2)*(1-q*(1-x i)))
  change (A (x ∘ π)).det/GogFold.pair (x ∘ π) f*V (x ∘ π)=_*( (A x).det/GogFold.pair x f*V x)
  rw [d,dp,hV];ring

/-- Permuting any spectral variables fixes the original physical density,
including both independent marking parameters. -/
theorem physical (m w h : ℕ) (π : Equiv.Perm (Fin (w+1))) :
    let φ := TowerReflection.lift (TowerReflection.lift (GogSpectralSwap.perm (K:=ℚ) π).toRingHom)
    φ (weight m w h*kernel .gog (w+1))=weight m w h*kernel .gog (w+1) := by
  intro φ
  let σ := (GogSpectralSwap.perm (K:=ℚ) π).toRingHom
  have hz (i : Fin (w+1)) : φ (z (w+1) i)=z (w+1) (π i) := by
    unfold z
    change TowerReflection.lift (TowerReflection.lift σ) _=_
    rw [TowerReflection.lift_C,TowerReflection.lift_C]
    exact congrArg (fun v : Spectral (w+1) => RatFunc.C (RatFunc.C v)) (GogSpectralSwap.variable_perm (K:=ℚ) π i)
  have hp : φ (P (w+1))=P (w+1) := TowerReflection.lift_X _
  have hq : φ (Q (w+1))=Q (w+1) := by
    change TowerReflection.lift (TowerReflection.lift σ) (RatFunc.C RatFunc.X)=_
    rw [TowerReflection.lift_C,TowerReflection.lift_X]
    rfl
  have hz' : (fun i => φ (z (w+1) i))=z (w+1) ∘ π := funext hz
  change φ (common (z (w+1)) (P (w+1)) (Q (w+1)) _ _ * (initialFactor (z (w+1)) (P (w+1))*gogKernel (z (w+1)) (Q (w+1))))=_
  rw [map_mul,map_mul,common_map,gog_map,hz',hp,hq,common_perm,gog_perm,initial_symmetric (by omega) π φ hz hp]
  unfold weight kernel
  linear_combination (common (z (w+1)) (P (w+1)) (Q (w+1)) (2-((m+w+1:ℕ):ℤ)) (w+h)*
    initialFactor (z (w+1)) (P (w+1))*gogKernel (z (w+1)) (Q (w+1))) * sign_sq (F:=Marked (w+1)) π

theorem extracted (m w h a b : ℕ) (π : Equiv.Perm (Fin (w+1))) :
    let W := extract (w+1) a b (weight m w h*kernel .gog (w+1))
    GogSpectralSwap.perm (K:=ℚ) π W=W := by
  intro W
  let σ := (GogSpectralSwap.perm (K:=ℚ) π).toRingHom
  let G := weight m w h*kernel .gog (w+1)
  have p := ParameterCoefficient.atCoeff_lift (TowerReflection.lift σ) 1 (a:ℤ) G
  have q := ParameterCoefficient.atCoeff_lift σ 1 (b:ℤ)
    (ParameterCoefficient.atCoeff (1:RatFunc (Spectral (w+1))) (a:ℤ) G)
  simp only [map_one] at p q
  change σ (extract (w+1) a b G)=extract (w+1) a b G
  dsimp only [extract,AddMonoidHom.comp_apply]
  rw [←q,←p,show TowerReflection.lift (TowerReflection.lift σ) G=G from physical m w h π]

end
end GogMagog.GogGeneralSymmetry
