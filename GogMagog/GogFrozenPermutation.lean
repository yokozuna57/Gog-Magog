import GogMagog.GogFrozenOrbit
import GogMagog.GogWaveFactors

/-! Relabel the actual independent spectral generators. All cleared
terminal terms transform by the determinant sign. -/
namespace GogMagog.GogFrozenPermutation
open Finset GogFold ConcreteWeight TowerReduction RationalTowerResidue
open private pairs_perm from GogMagog.GogWaveFactors
open private map_term from GogMagog.GogFoldPolynomial
noncomputable section
variable {F : Type*} [Field F] {k : ℕ}

private def relabel (π : Equiv.Perm (Fin k)) : Spectral k ≃+* Spectral k :=
  let e := MultivariateResidue.equiv ℚ k
  let p := (MvPolynomial.renameEquiv ℚ π).toRingEquiv
  e.symm.trans ((IsFractionRing.ringEquivOfRingEquiv p).trans e)

private theorem relabel_variable (π : Equiv.Perm (Fin k)) (i : Fin k) :
    relabel π (variableAt ℚ k i)=variableAt ℚ k (π i) := by
  let e := MultivariateResidue.equiv ℚ k
  let p := (MvPolynomial.renameEquiv ℚ π).toRingEquiv
  change e (IsFractionRing.ringEquivOfRingEquiv p (e.symm (variableAt ℚ k i)))=_
  rw [←MultivariateResidue.equiv_variable ℚ k i]
  change e (IsFractionRing.ringEquivOfRingEquiv p (e.symm (e _)))=_
  rw [e.symm_apply_apply,MultivariateResidue.variableAt,IsFractionRing.ringEquivOfRingEquiv_algebraMap]
  change e (algebraMap _ _ (MvPolynomial.rename π (MvPolynomial.X i)))=_
  rw [MvPolynomial.rename_X]
  exact MultivariateResidue.equiv_variable ℚ k (π i)

def permute (π : Equiv.Perm (Fin k)) : Marked k →+* Marked k :=
  TowerReflection.lift (TowerReflection.lift (relabel π).toRingHom)

theorem permute_z (π : Equiv.Perm (Fin k)) (i : Fin k) : permute π (z k i)=z k (π i) := by
  simp only [permute,z,TowerReflection.lift_C,RingEquiv.toRingHom_eq_coe,RingHom.coe_coe,relabel_variable]

private theorem pair_list (k : ℕ) (x : Fin k → F) (f : F → F → F) :
    pair x f=GogWaveFactors.pairs f (List.ofFn x) := by
  induction k with
  | zero => simp [pair,GogWaveFactors.pairs]
  | succ k ih =>
    rw [List.ofFn_succ,GogWaveFactors.pairs,List.map_ofFn,List.prod_ofFn,←ih]
    simp only [pair,Fin.prod_univ_succ (f:=fun i => ∏ j ∈ Ioi i, f (x i) (x j)),
      Fin.prod_Ioi_zero,Fin.prod_Ioi_succ,Function.comp_apply]

private theorem term_perm {n : ℕ} (π : Equiv.Perm (Fin (n+1))) (x : Fin (n+1) → F) (q : F) :
    term (x ∘ π) q=((Equiv.Perm.sign π:ℤ):F)*term x q := by
  have pa : pair (x ∘ π) Reflection.S=pair x Reflection.S := by
    rw [pair_list,pair_list]
    exact pairs_perm (fun a b => by unfold Reflection.S;ring) (π.ofFn_comp_perm x)
  have de := Matrix.det_permute π (Matrix.of (fun i j : Fin (n+1) => OrbitRows.clearEntry n j.val (x i)))
  have w := Equiv.prod_comp π (fun i => (x i)^(n+1)*(1-q*(1-x i)))
  unfold term
  rw [pa]
  have d : (Matrix.of (fun i j : Fin (n+1) => OrbitRows.clearEntry n j.val ((x ∘ π) i))).det =
      ((Equiv.Perm.sign π:ℤ):F)*(Matrix.of (fun i j : Fin (n+1) => OrbitRows.clearEntry n j.val (x i))).det := de
  simp only [Function.comp_apply] at d ⊢
  rw [d,w];ring

private def masks (π : Equiv.Perm (Fin k)) : Projection.Mask k ≃ Projection.Mask k where
  toFun ε := ε ∘ π.symm
  invFun ε := ε ∘ π
  left_inv ε := by funext i;simp
  right_inv ε := by funext i;simp

/-- The sign is simultaneous for every value q in the marked field, so q
may itself be one of the frozen spectral faces. -/
theorem sum_map {n : ℕ} (π : Equiv.Perm (Fin (n+1))) (φ : F →+* F)
    (x : Fin (n+1) → F) (h : ∀ i,φ (x i)=x (π i)) (q : F) :
    φ (reflectedSum x q) = ((Equiv.Perm.sign π:ℤ):F)*reflectedSum x (φ q) := by
  let sg (e : Projection.Mask (n+1)) := ∏ i,(if e i then (-1:F) else 1)
  let m := masks π
  have sfix (e : Projection.Mask (n+1)) : φ (sg e)=sg e := by
    simp only [sg,map_prod];apply prod_congr rfl;intro i _;cases e i <;> simp
  have sgMap (e : Projection.Mask (n+1)) : sg (m e)=sg e := Equiv.prod_comp π.symm (fun i => if e i then (-1:F) else 1)
  have arm (e : Projection.Mask (n+1)) : (fun i => φ (boundaryArm x e i))=boundaryArm x (m e) ∘ π := by
    funext i;cases b : e i <;> simp [boundaryArm,b,h,m,masks]
  change φ (∑ e : Projection.Mask (n+1),sg e*term (boundaryArm x e) q)=
    ((Equiv.Perm.sign π:ℤ):F)*(∑ e : Projection.Mask (n+1),sg e*term (boundaryArm x e) (φ q))
  rw [map_sum,←m.sum_comp (fun e => sg e*term (boundaryArm x e) (φ q)),mul_sum]
  apply sum_congr rfl;intro ε _
  rw [map_mul,sfix,map_term,arm,term_perm,sgMap]
  ring

end
end GogMagog.GogFrozenPermutation
