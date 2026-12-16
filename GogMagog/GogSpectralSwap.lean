import GogMagog.MultivariateResidue

/-! Coordinate permutation on the rational tower. It preserves exact
differentials and conjugates the two spectral reflections. -/
namespace GogMagog.GogSpectralSwap
open RationalTowerResidue TowerReflection ExactMovingPole
noncomputable section
variable {K : Type*} [Field K] {n : ℕ}

def perm (σ : Equiv.Perm (Fin n)) : (tower K n).carrier ≃+* (tower K n).carrier :=
  let t := MultivariateResidue.equiv K n
  let p := (MvPolynomial.renameEquiv K σ).toRingEquiv
  let r : MultivariateResidue.Rational K n ≃+* _ := IsFractionRing.ringEquivOfRingEquiv p
  t.symm.trans (r.trans t)

theorem ground_perm (σ : Equiv.Perm (Fin n)) (r : K) :
    perm σ (ground K n r)=ground K n r := by
  rw [←MultivariateResidue.equiv_constant]
  simp [perm,MultivariateResidue.constant]

theorem variable_perm (σ : Equiv.Perm (Fin n)) (j : Fin n) :
    perm σ (variableAt K n j)=variableAt K n (σ j) := by
  rw [←MultivariateResidue.equiv_variable,←MultivariateResidue.equiv_variable]
  simp [perm,MultivariateResidue.variableAt]

theorem chain (σ : Equiv.Perm (Fin n)) (j : Fin n) :
    ∀ f, perm σ (coordinate K n j f)=coordinate K n (σ j) (perm σ f) := by
  let D:=coordinate K n j
  let T:=coordinate K n (σ j)
  apply generators K n (fun f => perm σ (D f)=T (perm σ f))
  · intro r; simp [D,T,ground_perm,coordinate_ground]
  · intro i; by_cases eq : j=i <;> simp_all [D,T,variable_perm,coordinate_variable]
  · intro f g hf hg; simp only [map_add,hf,hg]
  · intro f g hf hg; simp only [D.leibniz,T.leibniz,smul_eq_mul,map_add,map_mul,hf,hg]
  · intro f hf; simp only [D.leibniz_inv,T.leibniz_inv,smul_eq_mul,map_mul,map_neg,map_pow,map_inv₀,hf]

theorem conjugate (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    ∀ f, perm σ (reflect K n i f)=reflect K n (σ i) (perm σ f) := by
  apply generators K n (fun f => perm σ (reflect K n i f)=reflect K n (σ i) (perm σ f))
  · intro r; simp [reflect_ground,ground_perm]
  · intro j; rw [reflect_variable,variable_perm,reflect_variable]
    by_cases eq : i=j <;> simp_all [variable_perm]
  · intro f g hf hg; simp only [map_add,hf,hg]
  · intro f g hf hg; simp only [map_mul,hf,hg]
  · intro f hf; simp only [map_inv₀,hf]

end
end GogMagog.GogSpectralSwap
