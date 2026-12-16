import GogMagog.GogResidue10Endpoint

/-! Genericity of the marked partner coordinate at the exceptional
differences and at both orbit row weights. -/
namespace GogMagog.TW10MixedGeneric
open TowerReduction RationalTowerResidue Polynomial
open private survives locus from GogMagog.GeneralPhysicalEndpointJets
noncomputable section

theorem exceptions (n : ℕ) :
    let Y:=MarkedRegularity.embed (n+1) (variableAt ℚ (n+1) 0)
    2*Y-1≠0 ∧ 2-Y≠0 ∧ PoleCancellation.special Y≠0 ∧
      OrbitRows.weight (OrbitRows.second Y)≠0 ∧ OrbitRows.weight (OrbitRows.third Y)≠0 := by
  intro Y
  let x:=RatFunc.X (K:=Spectral n)
  let φ : RatFunc (Spectral n) →+* Marked (n+1) := MarkedRegularity.embed (n+1)
  have l2 : (2*x-1)≠0 := by
    have t := survives (2*X-1 : Polynomial (Spectral n)) 0 (by simp)
    simpa only [map_sub,map_mul,map_ofNat,map_one,RatFunc.algebraMap_X] using t
  have l3 : (2-x)≠0 := by
    have t := survives (2-X : Polynomial (Spectral n)) 1 (by simp [show (2:Spectral n)=1+1 by ring])
    simpa only [map_sub,map_ofNat,RatFunc.algebraMap_X] using t
  have l : 1-x+x^2≠0 := (locus (1:Spectral n) one_ne_zero).2.2.1
  have t2 := (_root_.map_ne_zero φ).mpr l2
  have t3 := (_root_.map_ne_zero φ).mpr l3
  have ts := (_root_.map_ne_zero φ).mpr l
  change φ (2*x-1)≠0 at t2
  change φ (2-x)≠0 at t3
  change φ (1-x+x^2)≠0 at ts
  simp only [map_sub,map_one,map_ofNat,map_add,map_mul,map_pow] at t2 t3 ts
  have spec : PoleCancellation.special Y≠0 := by
    intro eq;apply ts;change Y^2-Y+1=0 at eq;change 1-Y+Y^2=0;linear_combination eq
  have nz : Y≠0 := (_root_.map_ne_zero φ).mpr (show x≠0 from RatFunc.X_ne_zero)
  have nb : 1-Y≠0 := by
    have q:=(_root_.map_ne_zero φ).mpr ((locus (1:Spectral n) one_ne_zero).2.1)
    simpa only [map_sub,map_one] using q
  refine ⟨t2,t3,spec,?_,?_⟩
  · have eq : OrbitRows.weight (OrbitRows.second Y) = PoleCancellation.special Y/Y^2 := by
      unfold OrbitRows.weight OrbitRows.second PoleCancellation.special
      field_simp [nz];ring
    rw [eq];exact div_ne_zero spec (pow_ne_zero 2 nz)
  · have eq : OrbitRows.weight (OrbitRows.third Y) = PoleCancellation.special Y/(1-Y)^2 := by
      unfold OrbitRows.weight OrbitRows.third PoleCancellation.special
      field_simp [nb];ring
    rw [eq];exact div_ne_zero spec (pow_ne_zero 2 nb)

end
end GogMagog.TW10MixedGeneric
