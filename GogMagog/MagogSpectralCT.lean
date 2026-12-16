import GogMagog.MagogExtraction
import GogMagog.LittlewoodSeries

/-! Conversion between the iterated residue and the iterated constant term,
and the closed Littlewood product in the actual Magog moments. -/
namespace GogMagog.MagogSpectralCT
open RationalTowerResidue ParameterCoefficient MagogFloorJet MagogExtraction
  MagogDeterminant MagogDensity ConcreteWeight ConcreteKernels TowerReduction
noncomputable section

private theorem first_shift {F : Type*} [Field F] (f : RatFunc F) :
    Residue.atPoint (0:F) (RatFunc.X⁻¹ * f) = atCoeff 0 0 f := by
  let E := RationalResidueDerivative.expand (0:F)
  have x : E RatFunc.X = HahnSeries.single (1:ℤ) (1:F) := by
    change ((RatFunc.laurent (0:F) RatFunc.X : RatFunc F) : LaurentSeries F) = _
    rw [RatFunc.laurent_X,map_zero,add_zero,RatFunc.coe_X]
  change (E (RatFunc.X⁻¹ * f)).coeff (-1) = (E f).coeff 0
  rw [map_mul,map_inv₀,x,← zpow_neg_one, ← RatFunc.single_zpow]
  simpa using HahnSeries.coeff_single_mul_add (r:=(1:F)) (x:=E f) (b:=(-1:ℤ)) (a:=0)

theorem residue_eq_ct (F : Type*) [Field F] (k : ℕ) (f : (tower F k).carrier) :
    residueAt F k (fun _ => 0) ((∏ j, (variableAt F k j)⁻¹)*f) = Andreief.ct F k f := by
  induction k with
  | zero => simp [residueAt,Andreief.ct]
  | succ k ih =>
    rw [Fin.prod_univ_succ]
    let c := ∏ j : Fin k, (variableAt F k j)⁻¹
    change residueAt F k (fun _ => 0) (Residue.atPoint (ground F k 0)
      ((RatFunc.X⁻¹ * ∏ j : Fin k, (RatFunc.C (variableAt F k j))⁻¹)*f)) = _
    rw [map_zero,show (∏ j : Fin k, (RatFunc.C (variableAt F k j))⁻¹)=RatFunc.C c by
      simp only [c,map_prod,map_inv₀], mul_assoc,first_shift,atCoeff_C_mul,ih]
    rfl

theorem spectral_product {F : Type*} [Field F] {k : ℕ} (x : Fin k → F) :
    spectralFactor x = (∏ j, (x j)⁻¹) * LittlewoodSeries.product x := by
  unfold spectralFactor delta pairE LittlewoodSeries.product
  simp only [Ring.inverse_eq_inv, mul_inv_rev, div_eq_mul_inv,
    Finset.prod_mul_distrib,← Finset.prod_inv_distrib]
  have one (i : Fin k) :
      (∏ j, if i<j then (x j-x i)*(1-x i*x j)⁻¹ else 1) =
      (∏ j ∈ Finset.Ioi i, (x j-x i)) * (∏ j ∈ Finset.Ioi i, (1-x i*x j))⁻¹ := by
    rw [← Finset.prod_filter, Finset.prod_mul_distrib, Finset.prod_inv_distrib]
    rw [show Finset.univ.filter (fun j : Fin k => i<j) = Finset.Ioi i by ext j; simp]
  simp_rw [one]
  rw [Finset.prod_mul_distrib]
  simp only [Finset.prod_inv_distrib]
  ring

/-- The finite floor row determinant, with Q-extraction first and P second.
The result lives just in the spectral field. -/
def rowMoment (m w h a b : ℕ) : Spectral (w+1) :=
  let F := RatFunc (Spectral (w+1))
  let x := fun j => RatFunc.C (variableAt ℚ (w+1) j)
  let trunc := fun r : F => ∑ n ∈ Finset.range (h+2), ((RatFunc.X-1)*RatFunc.C r)^n
  atCoeff 1 (a:ℤ) (atCoeff (1:F) (b:ℤ) (markedMatrix m w h x RatFunc.X trunc).det)

/-- The signed/marked Magog density has been converted to a genuine rational
tower constant term with the closed Littlewood kernel and finite row jets. -/
theorem density_moment (m w h a b : ℕ) (hb : b<h+2) :
    moment (w+1) a b (density (z (w+1)) (P _) (Q _) (1-(m:ℤ)) h) =
    Andreief.ct ℚ (w+1) (LittlewoodSeries.product (variableAt ℚ (w+1)) * rowMoment m w h a b) := by
  let t := variableAt ℚ (w+1)
  have mapFactor : spectralFactor (fun j => RatFunc.C (t j)) =
      RatFunc.C (spectralFactor t) := by
    simp only [spectralFactor, delta, pairE, map_prod, map_inv₀, map_div₀, map_mul, map_sub, map_one]
  simp only [moment,AddMonoidHom.comp_apply]
  rw [extract_density _ _ _ _ _ hb]
  simp only [finiteRowDensity]
  dsimp only [t] at mapFactor
  rw [mapFactor,atCoeff_C_mul,spectral_product,mul_assoc]
  exact residue_eq_ct _ _ _

open PhysicalMoments in

end
end GogMagog.MagogSpectralCT
