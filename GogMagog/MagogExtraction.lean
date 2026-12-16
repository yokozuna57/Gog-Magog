import GogMagog.MarkedOrder

/-! The actual Magog density after parameter extraction: Q can be taken
first, and its floor resolvents replaced by the physical finite sums. -/
namespace GogMagog.MagogExtraction
open MagogDeterminant MagogDensity MagogFloorJet MarkedOrder TowerReduction ParameterCoefficient
noncomputable section
variable {F : Type*} [Field F] {k : ℕ}

def spectralFactor (x : Fin k → F) :=
  delta x / pairE x * ∏ j, (x j*(1-x j))⁻¹

private theorem spectral_map {L : Type*} [Field L] (u : F →+* L) (x : Fin k → F) :
    u (spectralFactor x) = spectralFactor (fun j => u (x j)) := by
  simp only [spectralFactor,delta,pairE,map_div₀,map_prod,map_mul,map_one,map_sub,map_inv₀]

private theorem density_scale {w : ℕ} (x : Fin (w+1) → F) (p q : F) (d : ℤ) (h : ℕ) :
    density x p q d h = spectralFactor x *
      ((∏ j, lambda (x j)^h / amp p (x j)) * (magogMatrix x p q d).det) := by
  unfold density spectralFactor
  simp only [div_eq_mul_inv,mul_inv_rev,Finset.prod_mul_distrib,Finset.prod_pow]
  ring

/-- After taking b powers of Q−1, the sole remaining marked variable is P. -/
def finiteRowDensity (m w h b : ℕ) : RatFunc (Spectral (w+1)) :=
  let F := RatFunc (Spectral (w+1))
  let x := fun j => RatFunc.C (RationalTowerResidue.variableAt ℚ (w+1) j)
  let trunc := fun r : F => ∑ n ∈ Finset.range (h+2), ((RatFunc.X-1)*RatFunc.C r)^n
  spectralFactor x * atCoeff (1:F) (b:ℤ) (markedMatrix m w h x RatFunc.X trunc).det

theorem extract_density (m w h a b : ℕ) (hb : b<h+2) :
    extract (w+1) a b (density (ConcreteWeight.z (w+1)) (ConcreteWeight.P _)
      (ConcreteWeight.Q _) (1-(m:ℤ)) h) =
      atCoeff (1:Spectral (w+1)) (a:ℤ) (finiteRowDensity m w h b) := by
  let k := w+1
  let t := RationalTowerResidue.variableAt ℚ k
  let x := fun j => RatFunc.C (t j)
  let Z := fun j => RatFunc.C (x j)
  let p := (RatFunc.X : RatFunc (Spectral k))
  let P := (RatFunc.C p : Marked k)
  let Q := (RatFunc.X : Marked k)
  have exchange := density_exchange t (1-(m:ℤ)) h (a:ℤ) (b:ℤ)
  simp only [outer,inner,TowerReflection.lift_X] at exchange
  change coeff (a:ℤ) (b:ℤ) (density Z Q P (1-(m:ℤ)) h) = _
  change coeff (a:ℤ) (b:ℤ) (density Z Q P (1-(m:ℤ)) h) =
    coeff (b:ℤ) (a:ℤ) (density Z P Q (1-(m:ℤ)) h) at exchange
  rw [exchange]
  change atCoeff (1:Spectral k) (a:ℤ) (atCoeff (1:RatFunc (Spectral k)) (b:ℤ)
    (density Z P Q (1-(m:ℤ)) h)) = _
  apply congrArg (atCoeff (1:Spectral k) (a:ℤ))
  rw [density_scale, show spectralFactor Z = RatFunc.C (spectralFactor x) from (spectral_map RatFunc.C x).symm, atCoeff_C_mul]
  unfold finiteRowDensity
  congr 1
  apply rational_det_jet _ _ _ _ _ _ hb
  · intro j h0
    have z0 : Z j≠0 := MarkedRegularity.branch_ne_zero j false
    exact z0 (by simp [Z,h0])
  · intro j h1
    have z1 : 1-Z j≠0 := MarkedRegularity.branch_ne_zero j true
    exact z1 (by simpa only [map_sub,map_one,map_zero] using congrArg RatFunc.C h1)
  · intro j h2
    exact MarkedRegularity.reflection_denominator j
      (by simpa only [map_sub,map_one,map_zero,map_mul,map_ofNat] using congrArg RatFunc.C h2)
  · intro j
    exact MarkedRegularity.one_sub_X_mul_C (t j)
end
end GogMagog.MagogExtraction
