import GogMagog.GogPoleInterchange

/-! Taylor coefficients of a fraction in two marking variables at a joint
regular point. Their denominators in the endpoint variable can be chosen
to be powers of the original denominator at the two marking centers. -/
namespace GogMagog.GogJointTaylor
open Polynomial ParameterCoefficient GogPoleInterchange
open private read_jet from GogMagog.GogPoleInterchange
noncomputable section
universe u v

/-- Clearing a Taylor coefficient needs only powers of the constant
coefficient of the denominator. The numerator and the exponent are uniform
under specialization to every field in the specified universe. -/
theorem jet_fraction {A : Type u} [CommRing A] (N D : A[X]) (b : ℕ) :
    ∃ (p : A) (k : ℕ), ∀ {F : Type v} [Field F] (f : A →+* F), f (D.coeff 0) ≠ 0 →
      atCoeff (0:F) (b:ℤ) (marked f N / marked f D) = f p / f (D.coeff 0)^k := by
  let d := D.coeff 0
  let R := Localization.Away d
  let i := algebraMap A R
  have ud : IsUnit ((D.map i : R[X]) : PowerSeries R) := by
    rw [PowerSeries.isUnit_iff_constantCoeff,Polynomial.constantCoeff_coe,Polynomial.coeff_map]
    exact IsLocalization.Away.algebraMap_isUnit d
  obtain ⟨w,hw⟩ := ud
  let H := ((N.map i : R[X]) : PowerSeries R) * ↑w⁻¹
  have eqn : ((D.map i : R[X]) : PowerSeries R)*H=(N.map i : R[X]) := by
    rw [←hw]; unfold H; rw [mul_left_comm,Units.mul_inv,mul_one]
  let z := PowerSeries.coeff R b H
  obtain ⟨k,p,hp⟩ := IsLocalization.Away.surj d z
  change z * i d ^ k = i p at hp
  refine ⟨p,k,?_⟩
  intro F _ f hf
  let g : R →+* F := IsLocalization.Away.lift d hf.isUnit
  have comp : g.comp i = f := IsLocalization.Away.lift_comp d hf.isUnit
  have gi (x : A) : g (i x) = f x := DFunLike.congr_fun comp x
  have nz : g ((D.map i).coeff 0) ≠ 0 := by rw [Polynomial.coeff_map,gi]; exact hf
  have jet : atCoeff (0:F) (b:ℤ) (marked f N / marked f D) = g z := by
    simpa only [marked,Polynomial.map_map,comp] using read_jet g (N.map i) (D.map i) H eqn nz b
  rw [jet]
  apply (eq_div_iff (pow_ne_zero _ hf)).mpr
  simpa only [map_mul,map_pow,gi] using congrArg g hp

/-- Embed a polynomial into a rational-function field after mapping the
coefficient ring. -/
def markHom {A F : Type*} [CommRing A] [Field F] (f : A →+* F) :
    A[X] →+* RatFunc F := (algebraMap F[X] (RatFunc F)).comp (mapRingHom f)

variable {K : Type u} [Field K]

end
end GogMagog.GogJointTaylor
