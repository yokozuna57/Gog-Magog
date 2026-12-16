import GogMagog.CenterComparison
import GogMagog.ReciprocalDegree

/-! Inversion of the rational coordinate and the canonical residue at infinity. -/
namespace GogMagog.GogInversionResidue
open Polynomial RationalResidueDerivative
open private infinity_injective reciprocal_polynomial from GogMagog.Residue
open private extend extend_poly outer_C outer_X from GogMagog.TowerReflection
noncomputable section
variable {K : Type*} [Field K]

private def invPoly : K[X] →+* RatFunc K :=
  eval₂RingHom RatFunc.C (RatFunc.X⁻¹)

private theorem exX : expand (0:K) (RatFunc.X⁻¹) = HahnSeries.single (-1) 1 := by
  rw [map_inv₀]
  change ((RatFunc.laurent 0 RatFunc.X : RatFunc K) : LaurentSeries K)⁻¹=_
  rw [RatFunc.laurent_at_zero,RatFunc.coe_X,←RatFunc.single_inv 1 one_ne_zero,inv_one]

private theorem read_poly (p : K[X]) :
    expand (0:K) (invPoly p)=Residue.reciprocalPoly p := by
  have cc (k : K) : expand 0 (RatFunc.C k)=(HahnSeries.C k : LaurentSeries K) := by
    change ((RatFunc.laurent 0 (RatFunc.C k) : RatFunc K) : LaurentSeries K)=_
    rw [RatFunc.laurent_at_zero,RatFunc.coe_C]
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add,hp,hq]
  | monomial n v => simp only [invPoly,Residue.reciprocalPoly,coe_eval₂RingHom,eval₂_monomial,
      map_mul,map_pow,cc,exX]

private theorem pinj : Function.Injective (invPoly (K:=K)) := by
  intro p q h
  apply infinity_injective
  rw [←read_poly,←read_poly,h]

/-- Substitution of the reciprocal coordinate, retaining a rational function. -/
def invSub : RatFunc K →+* RatFunc K := extend invPoly pinj

theorem inv_X : invSub (RatFunc.X : RatFunc K)=RatFunc.X⁻¹ := by
  rw [←RatFunc.algebraMap_X,invSub,extend_poly]
  simp [invPoly]
theorem inv_C (v : K) : invSub (RatFunc.C v)=RatFunc.C v := by
  rw [←RatFunc.algebraMap_C,invSub,extend_poly]
  simp [invPoly]

theorem ex_inv (f : RatFunc K) : expand (0:K) (invSub f)=Residue.reciprocal f := by
  have poly (p : K[X]) : expand (0:K) (invSub (algebraMap _ (RatFunc K) p)) =
      Residue.reciprocal (algebraMap _ (RatFunc K) p) := by
    rw [invSub,extend_poly,reciprocal_polynomial,read_poly]
  induction f using RatFunc.induction_on with
  | f p q _ => simp only [map_div₀,poly]

/-- The change of variable y=1/t with its differential −dt/t². -/
theorem atInfinity_eq (f : RatFunc K) :
    Residue.atInfinity f = Residue.atPoint (0:K) (-(RatFunc.X⁻¹)^2*invSub f) := by
  change -(Residue.reciprocal f).coeff 1=(expand (0:K) _).coeff (-1)
  rw [map_mul,map_neg,map_pow,exX,ex_inv,neg_mul,HahnSeries.coeff_neg,HahnSeries.single_pow,
    one_pow,LaurentPair.translate]
  rfl

end
end GogMagog.GogInversionResidue
