import GogMagog.GogJointTaylor
import GogMagog.MagogFloorJet

/-! Taylor-regular rational functions over a specified coefficient subring.
A unit constant term guarantees that extraction lands in that subring. -/
namespace GogMagog.GogTaylorSubring
open Polynomial GogJointTaylor ParameterCoefficient
noncomputable section
variable {F : Type*} [Field F]
private abbrev eval (S : Subring F) := markHom S.subtype

private theorem den_ne (S : Subring F) (p : S[X]) (hp : IsUnit (p.coeff 0)) :
    eval S p ≠0 := by
  apply RatFunc.algebraMap_ne_zero
  intro h
  have hh:=congrArg (fun t : F[X] => t.coeff 0) h
  change (p.map S.subtype).coeff 0=(0:F[X]).coeff 0 at hh
  simp only [coeff_map,coeff_zero] at hh
  exact hp.ne_zero (Subtype.ext hh)

/-- Expand at the physical marking center 1. Both polynomials are in the
shifted variable, so their constant coefficients are the values at that center. -/
def reg (S : Subring F) : Subring (RatFunc F) where
  carrier := {w | ∃ p q : S[X], IsUnit (q.coeff 0) ∧ RatFunc.laurent 1 w=eval S p/eval S q}
  zero_mem' := ⟨0,1,by simp,by simp⟩
  one_mem' := ⟨1,1,by simp,by simp⟩
  neg_mem' := by
    rintro f ⟨p,q,h,e⟩
    exact ⟨-p,q,h,by rw [map_neg,map_neg,e,neg_div]⟩
  mul_mem' := by
    rintro f g ⟨p,q,h,e⟩ ⟨P,Q,H,E⟩
    refine ⟨p*P,q*Q,?_,?_⟩
    · simpa only [mul_coeff_zero] using h.mul H
    · rw [map_mul,map_mul,map_mul,e,E];ring
  add_mem' := by
    rintro f g ⟨p,q,h,e⟩ ⟨P,Q,H,E⟩
    refine ⟨p*Q+P*q,q*Q,?_,?_⟩
    · simpa only [mul_coeff_zero] using h.mul H
    · rw [map_add,map_add,map_mul,map_mul,map_mul,e,E]
      field_simp [den_ne S q h,den_ne S Q H]

theorem C_mem (S : Subring F) {a : F} (h : a∈S) : RatFunc.C a∈reg S := by
  refine ⟨C ⟨a,h⟩,1,by simp,?_⟩
  simp [eval,markHom]

theorem X_mem (S : Subring F) : RatFunc.X ∈ reg S := by
  refine ⟨X+1,1,by simp,?_⟩
  simp [eval,markHom]

/-- A single marked one-body factor introduces no new spectral denominator
once its value at the mark is invertible in the coefficient subring. -/
theorem inv_one_sub_X_C_mem (S : Subring F) (a : F) (ha : a∈S)
    (hz : 1-a≠0) (hi : (1-a)⁻¹∈S) :
    (1-(RatFunc.X:RatFunc F)*RatFunc.C a)⁻¹∈reg S := by
  let b:S:=⟨a,ha⟩
  let u:Sˣ:={val:=1-b,inv:=⟨(1-a)⁻¹,hi⟩,
               val_inv:=Subtype.ext (mul_inv_cancel₀ hz),inv_val:=Subtype.ext (inv_mul_cancel₀ hz)}
  refine ⟨1,1-(X+1)*C b,?_,?_⟩
  · simp only [coeff_sub,coeff_one,if_pos,coeff_C_zero,mul_coeff_zero,coeff_add,coeff_X_zero,zero_add,one_mul]
    exact u.isUnit
  · simp [eval,markHom,b]

/-- Every nonnegative Taylor coefficient of a certified fraction is back
in the specified subring. -/
theorem coeff_mem (S : Subring F) {f : RatFunc F} (h : f∈reg S) (a : ℕ) :
    atCoeff 1 (a:ℤ) f∈S := by
  obtain ⟨P,Q,hq,eq⟩:=h
  obtain ⟨q,k,hk⟩:=jet_fraction.{_,_} P Q a
  have ne : S.subtype (Q.coeff 0)≠0 := fun e => hq.ne_zero (Subtype.ext e)
  have read := hk S.subtype ne
  change atCoeff (0:F) (a:ℤ) (eval S P/eval S Q)=_ at read
  rw [←eq] at read
  have tr : atCoeff 0 (a:ℤ) (RatFunc.laurent 1 f)=atCoeff 1 (a:ℤ) f := by
    unfold atCoeff RationalResidueDerivative.expand
    simp [RatFunc.laurent_at_zero]
  rw [tr,div_eq_mul_inv] at read
  obtain ⟨u,hu⟩ := hq
  rw [←hu,←map_pow,←Units.val_pow_eq_pow_val] at read
  have iu : ((S.subtype ((u^k : Sˣ):S))⁻¹)∈S := by
    exact (show (S.subtype ((u^k : Sˣ):S))⁻¹=S.subtype (((u^k)⁻¹:Sˣ):S) by
      apply inv_eq_of_mul_eq_one_right
      rw [←map_mul,←Units.val_mul,mul_inv_cancel,Units.val_one,map_one]).symm ▸ (((u^k)⁻¹:Sˣ):S).property
  rw [read]
  exact S.mul_mem q.property iu

end
end GogMagog.GogTaylorSubring
