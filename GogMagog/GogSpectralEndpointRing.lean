import GogMagog.GogGeneralPoleDistinct

/-! The spectral coefficient subring allowing only poles at zero and one
in the outer variable. -/
namespace GogMagog.GogSpectralEndpointRing
open Polynomial RationalTowerResidue TowerReduction
open private variable_ne from GogMagog.MarkedRegularity
noncomputable section
variable (F : Type*) [Field F]

def edge : F[X] := X*(1-X)

private theorem nz : algebraMap F[X] (RatFunc F) (edge F)≠0 := by
  apply RatFunc.algebraMap_ne_zero
  apply mul_ne_zero Polynomial.X_ne_zero
  intro h
  have e:=congrArg (Polynomial.eval (0:F)) h
  simp at e

def endpoint : Subring (RatFunc F) where
  carrier := {f | ∃ (p : F[X]) (r : ℕ),
    f=algebraMap F[X] (RatFunc F) p / (algebraMap F[X] (RatFunc F) (edge F))^r}
  one_mem' := ⟨1,0,by simp⟩
  zero_mem' := ⟨0,0,by simp⟩
  neg_mem' := by rintro f ⟨p,r,h⟩;exact ⟨-p,r,by rw [map_neg,neg_div,h]⟩
  mul_mem' := by
    rintro f g ⟨p,r,hr⟩ ⟨q,t,ht⟩
    exact ⟨p*q,r+t,by rw [hr,ht,map_mul,pow_add];ring⟩
  add_mem' := by
    rintro f g ⟨p,r,hr⟩ ⟨q,t,ht⟩
    refine ⟨p*(edge F)^t+q*(edge F)^r,r+t,?_⟩
    rw [hr,ht,map_add,map_mul,map_mul,map_pow,map_pow,pow_add]
    field_simp [nz F]

theorem scalar (u : F) : RatFunc.C u∈endpoint F := ⟨C u,0,by simp⟩

theorem invX : (RatFunc.X : RatFunc F)⁻¹∈endpoint F := by
  refine ⟨1-X,1,?_⟩
  have z := nz F
  simp only [edge,map_mul,map_sub,map_one,RatFunc.algebraMap_X] at z ⊢
  field_simp [RatFunc.X_ne_zero,right_ne_zero_of_mul z]

theorem invBar : (1-(RatFunc.X : RatFunc F))⁻¹∈endpoint F := by
  refine ⟨X,1,?_⟩
  have z := nz F
  simp only [edge,map_mul,map_sub,map_one,RatFunc.algebraMap_X] at z ⊢
  field_simp [RatFunc.X_ne_zero,right_ne_zero_of_mul z]

def A (n : ℕ) : Subring (Spectral (n+1)) := endpoint (Spectral n)

theorem node (n : ℕ) (i : Fin (n+1)) : variableAt ℚ (n+1) i∈A n := by
  induction i using Fin.cases with
  | zero => exact ⟨X,0,by simp; rfl⟩
  | succ j => exact scalar _ _

theorem node_inv (n : ℕ) (i : Fin (n+1)) : (variableAt ℚ (n+1) i)⁻¹∈A n := by
  induction i using Fin.cases with
  | zero => exact invX _
  | succ j =>
    change (RatFunc.C (variableAt ℚ n j))⁻¹∈endpoint _
    rw [←map_inv₀];exact scalar _ _

theorem node_bar_inv (n : ℕ) (i : Fin (n+1)) : (1-variableAt ℚ (n+1) i)⁻¹∈A n := by
  induction i using Fin.cases with
  | zero => exact invBar _
  | succ j =>
    change (1-RatFunc.C (variableAt ℚ n j))⁻¹∈endpoint _
    rw [←map_one RatFunc.C,←map_sub,←map_inv₀];exact scalar _ _

end
end GogMagog.GogSpectralEndpointRing
