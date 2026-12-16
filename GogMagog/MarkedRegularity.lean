import GogMagog.ConcreteWeight

/-! Denominators in the spectral and marked variables over the rational tower. -/
namespace GogMagog.MarkedRegularity
open ConcreteWeight MagogDeterminant TowerReduction RationalTowerResidue
noncomputable section
variable {k : ℕ}

def embed (k : ℕ) : Spectral k →+* Marked k := RatFunc.C.comp RatFunc.C

private theorem variable_ne (j : Fin k) (a : ℚ) :
    variableAt ℚ k j ≠ ground ℚ k a := by
  intro e
  have h := congrArg (coordinate ℚ k j) e
  rw [coordinate_ground, coordinate_variable, if_pos rfl] at h
  exact one_ne_zero h

theorem branch_ne_zero (j : Fin k) (b : Bool) : branch (z k j) b ≠ 0 := by
  have h0 : variableAt ℚ k j ≠ 0 := by simpa using variable_ne j 0
  have h1 : variableAt ℚ k j ≠ 1 := by simpa using variable_ne j 1
  change branch ((embed k) _) b ≠ 0
  cases b
  · exact (embed k).injective.ne (by simpa using h0) |>.trans_eq (map_zero (embed k))
  · apply sub_ne_zero.mpr
    exact (map_one (embed k)) ▸ (embed k).injective.ne h1.symm

theorem reflection_denominator (j : Fin k) : 1-2*z k j ≠ 0 := by
  have two : (2:Spectral k) ≠ 0 := by
    simpa only [map_ofNat, map_zero] using (ground ℚ k).injective.ne (show (2:ℚ) ≠ 0 by decide)
  have hi : (1:Spectral k) ≠ 2*variableAt ℚ k j := by
    intro e
    have u := congrArg (coordinate ℚ k j) (e.trans (two_mul _))
    simp only [map_add, coordinate_variable, if_true, Derivation.map_one_eq_zero, one_add_one_eq_two] at u
    exact two u.symm
  apply sub_ne_zero.mpr
  change (1:Marked k) ≠ 2*embed k (variableAt ℚ k j)
  simpa only [map_one, map_mul, map_ofNat] using (embed k).injective.ne hi

theorem one_sub_X_mul_C {F : Type*} [Field F] (a : F) :
    1 - (RatFunc.X : RatFunc F) * RatFunc.C a ≠ 0 := by
  have poly : (1-Polynomial.X * Polynomial.C a : Polynomial F) ≠ 0 := by
    intro e
    have he := congrArg (Polynomial.eval 0) e
    simp at he
  simpa only [map_sub, map_mul, map_one, RatFunc.algebraMap_X, RatFunc.algebraMap_C]
    using RatFunc.algebraMap_ne_zero poly

theorem Q_denominator (j : Fin k) (b : Bool) : 1-Q k+Q k*branch (z k j) b ≠ 0 := by
  let t := branch (variableAt ℚ k j) b
  have e : branch (z k j) b = embed k t := by
    cases b <;> simp [t, branch, embed, z]
  rw [e, show 1-Q k+Q k*embed k t = RatFunc.C
    (1-RatFunc.X*RatFunc.C (1-t)) by simp [Q,embed]; ring]
  exact (map_ne_zero RatFunc.C).mpr (one_sub_X_mul_C _)

theorem P_denominator (j : Fin k) : 1-P k*z k j ≠ 0 :=
  one_sub_X_mul_C (RatFunc.C (variableAt ℚ k j))
end
end GogMagog.MarkedRegularity
