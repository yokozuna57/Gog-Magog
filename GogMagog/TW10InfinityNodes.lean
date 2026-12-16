import GogMagog.TW10InfinityChart
import GogMagog.GogInfinity10Factors

/-! Exact leading terms at the reciprocal spectral end. Both free marking
increments have positive coordinate degree at the common origin. -/
namespace GogMagog.GogInfinityChart
open GogInfinityDegree GogOriginSupport RationalTowerResidue TowerReduction
open private variable_ne from GogMagog.MarkedRegularity
noncomputable section

abbrev T (n : ℕ) := coord (Spectral n) 2
def A (n : ℕ) : Fin (n+1) → Spectral n := Fin.cons 1 (variableAt ℚ n)
def C0 (n : ℕ) : Fin (n+1) → Spectral n := Fin.cons 0 fun _ => 1

theorem T_ne (n : ℕ) : T n≠0 := by
  change RatFunc.C (RatFunc.C (RatFunc.X:RatFunc (Spectral n))) ≠ 0
  exact (map_ne_zero _).mpr ((map_ne_zero _).mpr RatFunc.X_ne_zero)
theorem T_germ (n : ℕ) : Germ (T n) (0:Spectral n) := Germ.coord (2:Fin 3)

theorem lead_one (n : ℕ) (i : Fin (n+1)) :
    Lead (T n) (s i) 1 (C0 n i) := by
  refine Fin.cases ?_ (fun j => ?_) i
  · simpa [s,C0,Lead] using T_germ n
  · simpa [s,C0] using Lead.one (T n)

theorem lead_point (n : ℕ) (i : Fin (n+1)) :
    Lead (T n) (s i) (points n i) (A n i) := by
  refine Fin.cases ?_ (fun j => ?_) i
  · simpa [s,Lead,points,A,mul_inv_cancel₀ (T_ne n)] using (Germ.one (K:=Spectral n) 3)
  · simpa [s,Lead,points,A] using (Germ.ground 3 (variableAt ℚ n j))

theorem lead_bar (n : ℕ) (i : Fin (n+1)) :
    Lead (T n) (s i) (1-points n i) (C0 n i-A n i) := (lead_one n i).sub (lead_point n i)

theorem A_ne (n : ℕ) (i : Fin (n+1)) : A n i≠0 := by
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [A]
  · simpa [A] using variable_ne j 0

theorem bar_ne (n : ℕ) (i : Fin (n+1)) : C0 n i-A n i ≠0 := by
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [C0,A]
  · simp only [C0,A,Fin.cons_succ];exact sub_ne_zero.mpr (by simpa using (variable_ne j 1).symm)

theorem mark_lead (n : ℕ) (i : Fin 3) : Lead (T n) 0 (1+coord (Spectral n) i) 1 := by
  apply Lead.ofGerm
  simpa using (Germ.one (K:=Spectral n) 3).add (Germ.coord i)

theorem units_point (n : ℕ) (i : Fin (n+1)) :
    UnitDeg (T n) (s i) (points n i) := ⟨_,A_ne n i,lead_point n i⟩

theorem units_bar (n : ℕ) (i : Fin (n+1)) :
    UnitDeg (T n) (s i) (1-points n i) := ⟨_,bar_ne n i,lead_bar n i⟩

theorem units_mark_point (n : ℕ) (j : Fin 3) (i : Fin (n+1)) :
    UnitDeg (T n) (s i) (1-(1+coord (Spectral n) j)*points n i) := by
  have h := (mark_lead n j).mul (T_ne n) (lead_point n i)
  simp only [zero_add,one_mul] at h
  exact ⟨_,bar_ne n i,(lead_one n i).sub h⟩

theorem units_mark_bar (n : ℕ) (j : Fin 3) (i : Fin (n+1)) :
    UnitDeg (T n) (s i) (1-(1+coord (Spectral n) j)*(1-points n i)) := by
  have h := (mark_lead n j).mul (T_ne n) (lead_bar n i)
  simp only [zero_add,one_mul] at h
  exact ⟨_,by simpa only [sub_sub_cancel] using A_ne n i,(lead_one n i).sub h⟩

end
end GogMagog.GogInfinityChart
