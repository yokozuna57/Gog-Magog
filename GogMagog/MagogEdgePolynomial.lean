import GogMagog.MagogSingleCenters

/-! At x=0 the Schur edge has coefficients polynomial in the partner y.
The inner residue has degree at most the negative x-exponent. -/
namespace GogMagog.MagogCollision
open MagogRationalRows MagogWallWalk RationalResidueDerivative ParameterCoefficient Polynomial Residue
noncomputable section
variable {F : Type} [Field F]

private def atom (u v : ℤ) (x : F) := x^u*(1-x)^v

private theorem atom_edge_reg (n : ℕ) (v : ℤ) (y : F) :
    atPoint 0 (atom (n:ℤ) v (RatFunc.X:RatFunc F)*schurEdge y)=0 := by
  let Z:RatFunc F:=RatFunc.X
  have hv : ∃ s : PowerSeries F,Rep ((1-Z)^v) s := by
    cases v with
    | ofNat n => exact ⟨_,(rep_one.sub rep_X).pow n⟩
    | negSucc n =>
      exact ⟨_,by simpa [zpow_negSucc,inv_pow,G,Z] using (rep_G (K:=F)).pow (n+1)⟩
  obtain ⟨s,hs⟩:=hv
  have dd:=((rep_one.sub ((rep_C y).mul rep_X)).unitInv (den_geo y))
  have ed := ((rep_C y).sub rep_X).mul dd
  have all:=(((rep_X (K:=F)).pow n).mul hs).mul ed
  change (expand 0 _).coeff (-1)=0
  have eq : Rep (atom (n:ℤ) v Z*schurEdge y) (PowerSeries.X^n*s*((PowerSeries.C F y-PowerSeries.X)*geo y)) := by
    simpa only [atom,schurEdge,div_eq_mul_inv,zpow_natCast,Z,mul_comm (RatFunc.X : RatFunc F) (RatFunc.C y)] using all
  rw [eq]; rw [PowerSeries.coeff_coe];rfl

private theorem atPoint_C_mul (c : F) (a : F) (f : RatFunc F) :
    atPoint a (RatFunc.C c*f)=c*atPoint a f := MagogFloorJet.atCoeff_C_mul a (-1) c f

private theorem atom_lift (u v : ℤ) :
    atPoint (0:RatFunc F) (atom u v RatFunc.X)=RatFunc.C (atPoint (0:F) (atom u v RatFunc.X)) := by
  have e:=atCoeff_lift (RatFunc.C : F →+* RatFunc F) 0 (-1) (atom u v RatFunc.X)
  simpa only [atom,map_zero,map_mul,map_zpow₀,map_sub,map_one,TowerReflection.lift_X] using e

/-- No coefficient-field dependence on y remains except this polynomial. -/
theorem edge_residue_polynomial (u v : ℤ) :
    ∃ p : F[X], p.natDegree≤(-u).toNat ∧ atPoint (0:RatFunc F)
      (atom u v (RatFunc.X : RatFunc (RatFunc F))*schurEdge (RatFunc.X : RatFunc F))=algebraMap F[X] (RatFunc F) p := by
  let y:RatFunc F:=RatFunc.X
  let z:RatFunc (RatFunc F):=RatFunc.X
  have rec (s : ℤ) :
      atPoint (0:RatFunc F) (atom s v z*schurEdge y) =
      y*RatFunc.C (atPoint (0:F) (atom s v RatFunc.X)) -
      RatFunc.C (atPoint (0:F) (atom (s+1) v RatFunc.X)) +
        y*atPoint 0 (atom (s+1) v z*schurEdge y) := by
    have nh : (1-z*RatFunc.C y)≠0 := MarkedRegularity.one_sub_X_mul_C _
    have mon : atom (s+1) v z=atom s v z*z := by
      rw [atom,atom,zpow_add_one₀ RatFunc.X_ne_zero];ring
    have eq : atom s v z*schurEdge y =
        RatFunc.C y*atom s v z -atom (s+1) v z+
        RatFunc.C y*(atom (s+1) v z*schurEdge y) := by
      rw [mon];change _*((RatFunc.C y-z)/(1-z*RatFunc.C y)) = _ - _ + RatFunc.C y*(_*((RatFunc.C y-z)/(1-z*RatFunc.C y)))
      field_simp [nh];ring
    rw [eq,map_add,map_sub,atPoint_C_mul,atPoint_C_mul,atom_lift,atom_lift]
  have neg (n : ℕ) : ∃ p : F[X],p.natDegree≤n ∧
      atPoint 0 (atom (-(n:ℤ)) v z*schurEdge y)=algebraMap F[X] (RatFunc F) p := by
    induction n with
    | zero => exact ⟨0,by simp,by simpa only [Nat.cast_zero,neg_zero,map_zero] using atom_edge_reg 0 v y⟩
    | succ n ih =>
      obtain ⟨p,deg,ep⟩:=ih
      let s:ℤ:= -((n+1:ℕ):ℤ)
      let A:=atPoint (0:F) (atom s v RatFunc.X)
      let B:=atPoint (0:F) (atom (-n) v RatFunc.X)
      refine ⟨X*C A - C B + X*p,?_,?_⟩
      · have r : (X*p).natDegree≤n+1 := natDegree_mul_le.trans (by rw [natDegree_X];omega)
        exact (natDegree_add_le ..).trans (max_le ((natDegree_sub_le ..).trans
          (max_le (natDegree_mul_le.trans (by simp)) (by simp))) r)
      · change atPoint 0 (atom s v z*schurEdge y)=_
        rw [rec,show s+1= -(n:ℤ) by dsimp [s];omega,ep]
        simp [A,B,y,map_add,map_sub,map_mul]; exact mul_comm _ _
  by_cases hu : 0≤u
  · refine ⟨0,by simp,?_⟩
    rw [map_zero,←Int.toNat_of_nonneg hu]
    exact atom_edge_reg _ _ _
  · have e : u= -(((-u).toNat:ℕ):ℤ) := by omega
    obtain ⟨p,d,eq⟩:=neg (-u).toNat
    exact ⟨p,d,by rwa [←e] at eq⟩

end
end GogMagog.MagogCollision
