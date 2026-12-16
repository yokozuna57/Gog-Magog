import GogMagog.GogResidue10Evaluation

/-! Geometric normalizer of each moving simple residue, and cancellation of
the common one-body factors to the exponent used in the endpoint computation. -/
namespace GogMagog.GogResidue10Normalization
open Polynomial Finset TowerReduction RationalTowerResidue GogGeneralPoleSupport
  GogResidue10Physical GogResidue10Evaluation GogTwoMovingPoles GeneralCollision
  ConcreteWeight
open private idx pole branch_idx diffs mixed_prod from GogMagog.GogResidue10Physical
open private slope remaining linear_factor mixed from GogMagog.GogTwoMovingPoles
open private cross_linear from GogMagog.GogGeneralPoleSupport
open private variable_ne from GogMagog.MarkedRegularity
noncomputable section
variable {F : Type*} [Field F]

private def cp (y : F) : F[X] := GeneralEndpointScalars.cross X (C y)
private def remPoly (c : Curve) (y : F) : F[X] := C (slope c y) * remaining c X (C y)

private theorem cp_map (y : F) :
    algebraMap F[X] (RatFunc F) (cp y) = cross RatFunc.X (RatFunc.C y) := by
  simp only [cp,cross,GeneralEndpointScalars.cross,Reflection.E,Reflection.D,map_mul,map_add,map_one,map_sub,RatFunc.algebraMap_X,RatFunc.algebraMap_C]

private theorem cp_eval (x y : F) : (cp y).eval x=cross x y := by
  simp only [cp,GeneralEndpointScalars.cross,cross,Reflection.E,Reflection.D,eval_mul,eval_add,eval_one,eval_sub,eval_C,eval_X]

private theorem divLinear (y : F) (c : Curve) (hy : y≠0) (hy1 : 1-y≠0) :
    cp y=(X-C (c.point y))*remPoly c y := by
  apply IsFractionRing.injective F[X] (RatFunc F)
  rw [cp_map]
  have y0 : (RatFunc.C y:RatFunc F)≠0 := by simpa using hy
  have y1 : 1-(RatFunc.C y:RatFunc F)≠0 := by
    exact (show RatFunc.C (1-y)=1-RatFunc.C y by simp only [map_sub,map_one]) ▸ ((_root_.map_ne_zero RatFunc.C).mpr hy1)
  have h := linear_factor c (RatFunc.X:RatFunc F) (RatFunc.C y) y0 y1
  cases c <;> simpa only [cp,mixed,cross,remPoly,slope,remaining,Curve.point,Reflection.E,Reflection.D,
    map_add,map_sub,map_one,map_pow,map_mul,map_neg,map_inv₀,RatFunc.algebraMap_X,
    RatFunc.algebraMap_C,mul_assoc] using h

private theorem rem_eval (c : Curve) (y : F) (hy : y≠0) (h1 : 1-y≠0) :
    ((remPoly c y).eval (c.point y))⁻¹=GeneralEndpointScalars.self c y := by
  cases c with
  | reciprocal =>
    simp only [remPoly,eval_mul,eval_C,remaining,Reflection.D,eval_add,eval_sub,eval_mul,eval_X,eval_C,eval_one]
    have eq := PoleCancellation.residue1 y hy
    simp only [PoleCancellation.t1,one_div,Reflection.D] at eq
    simp only [Curve.point,slope,GeneralEndpointScalars.self,PoleCancellation.self1]
    rw [←mul_assoc,eq,show -(2*y-1)*(2-y) = -((2*y-1)*(2-y)) by ring,inv_neg,neg_div,one_div]
  | second =>
    simp only [remPoly,eval_mul,eval_C,remaining,Reflection.E,Reflection.D,eval_add,eval_sub,eval_mul,eval_X,eval_C,eval_one]
    have eq := PoleCancellation.residue2 y hy
    simp only [PoleCancellation.t2,one_div,Reflection.E,Reflection.D] at eq
    simp only [Curve.point,slope,GeneralEndpointScalars.self,PoleCancellation.self2]
    rw [←mul_assoc,eq];simp
  | third =>
    simp only [remPoly,eval_mul,eval_C,remaining,Reflection.E,Reflection.D,eval_add,eval_sub,eval_mul,eval_X,eval_C,eval_one]
    have eq := PoleCancellation.residue3 y h1
    simp only [PoleCancellation.t3,one_div,Reflection.E,Reflection.D] at eq
    simp only [Curve.point,slope,GeneralEndpointScalars.self,PoleCancellation.self3]
    rw [←mul_assoc]
    have frac := (eq_div_iff h1).mpr ((mul_comm _ _).trans eq)
    rw [frac]
    simp only [div_eq_mul_inv,_root_.mul_inv_rev,inv_inv,inv_neg]
    ring

/-- Explicit normalization in terms of the two-body simple-edge residue
self(c,y), the surviving pair products, and the uncollided scattering factors. -/
theorem normalizer_inverse (n : ℕ) (i : Fin n) (c : Curve) :
    (normalizer n i c)⁻¹ =
      GeneralEndpointScalars.self c (variableAt ℚ n i) /
      (GogFold.pair (variableAt ℚ n) cross *
        ∏ j ∈ univ.erase i, cross (root n i c) (variableAt ℚ n j)) := by
  let z:=variableAt ℚ n
  let y:=z i
  let t:=root n i c
  let w:=(i,idx c)
  let D:=C (spectator n)* ∏ v : Fin n × Fin 3,(X-C (pole n v))
  have zeros (j : Fin n) : z j≠0 ∧ 1-z j≠0 :=
    ⟨by simpa [z] using variable_ne j 0,sub_ne_zero.mpr (by simpa [z] using (variable_ne j 1).symm)⟩
  have D1 : D=(C (spectator n)*diffs n w)*(X-C t) := by
    unfold D;rw [←prod_erase_mul _ _ (mem_univ w)];simp [diffs,pole,w,t,branch_idx,mul_assoc]
  have D2 : D=C (GogFold.pair z cross)*∏ j,cp (z j) := by
    apply IsFractionRing.injective (Spectral n)[X] (RatFunc (Spectral n))
    rw [show algebraMap _ (RatFunc (Spectral n)) D=mixedDen n from (mixed_prod n).symm]
    rw [map_mul,map_prod,RatFunc.algebraMap_C]
    simp only [cp_map,fun j => cross_linear (z j) (zeros j).1 (zeros j).2,mixedDen,spectator,map_mul,
      map_prod,prod_mul_distrib,root,z];ring
  have D3 : D=(C (GogFold.pair z cross)*(∏ j∈univ.erase i,cp (z j))*remPoly c y)*(X-C t) := by
    rw [D2,←prod_erase_mul _ _ (mem_univ i),divLinear (z i) c (zeros i).1 (zeros i).2]
    dsimp only [t,y,root,z];ring
  have canceled := mul_right_cancel₀ (X_sub_C_ne_zero t) (D1.symm.trans D3)
  have H := congrArg (Polynomial.eval t) canceled
  simp only [eval_mul,eval_C,eval_prod,cp_eval] at H
  change normalizer n i c= _ at H
  have re : ((remPoly c y).eval t)⁻¹=GeneralEndpointScalars.self c y := rem_eval c y (zeros i).1 (zeros i).2
  rw [H,_root_.mul_inv_rev,re,div_eq_mul_inv]

private theorem scalar (n h : ℕ) (q z : F) (v0 : Reflection.v z≠0) (unit : 1-q*(1-z)≠0) :
    (MagogDeterminant.lambda z)^(n+h) / ConcreteWeight.boundary q (ConcreteWeight.v z) *
      (ConcreteWeight.v z^(((n+1:ℕ):ℤ)-2)*(1-q*(1-z))) =
      ((Reflection.v z)^(h+1)*(1-q*z))⁻¹ := by
  change (Reflection.v z)⁻¹^(n+h)/Reflection.boundary q (Reflection.v z)*
    ((Reflection.v z)^(((n+1:ℕ):ℤ)-2)*(1-q*(1-z)))=_
  rw [Reflection.boundary_factor]
  have e : (Reflection.v z)⁻¹^(n+h)*(Reflection.v z)^(((n+1:ℕ):ℤ)-2) =
      ((Reflection.v z)^(h+1))⁻¹ := by
    rw [inv_pow,←zpow_natCast,←zpow_neg,←zpow_add₀ v0,←zpow_natCast,←zpow_neg]
    congr 1;push_cast;omega
  simp only [Reflection.bar,div_eq_mul_inv,_root_.mul_inv_rev]
  calc _ = ((Reflection.v z)⁻¹^(n+h)*(Reflection.v z)^(((n+1:ℕ):ℤ)-2)) *
      (1-q*z)⁻¹ * (((1-q*(1-z))⁻¹)*(1-q*(1-z))) := by ring
    _ = _ := by rw [e,inv_mul_cancel₀ unit];ring

def core {k : ℕ} (m h : ℕ) (p q : F) (z : Fin k → F) :=
  let u := fun j : ℕ => if H : j<k then Reflection.v (z ⟨j,H⟩) else 0
  regularInitial k p u * altDet z (oneBody p q (-(m:ℤ))) *
    (Matrix.of fun i j : Fin k => OrbitRows.g (z i) j.val).det /
    (∏ i, (Reflection.v (z i))^(h+1)*(1-q*z i))

/-- The exponent in the chart is m+n for the actual width n+2, after
all the one-body factors common to the original mixed denominator cancel. -/
theorem numerator_core (m n h : ℕ) (p q : F) (z : Fin (n+2) → F)
    (v0 : ∀ i,Reflection.v (z i)≠0) (unit : ∀ i,1-q*(1-z i)≠0) :
    numerator m (n+1) h p q z=core (m+n) h p q z := by
  have s := congrArg (fun f : Fin (n+2) → F => ∏ i,f i)
    (funext fun i => scalar (n+1) h q (z i) (v0 i) (unit i))
  simp only [prod_mul_distrib,prod_div_distrib,prod_pow,prod_inv_distrib] at s
  have e : (2:ℤ)-((m+(n+1)+1:ℕ):ℤ) = -((m+n:ℕ):ℤ) := by omega
  unfold numerator common core
  rw [e]
  simp only [prod_mul_distrib,prod_pow,prod_inv_distrib] at s ⊢
  linear_combination (regularInitial (n+2) p (fun j : ℕ => if H : j<n+2 then Reflection.v (z ⟨j,H⟩) else 0) *
    altDet z (oneBody p q (-((m+n:ℕ):ℤ))) * (Matrix.of fun i j : Fin (n+2) => OrbitRows.g (z i) j.val).det)*s

end
end GogMagog.GogResidue10Normalization
