import GogMagog.GogResidue10Exchange

/-! The partner residue at infinity, including the third (non-involutive)
collision curve. Its local coordinate changes by e/(e−1), which preserves
regularity at zero. No split-denominator assumption is needed. -/
namespace GogMagog.GogResidue10PartnerInfinity
open GogResidue10Exchange GogResidue10Endpoint GogTwoMovingPoles GogCollisionExchange
  GogInversionResidue TowerReflection TowerReduction GogOriginSupport Polynomial
  GeneralPhysicalEndpointJets
open private outer_X outer_C from GogMagog.TowerReflection
open private first_shift from GogMagog.MagogSpectralCT
open private variable_not_constant from GogMagog.GogTwoFirstResidue
noncomputable section
set_option maxHeartbeats 900000
variable {F : Type*} [Field F]

private def sub : RatFunc F →+* RatFunc F :=
  (invSub (K:=F)).comp ((outer F).comp invSub)
private theorem sub_C (v : F) : sub (RatFunc.C v)=RatFunc.C v := by simp [sub,inv_C,outer_C]
private theorem sub_X :
    sub (RatFunc.X:RatFunc F)=RatFunc.X/(RatFunc.X-1) := by
  simp only [sub,RingHom.comp_apply,inv_X,map_inv₀,outer_X,map_sub,map_one]
  have eq : 1-(RatFunc.X:RatFunc F)⁻¹=(RatFunc.X-1)/RatFunc.X := by field_simp [RatFunc.X_ne_zero]
  rw [eq,inv_div]

private theorem sub_poly (p : F[X]) : Germ (n:=1) (K:=F)
    (sub (algebraMap F[X] (RatFunc F) p)) (p.eval 0) := by
  have Xg : Germ (n:=1) (K:=F) (RatFunc.X:RatFunc F) 0 := Germ.coord (0:Fin 1)
  have X1 := (Xg.sub (Germ.one 1)).inv (show (0:F)-1≠0 by simp)
  have SX : Germ (n:=1) (K:=F) (sub (RatFunc.X:RatFunc F)) 0 := by
    rw [sub_X,div_eq_mul_inv]
    simpa only [zero_mul] using Xg.mul X1
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simpa only [map_add,eval_add] using hp.add hq
  | monomial n a =>
    rw [←C_mul_X_pow_eq_monomial]
    simp only [map_mul,map_pow,RatFunc.algebraMap_C,RatFunc.algebraMap_X,sub_C,eval_mul,eval_C,eval_pow,eval_X]
    have e : Germ (K:=F) (n:=1) (sub (RatFunc.C a)) a := (sub_C a).symm ▸ Germ.ground 1 a
    exact e.mul (SX.pow n)

private theorem res_germ {f : RatFunc F} {a : F} (H : Germ (n:=1) (K:=F) f a) :
    Residue.atPoint (0:F) f=0 := by
  have ct := constantTerm_zero H (fun _=>1) ⟨0,by simp⟩
  have m : GogOriginSupport.monomial (K:=F) 1 (fun _=>1)=RationalTowerResidue.variableAt F 1 0 := by
    simp [GogOriginSupport.monomial,Fin.prod_univ_one]
  rw [m] at ct
  change ParameterCoefficient.atCoeff (0:F) 0 ((RatFunc.X:RatFunc F)*f)=0 at ct
  rw [←first_shift,←mul_assoc,inv_mul_cancel₀ RatFunc.X_ne_zero,one_mul] at ct
  exact ct

/-- Canonical infinity residue in the original partner variable, with both
physical marking coefficients taken first. -/
theorem physical_infinity (n m h a b : ℕ) (c : Curve) (hb : b≤h) :
    Residue.atInfinity (Residue.atPoint (GogGeneralPoleSupport.root (n+1) 0 c)
      (extract (n+2) a b (ConcreteWeight.weight m (n+1) h*ConcreteKernels.kernel .gog (n+2))))=0 := by
  let y:RatFunc (Spectral n):=RatFunc.X
  let V (c : Curve) : RatFunc (Spectral n) → RatFunc (Spectral n) := value c n m h a b
  have far (c : Curve) : Residue.atPoint c.farCenter (V c y)=0 := by
    rw [show V c y=_ from (physical c n m h a b).symm]
    exact physical_far n m h a b c hb
  have nat (c : Curve) (f : RatFunc (Spectral n) →+* RatFunc (Spectral n)) (hf : ∀t,f (RatFunc.C t)=RatFunc.C t) (r : RatFunc (Spectral n)) :
      f (V c r)=V c (f r) := value_natural n m h a b c f hf r
  have hy : y≠0 := RatFunc.X_ne_zero
  have h1 : 1-y≠0 := sub_ne_zero.mpr (by simpa only [map_one,y] using (variable_not_constant (K:=Spectral n) 1).symm)
  rw [physical,atInfinity_eq]
  change Residue.atPoint (0:Spectral n) (-(y⁻¹)^2*invSub (V c y))=0
  rw [nat c invSub inv_C,show invSub y=y⁻¹ from inv_X]
  cases c with
  | reciprocal =>
    have E : V .reciprocal y= -(-(y⁻¹^2))*V .reciprocal y⁻¹ := value_exchange .reciprocal n m h a b y hy h1
    rw [neg_neg] at E
    rw [neg_mul,←E,map_neg,neg_eq_zero]
    exact far .reciprocal
  | second =>
    have E : V .third (1-y)= -((1-(1-y))⁻¹^2)*V .second (1-(1-y))⁻¹ :=
      value_exchange .third n m h a b ((1-y):RatFunc (Spectral n)) h1 (by simpa using hy)
    rw [sub_sub_cancel] at E
    rw [←E,←show (outer (Spectral n)) (V .third y)=V .third (1-y) from (nat _ _ outer_C y).trans (congrArg (V .third) outer_X),
      CenterComparison.reflect_residue,sub_zero,neg_eq_zero]
    exact far .third
  | third =>
    let s:=y/(y-1)
    have ym : y-1≠0 := sub_ne_zero.mpr (by simpa only [map_one,y] using (variable_not_constant (K:=Spectral n) 1))
    have s0 : s≠0 := div_ne_zero hy ym
    have s1 : 1-s≠0 := by
      change 1-y/(y-1)≠0
      intro H;field_simp [ym] at H
    have ps : 1-s⁻¹=y⁻¹ := by dsimp only [s];rw [inv_div];field_simp [hy]
    have E : V .second s= -(s⁻¹^2)*V .third (1-s⁻¹) := value_exchange .second n m h a b s s0 s1
    rw [ps] at E
    have comp : -(y⁻¹)^2*V .third y⁻¹=(y-1)⁻¹^2 * sub (V .second y) := by
      rw [nat _ _ sub_C,show sub y=s from sub_X,E]
      dsimp only [s];simp only [inv_div,div_pow,div_eq_mul_inv,inv_pow]
      field_simp [hy,ym]
      ring
    rw [comp]
    have chart:=chart_first_residue n m h a b .second
    have pp:=GeneralPhysicalEndpointJets.physical_jet .second n (m+n) h a b hb
    obtain ⟨p,q,hq,eq⟩:=pp
    have f : V .second y = algebraMap (Spectral n)[X] (RatFunc (Spectral n)) (X^(h-b)*p) / algebraMap (Spectral n)[X] (RatFunc (Spectral n)) q :=
      (physical .second n m h a b).symm.trans (chart.trans eq)
    have H := (sub_poly (X^(h-b)*p)).mul ((sub_poly q).inv hq)
    have xs : Germ (n:=1) (K:=Spectral n) y 0 := Germ.coord (0:Fin 1)
    have Z := (((xs.sub (Germ.one 1)).inv (show (0:Spectral n)-1≠0 by simp)).pow 2).mul H
    rw [f,map_div₀,div_eq_mul_inv]
    exact res_germ Z

end
end GogMagog.GogResidue10PartnerInfinity
