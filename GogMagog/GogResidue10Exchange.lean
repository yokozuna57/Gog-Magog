import GogMagog.GogResidue10Endpoint

/-! Coordinate exchange and Jacobian for the moving-pole residue of the
actual arbitrary-rank density, with spectators fixed. -/
namespace GogMagog.GogResidue10Exchange
open Finset TowerReduction RationalTowerResidue GogTwoMovingPoles GogCollisionExchange
  GogResidue10FirstPair GogResidue10Normalization GogResidue10Endpoint GeneralEndpointScalars
  ConcreteWeight ParameterCoefficient
open private core_perm from GogMagog.GogResidue10Chart
noncomputable section
variable {F : Type*} [Field F]

private theorem self_exchange (c : Curve) (y : F) (hy : y≠0) (hb : 1-y≠0) :
    self c y= -(jacobian c y)*self (reverse c) (c.point y) := by
  have h (t : F) (ht : t≠0) :
      2*t⁻¹-1=(2-t)/t ∧ 2-t⁻¹=(2*t-1)/t ∧
      1-2*(1-t⁻¹)=(2-t)/t ∧ PoleCancellation.special (1-t⁻¹)=PoleCancellation.special t/t^2 ∧
      PoleCancellation.special t⁻¹=PoleCancellation.special t/t^2 := by
    unfold PoleCancellation.special
    constructor
    · field_simp
    constructor
    · field_simp
    constructor
    · field_simp;ring
    constructor <;> field_simp <;>ring
  cases c with
  | reciprocal =>
    simp only [self,reverse,Curve.point,jacobian,PoleCancellation.self1,neg_neg,(h y hy).1,(h y hy).2.1]
    simp only [div_eq_mul_inv,_root_.mul_inv_rev,inv_inv,inv_pow]
    generalize (2-y)⁻¹=A
    generalize (2*y-1)⁻¹=B
    field_simp [hy];ring
  | second =>
    simp only [self,reverse,Curve.point,jacobian,PoleCancellation.self2,PoleCancellation.self3,sub_sub_cancel,(h y hy).2.2.1,(h y hy).2.2.2.1]
    simp only [div_eq_mul_inv,_root_.mul_inv_rev,inv_inv,inv_pow]
    generalize (2-y)⁻¹=A
    generalize (PoleCancellation.special y)⁻¹=B
    field_simp [hy];ring
  | third =>
    simp only [self,reverse,Curve.point,jacobian,PoleCancellation.self3,PoleCancellation.self2,
      (h (1-y) hb).2.1,(h (1-y) hb).2.2.2.2]
    rw [show 2*(1-y)-1=1-2*y by ring,
      show PoleCancellation.special (1-y)=PoleCancellation.special y by unfold PoleCancellation.special;ring]
    simp only [div_eq_mul_inv,_root_.mul_inv_rev,inv_inv,inv_pow]
    generalize (1-2*y)⁻¹=A
    generalize (PoleCancellation.special y)⁻¹=B
    generalize (1-y)=t at hb ⊢
    field_simp [hb];ring

private theorem core_swap (m h : ℕ) (p q x y : F) {n : ℕ} (z : Fin n → F) :
    core m h p q (Fin.cons x (Fin.cons y z))=core m h p q (Fin.cons y (Fin.cons x z)) := by
  let w : Fin (n+2) → F := Fin.cons x (Fin.cons y z)
  let π : Equiv.Perm (Fin (n+2)):=Equiv.swap 0 1
  have tup : w ∘ π=Fin.cons y (Fin.cons x z) := by
    funext i; induction i using Fin.cases with
    | zero => simp [w,π]
    | succ j =>
      induction j using Fin.cases with
      | zero => simp [w,π]
      | succ j =>
        have a : j.succ.succ≠0 := Fin.succ_ne_zero _
        have b : j.succ.succ≠1 := fun H => Fin.succ_ne_zero _ (Fin.succ_injective _ H)
        simp [w,π,Equiv.swap_apply_of_ne_of_ne a b]
  rw [←tup];exact (core_perm m h p q w π).symm

theorem face_exchange (c : Curve) (n m h : ℕ) (p q y : F) (z : Fin n → F)
    (hy : y≠0) (hb : 1-y≠0) :
    face c n m h p q y z= -(jacobian c y)*face (reverse c) n m h p q (c.point y) z := by
  have inv : (reverse c).point (c.point y)=y := by cases c <;> simp [reverse,Curve.point]
  unfold face
  rw [inv,core_swap (m+n) h p q (c.point y) y z,self_exchange c y hy hb]
  rw [mul_right_comm (GogFold.pair z cross)]
  ring

/-- Keep all spectators independent and vary the single partner coordinate. -/
def value (c : Curve) (n m h a b : ℕ) (y : Spectral (n+1)) :=
  extract (n+1) a b (face c n m h (P (n+1)) (Q (n+1))
    (MarkedRegularity.embed (n+1) y) (fun i : Fin n=>z (n+1) i.succ))

theorem physical (c : Curve) (n m h a b : ℕ) :
    Residue.atPoint (GogGeneralPoleSupport.root (n+1) 0 c)
      (extract (n+2) a b (weight m (n+1) h*ConcreteKernels.kernel .gog (n+2))) =
      value c n m h a b (RatFunc.X : RatFunc (Spectral n)) := physical_face c n m h a b

theorem value_exchange (c : Curve) (n m h a b : ℕ) (y : Spectral (n+1))
    (hy : y≠0) (hb : 1-y≠0) :
    value c n m h a b y= -(jacobian c y)*value (reverse c) n m h a b (c.point y) := by
  let e:=MarkedRegularity.embed (n+1)
  let z:=fun i : Fin n=>ConcreteWeight.z (n+1) i.succ
  have ne : e y≠0 := (_root_.map_ne_zero e).mpr hy
  have nb : 1-e y≠0 := by rw [←map_one e,←map_sub];exact (_root_.map_ne_zero e).mpr hb
  have J : e (-(jacobian c y))= -(jacobian c (e y)) := by cases c <;> simp [jacobian]
  have H:=face_exchange c n m h (P (n+1)) (Q (n+1)) (e y) z ne nb
  rw [←GogEndpointChart.map_point e,←J] at H
  unfold value
  rw [H]
  change atCoeff 1 (b:ℤ) (atCoeff 1 (a:ℤ) (RatFunc.C (RatFunc.C (-(jacobian c y)))*_))=_
  rw [MagogFloorJet.atCoeff_C_mul,MagogFloorJet.atCoeff_C_mul];rfl

theorem value_natural (n m h a b : ℕ) (c : Curve) (φ : Spectral (n+1) →+* Spectral (n+1))
    (fixes : ∀ t : Spectral n,φ (RatFunc.C t)=RatFunc.C t) (y : Spectral (n+1)) :
    φ (value c n m h a b y)=value c n m h a b (φ y) := by
  let ψ:=TowerReflection.lift (TowerReflection.lift φ)
  let e:=MarkedRegularity.embed (n+1)
  let z:=fun i : Fin n=>ConcreteWeight.z (n+1) i.succ
  have spec : ψ ∘ z=z := by
    funext i
    change ψ (RatFunc.C (RatFunc.C (RatFunc.C (variableAt ℚ n i))))=_
    simp only [ψ,TowerReflection.lift_C,fixes];rfl
  have py : ψ (e y)=e (φ y) := by simp [ψ,e,MarkedRegularity.embed,TowerReflection.lift_C]
  have M : ψ (face c n m h (P (n+1)) (Q (n+1)) (e y) z) =
      face c n m h (P (n+1)) (Q (n+1)) (e (φ y)) z := by
    rw [face_map,py,spec]
    simp [ψ,P,Q,TowerReflection.lift_X,TowerReflection.lift_C]
  let G:=face c n m h (P (n+1)) (Q (n+1)) (e y) z
  have L := atCoeff_lift (TowerReflection.lift φ) 1 (a:ℤ) G
  have R := atCoeff_lift φ 1 (b:ℤ) (atCoeff 1 (a:ℤ) G)
  rw [map_one] at L R
  unfold value
  change φ (atCoeff 1 (b:ℤ) (atCoeff 1 (a:ℤ) G))=_
  rw [←R,←L,show TowerReflection.lift (TowerReflection.lift φ) G=_ from M];rfl

end
end GogMagog.GogResidue10Exchange
