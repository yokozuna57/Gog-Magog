import GogMagog.GogResidue10Normalization

/-! Joint Laurent chart with coordinates (P−1,Q−1,1/x) in the physical
coefficient order. Positivity in the reciprocal coordinate controls every
ordered marking jet, without uniformity assumptions on analytic limits. -/
namespace GogMagog.GogInfinityChart
open Finset RationalTowerResidue TowerReduction ConcreteWeight TowerReflection
open GogInversionResidue GogOriginSupport ParameterCoefficient
open private expand_Z from GogMagog.MagogRationalRows
open private coeff_const_mul from GogMagog.Andreief
open private init_map gog_map from GogMagog.ConcreteAlternation
open private factor from GogMagog.GogOriginSupport
noncomputable section
variable {K : Type*} [Field K]

abbrev Triple (K : Type*) [Field K] := RatFunc (RatFunc (RatFunc K))

def chartBase : Triple K →+* Triple K :=
  (lift (lift (invSub (K:=K)))).comp
    ((lift (RatFunc.laurent (1:RatFunc K)).toRingHom).comp
      (RatFunc.laurent (1:RatFunc (RatFunc K))).toRingHom)

def chart (n : ℕ) : Marked (n+1) →+* (tower (Spectral n) 3).carrier := chartBase (K:=Spectral n)

abbrev coord (K : Type*) [Field K] := variableAt K 3

@[simp] theorem chart_P (n : ℕ) : chart n (P (n+1))=1+coord (Spectral n) 0 := by
  change chartBase (K:=Spectral n) (RatFunc.X:Triple (Spectral n))=_
  unfold chartBase
  dsimp only [RingHom.comp_apply,AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom]
  simp only [RingHom.comp_apply,AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,map_add,map_one,map_inv₀,RingHom.id_apply,RatFunc.laurent_X,TowerReflection.lift_X,TowerReflection.lift_C,add_comm]; rfl

@[simp] theorem chart_Q (n : ℕ) : chart n (Q (n+1))=1+coord (Spectral n) 1 := by
  change chartBase (K:=Spectral n) (RatFunc.C (RatFunc.X:RatFunc (RatFunc (Spectral n))))=_
  unfold chartBase
  dsimp only [RingHom.comp_apply,AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom]
  simp only [RingHom.comp_apply,AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,map_add,map_one,map_inv₀,RingHom.id_apply,RatFunc.laurent_X,RatFunc.laurent_C,TowerReflection.lift_X,TowerReflection.lift_C,add_comm]; rfl

@[simp] theorem chart_outer (n : ℕ) :
    chart n (z (n+1) 0)=(coord (Spectral n) 2)⁻¹ := by
  change chartBase (K:=Spectral n) (RatFunc.C (RatFunc.C (RatFunc.X:RatFunc (Spectral n))))=_
  unfold chartBase
  dsimp only [RingHom.comp_apply,AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom]
  simp only [RingHom.comp_apply,AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,map_add,map_one,map_inv₀,RingHom.id_apply,RatFunc.laurent_C,TowerReflection.lift_C,inv_X]; rfl

@[simp] theorem chart_spectator (n : ℕ) (i : Fin n) :
    chart n (z (n+1) i.succ)=ground (Spectral n) 3 (variableAt ℚ n i) := by
  change chartBase (K:=Spectral n) (RatFunc.C (RatFunc.C (RatFunc.C (variableAt ℚ n i))))=_
  unfold chartBase
  dsimp only [RingHom.comp_apply,AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom]
  simp only [RingHom.comp_apply,AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,map_add,map_one,map_inv₀,RingHom.id_apply,RatFunc.laurent_C,TowerReflection.lift_C,inv_C,ground];rfl

/-- The physical spectral nodes in the joint infinity chart. -/
def points (n : ℕ) : Fin (n+1) → (tower (Spectral n) 3).carrier :=
  Fin.cons ((coord (Spectral n) 2)⁻¹) (ground (Spectral n) 3 ∘ variableAt ℚ n)

/-- All original factors of the Gog density after the simultaneous change of
variables, including the Pfaffian and both mark arguments. -/
theorem density (m n h : ℕ) :
    chart n (weight m n h * ConcreteKernels.kernel .gog (n+1)) =
      let p := 1+coord (Spectral n) 0
      let q := 1+coord (Spectral n) 1
      let x := points n
      common x p q (2-((m+n+1:ℕ):ℤ)) (n+h) *
        (ConcreteKernels.initialFactor x p * ConcreteKernels.gogKernel x q) := by
  have zc : (fun i : Fin (n+1) => chart n (z _ i))=points n := by
    funext i
    exact Fin.cases (chart_outer n) (chart_spectator n) i
  simp only [weight,ConcreteKernels.kernel,map_mul,common_map,init_map,gog_map,zc,chart_P,chart_Q]

theorem chart_coeff (n a b : ℕ) (W : Marked (n+1)) :
    invSub (extract (n+1) a b W) =
      atCoeff (0:RatFunc (Spectral n)) (b:ℤ) (atCoeff 0 (a:ℤ) (chart n W)) := by
  let K := Spectral n
  let W₀ := RatFunc.laurent (1:RatFunc (RatFunc K)) W
  let W₁ := lift (RatFunc.laurent (1:RatFunc K)).toRingHom W₀
  have A := GogRecenterMarks.recenter (1:RatFunc (RatFunc K)) (a:ℤ) W
  have B := GogRecenterMarks.exchange a b W₀
  change invSub (atCoeff (1:RatFunc K) (b:ℤ) (atCoeff 1 (a:ℤ) W))=_
  rw [A]
  change invSub (atCoeff (1:RatFunc K) (b:ℤ) (atCoeff 0 (a:ℤ) W₀))=_
  rw [B]
  let φ := invSub (K:=K)
  have p := atCoeff_lift (lift φ) 0 (a:ℤ) W₁
  have q := atCoeff_lift φ 0 (b:ℤ) (atCoeff 0 (a:ℤ) W₁)
  rw [map_zero] at p q
  change φ (atCoeff 0 (b:ℤ) (atCoeff 0 (a:ℤ) W₁))=atCoeff 0 (b:ℤ) (atCoeff 0 (a:ℤ) (lift (lift φ) W₁))
  rw [p,q]

private def read : (n : ℕ) → (Fin n → ℤ) → (tower K n).carrier → K
  | 0,_,f => f
  | n+1,s,f => read n (s ∘ Fin.succ) (atCoeff 0 (s 0) f)

private theorem shift (e : ℤ) (f : RatFunc K) :
    atCoeff 0 0 (RatFunc.X^(-e)*f)=atCoeff 0 e f := by
  change (RationalResidueDerivative.expand 0 _).coeff 0=_
  rw [map_mul,map_zpow₀,expand_Z,←RatFunc.single_zpow,LaurentPair.translate,zero_sub,neg_neg]
  rfl

private theorem ct_read (n : ℕ) (s : Fin n → ℤ) (W : (tower K n).carrier) :
    Andreief.ct K n (monomial n (fun i => -s i)*W) = read n s W := by
  induction n with
  | zero => simp [monomial,Andreief.ct,read];rfl
  | succ n ih =>
    rw [factor]
    change Andreief.ct K n (atCoeff 0 0
      ((RatFunc.C (monomial n (fun i => -s i.succ)) * RatFunc.X^(-s 0))*W))=_
    rw [mul_assoc,coeff_const_mul,shift]
    exact ih (s ∘ Fin.succ) _

theorem atInfinity_of_germ (n a b : ℕ) (W : Marked (n+1)) (D : ℤ) (hD : 2≤D)
    (r : Spectral n) (h : Germ ((coord (Spectral n) 2)^(-D) * chart n W) r) :
    Residue.atInfinity (extract (n+1) a b W)=0 := by
  let S := Spectral n
  let t := coord S
  let E : Fin 3 → ℤ := ![-(a:ℤ),-(b:ℤ),D-1]
  let q : Fin 3 → ℤ := ![(a:ℤ),(b:ℤ),1]
  have nz : t 2 ≠ 0 := by
    change RatFunc.C (RatFunc.C (RatFunc.X:RatFunc S)) ≠ 0
    exact (map_ne_zero _).mpr ((map_ne_zero _).mpr RatFunc.X_ne_zero)
  have pos : 0<E 2 := by change 0<D-1;omega
  have vanish := constantTerm_zero h E ⟨2,pos⟩
  have M : monomial 3 E*((t 2)^(-D)*chart n W) =
      monomial 3 (fun i => -q i)*chart n W := by
    simp only [monomial,Fin.prod_univ_three]
    change t 0^(-(a:ℤ)) * t 1^(-(b:ℤ)) * t 2^(D-1) * (t 2^(-D)*chart n W)=
      t 0^(-(a:ℤ)) * t 1^(-(b:ℤ)) * t 2^(-1:ℤ)*chart n W
    calc
      _ = t 0^(-(a:ℤ))*t 1^(-(b:ℤ))*(t 2^(D-1)*t 2^(-D))*chart n W := by ring
      _ = _ := by rw [←zpow_add₀ nz,show D-1+-D=(-1:ℤ) by omega]
  rw [M,ct_read] at vanish
  change atCoeff (0:S) 1 (atCoeff (0:RatFunc S) (b:ℤ) (atCoeff 0 (a:ℤ) (chart n W)))=0 at vanish
  rw [←chart_coeff] at vanish
  change -(Residue.reciprocal (extract (n+1) a b W)).coeff 1=0
  rw [←ex_inv]
  exact neg_eq_zero.mpr vanish

end
end GogMagog.GogInfinityChart
