import GogMagog.GogResidue10Specialization
import GogMagog.GogGeneralConclusion

/-! First-residue formulas for the original two-mark Gog kernel in its
outer variable. Its generic simple-pole coefficient is the two-mark jet of
the specialized numerator divided by the other linear factors. -/
namespace GogMagog.GogResidue10Physical
open Polynomial Finset TowerReduction RationalTowerResidue GogGeneralPoleSupport
  GogTaylorSubring GogSpectralEndpointRing GogResidue10Specialization
  GogTwoMovingPoles ConcreteWeight ParameterCoefficient
open ConcreteKernels (kernel)
open GogSpectralEndpointRing (edge)
open private variable_ne from GogMagog.MarkedRegularity
open private regular_fraction from GogMagog.MixedPoleRegular
noncomputable section
universe u
variable {F : Type u} [Field F]

private theorem eval_denom {t : F} {f : RatFunc F} {p q : F[X]} (hq : q.eval t ≠0)
    (rep : f=algebraMap _ (RatFunc F) p / algebraMap _ _ q) : f.denom.eval t ≠0 := by
  have nz : q≠0 := fun h => hq (by rw [h,eval_zero])
  obtain ⟨d,hd⟩ := (RatFunc.denom_dvd nz).mpr ⟨p,rep⟩
  intro h; apply hq;rw [hd,eval_mul,h,zero_mul]

private theorem eval_fraction {t : F} {f : RatFunc F} {p q : F[X]} (hq : q.eval t ≠0)
    (rep : f=algebraMap _ (RatFunc F) p / algebraMap _ _ q) :
    RatFunc.eval (RingHom.id F) t f=p.eval t/q.eval t := by
  have d := eval_denom hq rep
  have nz : q≠0 := fun h => hq (by rw [h,eval_zero])
  have pair := congrArg (Polynomial.eval t) ((RatFunc.num_mul_eq_mul_denom_iff nz).mpr rep)
  unfold RatFunc.eval
  change f.num.eval t/f.denom.eval t=p.eval t/q.eval t
  exact (div_eq_div_iff d hq).mpr (by simpa only [eval_mul] using pair)

private theorem endpoint_regular {t : F} (ht : t*(1-t)≠0) (z : endpoint F) :
    z.val.denom.eval t ≠0 := by
  obtain ⟨p,r,h⟩:=z.property
  exact eval_denom (p:=p) (q:=(GogSpectralEndpointRing.edge F)^r) (by simpa [GogSpectralEndpointRing.edge] using pow_ne_zero r ht)
    (by rwa [map_pow])

/-- Genuine evaluation homomorphism on the spectral coefficient subring. -/
def atNode (t : F) (ht : t*(1-t)≠0) : endpoint F →+* F where
  toFun f := RatFunc.eval (RingHom.id F) t f.val
  map_zero' := RatFunc.eval_zero _ _
  map_one' := RatFunc.eval_one _ _
  map_add' f g := RatFunc.eval_add _ _ (by simpa using endpoint_regular ht f)
    (by simpa using endpoint_regular ht g)
  map_mul' f g := RatFunc.eval_mul _ _ (by simpa using endpoint_regular ht f)
    (by simpa using endpoint_regular ht g)

/-- Evaluation followed by the two original mark lifts. -/
def markedValue (m n h : ℕ) (t : Spectral n) (ht : t*(1-t)≠0) : Marked n :=
  lift (reg (A n)) (lift (A n) (atNode t ht))
    ⟨separated m n h,GogSeparatedRegular.marked m n h⟩

theorem two_coefficients (m n h a b : ℕ) (t : Spectral n) (ht : t*(1-t)≠0) :
    let f := extract (n+1) a b (separated m n h)
    atNode t ht ⟨f,GogSeparatedRegular.extracted m n h a b⟩ =
      extract n a b (markedValue m n h t ht) := by
  intro f
  let M := (⟨separated m n h,GogSeparatedRegular.marked m n h⟩ : reg (reg (A n)))
  let s := atNode t ht
  have p := lift_coeff (reg (A n)) (lift (A n) s) M a
  have q := lift_coeff (A n) s ⟨_,coeff_mem _ M.property a⟩ b
  exact q.trans (congrArg (atCoeff 1 (b:ℤ)) p)

theorem root_regular (n : ℕ) (i : Fin n) (c : Curve) :
    root n i c*(1-root n i c)≠0 := by
  let y:=variableAt ℚ n i
  have y0 : y≠0 := by simpa [y] using variable_ne i 0
  have y1 : y≠1 := by simpa [y] using variable_ne i 1
  have ny : 1-y≠0 := sub_ne_zero.mpr y1.symm
  have iy : y⁻¹≠1 := fun h => y1 (inv_eq_one.mp h)
  have i1 : (1-y)⁻¹≠1 := fun h => y0 (by have := inv_eq_one.mp h;linear_combination -this)
  change (c.point y)*(1-c.point y)≠0
  cases c <;> simp [Curve.point,inv_ne_zero y0,inv_ne_zero ny,sub_ne_zero.mpr iy.symm,
    sub_ne_zero.mpr i1.symm,y0,ny]

/-- A finite enumeration, with no repeated point, of all moving roots. -/
private def branch : Fin 3 → Curve := ![.reciprocal,.second,.third]
private def idx : Curve → Fin 3 | .reciprocal => 0 | .second => 1 | .third => 2
private theorem idx_branch (c : Fin 3) : idx (branch c)=c := by fin_cases c <;> rfl
private theorem branch_idx (c : Curve) : branch (idx c)=c := by cases c <;> rfl
private def pole (n : ℕ) (w : Fin n × Fin 3) := root n w.1 (branch w.2)
private theorem pole_inj (n : ℕ) : Function.Injective (pole n) := by
  intro i j h
  have H := root_injective n (a₁:=(i.1,branch i.2)) (a₂:=(j.1,branch j.2)) h
  exact Prod.ext (congrArg (fun z : Fin n × Curve => z.1) H)
    (by simpa only [idx_branch] using congrArg (fun z => idx z.2) H)

private def diffs (n : ℕ) (w : Fin n × Fin 3) : (Spectral n)[X] :=
  ∏ i ∈ univ.erase w, (X-C (pole n i))

/-- Spectator prefactor times the product of differences from every other
moving point, evaluated on the specified curve. -/
def normalizer (n : ℕ) (i : Fin n) (c : Curve) : Spectral n :=
  spectator n * (diffs n (i,idx c)).eval (root n i c)

private theorem dnonzero (n : ℕ) (w : Fin n × Fin 3) :
    (diffs n w).eval (pole n w)≠0 := by
  simp only [diffs,eval_prod,eval_sub,eval_X,eval_C]
  apply prod_ne_zero_iff.mpr;intro i hi
  exact sub_ne_zero.mpr (fun h => (mem_erase.mp hi).1 ((pole_inj n h).symm))

theorem normalizer_nonzero (n : ℕ) (i : Fin n) (c : Curve) :
    normalizer n i c≠0 := by
  apply mul_ne_zero (spectator_ne_zero n)
  simpa only [pole,branch_idx] using dnonzero n (i,idx c)

private theorem mixed_prod (n : ℕ) :
    mixedDen n=algebraMap (Spectral n)[X] (RatFunc (Spectral n))
      (C (spectator n)* ∏ i : Fin n × Fin 3,(X-C (pole n i))) := by
  simp only [map_mul,map_prod,map_sub,RatFunc.algebraMap_X,RatFunc.algebraMap_C,
    Fintype.prod_prod_type,Fin.prod_univ_succ,Fin.prod_univ_one,pole,branch,mixedDen]
  simp [mul_assoc]

/-- Exact first residue of the original physical kernel. Both mark extractions
can be taken after specialization to the chosen curve, in their original order. -/
theorem physical_first_residue (m n h a b : ℕ) (i : Fin n) (c : Curve) :
    Residue.atPoint (root n i c)
      (extract (n+1) a b (weight m n h*kernel .gog (n+1))) =
      extract n a b (markedValue m n h (root n i c) (root_regular n i c)) / normalizer n i c := by
  let w := (i,idx c)
  let t:=root n i c
  let s:=extract (n+1) a b (separated m n h)
  let d:=C (spectator n)*diffs n w
  have wt : pole n w=t := by simp [w,t,pole,branch_idx]
  have dn : d.eval t≠0 := by simpa [d,w,t,normalizer] using normalizer_nonzero n i c
  have fact : mixedDen n=algebraMap _ (RatFunc (Spectral n)) d * (RatFunc.X-RatFunc.C t) := by
    rw [mixed_prod,←prod_erase_mul _ _ (mem_univ w),wt]
    simp only [d,map_mul,map_sub,RatFunc.algebraMap_X,RatFunc.algebraMap_C,diffs];ring
  obtain ⟨p,r,hp⟩:=GogSeparatedRegular.extracted m n h a b
  let q:=(GogSpectralEndpointRing.edge (Spectral n))^r
  have qn : q.eval t≠0 := by simpa only [q,GogSpectralEndpointRing.edge,eval_pow,eval_mul,eval_X,eval_sub,eval_one,t] using pow_ne_zero r (root_regular n i c)
  have sq : s=algebraMap _ (RatFunc (Spectral n)) p/algebraMap _ (RatFunc (Spectral n)) q := by simpa only [q,map_pow] using hp
  have value := (eval_fraction qn sq).symm.trans (two_coefficients m n h a b t (root_regular n i c))
  rw [physical_fraction,fact,show extract (n+1) a b (separated m n h)=_ from sq,←value]
  rw [show normalizer n i c=d.eval t by simp [normalizer,d,w,t]]
  change Residue.atPoint t _=p.eval t/q.eval t/d.eval t
  have eq : (algebraMap _ (RatFunc (Spectral n)) p / algebraMap _ _ q) /
      (algebraMap _ _ d * (RatFunc.X-RatFunc.C t)) =
      (algebraMap _ _ p / algebraMap _ _ (q*d))/(RatFunc.X-RatFunc.C t) := by rw [map_mul _ q d];simp only [div_eq_mul_inv,mul_inv_rev];ring
  rw [eq,Residue.simple_pole _ _ _ (by rw [eval_mul];exact mul_ne_zero qn dn),eval_mul]
  ring

end
end GogMagog.GogResidue10Physical
