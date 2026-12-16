import GogMagog.GogResidue10FirstPair

/-! The first moving residue of the *original* physical Gog kernel has
zero partner residue at the endpoint where its outer coordinate tends to
infinity. This includes the boundary order b=h in every width. -/
namespace GogMagog.GogResidue10Endpoint
open GogResidue10FirstPair GogResidue10Chart GeneralPhysicalEndpointJets GeneralMovingEndpoint
  GeneralEndpointScalars GogTwoMovingPoles TowerReduction ConcreteWeight RationalTowerResidue
  Finset ParameterCoefficient
open private vs vb vt spec_generic locus from GogMagog.GeneralPhysicalEndpointJets
open private outer_X outer_C from GogMagog.TowerReflection
open IOTZProof (pair_fin)
noncomputable section

private def fieldNzd {L : Type*} [Field L] : NoZeroDivisors L := inferInstance

private theorem chart_regular (n : ℕ) (c : Curve) :
    let z:=node c n (spectator n)
    (∀i<n+2,Reflection.v (z i)≠0) ∧
    EvenDeterminants.vand (n+2) (fun i => Reflection.v (z i))≠0 := by
  letI := fieldNzd (L:=Field3 (Spectral n))
  let K:=Spectral n
  letI : CharZero K := (RingHom.charZero_iff (ground ℚ n).injective).1 inferInstance
  let z:=node c n (spectator n)
  let u (i : ℕ):=ConcreteWeight.v (z i)
  change (∀i<n+2,u i≠0) ∧ EvenDeterminants.vand (n+2) u≠0
  let y:=RatFunc.X (K:=K)
  let a:=y*(1-y)
  let b:= -(1-y)/y^2
  have zo:=spec_generic n
  have specV (i : ℕ) (hi : i<n) : ConcreteWeight.v (spectator n i)≠0 :=
    mul_ne_zero (zo.1 i hi) (zo.2.1 i hi)
  have distinct (i : ℕ) (hi : i<n) := locus (ConcreteWeight.v (spectator n i)) (specV i hi)
  have L := locus (1:K) one_ne_zero
  have s (i : ℕ) (hi : i<n) : u i=liftE (RatFunc.C (ConcreteWeight.v (spectator n i))) := vs c n _ hi
  have ua : u n=liftE a := vb c n _
  have ub : u (n+1)=liftE b := vt c n _
  have nz (i : ℕ) (hi : i<n+2) : u i≠0 := by
    by_cases ii : i<n
    · rw [s _ ii];exact (_root_.map_ne_zero liftE).mpr ((_root_.map_ne_zero RatFunc.C).mpr (specV i ii))
    rcases (show i=n ∨ i=n+1 by omega) with h|h
    · rw [h,ua];exact (_root_.map_ne_zero liftE).mpr L.2.2.2.1
    · rw [h,ub];exact (_root_.map_ne_zero liftE).mpr L.2.2.2.2.1
  refine ⟨nz,?_⟩
  rw [EvenDeterminants.vand,pair_fin]
  apply prod_ne_zero_iff.mpr;intro i _
  apply prod_ne_zero_iff.mpr;intro j hj
  have ij := mem_Ioi.mp hj
  apply sub_ne_zero.mpr;apply Ne.symm
  by_cases jj : j.val<n
  · rw [s i (by omega),s j jj]
    exact liftE.injective.ne (RatFunc.C.injective.ne (zo.2.2.2 _ (by omega) _ jj ij))
  by_cases ii : i.val<n
  · have I:=distinct i ii
    rcases (show j.val=n ∨ j.val=n+1 by omega) with h|h
    · rw [s i ii,h,ua];exact liftE.injective.ne I.2.2.2.2.2.2.1
    · rw [s i ii,h,ub];exact liftE.injective.ne I.2.2.2.2.2.2.2
  · rw [show i.val=n by omega,show j.val=n+1 by omega,ua,ub]
    exact liftE.injective.ne L.2.2.2.2.2.1

private def pull (n : ℕ) (c : Curve) : Marked (n+1) →+* Marked (n+1) :=
  (GogEndpointChart.chartLift (K:=Spectral n) c).comp (RatFunc.laurent 1).toRingHom

private theorem mark_pull (n : ℕ) (c : Curve) :
    pull n c (P (n+1))=leftMark ∧ pull n c (Q (n+1))=rightMark := by
  change GogEndpointChart.chartLift (K:=Spectral n) c (RatFunc.laurent 1 RatFunc.X)=_ ∧
    GogEndpointChart.chartLift (K:=Spectral n) c (RatFunc.laurent 1 (RatFunc.C RatFunc.X))=_
  simp [GogEndpointChart.chartLift,RatFunc.laurent_X, TowerReflection.lift_C,TowerReflection.lift_X,leftMark,rightMark,add_comm]

private theorem chart_y (n : ℕ) (c : Curve) :
    pull n c (MarkedRegularity.embed (n+1) (variableAt ℚ (n+1) 0))=
      bottom c (endpoint : Field3 (Spectral n)) := by
  change GogEndpointChart.chartLift (K:=Spectral n) c (RatFunc.laurent 1 (RatFunc.C (RatFunc.C RatFunc.X)))=_
  rw [RatFunc.laurent_C]
  simp only [GogEndpointChart.chartLift,TowerReflection.lift_C]
  cases c <;> simp [GogEndpointChart.chart,bottom,endpoint,liftE,outer_X]

private theorem chart_spectator (n : ℕ) (c : Curve) (i : Fin n) :
    pull n c (z (n+1) i.succ)=
      liftK (K:=Spectral n) (spectator n i.val) := by
  change GogEndpointChart.chartLift (K:=Spectral n) c (RatFunc.laurent 1 (RatFunc.C (RatFunc.C (RatFunc.C (variableAt ℚ n i)))))=_
  rw [RatFunc.laurent_C]
  simp only [GogEndpointChart.chartLift,TowerReflection.lift_C]
  cases c <;> simp [GogEndpointChart.chart,spectator,i.isLt,liftK,liftE,outer_C]

private theorem pull_coeff (n a b : ℕ) (c : Curve) (F : Marked (n+1)) :
    GogEndpointChart.chart c (extract (n+1) a b F)=jet a b (pull n c F) := by
  change GogEndpointChart.chart c (atCoeff 1 (b:ℤ) (atCoeff 1 (a:ℤ) F))=_
  trans GogEndpointChart.chart c (atCoeff 1 (b:ℤ) (atCoeff 0 (a:ℤ) (RatFunc.laurent 1 F)))
  · exact congrArg (fun z => GogEndpointChart.chart (K:=Spectral n) c (atCoeff (1:Spectral (n+1)) (b:ℤ) z)) (GogRecenterMarks.recenter _ _ F)
  exact (GogEndpointChart.chart_jets c (RatFunc.laurent 1 F) a b).symm

/-- Equality in the partner rational function field, after the actual
P-then-Q coefficient extraction followed by the first spectral residue. -/
theorem chart_first_residue (n m h a b : ℕ) (c : Curve) :
    let W:=extract (n+2) a b (weight m (n+1) h*ConcreteKernels.kernel .gog (n+2))
    GogEndpointChart.chart c (Residue.atPoint (GogGeneralPoleSupport.root (n+1) 0 c) W) =
      jet a b (afterEdge c n (m+n) h leftMark rightMark (node c n (spectator n))) := by
  intro W
  have first := physical_face c n m h a b
  dsimp only at first
  change GogEndpointChart.chart c (Residue.atPoint (c.point (variableAt ℚ (n+1) 0)) _)=_
  rw [first,pull_coeff,face_map,(mark_pull n c).1,(mark_pull n c).2,chart_y]
  let z:=node c n (spectator n)
  let x:=z (n+1)
  let y:=z n
  let w:=fun i : Fin n=>z i
  have spec : (pull n c ∘ fun i : Fin n => ConcreteWeight.z (n+1) i.succ)=w := by
    funext i
    rw [Function.comp_apply,chart_spectator]
    simp [w,z,node,i.isLt,show (i:ℕ)≠n by omega,show (i:ℕ)≠n+1 by omega]
  rw [spec]
  have yy : bottom c (endpoint:Field3 (Spectral n))=y := by simp [y,z,node]
  have xx : c.point y=x := by
    rw [←yy]
    have hn : (endpoint : Field3 (Spectral n))≠0 := (_root_.map_ne_zero liftE).mpr RatFunc.X_ne_zero
    cases c <;> simp only [x,z,node,if_pos,top,bottom,Curve.point,one_div,sub_sub_cancel] <;> field_simp [hn]
  have g:=chart_regular n c
  have EQ:=core_to_chart c n (m+n) h leftMark rightMark z g.1 g.2
  dsimp only at EQ
  congr 1
  change face c n m h _ _ _ w=_
  unfold face
  rw [yy,xx]
  exact EQ

/-- At each of the three genuine moving curves the actual iterated residue
vanishes at the partner endpoint where the first variable goes to infinity. -/
theorem physical_far (n m h a b : ℕ) (c : Curve) (hb : b≤h) :
    Residue.atPoint (c.farCenter : Spectral n)
      (Residue.atPoint (GogGeneralPoleSupport.root (n+1) 0 c)
        (extract (n+2) a b (weight m (n+1) h*ConcreteKernels.kernel .gog (n+2))))=0 := by
  let R:=Residue.atPoint (GogGeneralPoleSupport.root (n+1) 0 c)
    (extract (n+2) a b (weight m (n+1) h*ConcreteKernels.kernel .gog (n+2)))
  have eq:=chart_first_residue n m h a b c
  have vanish := GeneralPhysicalEndpointJets.physical_residue c n (m+n) h a b hb
  have h0 : Residue.atPoint (0:Spectral n) (GogEndpointChart.chart c R)=0 := by
    rw [show GogEndpointChart.chart c R=_ from eq]
    exact vanish
  cases c with
  | reciprocal => exact h0
  | second => exact h0
  | third =>
    change Residue.atPoint 0 (TowerReflection.outer (Spectral n) R)=0 at h0
    simpa only [CenterComparison.reflect_residue,sub_zero,neg_eq_zero] using h0

end
end GogMagog.GogResidue10Endpoint
