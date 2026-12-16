import GogMagog.GogMixed10Spectators
import GogMagog.TW10MixedGeneric

/-! Endpoint support of the original first moving residue after both marking
coefficients, for any number of independent spectator variables. -/
namespace GogMagog.GogMixed10Physical
open Finset TowerReduction RationalTowerResidue GogMixed10Det GeneralEndpointScalars
  GogTwoMovingPoles GogSpectralEndpointRing GogTaylorSubring ConcreteWeight
  GogResidue10FirstPair GogResidue10Chart GeneralCollision
open private variable_ne from GogMagog.MarkedRegularity
open private markInv from GogMagog.GogSeparatedRegular
open private pull chart_regular chart_y chart_spectator from GogMagog.GogResidue10Endpoint
noncomputable section
variable {F T : Type*} [Field F] [Field T]

private abbrev B (n : ℕ) := reg (reg (A n))
private abbrev e (n : ℕ) := MarkedRegularity.embed (n+1)
private abbrev y (n : ℕ) := variableAt ℚ (n+1) 0
private def base (n : ℕ) (c : Curve) (i : ℕ) : Spectral (n+1) :=
  if h:i<n then variableAt ℚ (n+1) (⟨i,h⟩ : Fin n).succ
  else if i=n then y n else c.point (y n)
private def row (n : ℕ) (c : Curve) (i : ℕ) := e n (base n c i)

private theorem small (n : ℕ) (c : Curve) (i : Fin n) :
    row n c i = ConcreteWeight.z (n+1) i.succ := by simp [row,base,i.isLt];rfl
private theorem middle (n : ℕ) (c : Curve) : row n c n = e n (y n) := by simp [row,base]
private theorem top (n : ℕ) (c : Curve) : row n c (n+1) = c.point (row n c n) := by
  simp [row,base,show ¬n+1<n by omega,GogEndpointChart.map_point]

private def unitNode (S : Subring F) (t : F) := regularNode S t ∧ t≠0 ∧ t⁻¹∈S
private theorem unit_bar {S : Subring F} {t : F} (h : unitNode S t) : unitNode S (1-t) := by
  unfold unitNode regularNode at *
  simpa only [sub_sub_cancel] using
    And.intro (And.intro (S.sub_mem S.one_mem h.1.1) h.2) h.1.2
private theorem unit_inv {S : Subring F} {t : F} (h : unitNode S t) : unitNode S t⁻¹ := by
  have b : 1-t⁻¹= -(1-t)/t := by field_simp [h.2.1]
  have u : (1-t⁻¹)⁻¹ = t * (-(1-t)⁻¹) := by rw [b,inv_div,div_eq_mul_inv,inv_neg]
  exact ⟨⟨h.2.2,by rw [b];exact div_ne_zero (neg_ne_zero.mpr h.1.2.1) h.2.1,
    u ▸ S.mul_mem h.1.1 (S.neg_mem h.1.2.2)⟩,inv_ne_zero h.2.1,by simpa using h.1.1⟩
private theorem unit_curve {S : Subring F} {t : F} (c : Curve) (h : unitNode S t) :
    unitNode S (c.point t) := by
  cases c with
  | reciprocal => exact unit_inv h
  | second => exact unit_bar (unit_inv h)
  | third => exact unit_inv (unit_bar h)
private theorem source (n : ℕ) (i : Fin (n+1)) : unitNode (A n) (variableAt ℚ (n+1) i) :=
  ⟨⟨GogSpectralEndpointRing.node n i,sub_ne_zero.mpr (by simpa using (variable_ne i 1).symm),
    node_bar_inv n i⟩,by simpa using variable_ne i 0,node_inv n i⟩
private theorem base_unit (n : ℕ) (c : Curve) (i : ℕ) : unitNode (A n) (base n c i) := by
  unfold base
  split
  · exact source _ _
  split
  · exact source _ _
  · exact unit_curve c (source _ _)
private theorem embed_mem (n : ℕ) {a : Spectral (n+1)} (ha : a∈A n) : e n a∈B n :=
  C_mem _ (C_mem _ ha)
private theorem bar_map (φ : F→+*T) (t : F) : φ (1-t)=1-φ t := by rw [map_sub,map_one]
private theorem unit_embed (n : ℕ) {t : Spectral (n+1)} (u : unitNode (A n) t) :
    unitNode (B n) (e n t) := by
  refine ⟨⟨embed_mem n u.1.1,?_,?_⟩,(_root_.map_ne_zero (e n)).mpr u.2.1,?_⟩
  · rw [←bar_map];exact (_root_.map_ne_zero (e n)).mpr u.1.2.1
  · rw [←bar_map,←map_inv₀];exact embed_mem n u.1.2.2
  · rw [←map_inv₀];exact embed_mem n u.2.2
private theorem marked_units (n : ℕ) {t : Spectral (n+1)} (u : unitNode (A n) t) :
    (Reflection.boundary (P (n+1)) (Reflection.v (e n t)))⁻¹∈B n ∧
    (1-Q (n+1)*e n t)⁻¹∈B n := by
  have g:=markInv n t u.1.1 u.1.2.1 u.1.2.2
  have b:=unit_bar u
  have h:=markInv n (1-t) b.1.1 b.1.2.1 b.1.2.2
  simp only [Reflection.boundary_factor,Reflection.bar,_root_.mul_inv_rev]
  exact ⟨(B n).mul_mem ((bar_map (e n) t) ▸ h.1) g.1,g.2⟩

private theorem pulled (n : ℕ) (c : Curve) (i : ℕ) (hi : i<n+2) :
    pull n c (row n c i)=GeneralPhysicalEndpointJets.node c n (GeneralPhysicalEndpointJets.spectator n) i := by
  by_cases k : i<n
  · have h:=chart_spectator n c (⟨i,k⟩:Fin n)
    rw [small n c (⟨i,k⟩:Fin n)]
    simpa only [GeneralPhysicalEndpointJets.node,show i≠n+1 by omega,show i≠n by omega,if_false] using h
  rcases (show i=n ∨ i=n+1 by omega) with rfl|rfl
  · simp [middle,chart_y,GeneralPhysicalEndpointJets.node]
  · rw [top,middle,GogEndpointChart.map_point,chart_y]
    have hn : (GeneralPhysicalEndpointJets.endpoint : GeneralPhysicalEndpointJets.Field3 (Spectral n))≠0 :=
      (_root_.map_ne_zero GeneralPhysicalEndpointJets.liftE).mpr RatFunc.X_ne_zero
    cases c <;> simp only [GeneralPhysicalEndpointJets.node,if_pos,GeneralEndpointScalars.top,
      GeneralEndpointScalars.bottom,Curve.point,one_div,sub_sub_cancel] <;> field_simp [hn]
private theorem vand_ne (n : ℕ) (c : Curve) :
    EvenDeterminants.vand (n+2) (fun i=>Reflection.v (row n c i))≠0 := by
  have h:=(chart_regular n c).2
  have eq : (pull n c) (EvenDeterminants.vand (n+2) (fun i=>Reflection.v (row n c i))) =
      EvenDeterminants.vand (n+2) (fun i=>Reflection.v (GeneralPhysicalEndpointJets.node c n (GeneralPhysicalEndpointJets.spectator n) i)) := by
    simp only [EvenDeterminants.vand,IOTZProof.pair_fin,map_prod,map_sub,Reflection.v,Reflection.bar,map_mul,map_one]
    apply prod_congr rfl;intro i _
    apply prod_congr rfl;intro j _
    rw [pulled _ _ i i.isLt,pulled _ _ j j.isLt]
  intro f;apply h;rw [←eq,f,map_zero]
private theorem ordered {n : ℕ} {c : Curve} {i j : ℕ} (hij : i<j) (hj : j<n+2) :
    Reflection.v (row n c i)≠Reflection.v (row n c j) := by
  have h:=vand_ne n c
  rw [EvenDeterminants.vand,IOTZProof.pair_fin] at h
  let I : Fin (n+2):=⟨i,by omega⟩
  let J : Fin (n+2):=⟨j,hj⟩
  exact (sub_ne_zero.mp ((prod_ne_zero_iff.mp (prod_ne_zero_iff.mp h I (mem_univ I))) J (mem_Ioi.mpr hij))).symm

private theorem mixed (n : ℕ) (c : Curve) (i : Fin n) :
    cross (row n c (n+1)) (row n c i)*cross (row n c n) (row n c i)≠0 := by
  let Y:=variableAt ℚ (n+1)
  let t:=c.point (Y 0)
  let d:=GogFold.pair Y cross * ∏j∈univ.erase (0 : Fin (n+1)),cross t (Y j)
  have u : d≠0 := by
    intro H
    have h := GogResidue10Normalization.normalizer_inverse (n+1) 0 c
    change _ = self c (Y 0)/d at h
    rw [H,div_zero] at h
    exact inv_ne_zero (GogResidue10Physical.normalizer_nonzero _ _ _) h
  have s : cross t (Y i.succ)≠0 := prod_ne_zero_iff.mp (right_ne_zero_of_mul u) _ (by simp)
  have q : cross (Y 0) (Y i.succ)≠0 :=
    prod_ne_zero_iff.mp (prod_ne_zero_iff.mp (left_ne_zero_of_mul u) 0 (mem_univ _)) _ (mem_Ioi.mpr (Fin.succ_pos i))
  have v := (_root_.map_ne_zero (e n)).mpr (mul_ne_zero s q)
  rw [top,middle,small]
  simpa only [t,Y,map_mul,cross,Reflection.E,Reflection.D,map_one,map_add,map_sub,
    GogEndpointChart.map_point] using v

private theorem marked (n m h : ℕ) (c : Curve)
    (X : let Y:=e n (y n); 2*Y-1≠0 ∧ 2-Y≠0 ∧ PoleCancellation.special Y≠0 ∧
        OrbitRows.weight (OrbitRows.second Y)≠0 ∧ OrbitRows.weight (OrbitRows.third Y)≠0) :
    face c n m h (P (n+1)) (Q (n+1)) (e n (y n))
      (fun i : Fin n=>ConcreteWeight.z (n+1) i.succ) ∈ B n := by
  let z:=row n c
  have U (i : ℕ) : unitNode (B n) (z i) := unit_embed n (base_unit n c i)
  have M (i : ℕ) := marked_units n (base_unit n c i)
  have II := GogMixed10Spectators.initial_mem n z (small n c) (fun i=>(M i).1)
  have DD := GogMixed10Spectators.den_mem n h z (small n c) (fun i=>(M i).2)
  have X' : 2*z n-1≠0 ∧ 2-z n≠0 ∧ PoleCancellation.special (z n)≠0 ∧
        OrbitRows.weight (OrbitRows.second (z n))≠0 ∧ OrbitRows.weight (OrbitRows.third (z n))≠0 := by
    rwa [show z n=e n (y n) from middle _ _]
  have eval : GeneralMovingEndpoint.afterEdge c n (m+n) h (P (n+1)) (Q (n+1)) z ∈ B n := by
    apply GogMixed10Regular.after_mem (B n) c n (m+n) h _ _ z (top n c) (X_mem _) (C_mem _ (X_mem _))
      (fun i=>U i) _ (mixed n c) _ (ordered (by omega) (by omega)) _ (fun i=>M i) II DD
    · rintro w (rfl|rfl)
      · exact ⟨by simpa only [OrbitRows.second,Curve.point,one_div] using (unit_curve .second (U n)).1,X'.2.2.2.1⟩
      · exact ⟨by simpa only [OrbitRows.third,Curve.point,one_div] using (unit_curve .third (U n)).1,X'.2.2.2.2⟩
    · rw [show z (n+1)=c.point (z n) from top _ _]
      exact GogMixed10Regular.fixed (B n) c (z n) (U n).1.1 (U n).2.2 (U n).1.2.2
        (U n).2.1 (U n).1.2.1 X'.1 X'.2.1 X'.2.2.1
    · intro i hi;exact ⟨ordered hi (by omega),ordered (by omega) (by omega)⟩
  have eq:=core_to_chart c n (m+n) h (P (n+1)) (Q (n+1)) z
    (fun i _=>mul_ne_zero (U i).2.1 (U i).1.2.1) (vand_ne n c)
  have eY : e n (y n)=z n := (middle n c).symm
  have eT : c.point (z n)=z (n+1) := (top n c).symm
  have eS : (fun i : Fin n=>ConcreteWeight.z (n+1) i.succ) = (fun i : Fin n=>z i) :=
    funext (fun i=>(small n c i).symm)
  rw [eS,face,eY,eT];exact eq.symm ▸ eval

/-- The physical first residue has only the possible finite poles 0 and 1
in the partner coordinate, for every width and every pair of Taylor degrees. -/
theorem support (n m h a b : ℕ) (c : Curve) :
    Residue.atPoint (GogGeneralPoleSupport.root (n+1) 0 c)
      (extract (n+2) a b (weight m (n+1) h*ConcreteKernels.kernel .gog (n+2)))∈A n := by
  change Residue.atPoint (c.point (y n)) _ ∈ A n
  have eq:=physical_face c n m h a b
  dsimp only at eq
  rw [eq]
  exact coeff_mem _ (coeff_mem _ (marked n m h c (TW10MixedGeneric.exceptions n)) a) b

end
end GogMagog.GogMixed10Physical
