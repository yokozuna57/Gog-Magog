import GogMagog.GogResidue10Chart

namespace GogMagog.GogResidue10FirstPair
open Finset Matrix TowerReduction RationalTowerResidue GogResidue10Physical GogResidue10Evaluation
  GogResidue10Normalization GogResidue10Chart ConcreteWeight GeneralCollision
  GogTwoMovingPoles GeneralEndpointScalars
open GogGeneralPoleSupport (root)
open ParameterCoefficient (atCoeff)
open private variable_ne from GogMagog.MarkedRegularity
open private specNum_map from GogMagog.GeneralEndpointPolynomial
noncomputable section
variable {F K : Type*} [Field F] [Field K]

def face (c : Curve) (n m h : ℕ) (p q y : F) (z : Fin n → F) :=
  core (m+n) h p q (Fin.cons (c.point y) (Fin.cons y z))*self c y /
    (GogFold.pair z cross * (∏i,cross y (z i))*(∏i,cross (c.point y) (z i)))

private theorem self_map (φ : F →+* K) (c : Curve) (y : F) : φ (self c y)=self c (φ y) := by
  cases c <;> simp [self,PoleCancellation.self1,PoleCancellation.self2,PoleCancellation.self3,
    PoleCancellation.special,map_ofNat]

private theorem core_map (φ : F →+* K) {k : ℕ} (m h : ℕ) (p q : F) (z : Fin k → F) :
    φ (core m h p q z)=core m h (φ p) (φ q) (φ ∘ z) := by
  let U (j : ℕ):=if H:j<k then Reflection.v (z ⟨j,H⟩) else 0
  let V (j : ℕ):=if H:j<k then Reflection.v (φ (z ⟨j,H⟩)) else 0
  have gU : φ ∘ U=V := by funext j;by_cases H : j<k <;> simp [U,V,H,Reflection.v,Reflection.bar,Function.comp_def]
  have gi : φ (regularInitial k p U)=regularInitial k (φ p) V := by
    change φ (spectatorNum k p U/spectatorDen k p U)=spectatorNum k (φ p) V/spectatorDen k (φ p) V
    rw [map_div₀,specNum_map,gU]
    simp only [spectatorDen,Reflection.boundary,map_prod,map_add,map_sub,map_one,map_mul,map_pow]
    simp only [show ∀ i,φ (U i)=V i from fun i=>congrFun gU i]
  have al : φ (altDet z (oneBody p q (-(m:ℤ))))=altDet (φ ∘ z) (oneBody (φ p) (φ q) (-(m:ℤ))) := by
    unfold altDet
    rw [RingHom.map_det];congr 1;ext i j
    simp [Function.comp_apply,oneBody,RingHom.mapMatrix_apply]
  have hom (s t : F) (j : ℕ) : φ (OrbitRows.hom s t j)=OrbitRows.hom (φ s) (φ t) j := by
    induction j with
    | zero => exact map_one φ
    | succ j ih => simp [OrbitRows.hom,ih]
  have dg : φ (of (fun i j : Fin k=>OrbitRows.g (z i) j.val)).det =
      (of (fun i j : Fin k=>OrbitRows.g (φ (z i)) j.val)).det := by
    rw [RingHom.map_det];congr 1;ext i j
    simp [RingHom.mapMatrix_apply,OrbitRows.g,OrbitRows.pos,OrbitRows.neg,hom]
  change φ (regularInitial k p U*_*_/_) = regularInitial k (φ p) V*_*_/_
  rw [map_div₀,map_mul,map_mul,gi,al,dg]
  simp [Reflection.v,Reflection.bar,Function.comp_apply]

theorem face_map (φ : F →+* K) (c : Curve) (n m h : ℕ) (p q y : F) (z : Fin n → F) :
    φ (face c n m h p q y z) = face c n m h (φ p) (φ q) (φ y) (φ ∘ z) := by
  have tuple : φ ∘ Fin.cons (c.point y) (Fin.cons y z)=
      Fin.cons (c.point (φ y)) (Fin.cons (φ y) (φ ∘ z)) := by
    funext i;induction i using Fin.cases with
    | zero => exact GogEndpointChart.map_point φ c y
    | succ i => induction i using Fin.cases <;> rfl
  simp only [face,map_div₀,map_mul,core_map,tuple,self_map,GogFold.pair,map_prod,
    cross,Reflection.D,Reflection.E,map_add,map_mul,map_sub,map_one,
    GogEndpointChart.map_point,Function.comp_apply]

private theorem pair_zero {n : ℕ} (y : Fin (n+1) → F) :
    GogFold.pair y cross = (∏i : Fin n,cross (y 0) (y i.succ)) * GogFold.pair (fun i : Fin n=>y i.succ) cross := by
  simp only [GogFold.pair,Fin.prod_univ_succ (f:=fun i=>∏j∈Ioi i,cross (y i) (y j)),
    Fin.prod_Ioi_zero,Fin.prod_Ioi_succ,Function.comp_apply]

private theorem zero_erase (n : ℕ) : (univ.erase (0:Fin (n+1)))=Ioi 0 := by
  ext i;simp [lt_iff_le_and_ne,ne_comm]

private theorem Qunit (n : ℕ) (s : Spectral n) :
    1-Q n*(1-MarkedRegularity.embed n s)≠0 := by
  let F:=Spectral n
  have nonzero : (1-(RatFunc.X:RatFunc F)*RatFunc.C (1-s))≠0 := by
    let p : Polynomial F:=1-Polynomial.X*Polynomial.C (1-s)
    have hp : p≠0 := by intro h;have:=congrArg (Polynomial.eval 0) h;simp [p] at this
    have hn:=RatFunc.algebraMap_ne_zero hp
    simpa only [p,map_sub,map_one,map_mul,RatFunc.algebraMap_X,RatFunc.algebraMap_C] using hn
  have lift:=(_root_.map_ne_zero (RatFunc.C : RatFunc F →+* RatFunc (RatFunc F))).mpr nonzero
  simpa only [map_sub,map_one,map_mul] using lift

/-- The original first residue at the moving root whose partner is the next
spectral variable, in the exact field and marking order of the conjecture. -/
theorem physical_face (c : Curve) (n m h a b : ℕ) :
    let k:=n+1
    let y:=variableAt ℚ k 0
    let z:=fun i : Fin n=>ConcreteWeight.z k i.succ
    Residue.atPoint (c.point y)
      (extract (k+1) a b (weight m k h*ConcreteKernels.kernel .gog (k+1))) =
      extract k a b (face c n m h (P k) (Q k) (MarkedRegularity.embed k y) z) := by
  intro k y z
  let T:=c.point y
  let e:=MarkedRegularity.embed k
  let Y:=variableAt ℚ k
  let spec:=fun i : Fin n=> Y i.succ
  let N:=nodes k T
  have ny (i : Fin k) : Reflection.v (Y i)≠0 :=
    mul_ne_zero (by simpa [Y] using variable_ne i 0) (sub_ne_zero.mpr (by simpa [Y] using (variable_ne i 1).symm))
  have nz (i : Fin (k+1)) : Reflection.v (N i)≠0 ∧ 1-Q k*(1-N i)≠0 := by
    have mapv (s : Spectral k) : e (Reflection.v s)=Reflection.v (e s) := by simp [Reflection.v,Reflection.bar]
    induction i using Fin.cases with
    | zero => exact ⟨mapv T ▸ ((_root_.map_ne_zero e).mpr (root_regular k 0 c)),Qunit k T⟩
    | succ j => exact ⟨mapv (Y j) ▸ ((_root_.map_ne_zero e).mpr (ny j)),Qunit k (Y j)⟩
  have tuple : N=Fin.cons (c.point (e y)) (Fin.cons (e y) z) := by
    funext i;induction i using Fin.cases with
    | zero => exact GogEndpointChart.map_point e c y
    | succ j => induction j using Fin.cases <;> rfl
  have iNorm := normalizer_inverse k 0 c
  change _=self c y / (GogFold.pair Y cross * ∏j∈univ.erase (0:Fin k),cross T (Y j)) at iNorm
  rw [zero_erase,Fin.prod_Ioi_zero,pair_zero] at iNorm
  let d:=self c y/(GogFold.pair spec cross*(∏j,cross y (spec j))*(∏j,cross T (spec j)))
  have norm : (normalizer k 0 c)⁻¹=d := by rw [iNorm];unfold d;congr 1;dsimp only [y,Y,spec];ring
  have de : e d=self c (e y)/(GogFold.pair z cross*(∏j,cross (e y) (z j))*(∏j,cross (c.point (e y)) (z j))) := by
    simp only [d,GogFold.pair,map_div₀,map_mul,map_prod,self_map,cross,Reflection.E,Reflection.D,
      map_add,map_one,map_sub,GogEndpointChart.map_point,T]
    rfl
  have h0 := kernel_first m k h a b 0 c
  change Residue.atPoint T _=extract k a b (numerator m k h (P k) (Q k) N)/_ at h0
  rw [numerator_core m n h _ _ N (fun i=>(nz i).1) (fun i=>(nz i).2),div_eq_mul_inv,norm] at h0
  rw [h0]
  let C:=core (m+n) h (P k) (Q k) N
  have sc : extract k a b (e d*C)=d*extract k a b C := by
    change atCoeff 1 (b:ℤ) (atCoeff 1 (a:ℤ) (RatFunc.C (RatFunc.C d)*C))=_
    rw [MagogFloorJet.atCoeff_C_mul,MagogFloorJet.atCoeff_C_mul];rfl
  rw [mul_comm,←sc]
  apply congrArg (extract k a b)
  change e d*core (m+n) h (P k) (Q k) N=_
  rw [de,tuple]
  unfold face
  ring

end
end GogMagog.GogResidue10FirstPair
