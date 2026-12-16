import GogMagog.GeneralEndpointSpectrum

/-! Double marking jets of the actual rational moving-edge expression at its
remaining endpoint. The outer variable is P−1 and the inner variable is Q. -/
namespace GogMagog.GeneralPhysicalEndpointJets
open Polynomial Finset GeneralMovingEndpoint GogTwoMovingPoles GeneralEndpointScalars
open GeneralEndpointPolynomial GogUnscaleRegular GogPoleInterchange ParameterCoefficient
open private regular_fraction from GogMagog.MixedPoleRegular
noncomputable section
set_option synthInstance.maxHeartbeats 900000
set_option maxHeartbeats 1800000
variable {K : Type*} [Field K]

abbrev Field3 (K : Type*) [Field K] := RatFunc (RatFunc (RatFunc K))
def chartMap : Chart K →+* Field3 K :=
  (algebraMap (RatFunc (RatFunc K))[X] (Field3 K)).comp (mapRingHom shift)
def liftE : RatFunc K →+* Field3 K := RatFunc.C.comp RatFunc.C
def liftK : K →+* Field3 K := liftE.comp RatFunc.C
def endpoint : Field3 K := liftE (RatFunc.X : RatFunc K)
def leftMark : Field3 K := 1+RatFunc.X
def rightMark : Field3 K := RatFunc.C RatFunc.X

private theorem eval_ep : chartMap (ep : Chart K)=endpoint := by
  simp [chartMap,ep,GogUnscaleRegular.shift,endpoint,liftE]
private theorem eval_P : chartMap (mkP : Chart K)=leftMark := by
  simp [chartMap,mkP,leftMark]
private theorem eval_d : chartMap (mkD : Chart K)=
    RatFunc.C ((RatFunc.X-1)/RatFunc.C (RatFunc.X : RatFunc K)) := by
  simp [chartMap,mkD,GogUnscaleRegular.shift]
private theorem eval_K (z : K) : chartMap (base z)=liftK z := by
  simp [chartMap,base,liftK,liftE,GogUnscaleRegular.shift]
private theorem eval_Q : 1+chartMap (ep : Chart K)*chartMap mkD=rightMark := by
  rw [eval_ep,eval_d]
  let e := RatFunc.C (RatFunc.X : RatFunc K)
  have ne : e≠0 := (_root_.map_ne_zero (RatFunc.C : RatFunc K →+* RatFunc (RatFunc K))).mpr RatFunc.X_ne_zero
  change 1+RatFunc.C e*RatFunc.C (((RatFunc.X:RatFunc (RatFunc K))-1)/e)=RatFunc.C (RatFunc.X:RatFunc (RatFunc K))
  rw [←map_mul,show e*((RatFunc.X-1)/e)=RatFunc.X-1 by field_simp]
  simp

/-- The spectral variables on one of the three actual endpoint charts. -/
def node (c : Curve) (n : ℕ) (z : ℕ → K) (i : ℕ) : Field3 K :=
  if i=n+1 then top c endpoint / endpoint else if i=n then bottom c endpoint else liftK (z i)

def jet (a b : ℕ) (f : Field3 K) :=
  atCoeff (1:RatFunc K) (b:ℤ) (atCoeff (0:RatFunc (RatFunc K)) (a:ℤ) f)

private theorem signs {L : Type*} [Field L] {v w : L} : v^2=w^2 → v=w ∨ v= -w := sq_eq_sq_iff_eq_or_eq_neg.mp

private theorem sq_jet {f g : Field3 K} (eq : f^2=g^2) (a b : ℕ) (j : ℕ) (r d : K[X])
    (gform : jet a b g = algebraMap K[X] (RatFunc K) (X^j*r) / algebraMap K[X] (RatFunc K) d) :
    ∃ r' : K[X],jet a b f = algebraMap K[X] (RatFunc K) (X^j*r') / algebraMap K[X] (RatFunc K) d := by
  rcases signs (L:=Field3 K) (v:=f) (w:=g) eq with same|opp
  · exact ⟨r,by rw [same,gform]⟩
  · refine ⟨-r,?_⟩
    rw [opp,show jet a b (-g)= -jet a b g by simp [jet],gform]
    simp only [map_mul,map_neg,mul_neg,neg_div]

variable [CharZero K]

/-- Divisibility by e^(h−b) in the double jet of afterEdge. The p-jet is
taken at zero in the outer coordinate P−1 and the q-jet at Q=1. -/
theorem jet_on_chart (c : Curve) (n m h a b : ℕ) (z : ℕ → K) (hb : b≤h)
    (z0 : ∀ i<n,z i≠0) (z1 : ∀ i<n,1-z i≠0)
    (zz : ∀ i : Fin n,∀ j∈Ioi i,cross (z i) (z j)≠0)
    (he : (endpoint : Field3 K)≠0) (hs : 1-(endpoint : Field3 K)≠0)
    (hc : 1-(endpoint : Field3 K)+endpoint^2≠0)
    (nz : ∀ i<n+2,ConcreteWeight.v (node c n z i)≠0)
    (ab : ConcreteWeight.v (node c n z n)≠ConcreteWeight.v (node c n z (n+1)))
    (outside : ∀ i<n, ConcreteWeight.v (node c n z i)≠ConcreteWeight.v (node c n z n) ∧
      ConcreteWeight.v (node c n z i)≠ConcreteWeight.v (node c n z (n+1)))
    (vd : EvenDeterminants.vand n (fun i=>ConcreteWeight.v (node c n z i))≠0)
    (hp : 1-(leftMark : Field3 K)*endpoint≠0)
    (bd : Reflection.boundary (leftMark : Field3 K) (endpoint*(1-endpoint))≠0) :
    ∃ r d : K[X], d.eval 0≠0 ∧
      jet a b (afterEdge c n m h leftMark rightMark (node c n z)) =
      algebraMap K[X] (RatFunc K) (X^(h-b)*r)/algebraMap K[X] (RatFunc K) d := by
  have sq:=finite_chart chartMap c n m h z (node c n z)
    (fun i hi => by simp [node,eval_K,show i≠n+1 by omega,hi.ne])
    (eval_ep (K:=K) ▸ he) (eval_ep (K:=K) ▸ hs) (eval_ep (K:=K) ▸ hc)
    (by rw [eval_ep];simp [node]) (by rw [eval_ep];simp [node]) nz ab outside vd
    (by simpa only [eval_ep,eval_P] using hp) (by simpa only [eval_ep,eval_P] using bd)
  rw [eval_P,eval_Q,eval_ep] at sq
  let N:=numer c n m z
  let D:=denom c n m h z
  let g := RatFunc.C (RatFunc.C ((RatFunc.X:RatFunc K)^h)) * (marked shift N / marked shift D)
  have scale : (endpoint:Field3 K)^h * chartMap N/chartMap D=g := by
    simp only [endpoint,←map_pow]
    change _ * marked shift N / marked shift D = _ * (marked shift N / marked shift D)
    rw [mul_div_assoc]
    rfl
  rw [scale] at sq
  obtain ⟨r,d,hd,J⟩:=chart_jet c n m h a b z hb z0 z1 zz
  obtain ⟨r',h'⟩:=sq_jet sq a b (h-b) r d J
  exact ⟨r',d,hd,h'⟩

private theorem survives {T : Type*} [Field T] (p : T[X]) (t : T) (ht : p.eval t≠0) :
    algebraMap T[X] (RatFunc T) p≠0 :=
  RatFunc.algebraMap_ne_zero (fun h => ht (by simp [h]))

private theorem locus {T : Type*} [Field T] (a : T) (ha : a≠0) :
    let e : RatFunc T := RatFunc.X
    let u := e*(1-e)
    let w := -(1-e)/e^2
    e≠0 ∧ 1-e≠0 ∧ 1-e+e^2≠0 ∧ u≠0 ∧ w≠0 ∧ u≠w ∧ RatFunc.C a≠u ∧ RatFunc.C a≠w := by
  intro e u w
  have he : e≠0 := RatFunc.X_ne_zero
  have hs : 1-e≠0 := by
    have H := survives (1-X:T[X]) 0 (by simp)
    simp only [e,_root_.map_sub,_root_.map_one,_root_.map_add,_root_.map_mul,_root_.map_pow,RatFunc.algebraMap_X,RatFunc.algebraMap_C] at H
    exact H
  have hc : 1-e+e^2≠0 := by
    have H := survives (1-X+X^2:T[X]) 0 (by simp)
    simp only [e,_root_.map_sub,_root_.map_one,_root_.map_add,_root_.map_mul,_root_.map_pow,RatFunc.algebraMap_X,RatFunc.algebraMap_C] at H
    exact H
  have B : (1-e)*(1+e^3)≠0 := by
    have H := survives ((1-X)*(1+X^3):T[X]) 0 (by simp)
    simp only [e,_root_.map_sub,_root_.map_one,_root_.map_add,_root_.map_mul,_root_.map_pow,RatFunc.algebraMap_X,RatFunc.algebraMap_C] at H
    exact H
  have C' : RatFunc.C a - u≠0 := by
    have H := survives (C a-X*(1-X)) 0 (by simpa using ha)
    simp only [e,u,_root_.map_sub,_root_.map_one,_root_.map_add,_root_.map_mul,_root_.map_pow,RatFunc.algebraMap_X,RatFunc.algebraMap_C] at H
    exact H
  have D : RatFunc.C a*e^2+(1-e)≠0 := by
    have H := survives (C a*X^2+(1-X)) 0 (by simp)
    simp only [e,_root_.map_sub,_root_.map_one,_root_.map_add,_root_.map_mul,_root_.map_pow,RatFunc.algebraMap_X,RatFunc.algebraMap_C] at H
    exact H
  refine ⟨he,hs,hc,mul_ne_zero he hs,div_ne_zero (neg_ne_zero.mpr hs) (pow_ne_zero _ he),?_,sub_ne_zero.mp C',?_⟩
  · intro eq
    change e*(1-e) = -(1-e)/e^2 at eq
    apply B
    linear_combination (eq_div_iff (pow_ne_zero 2 he)).mp eq
  · intro eq
    apply D
    exact (eq_div_iff (pow_ne_zero 2 he)).mp eq |> fun h => by linear_combination h

private theorem outer_locus {T : Type*} [Field T] (t : T) :
    let p : RatFunc T := 1+RatFunc.X
    1-p*RatFunc.C t≠0 ∧ Reflection.boundary p (RatFunc.C t*(1-RatFunc.C t))≠0 := by
  intro p
  constructor
  · have H := survives (1-(1+X)*C t) (-1) (by simp)
    simp only [map_sub,map_one,map_add,map_mul,RatFunc.algebraMap_C,RatFunc.algebraMap_X] at H
    exact H
  · have H := survives (Reflection.boundary (1+X) (C t*(1-C t))) (-1) (by simp [Reflection.boundary])
    simp only [Reflection.boundary,map_sub,map_one,map_add,map_mul,map_pow,RatFunc.algebraMap_C,RatFunc.algebraMap_X] at H
    exact H

private def fieldNzd {L : Type*} [Field L] : NoZeroDivisors L := inferInstance

omit [CharZero K] in
private theorem vb (c : Curve) (n : ℕ) (z : ℕ → K) :
    ConcreteWeight.v (node c n z n)=liftE (RatFunc.X*(1-(RatFunc.X:RatFunc K))) := by
  cases c <;> simp [node,bottom,ConcreteWeight.v,endpoint]
  ring

private theorem topf (c : Curve) {L : Type*} [Field L] (e : L) (h : e≠0) :
      ConcreteWeight.v (top c e/e)= -(1-e)/e^2 := by
    cases c <;> simp only [top,ConcreteWeight.v] <;> field_simp [h] <;> ring_nf <;> simp

omit [CharZero K] in
private theorem vt (c : Curve) (n : ℕ) (z : ℕ → K) :
    ConcreteWeight.v (node c n z (n+1))=liftE (-(1-(RatFunc.X:RatFunc K))/RatFunc.X^2) := by
  rw [node,if_pos rfl,topf]
  · simp [endpoint]
  · exact (_root_.map_ne_zero (liftE (K:=K))).mpr RatFunc.X_ne_zero

omit [CharZero K] in
private theorem vs (c : Curve) (n : ℕ) (z : ℕ → K) {i : ℕ} (hi : i<n) :
    ConcreteWeight.v (node c n z i)=liftE (RatFunc.C (ConcreteWeight.v (z i))) := by
  simp [node,hi.ne,show i≠n+1 by omega,ConcreteWeight.v,liftK]

/-- The formal endpoint and the two indeterminate marks satisfy the moving
genericity conditions for every spectator tuple with nonvanishing distinct
weights and nonzero scattering factors. -/
theorem endpoint_jet (c : Curve) (n m h a b : ℕ) (z : ℕ → K) (hb : b≤h)
    (z0 : ∀ i<n,z i≠0) (z1 : ∀ i<n,1-z i≠0)
    (zz : ∀ i : Fin n,∀ j∈Ioi i,cross (z i) (z j)≠0)
    (dist : ∀ i<n,∀ j<n,i<j → ConcreteWeight.v (z i)≠ConcreteWeight.v (z j)) :
    ∃ r d : K[X], d.eval 0≠0 ∧
      jet a b (afterEdge c n m h leftMark rightMark (node c n z)) =
      algebraMap K[X] (RatFunc K) (X^(h-b)*r)/algebraMap K[X] (RatFunc K) d := by
  letI := fieldNzd (L:=Field3 K)
  let e := (RatFunc.X:RatFunc K)
  have H := locus (1:K) one_ne_zero
  dsimp only at H
  have ne (x : RatFunc K) (hx : x≠0) : liftE x≠0 := (_root_.map_ne_zero liftE).mpr hx
  have weight (i : ℕ) (hi : i<n) : ConcreteWeight.v (z i)≠0 := mul_ne_zero (z0 i hi) (z1 i hi)
  have O := outer_locus (RatFunc.C e)
  apply jet_on_chart c n m h a b z hb z0 z1 zz (ne _ H.1)
    (by simpa only [endpoint,_root_.map_sub,_root_.map_one] using ne _ H.2.1)
    (by simpa only [endpoint,_root_.map_add,_root_.map_sub,_root_.map_one,_root_.map_pow] using ne _ H.2.2.1)
  · intro i hi
    by_cases hs : i<n
    · rw [vs c n z hs]
      exact ne _ ((_root_.map_ne_zero RatFunc.C).mpr (weight i hs))
    by_cases hh : i=n
    · rw [hh,vb];exact ne _ H.2.2.2.1
    · rw [show i=n+1 by omega,vt];exact ne _ H.2.2.2.2.1
  · rw [vb,vt]; exact liftE.injective.ne H.2.2.2.2.2.1
  · intro i hi
    have I := locus (ConcreteWeight.v (z i)) (weight i hi)
    rw [vs c n z hi,vb,vt]
    exact ⟨liftE.injective.ne I.2.2.2.2.2.2.1,liftE.injective.ne I.2.2.2.2.2.2.2⟩
  · unfold EvenDeterminants.vand EvenDeterminants.pairProd Schur.pairsProduct
    apply prod_ne_zero_iff.mpr; intro i hi
    apply prod_ne_zero_iff.mpr; intro j hj
    unfold Schur.directed
    split_ifs with ij
    · change ConcreteWeight.v (node c n z j) - ConcreteWeight.v (node c n z i) ≠ 0
      rw [vs c n z (mem_range.mp hj),vs c n z (mem_range.mp hi)]
      exact sub_ne_zero.mpr (liftE.injective.ne ((RatFunc.C : K →+* RatFunc K).injective.ne (dist i (mem_range.mp hi) j (mem_range.mp hj) ij).symm))
    · exact one_ne_zero
  · exact O.1
  · exact O.2

open RationalTowerResidue TowerReduction

/-- Independent spectator variables, in the order of the rational tower. -/
def spectator (n i : ℕ) : Spectral n :=
  if h : i<n then variableAt ℚ n ⟨i,h⟩ else 0

private theorem spectral_survives {n : ℕ} (p : MultivariateResidue.Poly ℚ n) (w : Fin n → ℚ)
    (ev : MvPolynomial.eval w p≠0) : MultivariateResidue.polyMap ℚ n p≠0 := by
  intro h
  have zero := MultivariateResidue.polyMap_injective ℚ n (h.trans (map_zero _).symm)
  exact ev (by rw [zero,map_zero])

private theorem spec_generic (n : ℕ) :
    (∀ i<n,spectator n i≠0) ∧ (∀ i<n,1-spectator n i≠0) ∧
    (∀ i : Fin n,∀ j∈Ioi i,cross (spectator n i) (spectator n j)≠0) ∧
    (∀ i<n,∀ j<n,i<j → ConcreteWeight.v (spectator n i)≠ConcreteWeight.v (spectator n j)) := by
  have Xspec (i : Fin n) : MultivariateResidue.polyMap ℚ n (MvPolynomial.X i)=spectator n i := by
    simp [MultivariateResidue.polyMap_X,spectator,i.isLt]
  refine ⟨?_,?_,?_,?_⟩
  · intro i hi
    have h := spectral_survives (MvPolynomial.X (⟨i,hi⟩:Fin n)) (fun _=>1) (by simp)
    rwa [Xspec] at h
  · intro i hi
    have h := spectral_survives (1-MvPolynomial.X (⟨i,hi⟩:Fin n)) (fun _=>0) (by simp)
    rwa [map_sub,map_one,Xspec] at h
  · intro i j _
    have h := spectral_survives (cross (MvPolynomial.X i) (MvPolynomial.X j)) (fun _=>0)
        (by simp [cross,Reflection.E,Reflection.D])
    simp only [cross,Reflection.E,Reflection.D,map_mul,map_add,map_sub,map_one,Xspec] at h
    exact h
  · intro i hi j hj ij
    let a : Fin n := ⟨i,hi⟩
    let b : Fin n := ⟨j,hj⟩
    let w := Function.update (fun _ : Fin n => (0:ℚ)) a 2
    have wa : w a=2 := Function.update_self ..
    have wb : w b=0 := Function.update_of_ne (fun h:b=a => by have := Fin.ext_iff.mp h; dsimp [a,b] at this;omega) ..
    have h := spectral_survives
      (MvPolynomial.X a*(1-MvPolynomial.X a)-MvPolynomial.X b*(1-MvPolynomial.X b)) w
      (by norm_num [wa,wb])
    simp only [map_sub,map_mul,map_one,Xspec] at h
    exact sub_ne_zero.mp h

/-- The order bound for the actual after-edge expression on the three edge
charts and any number of independent physical spectator coordinates. -/
theorem physical_jet (c : Curve) (n m h a b : ℕ) (hb : b≤h) :
    ∃ r d : (Spectral n)[X], d.eval 0≠0 ∧
      jet a b (afterEdge c n m h leftMark rightMark (node c n (spectator n))) =
      algebraMap (Spectral n)[X] (RatFunc (Spectral n)) (X^(h-b)*r)/
        algebraMap (Spectral n)[X] (RatFunc (Spectral n)) d := by
  letI : CharZero (Spectral n) := (RingHom.charZero_iff (ground ℚ n).injective).1 inferInstance
  obtain ⟨h0,h1,hc,hd⟩:=spec_generic n
  exact endpoint_jet c n m h a b (spectator n) hb h0 h1 hc hd

theorem physical_residue (c : Curve) (n m h a b : ℕ) (hb : b≤h) :
    Residue.atPoint (0:Spectral n) (jet a b (afterEdge c n m h leftMark rightMark
      (node c n (spectator n))))=0 := by
  obtain ⟨r,d,hd,f⟩:=physical_jet c n m h a b hb
  rw [f];exact regular_fraction 0 _ d hd

end
end GogMagog.GeneralPhysicalEndpointJets
