import GogMagog.GogMixed10Factors
import GogMagog.GogResidue10Endpoint

/-! Remove all spectator-dependent poles and all exceptional finite pair
poles from the full post-residue expression. -/
namespace GogMagog.GogMixed10Regular
open Finset Matrix GogMixed10Factors GogMixed10Det GeneralMovingEndpoint GeneralEndpointScalars
open GogTwoMovingPoles GeneralAlternantFactor GeneralCollision
open private mon_map from GogMagog.GeneralEndpointPolynomial
open private cross_vand from GogMagog.GeneralCollisionKernel
noncomputable section
variable {F : Type*} [Field F]

theorem fixed (B : Subring F) (c : Curve) (y : F) (hy : y∈B) (hi : y⁻¹∈B)
    (hb : (1-y)⁻¹∈B) (ny : y≠0) (nb : 1-y≠0)
    (h2 : 2*y-1≠0) (h3 : 2-y≠0) (h4 : PoleCancellation.special y≠0) :
    PoleCancellation.pairZero (c.point y) y*self c y∈B := by
  have h2' : 1-2*y≠0 := by intro e;apply h2;linear_combination -e
  have h : PoleCancellation.special y∈B := B.add_mem (B.sub_mem (B.pow_mem hy _) hy) B.one_mem
  have two : (2:F)∈B := by rw [show (2:F)=1+1 by ring];exact B.add_mem B.one_mem B.one_mem
  cases c <;> first
  | rw [show Curve.reciprocal.point y=PoleCancellation.t1 y by simp [Curve.point,PoleCancellation.t1,one_div],self,PoleCancellation.fixed_cancel1 _ ny h2 h3]
  | rw [show Curve.second.point y=PoleCancellation.t2 y by simp [Curve.point,PoleCancellation.t2,one_div],self,PoleCancellation.fixed_cancel2 _ ny h3 h4]
  | rw [show Curve.third.point y=PoleCancellation.t3 y by simp [Curve.point,PoleCancellation.t3,one_div],self,PoleCancellation.fixed_cancel3 _ nb h2' h4]
  all_goals simp only [div_eq_mul_inv,←inv_pow]
  all_goals repeat' first | assumption | exact B.one_mem | exact B.ofNat_mem 2 | apply B.add_mem | apply B.mul_mem | apply B.sub_mem | apply B.neg_mem | apply B.pow_mem

private theorem cf_mem (B : Subring F) (k m : ℕ) (p q : F) (hp : p∈B) (hq : q∈B)
    (u : Fin k → F) (hu : ∀i,u i∈B) :
    cofactor u (fun j=>GogTwoOrbitZeros.row p q m j.val) ∈ B := by
  let u' : Fin k → B:=fun i=>⟨u i,hu i⟩
  let f : Fin k → Polynomial B:=fun j=>GogTwoOrbitZeros.row ⟨p,hp⟩ ⟨q,hq⟩ m j.val
  have eq := GeneralEndpointPolynomial.cofactor_map B.subtype u' f
  exact (show B.subtype (cofactor u' f)=cofactor u (fun j=>GogTwoOrbitZeros.row p q m j.val) by
    simpa only [f,u',GogTwoOrbitZeros.row,Polynomial.map_sub,Polynomial.map_add,
      Polynomial.map_mul,Polynomial.map_C,mon_map, map_add,map_mul] using eq) ▸ (cofactor u' f).property

private theorem vand_det (k : ℕ) (u : ℕ → F) :
    (vandermonde (fun i : Fin k=>u i)).det=EvenDeterminants.vand k u := by
  simp only [det_vandermonde,EvenDeterminants.vand,IOTZProof.pair_fin]

/-- The certificate involves only units from the one-body and fixed spectator
denominators, genericity of the two colliding nodes, and subring arithmetic. -/
theorem after_mem (B : Subring F) (c : Curve) (n m h : ℕ) (p q : F) (z : ℕ → F)
    (hx : z (n+1)=c.point (z n)) (hp : p∈B) (hq : q∈B)
    (hz : ∀i : Fin (n+2),regularNode B (z i) ∧ z i≠0 ∧ (z i)⁻¹∈B)
    (hc : ∀ w : F, (w=OrbitRows.second (z n) ∨ w=OrbitRows.third (z n)) →
      regularNode B w ∧ OrbitRows.weight w≠0)
    (hmix : ∀i : Fin n,cross (z (n+1)) (z i)*cross (z n) (z i)≠0)
    (hfix : PoleCancellation.pairZero (z (n+1)) (z n)*self c (z n)∈B)
    (hab : Reflection.v (z n)≠Reflection.v (z (n+1)))
    (hout : ∀i<n, Reflection.v (z i)≠Reflection.v (z n) ∧ Reflection.v (z i)≠Reflection.v (z (n+1)))
    (hpr : ∀i : Fin (n+2),(Reflection.boundary p (Reflection.v (z i)))⁻¹∈B ∧ (1-q*z i)⁻¹∈B)
    (hspec : initial n p (fun i=>Reflection.v (z i))∈B)
    (hden : (fixedDen n h q (fun i=>z i))⁻¹∈B) :
    afterEdge c n m h p q z ∈ B := by
  let u := fun i : ℕ=>Reflection.v (z i)
  let y : Fin (n+2):= (Fin.last n).castSucc
  let x : Fin (n+2):= Fin.last (n+1)
  have um (i : Fin (n+2)) : u i∈B := B.mul_mem (hz i).1.1 (B.sub_mem B.one_mem (hz i).1.1)
  have ui (i : Fin (n+2)) : (u i)⁻¹∈B := by
    change (_*_)⁻¹∈B
    rw [_root_.mul_inv_rev];exact B.mul_mem (hz i).1.2.2 (hz i).2.2
  have un (i : Fin (n+2)) : u i≠0 := mul_ne_zero (hz i).2.1 (hz i).1.2.1
  have branch : z (n+1)=1/z n ∨ z (n+1)=1-1/z n ∨ z (n+1)=1/(1-z n) := by
    rw [hx];cases c <;> simp [Curve.point,one_div]
  have r3 := R3_on_orbit n p u (z n) (z (n+1)) rfl rfl branch (fun i hi=>un ⟨i,hi⟩) hab hout
  let vpow := ∏i : Fin (n+2),(u i)^m
  let cf := cofactor (fun i : Fin (n+2)=>u i) (fun j=>GogTwoOrbitZeros.row p q m j.val)
  let Z := ConcreteWeight.altDet (fun i : Fin (n+2)=>z i) (ConcreteWeight.oneBody p q (-(m:ℤ)))
  let G := (of fun i j : Fin (n+2)=>OrbitRows.g (z i) j.val).det
  let irr := ∏i : Fin n,(z i-(1-z i))
  let fold := EvenDeterminants.vand n u
  let d := ∏i : Fin n,(cross (z (n+1)) (z i)*cross (z n) (z i))
  let t := ∏i : Fin n,triple (z (n+1)) (z n) (z i)
  let pz := PoleCancellation.pairZero (z (n+1)) (z n)
  let gap := ∏i : Fin n,((u n-u i)*(u (n+1)-u i))
  let tail := ∏i : Fin n,(u i-(u n*u (n+1))⁻¹)
  have tE : t=gap*tail := by
    dsimp only [t,gap,tail,triple,u];rw [←prod_mul_distrib]
    apply prod_congr rfl;intro i _;ring
  have ZE := Z_factor p q m (fun i : Fin (n+2)=>z i) (fun i=>(hz i).2.1) (fun i=>(hz i).1.2.1)
  change vpow*Z=(∏i : Fin (n+2),(z i-(1-z i)))*(vandermonde (fun i : Fin (n+2)=>u i)).det*cf at ZE
  rw [vand_det,cross_vand,←Fin.prod_univ_eq_prod_range,Fin.prod_univ_castSucc (n:=n+1),Fin.prod_univ_castSucc (n:=n)] at ZE
  have nz : vpow≠0 := prod_ne_zero_iff.mpr (fun i _=>pow_ne_zero _ (un i))
  have flip : (z n-(1-z n))*(z (n+1)-(1-z (n+1)))*(u (n+1)-u n) = -pz := by
    unfold pz PoleCancellation.pairZero u;ring
  have Zdef : Z = (-pz)*irr*gap*fold*cf*vpow⁻¹ := by
    apply (mul_left_cancel₀ nz)
    calc
      _=irr*(z n-(1-z n))*(z (n+1)-(1-z (n+1)))*((u (n+1)-u n)*gap*fold)*cf := ZE
      _= (-pz)*irr*gap*fold*cf := by rw [←flip];ring
      _= _ := by linear_combination -((-pz)*irr*gap*fold*cf)*(inv_mul_cancel₀ nz)
  let R := (u n*u (n+1))^n*(1+p*(p-1)*u n*u (n+1)) /
    (Reflection.boundary p (u n)*Reflection.boundary p (u (n+1)))*initial n p u
  have Rmem : R∈B := by
    simp only [R,div_eq_mul_inv,_root_.mul_inv_rev]
    have a:=um y;have b:=um x
    change u n∈B at a;change u (n+1)∈B at b
    exact B.mul_mem (B.mul_mem (B.mul_mem (B.pow_mem (B.mul_mem a b) _) (B.add_mem B.one_mem
      (B.mul_mem (B.mul_mem (B.mul_mem hp (B.sub_mem hp B.one_mem)) a) b)))
      (B.mul_mem (hpr x).1 (hpr y).1)) hspec
  have Dmem : G*t/d∈B := cancellation _ _ _ _ hx (fun i=>(hz i).1) (hz y).2.1 (hz y).2.2 hc hmix
  have Imem : irr∈B := B.prod_mem (fun i _=>B.sub_mem (hz i.castSucc.castSucc).1.1 (B.sub_mem B.one_mem (hz i.castSucc.castSucc).1.1))
  have Fmem : fold∈B := by
    unfold fold EvenDeterminants.vand;rw [IOTZProof.pair_fin]
    exact B.prod_mem (fun i _=>B.prod_mem (fun j _=>B.sub_mem (um j.castSucc.castSucc) (um i.castSucc.castSucc)))
  have Vmem : vpow⁻¹∈B := by
    rw [show vpow⁻¹=∏i : Fin (n+2),((u i)⁻¹)^m by simp only [vpow,inv_pow,prod_inv_distrib]]
    exact B.prod_mem (fun i _=>B.pow_mem (ui i) _)
  let O := irr*fold*cf*vpow⁻¹*((u (n+1)*u n)⁻¹)^(h+1)*
      ((1-q*z (n+1))*(1-q*z n))⁻¹*(fixedDen n h q (fun i=>z i))⁻¹
  have Omem : O∈B := by
    simp only [O,_root_.mul_inv_rev]
    exact B.mul_mem (B.mul_mem (B.mul_mem (B.mul_mem (B.mul_mem (B.mul_mem Imem Fmem)
      (cf_mem B _ _ _ _ hp hq _ um)) Vmem) (B.pow_mem (B.mul_mem (ui y) (ui x)) _))
      (B.mul_mem (hpr y).2 (hpr x).2)) hden
  have reg : (pz*self c (z n))*(G*t/d)*R*O ∈B := B.mul_mem (B.mul_mem (B.mul_mem hfix Dmem) Rmem) Omem
  change initial (n+2) p u * Z * G * ((_ ^ _ * (self c (z n) / _))/d) / _ ∈B
  rw [Zdef]
  dsimp only at r3
  rw [←Fin.prod_univ_eq_prod_range] at r3
  change initial (n+2) p u=R*tail ∨ initial (n+2) p u= -(R*tail) at r3
  rcases r3 with e|e
  · rw [e];convert B.neg_mem reg using 1;dsimp only [O];rw [tE];simp only [div_eq_mul_inv];ring
  · rw [e];convert reg using 1;dsimp only [O];rw [tE];simp only [div_eq_mul_inv];ring

end
end GogMagog.GogMixed10Regular
