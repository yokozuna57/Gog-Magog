import GogMagog.GeneralEndpointScalars

/-! The full expression after taking the moving edge residue (prior to
interchanging any residue with marking coefficients). -/
namespace GogMagog.GeneralMovingEndpoint
open Finset GeneralEndpointScalars GeneralCollision ConcreteWeight GogTwoMovingPoles Matrix
open private cyc from GogMagog.GeneralGEndpoint
noncomputable section
variable {R K : Type*} [CommRing R] [Field K]

def flipX : Curve → Bool | .second => true | _ => false
def flipY : Curve → Bool | .third => true | _ => false

def gDen (c : Curve) (k : ℕ) (e : R) :=
  (1-e)^(if flipY c then k else 2*k) * (cyc e)^2

def gNum (c : Curve) {k : ℕ} (a b : Fin k) (z : Fin k → K) : Polynomial K :=
  match c with
  | .reciprocal => GeneralGEndpoint.leftNumerator false a b z
  | .second => GeneralGEndpoint.leftNumerator true a b z
  | .third => GeneralGEndpoint.numerator a b z

def fixedDen (n h : ℕ) (q : R) (z : Fin n → R) :=
  (∏ i, ((z i*(1-z i))^(h+1)*(1-q*z i))) *
    ∏ i, ∏ j ∈ Ioi i, cross (z i) (z j)

/-- Pullback of the scalar expression in (7) after replacing the single
colliding pair kernel by its actual simple-edge residue. -/
def afterEdge (c : Curve) (n m h : ℕ) (p q : K) (z : ℕ → K) :=
  let u := fun i => v (z i)
  let x := z (n+1)
  let y := z n
  let A := initial (n+2) p u * altDet (fun i : Fin (n+2) => z i) (oneBody p q (-(m:ℤ)))
  let G := (of fun i j : Fin (n+2) => OrbitRows.g (z i) j.val).det
  A*G * (((Reflection.v x*Reflection.v y)⁻¹)^(h+1) *
    (self c y / ((1-q*x)*(1-q*y))) /
    (∏ i : Fin n, (cross x (z i)*cross y (z i)))) /
    fixedDen n h q (fun i => z i.val)

def chartDen (c : Curve) (n m h : ℕ) (p e d : R) (z : ℕ → R) :=
  GeneralR5.localDen n m p e (fun i => z i*(1-z i)) * gDen c (n+2) e *
    den c n h e d (fun i => z i.val) * fixedDen n h (1+e*d) (fun i => z i.val)

/-- Substitution Q=1+εd yields an ε^h factor for all three curves.
The mark P is unrestricted on its regular locus. -/
theorem normal_form (c : Curve) (n m h : ℕ) (p e d : K) (z : ℕ → K)
    (he : e≠0) (hs : 1-e≠0) (hc : cyc e≠0)
    (hx : z (n+1)=top c e/e) (hy : z n=bottom c e)
    (nz : ∀ i<n+2, v (z i)≠0) (ab : v (z n)≠v (z (n+1)))
    (outside : ∀ i<n, v (z i)≠v (z n) ∧ v (z i)≠v (z (n+1)))
    (vd : EvenDeterminants.vand n (fun i => v (z i))≠0)
    (hp : 1-p*e≠0) (hb : Reflection.boundary p (e*(1-e))≠0) :
    let a : Fin (n+2) := ⟨n+1,by omega⟩
    let b : Fin (n+2) := ⟨n,by omega⟩
    let q := 1+e*d
    (afterEdge c n m h p q z)^2 =
      (e^h * (GeneralR5.localNum (RingHom.id K) n m (flipX c) (flipY c) p q e z *
        (gNum c a b (fun i => z i.val)).eval e) / chartDen c n m h p e d z)^2 := by
  intro a b q
  have xy : z (n+1) = if flipX c then 1-1/e else 1/e := by
    rw [hx]; cases c <;> simp [flipX,top]
    field_simp
  have yy : z n = if flipY c then 1-e else e := by rw [hy]; cases c <;> rfl
  let u := fun i => v (z i)
  let A := initial (n+2) p u * altDet (fun i : Fin (n+2) => z i) (oneBody p q (-(m:ℤ)))
  let G := (of fun i j : Fin (n+2) => OrbitRows.g (z i) j.val).det
  let an := GeneralR5.localNum (RingHom.id K) n m (flipX c) (flipY c) p q e z
  let ad := GeneralR5.localDen n m p e u
  let gn := (gNum c a b (fun i => z i.val)).eval e
  let gd := gDen c (n+2) e
  let dd := den c n h e d (fun i => z i.val)
  let ff := fixedDen n h q (fun i => z i.val)
  have hA : (e^(2*n+2)*A)^2=(an/ad)^2 :=
    GeneralR5.R5_squared n m _ _ p q e z he hs xy yy nz ab outside vd hp hb
  have ne : a≠b := by intro eq; have := congrArg Fin.val eq; simp [a,b] at this
  have hG : gd*e^n*G=gn := by
    have nk : n+2-2=n := by omega
    cases c
    · simpa only [gd,gDen,flipY,Bool.false_eq_true,if_false,G,gn,gNum,nk] using
        GeneralGEndpoint.left_chart false a b ne (fun i => z i.val) e he hs xy yy
    · simpa only [gd,gDen,flipY,Bool.false_eq_true,if_false,G,gn,gNum,nk] using
        GeneralGEndpoint.left_chart true a b ne (fun i => z i.val) e he hs xy yy
    · simpa only [gd,gDen,flipY,if_true,G,gn,gNum,nk] using
        GeneralGEndpoint.determinant_chart a b ne (fun i => z i.val) e he hs xy yy
  have gd0 : gd≠0 := mul_ne_zero (pow_ne_zero _ hs) (pow_ne_zero _ hc)
  have ge : e^n*G=gn/gd := (eq_div_iff gd0).mpr (by linear_combination hG)
  have scale := other_factors c n h e d (fun i => z i.val) he
  dsimp only at scale
  rw [←hx,←hy] at scale
  change (A*G*_/ff)^2 = _
  rw [scale]
  change (A*G*(e^(h+3*n+2)/dd)/ff)^2=(e^h*(an*gn)/(ad*gd*dd*ff))^2
  calc
    _ = (e^(2*n+2)*A)^2 * (e^n*G)^2 * (e^h/dd/ff)^2 := by
      rw [show h+3*n+2=(2*n+2)+n+h by omega,pow_add,pow_add];ring
    _ = _ := by rw [hA,ge]; ring

/-- The denominator of the normalized first-residue formula has a unit
constant term jointly in ε, P−1 and d, including all spectators. -/
theorem unit_origin [CharZero K] (c : Curve) (n m h : ℕ) (z : ℕ → K)
    (nz : ∀ i<n,z i≠0) (ns : ∀ i<n,1-z i≠0)
    (nn : ∀ i : Fin n, ∀ j ∈ Ioi i, cross (z i) (z j)≠0) :
    let p := 1+MvPowerSeries.X (R:=K) (0:Fin 3)
    let e := MvPowerSeries.X (R:=K) (2:Fin 3)
    let d := MvPowerSeries.X (R:=K) (1:Fin 3)
    IsUnit (chartDen c n m h p e d (fun i => MvPowerSeries.C _ K (z i))) := by
  intro p e d
  unfold chartDen
  apply IsUnit.mul
  · apply IsUnit.mul
    · apply IsUnit.mul
      · simpa only [map_mul,map_sub,map_one] using GeneralR5.R5_unit n m
          (fun i => z i*(1-z i)) (fun i hi => mul_ne_zero (nz i hi) (ns i hi))
      · apply MvPowerSeries.isUnit_iff_constantCoeff.mpr
        cases c <;> simp [gDen,flipY,cyc,e]
    · exact den_unit c n h (fun i => z i.val) (fun i => nz i i.isLt) (fun i => ns i i.isLt)
  · apply MvPowerSeries.isUnit_iff_constantCoeff.mpr
    apply isUnit_iff_ne_zero.mpr
    simp only [fixedDen,map_mul,map_prod,map_pow,map_one,map_sub,map_add,cross,Reflection.E,Reflection.D]
    simp only [e,map_mul,map_add,map_one,MvPowerSeries.constantCoeff_X,zero_mul,add_zero,one_mul,
      MvPowerSeries.constantCoeff_C]
    apply mul_ne_zero
    · apply prod_ne_zero_iff.mpr; intro i _
      exact mul_ne_zero (pow_ne_zero _ (mul_ne_zero (nz _ i.isLt) (ns _ i.isLt))) (ns _ i.isLt)
    · apply prod_ne_zero_iff.mpr; intro i _
      exact prod_ne_zero_iff.mpr (fun j hj => nn i j hj)

end
end GogMagog.GeneralMovingEndpoint
