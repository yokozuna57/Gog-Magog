import GogMagog.GeneralInitialEndpoint
import GogMagog.GeneralZEndpoint

/-! The collision order (R5) for the full product F_{P,k} Z_ell. -/
namespace GogMagog.GeneralR5
open Finset GeneralCollision GeneralZEndpoint ConcreteWeight
open private diff term from GogMagog.GeneralZEndpoint
noncomputable section
variable {K R : Type*} [Field K] [CommRing R]

private def xn (n : ℕ) : Fin (n+2) := ⟨n+1,by omega⟩
private def yn (n : ℕ) : Fin (n+2) := ⟨n,by omega⟩

/-- The spectator rows are polynomial in P,Q. Only constants from the
spectator field are inverted. -/
def arm (φ : K →+* R) (p q : R) (m j : ℕ) (z : K) :=
  φ (z^(-(m:ℤ))*z^j)*(1-p*φ z)*(1-q*φ z)

def localNum (φ : K →+* R) (n m : ℕ) (s t : Bool) (p q e : R) (z : ℕ → K) :=
  let u := fun i => φ (v (z i))
  (endNum n p e u * spectatorNum n p u) *
    numerator (xn n) (yn n) s t p q e m (fun i j =>
      arm φ p q m j.val (z i)-arm φ p q m j.val (1-z i))

def localDen (n m : ℕ) (p e : R) (u : ℕ → R) :=
  (endDen p e * spectatorDen n p u) * ((e-1)^m*(1-e)^m)

/-- k=n+2, ell=m+2. On all endpoint charts of the three moving poles the
scaled A_ell agrees up to sign with a single regular fraction. -/
theorem R5_squared (n m : ℕ) (s t : Bool) (p q e : K) (z : ℕ → K)
    (he : e≠0) (hs : 1-e≠0) (hx : z (n+1)=if s then 1-1/e else 1/e)
    (hy : z n=if t then 1-e else e)
    (nz : ∀ i<n+2, v (z i)≠0) (ab : v (z n)≠v (z (n+1)))
    (outside : ∀ i<n, v (z i)≠v (z n) ∧ v (z i)≠v (z (n+1)))
    (vd : EvenDeterminants.vand n (fun i => v (z i))≠0)
    (hp : 1-p*e≠0) (hb : Reflection.boundary p (e*(1-e))≠0) :
    (e^(2*n+2) * (initial (n+2) p (fun i => v (z i)) *
      altDet (fun i : Fin (n+2) => z i) (oneBody p q (-(m:ℤ)))))^2 =
      (localNum (RingHom.id K) n m s t p q e z / localDen n m p e (fun i => v (z i)))^2 := by
  let u := fun i => v (z i)
  have hy' : u n=e*(1-e) := by
    cases t <;> simp [u,hy,v]
    ring
  have hx' : u (n+1)=-(1-e)/e^2 := by
    cases s <;> simp only [u,hx,Bool.false_eq_true,if_false,if_true,v] <;> field_simp [he] <;> ring_nf <;> simp
  have f := initial_endpoint_squared n p e u hy' hx' nz ab outside vd hp hb
  let Z := altDet (fun i : Fin (n+2) => z i) (oneBody p q (-(m:ℤ)))
  let ZN := numerator (xn n) (yn n) s t p q e m
    (fun i j => diff p q m j.val (z i.val))
  let DZ := (e-1)^m*(1-e)^m
  have h := Z_chart (xn n) (yn n) (by intro h; have := congrArg Fin.val h; simp [xn,yn] at this)
    s t p q e m (fun i : Fin (n+2) => z i) he hs hx hy
  change DZ * e^(n+2+1)*Z=ZN at h
  have dz : DZ≠0 := mul_ne_zero (pow_ne_zero _ (sub_ne_zero.mpr (sub_ne_zero.mp hs).symm)) (pow_ne_zero _ hs)
  have zsc : e^(n+2+1)*Z = ZN/DZ := by
    apply (eq_div_iff dz).mpr
    linear_combination h
  have split : e^(2*n+2)=e^((n:ℤ)-1)*e^(n+2+1) := by
    rw [←zpow_natCast,←zpow_natCast e (n+2+1),←zpow_add₀ he]; congr 1; omega
  change (e^(2*n+2)*(initial (n+2) p u * Z))^2=_
  rw [split,mul_mul_mul_comm,mul_pow,f,zsc,←mul_pow,div_mul_div_comm]
  apply congrArg (fun v : K => v^2)
  unfold localNum localDen
  simp only [RingHom.id_apply]
  congr 2
  apply congrArg (numerator (xn n) (yn n) s t p q e m)
  funext i j
  simp only [arm, RingHom.id_apply,diff,term,oneBody]
  ring

/-- The R5 denominator has invertible constant coefficient in the joint
endpoint/mark Taylor ring; the two mark orders are unrestricted. -/
theorem R5_unit (n m : ℕ) (u : ℕ → K) (hn : ∀ i<n, u i≠0) :
    let p := 1 + MvPowerSeries.X (R:=K) (0:Fin 3)
    let e := MvPowerSeries.X (R:=K) (2:Fin 3)
    IsUnit (localDen n m p e (fun i => MvPowerSeries.C (Fin 3) K (u i))) := by
  intro p e
  apply MvPowerSeries.isUnit_iff_constantCoeff.mpr
  apply isUnit_iff_ne_zero.mpr
  simp only [localDen,endDen,spectatorDen,Reflection.boundary,map_prod,map_mul,map_pow,map_add,map_sub,map_one]
  have h : (∏ i ∈ range n, (u i^(n+2)*u i))≠0 := prod_ne_zero_iff.mpr
    (fun i hi => mul_ne_zero (pow_ne_zero _ (hn i (mem_range.mp hi))) (hn i (mem_range.mp hi)))
  simpa [p,e] using h

end
end GogMagog.GeneralR5
