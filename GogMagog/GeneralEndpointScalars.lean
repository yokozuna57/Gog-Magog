import GogMagog.GeneralR5
import GogMagog.GeneralGLeftEndpoint
import GogMagog.GogTwoMovingPoles
import GogMagog.PoleCancellation

/-! Local chart of all spectator and simple-edge scalar factors in §5.4. -/
namespace GogMagog.GeneralEndpointScalars
open Finset Reflection GogTwoMovingPoles
noncomputable section
variable {K R : Type*} [Field K] [CommRing R]

def top : Curve → R → R
  | .second,e => e-1
  | _,_ => 1
def bottom : Curve → R → R
  | .third,e => 1-e
  | _,e => e

def cross (x z : R) := E x z * D x z * D z x

def mix (c : Curve) (e z : R) : R :=
  (e-top c e*z)*(e-top c e+top c e*z)*(e*(1-z)+top c e*z)*cross (bottom c e) z

def self (c : Curve) (y : K) := match c with
  | .reciprocal => PoleCancellation.self1 y
  | .second => PoleCancellation.self2 y
  | .third => PoleCancellation.self3 y

def localEdge (c : Curve) (e d : R) : R :=
  let q := 1+e*d
  let x := top c e
  match c with
  | .reciprocal => -((2*e-1)*(2-e))*(e-q*x)*(1-q*e)
  | .second => ((2-e)*(e^2-e+1))*(e-q*x)*(1-q*e)
  | .third => -((2*e-1)*((1-e)^2-(1-e)+1))*(e-q*x)*(1-d*(1-e))

def den (c : Curve) (n h : ℕ) (e d : R) (z : Fin n → R) :=
  (-(1-e)^2)^(h+1)*localEdge c e d*(∏ i, mix c e (z i))

theorem edge_eq (c : Curve) (e d : K) (he : e≠0) :
    let q := 1+e*d
    let y := bottom c e
    self c y / ((1-q*(top c e/e))*(1-q*y))= e / localEdge c e d := by
  intro q y
  have xeq : 1-q*(top c e/e)=(e-q*top c e)/e := by field_simp
  rw [xeq]
  have yeq : 1-q*(1-e)=e*(1-d*(1-e)) := by dsimp [q];ring
  cases c
  · simp only [self,y,bottom,top,localEdge,PoleCancellation.self1]
    dsimp only [q]; simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,inv_neg];ring
  · simp only [self,y,bottom,top,localEdge,PoleCancellation.self2,PoleCancellation.special]
    dsimp only [q]; simp only [div_eq_mul_inv,mul_inv_rev,inv_inv];ring
  · simp only [self,y,bottom,top,localEdge,PoleCancellation.self3,PoleCancellation.special]
    rw [yeq,sub_sub_cancel,show 1-2*(1-e)=2*e-1 by ring]
    dsimp only [q]; simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,inv_neg]
    have cancel := mul_inv_cancel₀ he
    linear_combination -(e*((2*e-1)⁻¹)*(((1-e)^2-(1-e)+1)⁻¹)*
      (e-(1+e*d)*1)⁻¹*(1-d*(1-e))⁻¹)*cancel

theorem other_factors (c : Curve) (n h : ℕ) (e d : K) (z : Fin n → K) (he : e≠0) :
    let x := top c e/e
    let y := bottom c e
    let q := 1+e*d
    ((v x*v y)⁻¹)^(h+1) * (self c y / ((1-q*x)*(1-q*y))) /
      (∏ i, (cross x (z i)*cross y (z i))) = e^(h+3*n+2)/den c n h e d z := by
  intro x y q
  have vxy : v x*v y= -(1-e)^2/e := by
    cases c <;> simp only [x,y,top,bottom,v,bar] <;> field_simp [he] <;> ring
  have one (u : K) : cross x u * cross y u=mix c e u/e^3 := by
    dsimp only [x,y,cross,mix,E,D];field_simp [he];ring
  rw [vxy,edge_eq c e d he]
  simp only [one,prod_div_distrib,prod_const,card_univ,Fintype.card_fin,←pow_mul,inv_div,div_pow]
  rw [show h+3*n+2=(h+1)+1+3*n by omega,pow_add,pow_add,pow_one]
  unfold den
  simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,←inv_pow];ring

/-- All remaining scalar denominators are units at the joint Taylor origin. -/
theorem den_unit [CharZero K] (c : Curve) (n h : ℕ) (z : Fin n → K)
    (nz : ∀ i,z i≠0) (ns : ∀ i,1-z i≠0) :
    IsUnit (den c n h (MvPowerSeries.X (R:=K) (2:Fin 3))
      (MvPowerSeries.X (R:=K) (1:Fin 3)) (fun i => MvPowerSeries.C _ K (z i))) := by
  apply MvPowerSeries.isUnit_iff_constantCoeff.mpr
  apply isUnit_iff_ne_zero.mpr
  have u (i : Fin n) : -1+z i≠0 := by
    intro H; apply ns i; linear_combination -H
  have w (i : Fin n) : 1 + -z i≠0 := by simpa only [sub_eq_add_neg] using ns i
  cases c <;> simp [den,localEdge,mix,top,bottom,cross,E,D,nz,ns,u,w,Finset.prod_ne_zero_iff,
    map_ofNat]

end
end GogMagog.GeneralEndpointScalars
