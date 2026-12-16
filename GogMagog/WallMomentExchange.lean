import GogMagog.MagogPJet
import GogMagog.MarkedOrder

/-! Interchanging parameter and spectral coefficients for the normalized
one-body wall with u=z/(1-z). A finite geometric cutoff kills the remainder
in both extraction orders, including when the row has a spectral pole. -/
namespace GogMagog.WallMomentExchange
open ParameterCoefficient MagogRationalRows MagogPJet MagogFloorJet MagogWallWalk
noncomputable section
variable {F : Type*} [Field F]
local notation "Z" => (RatFunc.X : RatFunc F)

def truncWall {K : Type*} [Field K] (p u : K) (L : ℕ) :=
  -u+(1-u^2)*(p-1)*∑ j ∈ Finset.range L, ((p-1)*u)^j

private theorem wall_reg (p : F) :
    Rep ((1-(RatFunc.C p-1)*(Z*G))⁻¹)
      (fractionalSubst (geo (p-1))) := by
  let u := PowerSeries.X*geo (1:F)
  have key := congrArg (fun s : PowerSeries F => fractionalSubst s) (den_geo (p-1))
  have hc (r : F) : fractionalSubst (PowerSeries.C F r) = PowerSeries.C F r :=
    fractionalSubst.commutes r
  simp only [den,map_mul,map_sub,map_one,hc,fractionalSubst_X] at key
  apply (rep_one.sub (((rep_C p).sub rep_one).mul (rep_X.mul rep_G))).unitInv
  simpa only [map_sub,map_one] using key

private theorem nonzero_den (p : F) : 1-(RatFunc.C p-1)*(Z*G)≠0 := by
  unfold G
  have hu : 1-Z ≠0 := by
    simpa only [map_one,mul_one] using MarkedRegularity.one_sub_X_mul_C (1:F)
  have eq : 1-(RatFunc.C p-1)*(Z*(1-Z)⁻¹) = (1-Z*RatFunc.C p)/(1-Z) := by
    field_simp [hu]; ring
  rw [eq]
  exact div_ne_zero (MarkedRegularity.one_sub_X_mul_C p) hu

/-- A positive spectral power kills the geometric wall remainder. This is
uniform in the value of p, in particular for an indeterminate p. -/
theorem truncation_ct (p : F) (a D d L : ℕ) (hL : a<L) :
    let u := Z*G
    let g := Z^(-(a:ℤ))*G^D
    atCoeff 0 0 (g*wall (RatFunc.C p) u *Z^d) =
    atCoeff 0 0 (g*truncWall (RatFunc.C p) u L *Z^d) := by
  intro u g
  have reg := (((rep_G (K:=F)).pow D).mul
    ((((rep_C p).sub rep_one).pow (L+1)).mul
      (((rep_G.pow L).mul (rep_one.sub ((rep_X.mul rep_G).pow 2))).mul
        (wall_reg p))))
  let r := G^D * ((RatFunc.C p-1)^(L+1)*(G^L*(1-u^2)*(1-(RatFunc.C p-1)*u)⁻¹))
  have er : g*wall (RatFunc.C p) u*Z^d - g*truncWall (RatFunc.C p) u L*Z^d =
      (Z^(-((a:ℤ)-L))*r)*Z^d := by
    rw [← sub_mul,← mul_sub,show wall (RatFunc.C p) u - truncWall (RatFunc.C p) u L = _
      from wall_remainder (RatFunc.C p) u L (nonzero_den p)]
    rw [show -((a:ℤ)-L)= -(a:ℤ)+(L:ℤ) by ring,zpow_add₀ RatFunc.X_ne_zero,zpow_natCast]
    dsimp [g,r,u]
    rw [mul_pow]
    ring
  apply sub_eq_zero.mp
  rw [← map_sub,er,moment_shift r _ reg]
  unfold coeffZ
  rw [if_neg (by omega)]

/-- The corresponding finite cutoff in the P-jet of the wall for any
spectral coefficient field, including z-rational functions. -/
theorem truncation_jet (u : F) (a : ℤ) (L : ℕ) (ha : a≤L) :
    atCoeff (1:F) (a:ℤ) (wall RatFunc.X (RatFunc.C u)) =
    atCoeff (1:F) (a:ℤ) (truncWall RatFunc.X (RatFunc.C u) L) := by
  let e := (RatFunc.X:RatFunc F)-1
  let r := RatFunc.C u
  have he : RationalResidueDerivative.expand (1:F) e = HahnSeries.single 1 1 := by
    change ((RatFunc.laurent 1 (RatFunc.X-1) : RatFunc F) : LaurentSeries F) = _
    rw [map_sub,RatFunc.laurent_X,map_one,map_one,add_sub_cancel_right,RatFunc.coe_X]
  have non : 1-e*r ≠0 := by
    intro h
    have hh := congrArg (RationalResidueDerivative.expand (1:F)) h
    simp only [map_sub,map_one,map_mul,he,map_zero] at hh
    have ec : RationalResidueDerivative.expand (1:F) r = HahnSeries.single 0 u := by
      change ((RatFunc.laurent 1 (RatFunc.C u) : RatFunc F) : LaurentSeries F) = _
      rw [RatFunc.laurent_C,RatFunc.coe_C,HahnSeries.C_apply]
    rw [ec] at hh
    have hc := congrArg (fun s : LaurentSeries F => s.coeff 0) hh
    simp [HahnSeries.single_mul_single,HahnSeries.coeff_sub,HahnSeries.coeff_single] at hc
  apply sub_eq_zero.mp
  rw [← map_sub,show wall RatFunc.X r-truncWall RatFunc.X r L = _
      from wall_remainder _ _ L non]
  rw [div_eq_mul_inv, show e^(L+1)*r^L*((1-r^2)*(1-e*r)⁻¹) =
    RatFunc.C (u^L*(1-u^2)) * (e^(L+1)*(1-e*r)⁻¹) by simp [r];ring,atCoeff_C_mul]
  suffices h : atCoeff (1:F) (a:ℤ) (e^(L+1)*(1-e*r)⁻¹) = 0 by rw [h,mul_zero]
  change (RationalResidueDerivative.expand (1:F) _).coeff (a:ℤ) = 0
  rw [map_mul,map_pow,he,← RatFunc.single_one_eq_pow,resolvent_series]
  rw [show (a:ℤ)=((a:ℤ)-(L+1))+(L+1:ℕ) by omega,HahnSeries.coeff_single_mul_add,one_mul]
  simp [PowerSeries.coeff_coe,show (a:ℤ)-(L+1)<0 by omega]

open MarkedOrder
private theorem extract_product (c d : F) (a b : ℤ) (f g : RatFunc F) :
    atCoeff d b (atCoeff (RatFunc.C c) a (outer f * inner g)) =
      atCoeff c a f * atCoeff d b g := by
  have h := atCoeff_lift (RatFunc.C : F →+* RatFunc F) c a f
  change atCoeff d b (atCoeff (RatFunc.C c) a (outer f * RatFunc.C g)) = _
  rw [mul_comm,atCoeff_C_mul,show atCoeff (RatFunc.C c) a (outer f) = _ from h,
    mul_comm,atCoeff_C_mul]

private theorem commute {x y : Two F} (h : Separated x y) (c d : F) (a b : ℤ) :
    atCoeff d b (atCoeff (RatFunc.C c) a x) = atCoeff c a (atCoeff (RatFunc.C d) b y) := by
  induction h with
  | zero => simp
  | add _ _ h1 h2 => simp only [map_add,h1,h2]
  | product => rw [extract_product,extract_product,mul_comm]

private theorem trunc_sep (u g : RatFunc F) (L : ℕ) :
    Separated (outer g * truncWall (inner Z) (outer u) L)
      (inner g * truncWall (outer Z) (inner u) L) := by
  have e : Separated (inner Z-1) (outer Z-1) := by
    simpa only [outer,inner,map_sub,map_one] using (Separated.pure_right (F:=F) (Z-1))
  have power {s t : Two F} (h : Separated s t) (n : ℕ) : Separated (s^n) (t^n) := by
    induction n with
    | zero => simpa using Separated.const (1:F)
    | succ n ih => simpa only [pow_succ] using ih.mul h
  have geom (s t : Two F) (h : Separated s t) (n : ℕ) :
      Separated (∑ j ∈ Finset.range n, s^j) (∑ j ∈ Finset.range n, t^j) := by
    induction n with
    | zero => simpa using (Separated.zero (F:=F))
    | succ n ih => simpa only [Finset.sum_range_succ] using ih.add (power h n)
  have m := Separated.pure_left u
  have h1 : Separated (1-(outer u)^2) (1-(inner u)^2) := by
    convert Separated.pure_left (1-u^2) using 1
    · exact (map_sub outer 1 (u^2) |>.trans (by rw [map_one,map_pow])).symm
    · exact (map_sub inner 1 (u^2) |>.trans (by rw [map_one,map_pow])).symm
  have neg : Separated (-(outer u)) (-(inner u)) := by simpa only [outer,inner,map_neg] using (Separated.pure_left (F:=F) (-u))
  exact (Separated.pure_left g).mul (neg.add ((h1.mul e).mul (geom _ _ (e.mul m) L)))

/-- The actual one-variable exchange, including all the negative orders.
The outer variables on the left and the right are z and P, respectively. -/
theorem exchange (a D d : ℕ) (s : ℤ) :
    let u := Z*G
    let g := Z^(-(a:ℤ))*G^D*Z^d
    atCoeff (1:F) s (atCoeff (0:RatFunc F) 0 (outer g * wall (inner Z) (outer u))) =
      atCoeff (0:F) 0 (g * atCoeff (1:RatFunc F) s (wall RatFunc.X (RatFunc.C u))) := by
  intro u g
  let L := a+s.toNat+1
  have hL : a<L := by dsimp [L];omega
  have hs : s≤L := by dsimp [L];omega
  have ew : (outer g : Two F) *
      wall (inner Z) (outer u) =
      (((RatFunc.X : Two F)^(-(a:ℤ))*G^D)*wall (RatFunc.C Z) (RatFunc.X*G))*RatFunc.X^d := by
    simp only [g,u,outer,inner,G,map_mul,map_zpow₀,map_pow,map_inv₀,map_sub,map_one,
      TowerReflection.lift_X]
    ring
  have et : (outer g : Two F) * truncWall (inner Z) (outer u) L =
      (((RatFunc.X : Two F)^(-(a:ℤ))*G^D)*truncWall (RatFunc.C Z) (RatFunc.X*G) L)*RatFunc.X^d := by
    simp only [g,u,outer,inner,G,map_mul,map_zpow₀,map_pow,map_inv₀,map_sub,map_one,
      TowerReflection.lift_X]
    ring
  calc
    _ = atCoeff (1:F) s (atCoeff (0:RatFunc F) 0 (outer g * truncWall (inner Z) (outer u) L)) := by
      rw [ew,et,truncation_ct Z a D d L hL]
    _ = atCoeff (0:F) 0 (atCoeff (1:RatFunc F) s (inner g * truncWall (outer Z) (inner u) L)) := by
      simpa only [map_one,map_zero] using commute (trunc_sep u g L) 0 1 0 s
    _ = _ := by
      change atCoeff (0:F) 0 (atCoeff (1:RatFunc F) s
        (RatFunc.C g * truncWall (outer Z) (RatFunc.C u) L)) = _
      rw [atCoeff_C_mul, outer, TowerReflection.lift_X, ← truncation_jet _ _ _ hs]

end
end GogMagog.WallMomentExchange
