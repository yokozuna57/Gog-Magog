import GogMagog.Andreief

/-! Rational spectral rows for the two endpoint branches of a Magog path.
All expansions are in the spectral variable at zero. -/
namespace GogMagog.MagogRationalRows
open RationalResidueDerivative ParameterCoefficient MagogWallWalk Finset
noncomputable section
variable {K : Type*} [Field K]
local notation "Z" => (RatFunc.X : RatFunc K)
local notation "T" => (PowerSeries.X : PowerSeries K)

/-- Rational representatives of ordinary (regular at zero) generating series. -/
def Rep (r : RatFunc K) (s : PowerSeries K) : Prop :=
  expand 0 r = (s : LaurentSeries K)

theorem rep_one : Rep (1 : RatFunc K) 1 := by
  simp [Rep,PowerSeries.coe_one]

theorem rep_X : Rep Z T := by
  change ((RatFunc.laurent 0 Z : RatFunc K) : LaurentSeries K) = _
  rw [RatFunc.laurent_X, map_zero, add_zero, RatFunc.coe_X, PowerSeries.coe_X]

theorem rep_C (c : K) : Rep (RatFunc.C c) (PowerSeries.C K c) := by
  change ((RatFunc.laurent 0 (RatFunc.C c) : RatFunc K) : LaurentSeries K) = _
  rw [RatFunc.laurent_C, RatFunc.coe_C, PowerSeries.coe_C]

theorem Rep.mul {r t : RatFunc K} {s u : PowerSeries K}
    (hr : Rep r s) (ht : Rep t u) : Rep (r*t) (s*u) := by
  simpa only [Rep,map_mul,PowerSeries.coe_mul,hr,ht] using (congrArg₂ (·*·) hr ht)

theorem Rep.sub {r t : RatFunc K} {s u : PowerSeries K}
    (hr : Rep r s) (ht : Rep t u) : Rep (r-t) (s-u) := by
  unfold Rep at *
  rw [map_sub, PowerSeries.coe_sub, hr,ht]

theorem Rep.pow {r : RatFunc K} {s : PowerSeries K}
    (hr : Rep r s) (n : ℕ) : Rep (r^n) (s^n) := by
  unfold Rep at *
  rw [map_pow, PowerSeries.coe_pow,hr]

theorem Rep.unitInv {r : RatFunc K} {s u : PowerSeries K}
    (hr : Rep r s) (hu : s*u=1) : Rep r⁻¹ u := by
  unfold Rep at *
  rw [map_inv₀,hr]
  symm
  apply eq_inv_of_mul_eq_one_left
  rw [← PowerSeries.coe_mul,mul_comm,hu,PowerSeries.coe_one]

def G : RatFunc K := (1-Z)⁻¹
theorem rep_G : Rep (G : RatFunc K) (geo 1) := by
  apply (rep_one.sub rep_X).unitInv
  simpa [den] using (den_geo (1:K))

/-- Rational reflected wall factor after the fractional substitution z/(1-z). -/
def reflected (p : K) : RatFunc K :=
  (RatFunc.C (p-1)-Z*G)/(1-RatFunc.C (p-1)*(Z*G))

private theorem rep_reflected (p : K) :
    Rep (reflected p) (fractionalSubst (rho p)) := by
  let c := p-1
  let z := T*geo (1:K)
  have hc (v : K) : fractionalSubst (PowerSeries.C K v) = PowerSeries.C K v :=
    fractionalSubst.commutes v
  have hz : Rep (Z*G) z := rep_X.mul rep_G
  have hd : Rep (1-RatFunc.C c*(Z*G)) (1-PowerSeries.C K c*z) :=
    rep_one.sub ((rep_C c).mul hz)
  have hn : Rep (RatFunc.C c-Z*G) (PowerSeries.C K c-z) := (rep_C c).sub hz
  have hu := congrArg (fun s : PowerSeries K => fractionalSubst s) (den_geo c)
  simp only [den,map_mul,map_sub,map_one,hc,fractionalSubst_X] at hu
  have h := congrArg (fun s : PowerSeries K => fractionalSubst s) (rho_eq p)
  simp only [den,map_mul,map_sub,map_one,hc,fractionalSubst_X] at h
  have e : (PowerSeries.C K c-z)*fractionalSubst (geo c) = fractionalSubst (rho p) := by
    have hh : (1-PowerSeries.C K c*z)*fractionalSubst (rho p) = PowerSeries.C K c-z := by
      simpa only [c,z,map_sub,map_one] using h
    rw [←hh,mul_right_comm,hu,one_mul]
  rw [← e,reflected,div_eq_mul_inv]
  exact hn.mul (hd.unitInv hu)

private theorem expand_Z : expand (0:K) Z = HahnSeries.single 1 1 :=
  rep_X.trans PowerSeries.coe_X

/-- Removing the Laurent monomial leaves the indicated integer coefficient,
including the vanishing convention for negative indices. -/
theorem moment_shift (r : RatFunc K) (s : PowerSeries K) (hs : Rep r s)
    (a : ℤ) (d : ℕ) :
    atCoeff 0 0 ((Z^(-a)*r)*Z^d) = coeffZ s (a-d) := by
  have ez : (Z^(-a)*r)*Z^d = Z^((d:ℤ)-a)*r := by
    rw [← zpow_natCast Z d, mul_right_comm,← zpow_add₀ RatFunc.X_ne_zero]
    congr 2
    omega
  rw [ez]
  change (expand 0 (Z^((d:ℤ)-a)*r)).coeff 0 = _
  rw [map_mul,map_zpow₀,expand_Z,← RatFunc.single_zpow, hs]
  conv_lhs => rw [show (0:ℤ)=(a-d)+(d-a) by omega,HahnSeries.coeff_single_mul_add,one_mul]
  rw [PowerSeries.coeff_coe,coeffZ]
  generalize a - (d:ℤ) = b
  cases b <;> simp

private def endpoint (a j : ℕ) : RatFunc K :=
  if j≤a then G^(a+1-j) else (1-Z)^(j-a-1)

private theorem rep_endpoint (a j : ℕ) : Rep (endpoint (K:=K) a j) (endpointPower a j) := by
  unfold endpoint endpointPower
  split
  · exact rep_G.pow _
  · exact (rep_one.sub rep_X).pow _

/-- A single row as a univariate rational function, with the last row
truncated at the exact physical degree in q-1. -/
def row (m w h : ℕ) (p q : K) (i : ℕ) : RatFunc K :=
  let a := w+h-i
  let D := m+w+h+i
  let b := m+2*w+h
  if i<w then Z^(-(D:ℤ))*G^(a+1) + Z^(-(a:ℤ))*(G^(D+1)*reflected p)
  else ∑ j ∈ range (h+2), RatFunc.C ((q-1)^j) *
    (Z^(-((b:ℤ)+j))*endpoint h j +
      Z^(-((h:ℤ)-j))*(G^(b+j+1)*reflected p))

private theorem moment_C (v : K) (r : RatFunc K) :
    atCoeff 0 0 (RatFunc.C v*r) = v*atCoeff 0 0 r := by
  change (expand 0 (RatFunc.C v*r)).coeff 0 = _
  rw [map_mul,(rep_C v : expand 0 (RatFunc.C v) = _),PowerSeries.coe_C,HahnSeries.C_apply,
    HahnSeries.coeff_single_zero_mul]
  rfl

theorem row_moment (m w h : ℕ) (p q : K) (i d : ℕ) :
    atCoeff 0 0 (row m w h p q i * Z^d) = StripCoefficients.branchEntry m w h p q i d := by
  unfold row StripCoefficients.branchEntry
  split
  · rw [add_mul,map_add,moment_shift _ _ (rep_G.pow _) _ _,
      moment_shift _ _ ((rep_G.pow _).mul (rep_reflected p)) _ _]
  · rw [sum_mul,map_sum]
    apply sum_congr rfl
    intro j _
    rw [mul_assoc,add_mul,moment_C,map_add,moment_shift _ _ (rep_endpoint _ _) _ _,
      moment_shift _ _ ((rep_G.pow _).mul (rep_reflected p)) _ _,floorTerm]
    congr 2
    have e : (h:ℤ)-j-d=(h:ℤ)-d-j := by omega
    rw [e]
    by_cases hn : 0≤(h:ℤ)-d-j
    · let n := ((h:ℤ)-d-j).toNat
      have eqn : (h:ℤ)-d-j = (n:ℤ) := by dsimp [n]; omega
      simp only [coeffZ,hn,if_true]
      change PowerSeries.coeff K n _ = PowerSeries.coeff K n _
      rw [fractional_series_coeff]
      congr 3
      omega
    · rw [coeffZ_neg _ _ (by omega),coeffZ_neg _ _ (by omega)]

end
end GogMagog.MagogRationalRows
