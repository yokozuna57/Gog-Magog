import GogMagog.MagogFloorJet

/-! Explicit P=1+η coefficients of the only P-dependent denominator in
the normalized Magog rows. The formulas apply before taking spectral CT. -/
namespace GogMagog.MagogPJet
open ParameterCoefficient RationalResidueDerivative MagogFloorJet
noncomputable section
variable {F : Type*} [Field F]

def wall (p u : F) := (p-1-u)/(1-(p-1)*u)

theorem wall_series (u : F) :
    expand (1:F) (wall RatFunc.X (RatFunc.C u)) =
      (((PowerSeries.X-PowerSeries.C F u)*MagogWallWalk.geo u : PowerSeries F) : LaurentSeries F) := by
  have shift : expand (1:F) (RatFunc.X-1) = ((PowerSeries.X : PowerSeries F) : LaurentSeries F) := by
    change ((RatFunc.laurent 1 (RatFunc.X-1) : RatFunc F) : LaurentSeries F) = _
    rw [map_sub,RatFunc.laurent_X,map_one,map_one,add_sub_cancel_right,RatFunc.coe_X,PowerSeries.coe_X]
  have c : expand (1:F) (RatFunc.C u) = ((PowerSeries.C F u : PowerSeries F) : LaurentSeries F) := by
    change ((RatFunc.laurent 1 (RatFunc.C u) : RatFunc F) : LaurentSeries F) = _
    rw [RatFunc.laurent_C,RatFunc.coe_C,PowerSeries.coe_C]
  simp only [wall,div_eq_mul_inv,map_mul,resolvent_series,map_sub _ (RatFunc.X-1),
    shift,c,PowerSeries.coe_mul,PowerSeries.coe_sub]

/-- The constant coefficient is −u. The coefficient at η^(j+1) is
u^j−u^(j+2), with no genericity conditions on u. -/
theorem wall_coeff (u : F) (a : ℕ) :
    atCoeff (1:F) (a:ℤ) (wall RatFunc.X (RatFunc.C u)) =
      match a with
      | 0 => -u
      | j+1 => u^j-u^(j+2) := by
  change (expand (1:F) _).coeff (a:ℤ) = _
  rw [wall_series,LaurentSeries.coeff_coe_powerSeries,sub_mul]
  cases a with
  | zero =>
    have cg : PowerSeries.constantCoeff F (MagogWallWalk.geo u) = 1 := by
      simpa using MagogWallWalk.coeff_geo u 0
    simp [PowerSeries.coeff_C_mul,cg]
  | succ j =>
    simp [PowerSeries.coeff_succ_X_mul,PowerSeries.coeff_C_mul,MagogWallWalk.coeff_geo,pow_succ]
    ring

/-- After degree L in η, the remaining geometric term also carries u^L.
At u=z/(1−z), this is a zero of order at least L in z. -/
theorem wall_remainder (p u : F) (L : ℕ) (hn : 1-(p-1)*u ≠ 0) :
    wall p u - (-u + (1-u^2)*(p-1)*∑ j ∈ Finset.range L, ((p-1)*u)^j) =
      (p-1)^(L+1)*u^L*((1-u^2)/(1-(p-1)*u)) := by
  let e := p-1
  let k := e*u
  have hg := geom_sum_mul_neg k L
  unfold wall
  apply mul_right_cancel₀ hn
  rw [sub_mul, div_mul_cancel₀ _ hn,add_mul,mul_assoc ((1-u^2)*(p-1)),hg,
    mul_assoc _ ((1-u^2)/_), div_mul_cancel₀ _ hn]
  dsimp [k,e]
  rw [mul_pow]
  ring
end
end GogMagog.MagogPJet
