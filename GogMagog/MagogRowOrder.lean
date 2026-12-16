import GogMagog.WallMomentExchange

/-! Exchanging P-Taylor coefficients and spectral moments for the complete
Q-extracted physical row, inclusive of the reflected and unreflected terms. -/
namespace GogMagog.WallMomentExchange
open ParameterCoefficient MagogRationalRows MagogRowComparison MagogPJet MagogFloorJet MarkedOrder
noncomputable section
variable {F : Type*} [Field F]
local notation "Z" => (RatFunc.X : RatFunc F)

def front {K : Type*} [Field K] (a D j : ℕ) (x : K) :=
  forward x a D * ((1-x)/x)^j

def bare {K : Type*} [Field K] (a D j : ℕ) (x : K) :=
  x^(-(a:ℤ))*((1-x)⁻¹)^D*x^j

/-- Q-degree b on the last row; upper rows carry no Q-variable. -/
def row {K : Type*} [Field K] (m w h b : ℕ) (i : Fin (w+1)) (p x : K) :=
  let j := if i.val<w then 0 else b
  let a := w+h-i.val
  let D := m+w+h+i.val
  front a D j x + bare a (D+1+j) j x * wall p (x*(1-x)⁻¹)

theorem row_eq {K : Type*} [Field K] (m w h b : ℕ) (i : Fin (w+1)) (p x : K) :
    let j := if i.val<w then 0 else b
    let a := w+h-i.val
    let D := m+w+h+i.val
    row m w h b i p x =
      forward x a D*((1-x)/x)^j + backward p x a D*(x/(1-x))^j := by
  unfold row front bare backward MagogRowComparison.rho wall
  simp only [div_eq_mul_inv,mul_pow,pow_add]
  ring

private theorem front_map {K L : Type*} [Field K] [Field L] (f : K →+* L) (a D j : ℕ) (x : K) :
    f (front a D j x) = front a D j (f x) := by
  simp only [front,forward,map_mul,map_zpow₀,map_inv₀,map_sub,map_pow,map_one,map_div₀]

private theorem bare_map {K L : Type*} [Field K] [Field L] (f : K →+* L) (a D j : ℕ) (x : K) :
    f (bare a D j x) = bare a D j (f x) := by
  simp only [bare,map_mul,map_zpow₀,map_inv₀,map_sub,map_pow,map_one]

theorem coeff_C (c : F) (q : ℤ) :
    atCoeff (1:F) q (RatFunc.C c) = if q=0 then c else 0 := by
  change ((RatFunc.laurent 1 (RatFunc.C c) : RatFunc F) : LaurentSeries F).coeff q = _
  rw [RatFunc.laurent_C,RatFunc.coe_C,HahnSeries.C_apply,HahnSeries.coeff_single]
  by_cases h : q=0 <;> simp_all

private theorem product_const (c : RatFunc F) (j : ℤ) :
    atCoeff (1:F) j (atCoeff (0:RatFunc F) 0 (outer c)) =
    atCoeff (0:F) 0 (atCoeff (1:RatFunc F) j (inner c)) := by
  have e := atCoeff_lift (RatFunc.C : F →+* RatFunc F) 0 0 c
  rw [map_zero] at e
  rw [show atCoeff (0:RatFunc F) 0 (outer c) = _ from e,coeff_C,inner,coeff_C]
  split <;> simp

theorem row_exchange (m w h b d : ℕ) (i : Fin (w+1)) (s : ℤ) :
    atCoeff (1:F) s (atCoeff (0:RatFunc F) 0
      (row m w h b i (RatFunc.C Z) RatFunc.X * RatFunc.X^d)) =
    atCoeff (0:F) 0 ((atCoeff (1:RatFunc F) s (row m w h b i RatFunc.X (RatFunc.C Z)))*Z^d) := by
  let a := w+h-i.val
  let D := m+w+h+i.val
  let j := if i.val<w then 0 else b
  let A := front a D j Z
  let B := bare a (D+1+j) j Z
  let u := Z*G
  have zp : outer Z = (RatFunc.X:RatFunc (RatFunc F)) := TowerReflection.lift_X _
  have liftA : outer A = front a D j RatFunc.X := (front_map (outer (F:=F)) a D j Z).trans (by rw [zp])
  have liftB : outer B = bare a (D+1+j) j RatFunc.X := (bare_map (outer (F:=F)) a (D+1+j) j Z).trans (by rw [zp])
  have liftU : outer u = (RatFunc.X:RatFunc (RatFunc F))*G := by
    simp only [u,G,map_mul,map_inv₀,map_sub,map_one,zp]
  have R : row m w h b i (RatFunc.C Z) RatFunc.X * RatFunc.X^d =
      outer (A*Z^d) + outer (B*Z^d)*wall (inner Z) (outer u) := by
    simp only [row,map_mul,map_pow,liftA,liftB,liftU,zp]
    dsimp [A,B,G,a,j,D,inner]
    ring
  have L' : row m w h b i (RatFunc.X:RatFunc (RatFunc F)) (RatFunc.C Z) =
      RatFunc.C A + RatFunc.C B * wall RatFunc.X (RatFunc.C u) := by
    simp only [row,A,B,u,G,front_map,bare_map,map_mul,map_inv₀,map_sub,map_one,a,D,j]
  rw [R,L',map_add,map_add,map_add,atCoeff_C_mul,add_mul,map_add]
  congr 1
  · have e := product_const (A*Z^d) s
    rw [inner,coeff_C] at e
    rw [e,coeff_C]
    split <;> simp
  · have he := exchange (F:=F) a (D+1+j) (j+d) s
    dsimp only at he
    have eq : B*Z^d = Z^(-(a:ℤ))*G^(D+1+j)*Z^(j+d) := by
      simp only [B,bare,G,pow_add,mul_assoc]
    rw [eq,he,← eq]
    congr 1
    ring

theorem row_regular (m w h b : ℕ) (i : Fin (w+1)) (s : ℤ) (hs : s<0) :
    atCoeff (1:RatFunc F) s (row m w h b i RatFunc.X (RatFunc.C Z)) = 0 := by
  let j := if i.val<w then 0 else b
  let a := w+h-i.val
  let D := m+w+h+i.val
  let A := front a D j Z
  let B := bare a (D+1+j) j Z
  let u := Z*G
  have shape : row m w h b i (RatFunc.X:RatFunc (RatFunc F)) (RatFunc.C Z) =
      RatFunc.C A+RatFunc.C B*wall RatFunc.X (RatFunc.C u) := by
    simp only [row,A,B,u,G,front_map,bare_map,map_mul,map_inv₀,map_sub,map_one,a,D,j]
  rw [shape,map_add,coeff_C,if_neg (ne_of_lt hs),zero_add,atCoeff_C_mul]
  have van : atCoeff (1:RatFunc F) s (wall RatFunc.X (RatFunc.C u)) = 0 := by
    change (RationalResidueDerivative.expand 1 _).coeff s = 0
    rw [wall_series]
    rw [PowerSeries.coeff_coe,if_pos hs]
  rw [van,mul_zero]

theorem row_moment_regular (m w h b d : ℕ) (i : Fin (w+1)) (s : ℤ) (hs : s<0) :
    atCoeff (1:F) s (atCoeff (0:RatFunc F) 0
      (row m w h b i (RatFunc.C Z) RatFunc.X * RatFunc.X^d)) = 0 := by
  rw [row_exchange,row_regular _ _ _ _ _ _ hs,zero_mul,map_zero]
end
end GogMagog.WallMomentExchange
