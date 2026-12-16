import GogMagog.PhysicalMoments

/-! The finite-CT rows and the rational determinant (M) share the same
unmarked branches. On the last row only two elementary Q-resolvents remain. -/
namespace GogMagog.MagogRowComparison
open MagogDeterminant Finset
noncomputable section
variable {K : Type*} [Field K]

def rho (p x : K) := (p-1-x/(1-x))/(1-(p-1)*(x/(1-x)))
def forward (x : K) (a D : ℕ) := x^(-(D:ℤ)) * ((1-x)⁻¹)^(a+1)
def backward (p x : K) (a D : ℕ) := x^(-(a:ℤ)) * (((1-x)⁻¹)^(D+1) * rho p x)
def floorFactor (q t : K) := 1/(1-(q-1)*((1-t)/t))

private theorem amp_ratio (p x : K) (hu : 1-x ≠ 0)
    (hr : 1-2*x ≠ 0) (hp : 1-p*x ≠ 0) :
    amp p (1-x) / amp p x = x/(1-x)*rho p x := by
  have he : 1-(p-1)*(x/(1-x)) = (1-p*x)/(1-x) := by field_simp; ring
  have r : rho p x = -(1-p*(1-x))/(1-p*x) := by
    unfold rho
    rw [he]
    apply (div_eq_div_iff (div_ne_zero hp hu) hp).mpr
    field_simp [hu,hp]
    ring
  rw [r]
  unfold amp
  rw [show 1-2*(1-x) = -(1-2*x) by ring, sub_sub_cancel]
  simp only [div_eq_mul_inv, mul_inv_rev, inv_inv, inv_neg]
  field_simp [hu,hr,hp]
  ring

private theorem factor_eq (q t : K) (ht : t≠0) :
    t/(1-q+q*t) = floorFactor q t := by
  have h : 1-(q-1)*((1-t)/t) = (1-q+q*t)/t := by field_simp; ring
  simp [floorFactor,h]

private theorem branch_powers (m w h i : ℕ) (hi : i≤w) (x : K)
    (hx : x≠0) (hu : 1-x≠0) :
    let a := w+h-i
    let D := m+w+h+i
    let l := lambda x^h * lambda x^(w+1-i)
    l*x^(1-(m:ℤ)-2*(i:ℤ)) = forward x a D ∧
    l*(1-x)^(1-(m:ℤ)-2*(i:ℤ))*(x/(1-x)) =
      x^(-(a:ℤ))*((1-x)⁻¹)^(D+1) := by
  dsimp only
  have hw : h+(w+1-i) = w+h-i+1 := by omega
  rw [← pow_add,hw]
  let a := w+h-i
  let D := m+w+h+i
  have poweq : -((a+1:ℕ):ℤ) + (1-(m:ℤ)-2*(i:ℤ)) = -(D:ℤ) := by dsimp [a,D]; omega
  have shift (y : K) (n : ℕ) : (y⁻¹)^n=y^(-(n:ℤ)) := by simp
  unfold forward lambda
  simp only [mul_inv_rev,mul_pow,shift]
  change (1-x)^(-((a+1:ℕ):ℤ))*x^(-((a+1:ℕ):ℤ))*x^(1-(m:ℤ)-2*↑i) =
    x^(-(D:ℤ))*(1-x)^(-((a+1:ℕ):ℤ)) ∧ _
  constructor
  · rw [mul_assoc,← zpow_add₀ hx, poweq, mul_comm]
  · calc
      _ = ((1-x)^(-((a+1:ℕ):ℤ))*(1-x)^(1-(m:ℤ)-2*↑i)*(1-x)^(-1:ℤ)) *
          (x^(-((a+1:ℕ):ℤ))*x^(1:ℤ)) := by
            simp only [zpow_neg_one,zpow_one,div_eq_mul_inv]; ring
      _ = _ := by
        rw [← zpow_add₀ hu,poweq, ← zpow_add₀ hu, ← zpow_add₀ hx,
          show -(D:ℤ)+ -1 = -((D+1:ℕ):ℤ) by omega,
          show -((a+1:ℕ):ℤ)+1 = -(a:ℤ) by omega, mul_comm]

/-- Pointwise comparison before performing any coefficient extraction. -/
theorem scaled_entry (m w h : ℕ) (x : Fin (w+1) → K) (p q : K) (i j : Fin (w+1))
    (hx : x j ≠ 0) (hu : 1-x j ≠ 0) (hr : 1-2*x j ≠ 0) (hp : 1-p*x j ≠ 0) :
    let a := w+h-i.val
    let D := m+w+h+i.val
    lambda (x j)^h * magogMatrix x p q (1-(m:ℤ)) i j / amp p (x j) =
      forward (x j) a D * (if i.val<w then 1 else floorFactor q (x j)) +
      backward p (x j) a D * (if i.val<w then 1 else floorFactor q (1-x j)) := by
  dsimp only
  let y := x j
  have hy : amp p y ≠ 0 := div_ne_zero (mul_ne_zero hp hu) hr
  obtain ⟨hf,hb⟩ := branch_powers m w h i.val (by omega) y hx hu
  have h1 : amp p y / amp p y = 1 := div_self hy
  have h2 := amp_ratio p y hu hr hp
  let d := 1-(m:ℤ)-2*(i.val:ℤ)
  let l := lambda y^h * lambda y^(w+1-i.val)
  let f := fun t : K => if i.val<w then (1:K) else floorFactor q t
  simp only [magogMatrix, Matrix.of_apply, Fintype.sum_bool, branch]
  rw [factor_eq q (x j) hx, factor_eq q (1-x j) hu]
  change lambda y^h * (lambda y^(w+1-i.val)*(1-y)^d*amp p (1-y)*f (1-y) +
    lambda y^(w+1-i.val)*y^d*amp p y*f y) / amp p y = _
  calc
    _ = (l*y^d)*(amp p y/amp p y)*f y +
        (l*(1-y)^d)*(amp p (1-y)/amp p y)*f (1-y) := by dsimp [l]; ring
    _ = _ := by
      rw [h1,h2,mul_one,hf, ← mul_assoc (l*(1-y)^d),hb]
      change _ = forward y _ _ * f y + backward p y _ _ * f (1-y)
      unfold backward
      ring

/-- Degree L−1 Taylor polynomial of the floor resolvent, in q−1. -/
def floorTrunc (L : ℕ) (q t : K) := ∑ j ∈ range L, ((q-1)*((1-t)/t))^j

private theorem endpoint_factor (x : K) (a D j : ℕ) (hx : x≠0) (hu : 1-x≠0) :
    x^(-((D:ℤ)+j)) * (if j≤a then ((1-x)⁻¹)^(a+1-j) else (1-x)^(j-a-1)) =
      forward x a D * ((1-x)/x)^j := by
  have e : ((1-x)⁻¹)^(a+1) * (1-x)^j = (1-x)^((j:ℤ)-(a+1:ℕ)) := by
    rw [zpow_sub₀ hu,zpow_natCast,zpow_natCast,div_eq_mul_inv,inv_pow,mul_comm]
  rw [div_pow, div_eq_mul_inv]
  unfold forward
  have xeq : x^(-((D:ℤ)+j)) = x^(-(D:ℤ))*(x^j)⁻¹ := by
    rw [neg_add,zpow_add₀ hx,zpow_neg x (j:ℤ),zpow_natCast]
  rw [xeq]
  by_cases h : j≤a
  · rw [if_pos h]
    have b : ((1-x)⁻¹)^(a+1-j) = (1-x)^((j:ℤ)-(a+1:ℕ)) := by
      have he : (j:ℤ)-(a+1:ℕ) = -((a+1-j:ℕ):ℤ) := by omega
      rw [he,zpow_neg,zpow_natCast,inv_pow]
    rw [b,← e]; ring
  · rw [if_neg h]
    have b : (1-x)^(j-a-1) = (1-x)^((j:ℤ)-(a+1:ℕ)) := by
      rw [show (j:ℤ)-(a+1:ℕ) = ((j-a-1:ℕ):ℤ) by omega,zpow_natCast]
    rw [b,← e]; ring

private theorem reflected_factor (p x : K) (a D j : ℕ) (hx : x≠0) :
    x^(-((a:ℤ)-j))*(((1-x)⁻¹)^(D+j+1)*rho p x) =
    backward p x a D * (x/(1-x))^j := by
  rw [show -((a:ℤ)-j) = -(a:ℤ)+(j:ℤ) by ring,zpow_add₀ hx,zpow_natCast,
    show D+j+1=D+1+j by omega,pow_add]
  simp only [backward,div_pow,div_eq_mul_inv,inv_pow]
  ring

/-- The physical one-variable row of the finite endpoint CT is exactly
the sum of these two forward/backward branches, with truncated resolvents
only on the last row. -/
theorem finite_row (m w h : ℕ) (p q : K) (i : Fin (w+1)) :
    let x := (RatFunc.X : RatFunc K)
    let pp := RatFunc.C p
    let qq := RatFunc.C q
    let a := w+h-i.val
    let D := m+w+h+i.val
    MagogRationalRows.row m w h p q i.val =
      forward x a D * (if i.val<w then 1 else floorTrunc (h+2) qq x) +
      backward pp x a D * (if i.val<w then 1 else floorTrunc (h+2) qq (1-x)) := by
  dsimp only
  let x := (RatFunc.X:RatFunc K)
  have hx : x≠0 := RatFunc.X_ne_zero
  have hu : 1-x≠0 := by
    have hh : (1-Polynomial.X : Polynomial K) ≠ 0 := by
      intro e
      have eq := congrArg (Polynomial.eval 0) e
      simp at eq
    simpa only [map_sub,map_one,RatFunc.algebraMap_X] using RatFunc.algebraMap_ne_zero hh
  let pp := RatFunc.C p
  let qq := RatFunc.C q
  have rh : MagogRationalRows.reflected p = rho pp x := by
    simp only [MagogRationalRows.reflected, rho, map_sub,map_one,div_eq_mul_inv]; rfl
  unfold MagogRationalRows.row
  by_cases ord : i.val < w
  · simp only [ord,if_true,mul_one,rh]
    rfl
  · have hi : i.val=w := by omega
    simp only [hi,lt_self_iff_false,if_false,rh,sub_sub_cancel_left]
    have eqD : m+w+h+w=m+2*w+h := by omega
    rw [eqD, show w+h-w=h by omega]
    simp only [floorTrunc,sub_sub_cancel,Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    simp only [map_pow,map_sub,map_one]
    have ep := endpoint_factor x h (m+2*w+h) j hx hu
    have ref := reflected_factor pp x h (m+2*w+h) j hx
    change (qq-1)^j * (x^(-((((m+2*w+h):ℕ):ℤ)+j)) *
      (if j≤h then ((1-x)⁻¹)^(h+1-j) else (1-x)^(j-h-1)) +
      x^(-((h:ℤ)-j))*(((1-x)⁻¹)^(m+2*w+h+j+1)*rho pp x)) = _
    rw [ep,ref]
    simp only [mul_pow]
    ring

end
end GogMagog.MagogRowComparison
