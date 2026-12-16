import GogMagog.GeneralAlternantFactor

/-! Uniform endpoint order of the full reflected determinant Z_l,
before extracting either marked parameter. -/
namespace GogMagog.GeneralZEndpoint
open Matrix Finset ConcreteWeight
noncomputable section
variable {K R : Type*} [Field K] [CommRing R] {k : ℕ}

private def term (p q : K) (m j : ℕ) (x : K) :=
  oneBody p q (-(m:ℤ)) x*x^j
private def diff (p q : K) (m j : ℕ) (x : K) :=
  term p q m j x - term p q m j (1-x)

/-- Homogenization of one spectral monomial by its denominator. -/
private theorem at_infinite (p q t e : K) (he : e≠0) (ht : t≠0) (m k j : ℕ) (hj : j<k) :
    e^(k+1)*term p q m j (t/e) =
      e^m * e^(k-1-j) * t^j * (e-p*t)*(e-q*t)/t^m := by
  have hpow : e^(k+1) = e^(k-1-j)*e^j*e^2 := by
    rw [←pow_add,←pow_add]; congr 1; omega
  have one (a : K) : 1-a*(t/e) = (e-a*t)/e := by field_simp
  rw [hpow]
  unfold term oneBody
  rw [one,one,zpow_neg,zpow_natCast,div_pow,div_pow,inv_div]
  field_simp [he,ht]
  ring

/-- The numerator rows involve only nonnegative powers of e and polynomial
dependence on both marks. The remaining nodes are scalar coefficients. -/
def chart (p q e : R) (m k j : ℕ) : R :=
  e^(k-1-j)*((e-1)^m*(e-p)*(e-q) -
    (e-1)^j*(e-p*(e-1))*(e-q*(e-1)))

def small (p q e : R) (m j : ℕ) : R :=
  (e-(1-e))*(GogTwoOrbitZeros.row p q m j).eval (e*(1-e))

private theorem rows (p q e : K) (m j : ℕ) (hj : j<k) (he : e≠0) (hs : 1-e≠0) :
    (e-1)^m*e^(k+1)*diff p q m j (1/e)=e^m*chart p q e m k j ∧
    (e*(1-e))^m*diff p q m j e=small p q e m j := by
  have ht : e-1≠0 := by intro h; apply hs; rw [sub_eq_zero.mp h,sub_self]
  have e' : 1-1/e=(e-1)/e := by field_simp
  constructor
  · unfold diff; rw [e']
    let w := e-1
    have a := at_infinite p q 1 e he one_ne_zero m k j hj
    have b := at_infinite p q w e he ht m k j hj
    simp only [one_pow,mul_one,div_one] at a
    change w^m * e^(k+1)*(term p q m j (1/e)-term p q m j (w/e))=_
    rw [mul_assoc,mul_sub,a,b]
    unfold chart
    change _ = e^m*(e^(k-1-j)*(w^m*(e-p)*(e-q)-w^j*(e-p*w)*(e-q*w)))
    field_simp [pow_ne_zero m ht, show w≠0 from ht]; ring
  · exact GogTwoOrbitZeros.row_clear p q e m j he hs

def switched {A : Type*} [Ring A] (b : Bool) (v : A) : A := if b then -v else v

private theorem change_branch (b : Bool) (p q : K) (m j : ℕ) (v : K) :
    diff p q m j (if b then 1-v else v)=switched b (diff p q m j v) := by
  cases b <;> simp [diff,switched]

/-- Polynomial numerator of the scaled Z, retaining arbitrary spectator
rows. The coefficient field supplies only the constant spectator weights. -/
def numerator (a b : Fin k) (s t : Bool) (p q e : R) (m : ℕ) (spect : Fin k → Fin k → R) :=
  (of fun i j => if i=a then switched s (chart p q e m k j.val) else
    if i=b then switched t (small p q e m j.val) else spect i j).det

theorem Z_chart (a b : Fin k) (ab : a≠b) (s t : Bool) (p q e : K) (m : ℕ)
    (z : Fin k → K) (he : e≠0) (hs : 1-e≠0)
    (hx : z a=if s then 1-1/e else 1/e) (hy : z b=if t then 1-e else e) :
    (e-1)^m*(1-e)^m*e^(k+1)*altDet z (oneBody p q (-(m:ℤ))) =
    numerator a b s t p q e m (fun i j => diff p q m j.val (z i)) := by
  let A : Matrix (Fin k) (Fin k) K := of fun i j => diff p q m j.val (z i)
  let V := of (fun (i j : Fin k) => if i=a then switched s (chart p q e m k j.val) else
    if i=b then switched t (small p q e m j.val) else A i j)
  let u := (e-1)^m * e^(k+1)
  let v := (e*(1-e))^m
  let T := A.updateRow a (u • A a)
  let S := T.updateRow b (v • T b)
  have trans : altDet z (oneBody p q (-(m:ℤ)))=A.det := det_transpose A
  have eq : S=V.updateRow a ((e^m) • V a) := by
    ext i j
    obtain ⟨hi,lo⟩ := rows p q e m j.val j.isLt he hs
    by_cases h : i=a
    · subst i
      simp only [S,T,updateRow_ne ab,updateRow_self,Pi.smul_apply,smul_eq_mul,V,
        of_apply,if_pos rfl,A,hx,change_branch]
      change u*switched s _=e^m*switched s _
      cases s <;> simpa only [switched,Bool.false_eq_true,if_false,if_true,mul_neg,neg_inj] using hi
    by_cases g : i=b
    · subst i
      simp only [S,T,updateRow_ne ab.symm,updateRow_self,Pi.smul_apply,smul_eq_mul,V,
        of_apply,if_neg ab.symm,if_pos rfl,A,hy,change_branch]
      change v*switched t _=switched t _
      cases t <;> simp [switched,v,lo]
    · simp [S,T,V,h,g]
  have det := congrArg Matrix.det eq
  simp only [S,T,det_updateRow_smul,updateRow_eq_self] at det
  change v*(u*A.det)=e^m*V.det at det
  rw [trans]
  change _ = V.det
  apply mul_left_cancel₀ (pow_ne_zero m he)
  rw [←det]
  dsimp only [u,v]; rw [mul_pow]; ring

end
end GogMagog.GeneralZEndpoint
