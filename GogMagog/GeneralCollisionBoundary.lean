import GogMagog.GeneralCollisionKernel
import Mathlib.RingTheory.MvPowerSeries.Inverse

/-! An exact local chart of the normalized collision near an infinite
spectral vertex, and joint regularity in the endpoint and the boundary mark. -/
namespace GogMagog.GeneralCollision
open Finset
noncomputable section
variable {K R : Type*} [Field K] [CommRing R]

def endDen (p e : R) := (1-p*e)*((1-p)*e^2-p^2*(1-e))
def endNum (n : ℕ) (p e : R) (u : ℕ → R) :=
  (-1:R)^n*(1+(p-1)*(1-e))*(∏ i ∈ range n, (u i*(1-e)^2+e))

/-- The R3 multiplier multiplied by ε^(n−1), where k=n+2.
After R4 even the apparent powers of (1−ε) cancel from the product
over the spectator vertices. -/
theorem end_multiplier (n : ℕ) (p e : K) (u : ℕ → K)
    (he : e≠0) (hs : 1-e≠0) (hp : 1-p*e≠0)
    (h₁ : Reflection.boundary p (e*(1-e)) ≠ 0) :
    let a := e*(1-e)
    let b := -(1-e)/e^2
    e^((n:ℤ)-1) * ((a*b)^n*(1+p*(p-1)*a*b) /
      (Reflection.boundary p a*Reflection.boundary p b)) *
      (∏ i ∈ range n, (u i-(a*b)⁻¹)) = endNum n p e u / endDen p e := by
  intro a b
  let s := 1-e
  let d := (1-p)*e^2 - p^2*s
  have ab : a*b = -(s^2)/e := by dsimp [a,b,s]; field_simp; ring
  have r4 : (1+p*(p-1)*a*b)/Reflection.boundary p a =
      (1+(p-1)*s)/(e*(1-p*e)) := by
    rw [mul_assoc (p*(p-1)),ab]
    exact Reflection.boundary_collision p e he hp h₁
  have bd : Reflection.boundary p b = d/e^2 := by
    dsimp [b,d,s,Reflection.boundary]; field_simp; ring
  have iv : (a*b)⁻¹ = -e/s^2 := by rw [ab]; simp [div_eq_mul_inv]
  have pr : (∏ i ∈ range n, (u i-(a*b)⁻¹)) =
      (∏ i ∈ range n, (u i*s^2+e)) / (s^2)^n := by
    have one (i : ℕ) : u i-(a*b)⁻¹=(u i*s^2+e)/s^2 := by rw [iv]; field_simp [show s≠0 from hs]
    simp only [one,prod_div_distrib,prod_const,card_range]
  have pow_eq : (a*b)^n = (-1:K)^n*(s^2)^n/e^n := by
    rw [ab,neg_eq_neg_one_mul,div_pow,mul_pow]
  have frac : (a*b)^n*(1+p*(p-1)*a*b)/(Reflection.boundary p a*Reflection.boundary p b) =
      ((a*b)^n / Reflection.boundary p b)*((1+p*(p-1)*a*b)/Reflection.boundary p a) := by ring
  rw [frac,r4,pow_eq,bd,pr,zpow_sub₀ he,zpow_natCast,zpow_one]
  unfold endNum endDen
  change _ = ((-1:K)^n*(1+(p-1)*s)*(∏ i ∈ range n, (u i*s^2+e))) / ((1-p*e)*d)
  have se : (s^2)^n ≠ 0 := pow_ne_zero _ (pow_ne_zero _ hs)
  have en : e^n ≠ 0 := pow_ne_zero _ he
  let value := ((-1:K)^n*(1+(p-1)*s)*(∏ i ∈ range n, (u i*s^2+e))) / ((1-p*e)*d)
  calc
    _ = value*(e^n*(e^n)⁻¹)*((s^2)^n*((s^2)^n)⁻¹)*(e*e⁻¹)^2 := by
      dsimp only [value]; simp only [div_eq_mul_inv,mul_inv_rev,inv_inv]; ring
    _ = _ := by rw [mul_inv_cancel₀ en,mul_inv_cancel₀ se,mul_inv_cancel₀ he]; simp [value]

end
end GogMagog.GeneralCollision
