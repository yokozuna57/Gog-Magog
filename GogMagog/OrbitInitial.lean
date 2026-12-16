import GogMagog.OrbitRows

/-! The extra zero supplied by the determinant of (A3) at the same
third-vertex specialization. This uses its two explicit column blocks. -/
namespace GogMagog.OrbitInitial

noncomputable section
open Matrix Polynomial GogMagog.OrbitRows
variable {K : Type*} [Field K]

def v (y : K) := y*(1-y)
def J (u : K) := (1-u)^3/u^2
def ℓ (p u : K) := (1-p*u^2)/u

/-- The entire orbit under the order-three transformation has the same J. -/
theorem orbit_J (y : K) (hy : y≠0) (h1 : 1-y≠0) :
    J (v (second y)) = J (v y) ∧ J (v (third y)) = J (v y) := by
  have e : v (second y) = -(1-y)/y^2 := by
    unfold v second
    apply (eq_div_iff (pow_ne_zero _ hy)).mpr
    field_simp [hy]
    ring
    simp
  have f : v (third y) = -y/(1-y)^2 := by
    unfold v third
    apply (eq_div_iff (pow_ne_zero _ h1)).mpr
    field_simp [h1]
    ring
    simp
  have jump (a : K) (ha : a≠0) (hb : 1-a≠0) :
      J (-(1-a)/a^2) = J (a*(1-a)) := by
    apply (div_eq_div_iff (pow_ne_zero 2 (div_ne_zero (neg_ne_zero.mpr hb) (pow_ne_zero 2 ha)))
      (pow_ne_zero 2 (mul_ne_zero ha hb))).mpr
    field_simp [ha]
    ring
  rw [e,f]
  refine ⟨jump y hy h1,?_⟩
  have j := jump (1-y) h1 (by simpa using hy)
  rw [sub_sub_cancel] at j
  simpa [v, mul_comm] using j

/-- Clear the individual row denominators of H_k uniformly by multiplying
the row by v^(2k). Here p=P(P-1), size k, and j is zero based. -/
def clearH {R : Type*} [CommRing R] (k j : ℕ) (p u : R) :=
  let left := j<k/2
  let n := if left then j else j-k/2
  (if left then 1-p*u^2 else u) * (1-u)^(3*n) * u^(2*(k-n))

private theorem clearH_eq (k j : ℕ) (hj : j<k) (p u : K) (hu : u≠0) :
    clearH k j p u = (u^(2*k)*u) *
      (if j<k/2 then ℓ p u*J u^j else J u^(j-k/2)) := by
  have hpow (n : ℕ) (hn : n ≤ k) :
      (1-u)^(3*n)*u^(2*(k-n)) = u^(2*k)*(J u)^n := by
    unfold J
    rw [div_pow,← pow_mul, ← pow_mul]
    rw [← mul_div_assoc]
    apply (eq_div_iff (pow_ne_zero _ hu)).mpr
    have e : 2*k = 2*(k-n)+2*n := by omega
    rw [e,pow_add]
    ring
  by_cases e : j<k/2
  · simp only [clearH, e, if_true]
    rw [mul_assoc, hpow j (by omega)]
    unfold ℓ
    field_simp [hu]
    ring
  · simp only [clearH, e, if_false]
    rw [mul_assoc, hpow (j-k/2) (by omega)]
    ring

end
end GogMagog.OrbitInitial
