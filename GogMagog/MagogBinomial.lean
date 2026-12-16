import GogMagog.MagogWallWalk

/-! Binomial extraction and the
unphysical endpoint columns in (M). The identities work in any commutative
ring, so the boundary variable P may be an indeterminate. -/
namespace GogMagog.MagogWallWalk

open scoped BigOperators
variable {R : Type*} [CommRing R]
local notation "S" => PowerSeries R
local notation "X" => (PowerSeries.X : S)
local notation "C" => PowerSeries.C R

noncomputable section

private theorem coeffZ_sub (f g : S) (a : ℤ) :
    coeffZ (f-g) a = coeffZ f a - coeffZ g a := by
  by_cases h : 0≤a <;> simp [coeffZ,h]

private theorem geo_pow_step (r : ℕ) :
    (geo (1:R))^(r+1) = (geo (1:R))^r + X*(geo (1:R))^(r+1) := by
  have h := den_geo (1:R)
  simp only [den,map_one,one_mul] at h
  simp only [pow_succ]
  linear_combination (geo (1:R))^r*h

/-- Coefficients of (1-X)^(-r-1), proved using just the geometric
series equation and Pascal's rule. -/
theorem negative_binomial (r q : ℕ) :
    coeffZ ((geo (1:R))^(r+1)) (q:ℤ) = (Nat.choose (r+q) q : R) := by
  have step (r q : ℕ) : coeffZ ((geo (1:R))^(r+1)) (q:ℤ) =
      coeffZ ((geo (1:R))^r) (q:ℤ) +
      coeffZ ((geo (1:R))^(r+1)) ((q:ℤ)-1) := by
    conv_lhs => rw [geo_pow_step]
    rw [coeffZ_add,coeffZ_X_mul]
  induction r generalizing q with
  | zero =>
    induction q with
    | zero => rw [step,coeffZ_neg _ (↑(0:ℕ)-1) (by decide)]; simp
    | succ q ih =>
      rw [step,show ((q+1:ℕ):ℤ)-1=(q:ℤ) by omega,ih]
      simp [show (q:ℤ)+1≠0 by omega]
  | succ r ih =>
    induction q with
    | zero =>
      rw [step,coeffZ_neg _ (↑(0:ℕ)-1) (by decide),ih 0]
      simp
    | succ q iq =>
      rw [step,show ((q+1:ℕ):ℤ)-1=(q:ℤ) by omega,iq,ih (q+1)]
      rw [show r+1+(q+1)=(r+(q+1))+1 by omega, Nat.choose_succ_succ]
      rw [show r+1+q=r+(q+1) by omega,Nat.cast_add]
      ring

/-- A coefficient of a nonnegative power of 1-X outside its degree bound. -/
theorem positive_binomial_above (e : ℕ) (j : ℤ) (hj : (e:ℤ)<j) :
    coeffZ ((1-X)^e) j = (0:R) := by
  induction e generalizing j with
  | zero => simp [show j≠0 by omega]
  | succ e ih =>
    rw [pow_succ, mul_sub, mul_one,coeffZ_sub,mul_comm ((1-X)^e) X,coeffZ_X_mul]
    rw [ih j (by omega),ih (j-1) (by omega),sub_zero]

/-- The exact series (1-X)^(j-a-1), including both signs of the exponent. -/
def endpointPower (a j : ℕ) : S :=
  if j≤a then (geo (1:R))^(a+1-j) else (1-X)^(j-a-1)

private theorem remove_positive (e : ℕ) :
    (1-X)^(e+1)*geo (1:R) = (1-X)^e := by
  rw [pow_succ,mul_assoc]
  have h := den_geo (1:R)
  simp only [den,map_one,one_mul] at h
  rw [h,mul_one]

/-- Summing the first branch in all columns d≥D yields the δ^j
coefficient of Q^(a+1). No truncation in the parameters a,j is assumed. -/
theorem endpoint_tail (a j : ℕ) :
    (∑ r ∈ Finset.range (j+1), coeffZ (endpointPower (R:=R) a j) (r:ℤ)) =
      (Nat.choose (a+1) j : R) := by
  rw [←prefix_coeff]
  by_cases h : j≤a
  · rw [endpointPower,if_pos h,←pow_succ,negative_binomial]
    rw [show a+1-j+j=a+1 by omega]
  · by_cases e : j=a+1
    · subst j
      rw [endpointPower,if_neg h,show a+1-a-1=0 by omega,pow_zero,one_mul]
      simpa using negative_binomial (R:=R) 0 (a+1)
    · have gt : a+1<j := by omega
      rw [endpointPower,if_neg h,show j-a-1=(j-a-2)+1 by omega,remove_positive,
        positive_binomial_above _ _ (by omega),Nat.choose_eq_zero_of_lt gt,Nat.cast_zero]

end
end GogMagog.MagogWallWalk
