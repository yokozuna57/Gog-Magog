import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Weighted half-line walks (M1) and the floor factor

The identification with the single-path entries of the physical
enumerator is proved in GogMagog.StripCoefficients.
The ring R can in particular be ℤ[P,Q]. All identities are formal series.
-/
namespace GogMagog.MagogWallWalk

variable {R : Type*} [CommRing R]
local notation "S" => PowerSeries R
local notation "X" => (PowerSeries.X : S)
local notation "C" => PowerSeries.C R

noncomputable section

/-- Negative coefficient indices mean zero. This avoids parity and range
exceptions in the two recurrences. -/
def coeffZ (f : S) (a : ℤ) : R :=
  if 0 ≤ a then PowerSeries.coeff R a.toNat f else 0

@[simp] theorem coeffZ_neg (f : S) (a : ℤ) (h : a < 0) : coeffZ f a = 0 := by
  simp [coeffZ, not_le.mpr h]

@[simp] theorem coeffZ_add (f g : S) (a : ℤ) :
    coeffZ (f+g) a = coeffZ f a + coeffZ g a := by
  by_cases h : 0 ≤ a <;> simp [coeffZ,h]

@[simp] theorem coeffZ_C_mul (c : R) (f : S) (a : ℤ) :
    coeffZ (C c*f) a = c*coeffZ f a := by
  by_cases h : 0 ≤ a <;> simp [coeffZ,h,PowerSeries.coeff_C_mul]

@[simp] theorem coeffZ_X_mul (f : S) (a : ℤ) :
    coeffZ (X*f) a = coeffZ f (a-1) := by
  by_cases h : a < 0
  · rw [coeffZ_neg _ _ h, coeffZ_neg _ _ (by omega)]
  by_cases e : a = 0
  · subst a
    simp [coeffZ, PowerSeries.coeff_zero_eq_constantCoeff_apply]
  have ha : 0 ≤ a := by omega
  have hb : 0 ≤ a-1 := by omega
  have ht : 1 ≤ a.toNat := by omega
  have he : a.toNat-1 = (a-1).toNat := by omega
  rw [coeffZ, if_pos ha, coeffZ, if_pos hb, mul_comm X f]
  rw [show (f*X) = f*X^1 by simp, PowerSeries.coeff_mul_X_pow']
  rw [if_pos ht,he]

@[simp] theorem coeffZ_mul_X_pow (f : S) (d : ℕ) (a : ℤ) :
    coeffZ (f*X^d) a = coeffZ f (a-(d:ℤ)) := by
  induction d generalizing a with
  | zero => simp
  | succ d ih =>
    rw [pow_succ, ← mul_assoc, mul_comm (f*X^d) X, coeffZ_X_mul, ih]
    congr 1
    omega

@[simp] theorem coeffZ_one (a : ℤ) :
    coeffZ (1 : S) a = if a=0 then 1 else 0 := by
  by_cases h : a < 0
  · simp [coeffZ, not_le.mpr h, show a≠0 by omega]
  by_cases e : a=0
  · subst a; simp [coeffZ]
  have hz : a.toNat ≠ 0 := by omega
  simp [coeffZ, show 0 ≤ a by omega, e, hz]

/-- (1-cX) is a formal unit even when the coefficient ring is not a field. -/
def den (c : R) : S := 1-C c*X

def geo (c : R) : S := (den c).invOfUnit 1

@[simp] theorem den_geo (c : R) : den c*geo c=1 := by
  exact PowerSeries.mul_invOfUnit _ _ (by simp [den])

def rho (p : R) : S := (C (p-1)-X)*geo (p-1)

theorem rho_eq (p : R) : den (p-1)*rho p = C (p-1)-X := by
  unfold rho
  rw [mul_left_comm, den_geo, mul_one]

@[simp] theorem rho_const (p : R) : PowerSeries.constantCoeff R (rho p) = p-1 := by
  have h := congrArg (PowerSeries.constantCoeff R) (rho_eq p)
  simpa [den] using h

/-- The sole identity needed at the ceiling (height zero). -/
theorem wall_identity (p : R) : (1+X)*(1+rho p) = C p*(1+rho p*X) := by
  have h := rho_eq p
  simp only [den, map_sub, map_one] at h
  linear_combination h

/-- Coefficient kernel of (M1), with L the number of steps before the final
horizontal edge and d the distance from the ceiling at that edge. -/
def kernel (p : R) (L d : ℕ) : S := (1+X)^L*(1+rho p*X^d)

theorem kernel_interior (p : R) (L d : ℕ) :
    kernel p (L+1) (d+1) = kernel p L (d+2) + X*kernel p L d := by
  simp only [kernel, pow_succ]
  ring

theorem kernel_wall (p : R) (L : ℕ) :
    kernel p (L+1) 0 = C p*kernel p L 1 := by
  simp only [kernel, pow_succ, pow_zero, mul_one, pow_one]
  rw [mul_assoc, wall_identity]
  ring

/-- Raw walks on the nonnegative heights, with weight p on departures 0→1.
The last horizontal edge of the original strip has NOT yet been appended. -/
def raw (p : R) (H : ℕ) : ℕ → ℕ → R
  | 0, d => if d=H then 1 else 0
  | L+1, 0 => raw p H L 1
  | L+1, d+1 => raw p H L (d+2) + (if d=0 then p else 1)*raw p H L d

/-- Appending that last horizontal edge adds p exactly when d=0. -/
def walk (p : R) (H : ℕ) : ℕ → ℕ → R
  | 0, d => if d=H then (if d=0 then p else 1) else 0
  | L+1, 0 => p*walk p H L 1
  | L+1, d+1 => walk p H L (d+2) + walk p H L d

private theorem base (p : R) (H d : ℕ) (a : ℤ) (rel : (d:ℤ)=(H:ℤ)+2*a) :
    walk p H 0 d = coeffZ (kernel p 0 d) a := by
  by_cases h : a<0
  · rw [coeffZ_neg _ _ h]
    simp [walk, show d≠H by omega]
  by_cases e : a=0
  · subst a
    have hd : d=H := by omega
    subst d
    cases H with
    | zero => simp [walk,kernel,coeffZ,PowerSeries.coeff_zero_eq_constantCoeff_apply]
    | succ H =>
      simp [walk,kernel,coeffZ_add,coeffZ_mul_X_pow,
        coeffZ_neg _ _ (show (0:ℤ)-(H+1:ℕ)<0 by omega)]
      apply coeffZ_neg
      omega
  · have hd : d≠H := by omega
    have hd' : a-(d:ℤ)<0 := by omega
    simp [walk,hd,kernel,coeffZ_add,coeffZ_mul_X_pow,e,coeffZ_neg _ _ hd']

/-- (M1) for all H,L,d and every signed coefficient index satisfying the
step-count equation. This is an induction on L, not a finite-size test. -/
theorem walk_closed (p : R) (H L d : ℕ) (a : ℤ)
    (rel : (L:ℤ)+d=(H:ℤ)+2*a) :
    walk p H L d = coeffZ (kernel p L d) a := by
  induction L generalizing d a with
  | zero => apply base; omega
  | succ L ih =>
    cases d with
    | zero =>
      rw [walk,kernel_wall,coeffZ_C_mul,ih 1 a (by omega)]
    | succ d =>
      rw [walk,kernel_interior,coeffZ_add,coeffZ_X_mul,
        ih (d+2) a (by omega),ih d (a-1) (by omega)]

/-- Initial floor-run counts. H+1 is the initial distance from the ceiling.
The walk must take at least one down step before its final horizontal edge.
An initial up step earns q; the first down step erases the floor flag. -/
def floorPrefix (p q : R) : ℕ → ℕ → ℕ → R
  | 0, _, _ => 0
  | L+1, H, d => walk p H L d + q*floorPrefix p q L (H+1) d

theorem floor_geo_identity (q : R) : (1+X)*geo (q-1) = 1+C q*X*geo (q-1) := by
  have h := den_geo (q-1)
  simp only [den,map_sub,map_one] at h
  linear_combination h

theorem floor_kernel (p q : R) (L d : ℕ) :
    kernel p (L+1) d*geo (q-1) =
      kernel p L d + C q*(X*(kernel p L d*geo (q-1))) := by
  have h := floor_geo_identity q
  simp only [kernel,pow_succ]
  linear_combination ((1+X)^L*(1+rho p*X^d))*h

/-- The floor refinement of (M1) for every d strictly below the all-horizontal
endpoint. The endpoint itself instead has weight q^(L+1). -/
theorem floorPrefix_closed (p q : R) (L H d : ℕ) (a : ℤ)
    (rel : (L:ℤ)+d=(H:ℤ)+1+2*a) (hasDown : a<(L:ℤ)) :
    floorPrefix p q L H d = coeffZ (kernel p L d*geo (q-1)) a := by
  induction L generalizing H d a with
  | zero => rw [floorPrefix,coeffZ_neg _ _ (by omega)]
  | succ L ih =>
    rw [floorPrefix,floor_kernel,coeffZ_add,coeffZ_C_mul,coeffZ_X_mul,
      walk_closed p H L d a (by omega),ih (H+1) d (a-1) (by omega) (by omega)]

/-- Summing the unphysical tail of endpoint columns is the usual prefix-sum
identity in the formal series ring, also valid over arbitrary R. -/
theorem geo_one (f : S) : f*geo (1:R) = f+X*(f*geo (1:R)) := by
  have h := den_geo (1:R)
  simp only [den,map_one] at h
  linear_combination f*h

theorem prefix_coeff (f : S) (j : ℕ) :
    coeffZ (f*geo (1:R)) (j:ℤ) = ∑ i ∈ Finset.range (j+1), coeffZ f (i:ℤ) := by
  have rec (a : ℤ) : coeffZ (f*geo (1:R)) a =
      coeffZ f a + coeffZ (f*geo (1:R)) (a-1) := by
    conv_lhs => rw [geo_one f]
    rw [coeffZ_add,coeffZ_X_mul]
  induction j with
  | zero => rw [rec,coeffZ_neg (f*geo 1) _ (by decide)]; simp
  | succ j ih =>
    rw [rec,show ((j+1:ℕ):ℤ)-1=(j:ℤ) by omega,ih,Finset.sum_range_succ (n := j+1),add_comm]

end
end GogMagog.MagogWallWalk
