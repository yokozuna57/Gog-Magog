import Std

/-!
# Recovering a bounded polynomial from its lower Taylor coefficients and its constant term

This file treats a polynomial of degree at most `d` as a vector indexed from
0 to `d`. Its `b`-th binomial moment is the coefficient of `Y^b` after
substituting `X = 1 + Y`. Everything uses integer arithmetic.
-/

namespace GogMagog.Taylor

/-- Pascal's binomial coefficients, with values in the integers. -/
def binom : Nat → Nat → Int
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, b + 1 => binom n b + binom n (b + 1)

/-- Sum over the inclusive interval from 0 to `d`. -/
def total : Nat → (Nat → Int) → Int
  | 0, f => f 0
  | d + 1, f => total d f + f (d + 1)

/-- The binomial moment ∑ₜ binom(t,b) cₜ, with 0 ≤ t ≤ d. -/
def moment (c : Nat → Int) (d b : Nat) : Int :=
  total d (fun t => binom t b * c t)

private theorem total_congr {f g : Nat → Int} {d : Nat}
    (h : ∀ t, t ≤ d → f t = g t) : total d f = total d g := by
  induction d with
  | zero => exact h 0 (by omega)
  | succ d ih =>
    simp only [total]
    rw [ih (fun t ht => h t (by omega)), h (d+1) (by omega)]

private theorem total_zero (d : Nat) : total d (fun _ => 0) = 0 := by
  induction d with
  | zero => rfl
  | succ d ih => simp [total, ih]

private theorem total_add (d : Nat) (f g : Nat → Int) :
    total d (fun t => f t + g t) = total d f + total d g := by
  induction d with
  | zero => rfl
  | succ d ih =>
    simp only [total, ih]
    omega

private theorem total_shift (d : Nat) (f : Nat → Int) :
    total (d+1) f = f 0 + total d (fun t => f (t+1)) := by
  induction d with
  | zero => rfl
  | succ d ih =>
    change total (d+1) f + f (d+2) =
      f 0 + (total d (fun t => f (t+1)) + f (d+2))
    rw [ih]
    omega

private theorem binom_above {n b : Nat} (h : n < b) : binom n b = 0 := by
  induction n generalizing b with
  | zero => cases b with
            | zero => omega
            | succ _ => rfl
  | succ n ih =>
    cases b with
    | zero => omega
    | succ b =>
      rw [binom, ih (show n < b by omega), ih (show n < b+1 by omega)]
      decide

private theorem binom_diag (n : Nat) : binom n n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [binom, ih, binom_above (show n < n+1 by omega)]; decide

theorem moment_top (c : Nat → Int) (d : Nat) : moment c d d = c d := by
  cases d with
  | zero => simp [moment, total, binom]
  | succ d =>
    change total d (fun t => binom t (d+1) * c t) + binom (d+1) (d+1) * c (d+1) = _
    rw [total_congr (g := fun _ => 0)
      (fun t ht => by simp [binom_above (show t < d+1 by omega)]),
      total_zero, binom_diag]
    simp

/-- Upper triangularity, with unit diagonal, recovers the entire vector. -/
theorem recover_all_moments {a c : Nat → Int} {d : Nat}
    (eq : ∀ b, b ≤ d → moment a d b = moment c d b) :
    ∀ t, t ≤ d → a t = c t := by
  induction d with
  | zero =>
    intro t ht
    have ht' : t = 0 := by omega
    subst t
    simpa only [moment_top] using eq 0 (by omega)
  | succ d ih =>
    have top : a (d+1) = c (d+1) := by
      simpa only [moment_top] using eq (d+1) (by omega)
    have lower (b : Nat) (hb : b ≤ d) : moment a d b = moment c d b := by
      have e := eq b (by omega)
      change moment a d b + binom (d+1) b * a (d+1) =
        moment c d b + binom (d+1) b * c (d+1) at e
      rw [top] at e
      omega
    intro t ht
    by_cases h : t ≤ d
    · exact ih lower t h
    · have u : t = d+1 := by omega
      simpa [u] using top

private theorem tail_zero (a : Nat → Int) (d : Nat) :
    moment a (d+1) 0 = a 0 + moment (fun t => a (t+1)) d 0 := by
  unfold moment
  rw [total_shift]
  simp [binom]

private theorem tail_succ (a : Nat → Int) (d b : Nat) :
    moment a (d+1) (b+1) =
    moment (fun t => a (t+1)) d b + moment (fun t => a (t+1)) d (b+1) := by
  unfold moment
  rw [total_shift]
  simp only [binom, Int.zero_mul, Int.zero_add, Int.add_mul]
  exact total_add _ _ _

/-- A polynomial of degree ≤ h+1 is determined by its binomial moments of
orders 0, …, h and its value at zero. The vectors are read only at
indices 0, …, h+1. -/
theorem recover_lower_and_constant {a c : Nat → Int} {h : Nat}
    (constant : a 0 = c 0)
    (lower : ∀ b, b ≤ h → moment a (h+1) b = moment c (h+1) b) :
    ∀ t, t ≤ h+1 → a t = c t := by
  have shifted (b : Nat) (hb : b ≤ h) :
      moment (fun t => a (t+1)) h b = moment (fun t => c (t+1)) h b := by
    induction b with
    | zero =>
      have e := lower 0 (by omega)
      simp only [tail_zero, constant] at e
      omega
    | succ b ih =>
      have prev := ih (by omega)
      have e := lower (b+1) hb
      simp only [tail_succ, prev] at e
      omega
  intro t ht
  cases t with
  | zero => exact constant
  | succ t => exact recover_all_moments shifted t (by omega)

end GogMagog.Taylor
