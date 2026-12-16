import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! The third row at the double mixed root in §5.3 of the draft.
All matrix sizes and all column powers are allowed. -/
namespace GogMagog.OrbitRows

noncomputable section
open Matrix Polynomial
variable {R : Type*} [CommRing R] {K : Type*} [Field K]

/-- h_n(a,b), the coefficient of U^n in 1/((1-aU)(1-bU)). -/
def hom (a b : R) : ℕ → R
  | 0 => 1
  | n+1 => a * hom a b n + b^(n+1)

private theorem diff_hom (a b : R) : ∀ n : ℕ,
    (a-b)*hom a b n = a^(n+1)-b^(n+1)
  | 0 => by simp [hom]
  | n+1 => by
    rw [hom]
    calc
      _ = a*((a-b)*hom a b n) + (a-b)*b^(n+1) := by ring
      _ = _ := by rw [diff_hom a b n, pow_succ a (n+1),pow_succ b (n+1)]; ring

private theorem hom_scale (a b c : R) : ∀ n : ℕ,
    hom (c*a) (c*b) n = c^n*hom a b n
  | 0 => by simp [hom]
  | n+1 => by rw [hom,hom,hom_scale a b c n,mul_pow,pow_succ c]; ring

def pos (y : K) := y/(1-y)
def neg (y : K) := y-1
def weight (y : K) := 1-y*(1-y)

/-- The analytic endpoint entry g_j of (7), with the removable v=1
singularity already removed. Its sole possible denominator is 1-y. -/
def g (y : K) (j : ℕ) := hom (pos y) (neg y) j / (1-y)

theorem weighted_g (y : K) (hy : 1-y ≠ 0) (j : ℕ) :
    weight y * g y j = (pos y)^(j+1)-(neg y)^(j+1) := by
  rw [← diff_hom]
  have rel : weight y = (1-y)*(pos y-neg y) := by
    unfold weight pos neg
    field_simp [hy]
    ring
  unfold g
  rw [rel]
  field_simp [hy]; ring

def second (y : K) := 1-1/y
def third (y : K) := 1/(1-y)

private theorem cycle (y : K) (hy : y ≠ 0) (h1 : 1-y ≠ 0) :
    pos (second y) = neg y ∧ pos (third y) = neg (second y) ∧ pos y = neg (third y) := by
  have hx : 1-second y = 1/y := by unfold second; ring
  have hw : 1-third y = -y/(1-y) := by unfold third; field_simp [h1]
  constructor
  · unfold pos; rw [hx]
    unfold second neg
    field_simp [hy]
  constructor
  · unfold pos; rw [hw]
    unfold third neg second
    field_simp [h1,hy]
  · unfold pos neg third
    field_simp [h1]

/-- All three pairwise-different vertex indices on the Möbius orbit give
one zero sum of weighted rows. -/
theorem orbit_sum (y : K) (hy : y ≠ 0) (h1 : 1-y ≠ 0) (j : ℕ) :
    weight y*g y j + weight (second y)*g (second y) j +
      weight (third y)*g (third y) j = 0 := by
  have hx : 1-second y ≠ 0 := by simpa [second] using (inv_ne_zero hy)
  have hw : 1-third y ≠ 0 := by
    have e : 1-third y = -y/(1-y) := by unfold third; field_simp [h1]
    rw [e]; exact div_ne_zero (neg_ne_zero.mpr hy) h1
  obtain ⟨ex, ew, ey⟩ := cycle y hy h1
  rw [weighted_g y h1, weighted_g (second y) hx, weighted_g (third y) hw, ex, ew, ey]
  ring

/-- Uniform polynomial representation of the endpoint row, with common
denominator (1-t)^(d+1) for 0 ≤ j ≤ d. -/
def clearEntry (d j : ℕ) (t : R) := (1-t)^(d-j)*hom t (-(1-t)^2) j

theorem clearEntry_eval {d j : ℕ} (hj : j≤d) (t : K) (ht : 1-t ≠ 0) :
    clearEntry d j t = (1-t)^(d+1)*g t j := by
  have e : (1-t)*pos t=t := by unfold pos; field_simp [ht]
  have f : (1-t)*neg t= -(1-t)^2 := by unfold neg; ring
  unfold clearEntry g
  have scale := hom_scale (pos t) (neg t) (1-t) j
  rw [e,f] at scale
  rw [scale]
  rw [show d+1=(d-j+j)+1 by omega, pow_succ, pow_add]
  field_simp [ht]; ring

private theorem hom_eval (w : K) (a b : Polynomial K) (j : ℕ) :
    (hom a b j).eval w = hom (a.eval w) (b.eval w) j := by
  induction j with
  | zero => simp [hom]
  | succ j ih => simp [hom, ih]

end
end GogMagog.OrbitRows
