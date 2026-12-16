import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Two-variable identities for the reflection proof of Gog–Magog

The notation follows §§4–5 of the 2026-11-29 draft. Polynomial forms work
over an arbitrary commutative ring, including at coincident arguments.
The two rational statements take only the nonvanishing hypotheses needed
by their denominators. None of these lemmas assumes the enumeration identity.
-/

namespace GogMagog.Reflection

variable {R : Type*} [CommRing R]

def bar (x : R) : R := 1 - x
def v (x : R) : R := x * bar x
def D (x y : R) : R := 1 - x + x*y
def E (x y : R) : R := 1 - x*y
def S (x y : R) : R := x + y - x*y
def V (a b : R) : R := a + b - 3*a*b + a^2*b^2
def boundary (p a : R) : R := 1 - p + p^2*a

theorem v_bar (x : R) : v (bar x) = v x := by
  unfold v bar
  ring

/-- The common product of the four reflected two-body denominators. -/
theorem reflected_denominators (x y : R) :
    E x y * S x y * D x y * D y x = V (v x) (v y) := by
  unfold E S D V v bar
  ring

theorem boundary_factor (p x : R) :
    boundary p (v x) = (1-p*x)*(1-p*bar x) := by
  unfold boundary v bar
  ring

/-- The divided difference of J(a) = (1-a)^3 / a^2, with denominators cleared. -/
theorem orbit_difference (a b : R) :
    (1-b)^3*a^2 - (1-a)^3*b^2 = (a-b)*V a b := by
  unfold V
  ring

/-- The two remaining orbit factors at a point parametrised by x. -/
theorem orbit_specialization (x b : R) :
    V (v x) b = (x + (bar x)^2*b) * (bar x + x^2*b) := by
  unfold V v bar
  ring

/-- The reflection weight cancellation (R4) after clearing denominators. -/
theorem boundary_collision_cleared (p u : R) :
    (u - p*(p-1)*(bar u)^2) * (1-p*u)
      = (1+(p-1)*bar u) * boundary p (v u) := by
  unfold boundary v bar
  ring

/-- Numerator of the unreflected two-vertex edge in the Magog Pfaffian. -/
def edgeNumerator (p x y : R) : R := (x-p*v x)*(y-p*v y)*(y-x)

/-- The two-reflection calculation preceding (A9), multiplied by V. -/
theorem magog_edge_cleared (p x y : R) :
      edgeNumerator p x y             * S x y * D x y * D y x
    - edgeNumerator p (bar x) y       * E x y * S x y * D x y
    - edgeNumerator p x (bar y)       * E x y * S x y * D y x
    + edgeNumerator p (bar x) (bar y) * E x y * D x y * D y x
    = (2*x-1)*(2*y-1)*(v x-v y)*(1+p*(p-1)*v x*v y) := by
  unfold edgeNumerator E S D v bar
  ring

section RationalForm

variable {K : Type*} [Field K]

/-- Identity (R4) on its domain. The pole-side value is v_x v_y = -(1-u)^2/u. -/
theorem boundary_collision (p u : K) (hu : u ≠ 0)
    (hpu : 1 - p*u ≠ 0) (hb : boundary p (v u) ≠ 0) :
    (1+p*(p-1)*(-(bar u)^2/u))/boundary p (v u)
      = (1+(p-1)*bar u)/(u*(1-p*u)) := by
  apply (div_eq_div_iff hb (mul_ne_zero hu hpu)).mpr
  field_simp [hu]
  linear_combination u * boundary_collision_cleared p u

/-- Exact alternating sum of the four reflected versions of one Pfaffian edge. -/
theorem magog_edge (p x y : K) (he : E x y ≠ 0) (hs : S x y ≠ 0)
    (hxy : D x y ≠ 0) (hyx : D y x ≠ 0) :
    edgeNumerator p x y / E x y
      - edgeNumerator p (bar x) y / D y x
      - edgeNumerator p x (bar y) / D x y
      + edgeNumerator p (bar x) (bar y) / S x y
    = (2*x-1)*(2*y-1)*(v x-v y)*(1+p*(p-1)*v x*v y) / V (v x) (v y) := by
  rw [← reflected_denominators x y]
  field_simp [he, hs, hxy, hyx]
  linear_combination (E x y * S x y * D x y * D y x) * magog_edge_cleared p x y

def rawEdge (p : K) (xy : K × K) : K :=
  edgeNumerator p xy.1 xy.2 / E xy.1 xy.2

def reducedEdge (p : K) (xy : K × K) : K :=
  (2*xy.1-1)*(2*xy.2-1)*(v xy.1-v xy.2)*(1+p*(p-1)*v xy.1*v xy.2)
    / V (v xy.1) (v xy.2)

end RationalForm

end GogMagog.Reflection
