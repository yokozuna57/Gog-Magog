import GogMagog.ReflectionAlgebra
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.GroupTheory.Perm.Sign

/-!
# Simultaneous reflection of a signed Pfaffian sum

The alternating sum is indexed by *all* binary masks on the labelled vertices.
The Pfaffian uses its permutation formula. A slot of type `Fin r × Bool`
belongs to an ordered pair. The `Fin s` slots are unpaired vertices; take s=0
for even rank, and s=1 for the usual bordered odd rank (border last).
-/

namespace GogMagog.MatchingSum
open GogMagog.Reflection
open scoped BigOperators

variable {K : Type*} [Field K]

def edgeAlt (e : K → K → K) (x y : K) : K :=
  e x y - e (bar x) y - e x (bar y) + e (bar x) (bar y)

def orbitEdge (p x y : K) : K := (v x-v y)*(1+p*(p-1)*v x*v y)/V (v x) (v y)
def magogWeight (p x : K) : K := 1/(x*(1-p*x)*(bar x)^2)
def invariantWeight (p x : K) : K := 1/((v x)^2*boundary p (v x))

theorem weight_factor (p x : K) (hv : v x ≠ 0) (hb : boundary p (v x) ≠ 0) :
    magogWeight p x = invariantWeight p x * (x-p*v x) := by
  rw [boundary_factor] at hb
  have hx := hv
  simp only [v,mul_ne_zero_iff] at hx
  simp only [mul_ne_zero_iff] at hb
  unfold magogWeight invariantWeight
  rw [boundary_factor]
  unfold v
  field_simp [hx.1,hx.2,hb.1,hb.2]
  unfold bar
  ring

end GogMagog.MatchingSum
