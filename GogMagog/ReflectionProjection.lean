import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Positivity

/-! The signed averaging step of §5.5. Each ε chooses a subset of the k
variables to reflect. The hypothesis on the coefficient/residue functional
is imposed only on the orbit of the integrand being averaged. -/
namespace GogMagog.Projection
open scoped BigOperators
variable {A : Type*} [CommRing A] {k : ℕ}

abbrev Mask (k : ℕ) := Fin k → Bool

def oddMask (ε : Mask k) : Bool :=
  decide (Odd ((Finset.univ.filter (fun i => ε i = true)).card))

def signed {T : Type*} [Neg T] (b : Bool) (x : T) := if b then -x else x

/-- Unnormalized independent reflection alternant. -/
def alternant (R : Mask k → A →+* A) (K : A) : A :=
  ∑ ε : Mask k, signed (oddMask ε) (R ε K)

end GogMagog.Projection
