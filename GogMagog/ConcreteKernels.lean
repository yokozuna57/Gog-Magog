import GogMagog.MagogDensity
import GogMagog.MarkedRegularity
import GogMagog.Schur
import GogMagog.OrbitRows
import GogMagog.ReflectionAlgebra

/-! The fixed rational functions in (A1), (A9) and (R1), with the width-one
case supplied by the physical enumeration theorem. -/
namespace GogMagog.ConcreteKernels
open ConcreteWeight MagogDeterminant MagogDensity TowerReduction RationalTowerResidue
noncomputable section
variable {K : Type*} [Field K] {k : ℕ}

private def pairs (x : Fin k → K) (f : K → K → K) :=
  ∏ i, ∏ j ∈ Finset.Ioi i, f (x i) (x j)

def C (a b : K) := Reflection.E a b * Reflection.S a b

def correction (x : Fin k → K) (p : K) (i : Fin k) :=
  p*(1-x i)/(1-p*(1-x i)) *
    ∏ j ∈ Finset.univ.erase i, Reflection.D (x i) (x j) / Reflection.S (x i) (x j)

/-- The odd border is the last index. Cofactor expansion uses increasing edges. -/
def initialEdge (x : Fin k → K) (p : K) (i j : ℕ) : K :=
  if hi : i<k then
    if hj : j<k then
      let a : Fin k := ⟨i,hi⟩
      let b : Fin k := ⟨j,hj⟩
      (x b-x a)/C (x a) (x b) +
        (if Even k then correction x p a - correction x p b else 0)
    else if j=k then 1+correction x p ⟨i,hi⟩ else 0
  else if i=k then
    if hj : j<k then -(1+correction x p ⟨j,hj⟩) else 0
  else 0

def initialFactor (x : Fin k → K) (p : K) : K :=
  pairs x C / (delta x * ∏ j, (1-p*x j)) *
    Schur.recursivePf (initialEdge x p) ((k+1)/2) (Finset.range (2*((k+1)/2)))

def gogKernel (x : Fin k → K) (q : K) :=
  (Matrix.of (fun (i j : Fin k) => OrbitRows.g (x i) j.val)).det /
    pairs x (fun a b => Reflection.E a b * Reflection.D a b * Reflection.D b a) *
    ∏ i, v (x i)^((k:ℤ)-2)*(1-q*(1-x i))

def kernel (side : Side) (k : ℕ) : Marked k :=
  match side with
  | .gog => initialFactor (z k) (P k) * gogKernel (z k) (Q k)
  | .magog => magogKernel (z k) (P k)

/-- The unreflected determinant density is the signed factored Magog integrand.
No conditions on coordinates, marked parameters or shape are needed here. -/
theorem magog_density (m w h : ℕ) :
    density (z (w+1)) (P _) (Q _) (1-(m:ℤ)) h =
      (-1:Marked (w+1))^((w+1).choose 2) * (weight m w h * kernel .magog (w+1)) := by
  rw [density_factor _ _ _ _ _ MarkedRegularity.branch_ne_zero
    MarkedRegularity.Q_denominator MarkedRegularity.reflection_denominator]
  simp only [weight, kernel, Nat.cast_add, Nat.cast_one]
  congr 3
  ring

/-- The original two marked coefficients are extracted in P,Q before
taking residues in the indicated fixed order. -/
def moment (k a b : ℕ) : Marked k →+ ℚ :=
  (residueAt ℚ k (fun _ => 0)).comp (extract k a b)

end
end GogMagog.ConcreteKernels
