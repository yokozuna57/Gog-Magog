import GogMagog.TowerReflection
import Mathlib.Algebra.MvPolynomial.Equiv

/-! The ordinary fraction field of multivariate polynomials is identified with
the rational tower, preserving each named variable and each coefficient. -/
namespace GogMagog.MultivariateResidue
open RationalTowerResidue
noncomputable section
variable (K : Type u) [Field K]

abbrev Poly (n : ℕ) := MvPolynomial (Fin n) K
abbrev Rational (n : ℕ) := FractionRing (Poly K n)

/-- Regard a multivariate polynomial as a member of the iterated field. -/
def polyMap : (n : ℕ) → Poly K n →+* (tower K n).carrier
  | 0 => (MvPolynomial.isEmptyAlgEquiv K (Fin 0)).toRingEquiv.toRingHom
  | n+1 => ((algebraMap _ (RatFunc (tower K n).carrier)).comp
      (Polynomial.mapRingHom (polyMap n))).comp (MvPolynomial.finSuccEquiv K n).toRingEquiv.toRingHom

theorem polyMap_injective : ∀ n, Function.Injective (polyMap K n) := by
  intro n
  induction n with
  | zero => exact (MvPolynomial.isEmptyAlgEquiv K (Fin 0)).injective
  | succ n ih =>
    exact ((RatFunc.algebraMap_injective _).comp (Polynomial.map_injective _ ih)).comp
      (MvPolynomial.finSuccEquiv K n).injective

theorem polyMap_C : ∀ n (a : K), polyMap K n (MvPolynomial.C a) = ground K n a := by
  intro n
  induction n with
  | zero => intro a; exact (MvPolynomial.isEmptyAlgEquiv K (Fin 0)).commutes a
  | succ n ih =>
    intro a
    change algebraMap (Polynomial (tower K n).carrier) (RatFunc (tower K n).carrier) (Polynomial.map (polyMap K n) (MvPolynomial.finSuccEquiv K n (MvPolynomial.C a))) =
      RatFunc.C (ground K n a)
    simp only [MvPolynomial.finSuccEquiv_apply, MvPolynomial.eval₂Hom_C, RingHom.comp_apply,
      Polynomial.map_C, ih, RatFunc.algebraMap_C]

theorem polyMap_X : ∀ n (i : Fin n), polyMap K n (MvPolynomial.X i) = variableAt K n i := by
  intro n
  induction n with
  | zero => intro i; exact Fin.elim0 i
  | succ n ih =>
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · change algebraMap (Polynomial (tower K n).carrier) (RatFunc (tower K n).carrier) (Polynomial.map (polyMap K n) (MvPolynomial.finSuccEquiv K n (MvPolynomial.X 0))) =
        RatFunc.X
      rw [MvPolynomial.finSuccEquiv_X_zero, Polynomial.map_X, RatFunc.algebraMap_X]
    · change algebraMap (Polynomial (tower K n).carrier) (RatFunc (tower K n).carrier) (Polynomial.map (polyMap K n) (MvPolynomial.finSuccEquiv K n (MvPolynomial.X j.succ))) =
        RatFunc.C (variableAt K n j)
      rw [MvPolynomial.finSuccEquiv_X_succ, Polynomial.map_C, RatFunc.algebraMap_C, ih]

private def fractionMap (n : ℕ) : Rational K n →+* (tower K n).carrier :=
  IsFractionRing.lift (polyMap_injective K n)

private theorem on_poly (n : ℕ) (p : Poly K n) :
    fractionMap K n (algebraMap _ _ p) = polyMap K n p :=
  IsFractionRing.lift_algebraMap _ _

/-- A coordinate-preserving field equivalence Frac(K[X₀,…,Xₙ₋₁]) ≃ Kₙ. -/
def equiv (n : ℕ) : Rational K n ≃+* (tower K n).carrier :=
  RingEquiv.ofBijective (fractionMap K n) ⟨(fractionMap K n).injective, by
    apply TowerReflection.generators K n (fun f => ∃ p, fractionMap K n p = f)
    · intro a; exact ⟨_, (on_poly K n (MvPolynomial.C a)).trans (polyMap_C K n a)⟩
    · intro i; exact ⟨_, (on_poly K n (MvPolynomial.X i)).trans (polyMap_X K n i)⟩
    · rintro _ _ ⟨p,rfl⟩ ⟨q,rfl⟩; exact ⟨_, map_add _ p q⟩
    · rintro _ _ ⟨p,rfl⟩ ⟨q,rfl⟩; exact ⟨_, map_mul _ p q⟩
    · rintro _ ⟨p,rfl⟩; exact ⟨_, map_inv₀ _ p⟩⟩

theorem equiv_poly (n : ℕ) (p : Poly K n) : equiv K n (algebraMap _ _ p) = polyMap K n p :=
  on_poly K n p

def variableAt (n : ℕ) (i : Fin n) : Rational K n := algebraMap _ _ (MvPolynomial.X i : Poly K n)
def constant (n : ℕ) (c : K) : Rational K n := algebraMap _ _ (MvPolynomial.C c : Poly K n)

theorem equiv_variable (n : ℕ) (j : Fin n) :
    equiv K n (variableAt K n j) = RationalTowerResidue.variableAt K n j :=
  (equiv_poly K n _).trans (polyMap_X K n j)

theorem equiv_constant (n : ℕ) (c : K) : equiv K n (constant K n c) = ground K n c :=
  (equiv_poly K n _).trans (polyMap_C K n c)

end
end GogMagog.MultivariateResidue
