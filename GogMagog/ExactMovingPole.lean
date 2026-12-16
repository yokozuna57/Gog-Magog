import Mathlib.RingTheory.Derivation.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Algebraic replacement for the moving-contour argument in §5.1.
The field can be a multivariate rational
function field, and the derivations the coordinate partial derivatives.
No enumeration equality or residue identity is assumed by the certificate
of exactness. The final corollary makes the required property of a residue
functional explicit. -/
namespace GogMagog.ExactMovingPole
open scoped BigOperators
variable {K F : Type*} [CommRing K] [Field F] [Algebra K F]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The additive subgroup of divergences (exact rational top forms). -/
def Exact (D : ι → Derivation K F F) (f : F) : Prop :=
  ∃ u : ι → F, (∑ i, D i (u i)) = f

omit [DecidableEq ι] in
theorem exact_zero [DecidableEq ι] (D : ι → Derivation K F F) : Exact D 0 := by
  refine ⟨fun _ => 0, ?_⟩
  simp

omit [DecidableEq ι] in
theorem exact_add [DecidableEq ι] {D : ι → Derivation K F F} {f g : F}
    (hf : Exact D f) (hg : Exact D g) : Exact D (f+g) := by
  obtain ⟨u,hu⟩ := hf
  obtain ⟨v,hv⟩ := hg
  refine ⟨fun i => u i+v i, ?_⟩
  simp only [map_add, Finset.sum_add_distrib, hu, hv]

omit [DecidableEq ι] in
theorem exact_neg [DecidableEq ι] {D : ι → Derivation K F F} {f : F}
    (hf : Exact D f) : Exact D (-f) := by
  obtain ⟨u,hu⟩ := hf
  refine ⟨fun i => -u i, ?_⟩
  simp only [map_neg, Finset.sum_neg_distrib, hu]

theorem exact_sub {D : ι → Derivation K F F} {f g : F}
    (hf : Exact D f) (hg : Exact D g) : Exact D (f-g) := by
  rw [sub_eq_add_neg]
  exact exact_add hf (exact_neg hg)

theorem exact_deriv (D : ι → Derivation K F F) (i : ι) (u : F) :
    Exact D (D i u) := by
  refine ⟨fun j => if j=i then u else 0, ?_⟩
  simp only [apply_ite, map_zero]
  simp

theorem exact_sum {D : ι → Derivation K F F} {J : Type*} (s : Finset J)
    (f : J → F) (h : ∀ j ∈ s, Exact D (f j)) :
    Exact D (∑ j ∈ s, f j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using exact_zero D
  | @insert j s hj ih =>
    rw [Finset.sum_insert hj]
    exact exact_add (h j (Finset.mem_insert_self _ _))
      (ih (fun i hi => h i (Finset.mem_insert_of_mem hi)))

/-- A moving simple pole whose numerator is a derivative in y is an
explicit sum of x and y derivatives. No Möbius or collision assumption. -/
theorem moving_identity (Dx Dy : Derivation K F F) (x T S : F)
    (hx : Dx x = 1) (hT : Dx T = 0) (hS : Dx S = 0)
    (hy : Dy x = 0) (hcomm : Dx (Dy T) = 0) (hn : x-T ≠ 0) :
    Dy S / (x-T) = Dy (S/(x-T)) + Dx (S*Dy T/(x-T)) := by
  rw [Dy.leibniz_div, Dx.leibniz_div, Dy.map_sub, Dx.map_sub,
    Dx.leibniz, hx, hT, hS, hy, hcomm]
  simp only [smul_eq_mul, zero_mul, mul_zero, add_zero, sub_zero, zero_sub]
  field_simp [hn]
  ring

theorem moving_exact (D : ι → Derivation K F F) (i j : ι) (x T S : F)
    (hx : D i x = 1) (hT : D i T = 0) (hS : D i S = 0)
    (hy : D j x = 0) (hcomm : D i (D j T) = 0) (hn : x-T ≠ 0) :
    Exact D (D j S / (x-T)) := by
  rw [moving_identity (D i) (D j) x T S hx hT hS hy hcomm hn]
  exact exact_add (exact_deriv D j _) (exact_deriv D i _)

/-- A reflection that changes the sign of the corresponding coordinate
derivative preserves the additive subgroup of exact top forms. -/
theorem exact_reflect (D : ι → Derivation K F F) (i : ι) (R : F →+* F)
    (chain : ∀ j u, R (D j u) = D j (if j=i then -R u else R u))
    {f : F} (hf : Exact D f) : Exact D (R f) := by
  obtain ⟨u,hu⟩ := hf
  refine ⟨fun j => if j=i then -R (u j) else R (u j), ?_⟩
  rw [← hu, map_sum]
  apply Finset.sum_congr rfl
  intro j _
  exact (chain j (u j)).symm

/-- If every generating reflection has an exact defect on W, every word
of reflections has an exact defect. No repeated pole estimates are needed. -/
theorem word_defect (D : ι → Derivation K F F) (R : ι → F →+* F) (W : F)
    (chain : ∀ i j u, R i (D j u) = D j (if j=i then -R i u else R i u))
    (single : ∀ i, Exact D (W-R i W)) (word : List ι) :
    Exact D (W-word.foldr (fun i w => R i w) W) := by
  induction word with
  | nil => simpa using exact_zero D
  | cons i tail ih =>
    simp only [List.foldr_cons]
    have H := exact_reflect D i (R i) (chain i) ih
    rw [map_sub] at H
    have E := exact_add (single i) H
    convert E using 1
    ring

omit [DecidableEq ι] in
/-- Every additive residue functional annihilating all coordinate
derivatives annihilates the whole exact subgroup. -/
theorem annihilate_exact [DecidableEq ι] {A : Type*} [AddCommGroup A]
    (D : ι → Derivation K F F) (ρ : F →+ A)
    (ann : ∀ i u, ρ (D i u) = 0) {f : F} (hf : Exact D f) : ρ f = 0 := by
  obtain ⟨u,hu⟩ := hf
  rw [← hu, map_sum]
  simp [ann]

theorem residue_eq_of_defect {A : Type*} [AddCommGroup A]
    (D : ι → Derivation K F F) (ρ : F →+ A)
    (ann : ∀ i u, ρ (D i u) = 0) {f g : F} (hf : Exact D (f-g)) :
    ρ f = ρ g := by
  have h := annihilate_exact D ρ ann hf
  rw [map_sub, sub_eq_zero] at h
  exact h
end GogMagog.ExactMovingPole
