import GogMagog.PolynomialStatement
import GogMagog.ConstantTermReduction
import GogMagog.ParameterCoefficient
import Mathlib.Data.Finset.Sort

/-! Reduction of the original two-statistic polynomial identity to exactness
of the individual reflection defects after extracting each required Taylor
coefficient. The highest Q-degree is recovered by the boundary argument. -/
namespace GogMagog.TowerReduction
open Projection Polynomial RationalTowerResidue
noncomputable section

/-- Coefficient of η^a δ^b in the actual enumerator at P=1+η, Q=1+δ. -/
def markedCoeff (side : Side) (m w h a b : ℕ) : ℤ :=
  (taylor (1:ℤ) ((taylor (1:Polynomial ℤ) (series side m w h)).coeff b)).coeff a

theorem conjecture_iff_marked_coefficients :
    KrattenthalerConjecture ↔ ∀ m w h a b, b≤h →
      markedCoeff .gog m w h a b = markedCoeff .magog m w h a b := by
  rw [krattenthaler_iff_taylor_coefficients]
  constructor
  · intro e m w h a b hb
    simp only [markedCoeff,e m w h b hb]
  · intro e m w h b hb
    apply taylor_injective (1:ℤ)
    exact Polynomial.ext (fun a => e m w h a b hb)

abbrev Spectral (n : ℕ) := (tower ℚ n).carrier
abbrev Marked (n : ℕ) := RatFunc (RatFunc (Spectral n))

/-- The two outer variables carry P and Q. This reflection fixes both. -/
def generator (n : ℕ) (i : Fin n) : Marked n →+* Marked n :=
  TowerReflection.lift (TowerReflection.lift (TowerReflection.reflect ℚ n i))

private def wordHom {A : Type*} [CommRing A] {n : ℕ} (S : Fin n → A →+* A) :
    List (Fin n) → A →+* A
  | [] => RingHom.id A
  | i::is => (S i).comp (wordHom S is)

private def indices {n : ℕ} (ε : Mask n) : List (Fin n) :=
  (Finset.univ.filter (fun i => ε i = true)).sort (· ≤ ·)

def maskAction (n : ℕ) (ε : Mask n) : Marked n →+* Marked n :=
  wordHom (generator n) (indices ε)

/-- An element fixed by all generator reflections is fixed by every mask. -/
theorem mask_fixed {n : ℕ} (v : Marked n) (h : ∀ i, generator n i v=v) (ε : Mask n) :
    maskAction n ε v = v := by
  have e (l : List (Fin n)) : wordHom (generator n) l v = v := by
    induction l with
    | nil => rfl
    | cons i l ih => simpa only [wordHom,RingHom.comp_apply,ih] using h i
  exact e _

/-- Ordered composition of the mask performs precisely the selected flips on
a coordinate that is affected by just its own generator. -/
theorem mask_coordinate {n : ℕ} (j : Fin n) (v : Marked n)
    (h : ∀ i, generator n i v = if i=j then 1-v else v) (ε : Mask n) :
    maskAction n ε v = if ε j then 1-v else v := by
  have e (l : List (Fin n)) (hl : l.Nodup) :
      wordHom (generator n) l v = if j∈l then 1-v else v := by
    induction l with
    | nil => simp [wordHom]
    | cons i l ih =>
      obtain ⟨ha,ht⟩ := List.nodup_cons.mp hl
      simp only [wordHom,RingHom.comp_apply,ih ht,List.mem_cons]
      by_cases hj : j∈l
      · have hi : i≠j := fun v => ha (v.symm ▸ hj)
        simp [hj,hi,h]
      · by_cases hi : i=j
        · subst i; simp [hj,h]
        · simp [hj,hi,Ne.symm hi,h]
  unfold maskAction
  rw [e (indices ε) (by unfold indices; apply Finset.sort_nodup)]
  simp only [indices,Finset.mem_sort,Finset.mem_filter,Finset.mem_univ,true_and]

private theorem anti_mask {n : ℕ} (v : Marked n)
    (ha : ∀ i, generator n i v = -v) (ε : Mask n) :
    maskAction n ε v = signed (oddMask ε) v := by
  have word (l : List (Fin n)) : wordHom (generator n) l v = (-1)^l.length*v := by
    induction l with
    | nil => simp [wordHom]
    | cons i is ih =>
      simp only [wordHom, RingHom.comp_apply, ih, map_mul, map_pow, map_neg, map_one,
        ha, List.length_cons, pow_succ]
      ring
  rw [maskAction,word,indices,Finset.length_sort,neg_one_pow_eq_ite]
  unfold signed oddMask
  by_cases o : Odd ((Finset.univ.filter (fun i => ε i = true)).card)
  · simp [o,Nat.not_even_iff_odd.mpr o]
  · simp [o,Nat.not_odd_iff_even.mp o]

/-- A coefficient extraction commuting with each generator commutes with the
whole ordered mask. The extraction takes place before the spectral residues. -/
private theorem project_word {n : ℕ} (π : Marked n →+ Spectral n)
    (hπ : ∀ i f, π (generator n i f) = TowerReflection.reflect ℚ n i (π f))
    (l : List (Fin n)) (f : Marked n) :
    π (wordHom (generator n) l f) = l.foldr (fun i v => TowerReflection.reflect ℚ n i v) (π f) := by
  induction l with
  | nil => rfl
  | cons i is ih =>
    change π (generator n i (wordHom (generator n) is f)) = _
    rw [hπ,ih]
    rfl

/-- Expand first in P-1 and then in Q-1, before taking any z-residue.
P is the outer rational variable and Q the next variable in the tower. -/
def extract (n a b : ℕ) : Marked n →+ Spectral n :=
  (ParameterCoefficient.atCoeff (1:Spectral n) (b:ℤ)).comp
    (ParameterCoefficient.atCoeff (1:RatFunc (Spectral n)) (a:ℤ))

theorem extract_reflect (n a b : ℕ) (i : Fin n) (f : Marked n) :
    extract n a b (generator n i f) = TowerReflection.reflect ℚ n i (extract n a b f) := by
  let r := TowerReflection.reflect ℚ n i
  have p := ParameterCoefficient.atCoeff_lift (TowerReflection.lift r) 1 (a:ℤ) f
  have q := ParameterCoefficient.atCoeff_lift r 1 (b:ℤ)
    (ParameterCoefficient.atCoeff (1:RatFunc (Spectral n)) (a:ℤ) f)
  simp only [map_one] at p q
  simp only [extract, generator, AddMonoidHom.comp_apply]
  exact (congrArg (ParameterCoefficient.atCoeff (1:Spectral n) (b:ℤ)) p).trans q

end
end GogMagog.TowerReduction
