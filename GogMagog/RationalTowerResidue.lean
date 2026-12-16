import GogMagog.RationalResidueDerivative
import GogMagog.ExactMovingPole

/-! Coordinate derivations and finite iterated residues on actual nested fields
of rational functions. Inner derivations act coefficientwise in the outer
variable. A finite center is held fixed when it is a constant of the derivation. -/

namespace GogMagog.RationalTowerResidue
open RationalResidueDerivative
attribute [local instance 1600] Ring.toIntAlgebra
noncomputable section
variable {F : Type*} [Field F]

private def coeffMap (d : Derivation ℤ F F) : LaurentSeries F →+ LaurentSeries F where
  toFun s := s.map d.toLinearMap
  map_zero' := by ext; simp
  map_add' s t := by ext; simp [HahnSeries.coeff_add]

private theorem coeff_apply (d : Derivation ℤ F F) (s : LaurentSeries F) (m : ℤ) :
    (coeffMap d s).coeff m = d (s.coeff m) := rfl

/-- Multiplication by a rational expansion obeys the coefficientwise product
rule at each fixed center. -/
private def Rule (d : Derivation ℤ F F) (f g : RatFunc F) : Prop :=
  ∀ a : F, d a = 0 → ∀ s : LaurentSeries F,
    coeffMap d (expand a f * s) = expand a g * s + expand a f * coeffMap d s

variable (d : Derivation ℤ F F)

private theorem expand_const (a c : F) : expand a (RatFunc.C c) = HahnSeries.single 0 c := by
  change ((RatFunc.laurent a (RatFunc.C c) : RatFunc F) : LaurentSeries F) = _
  rw [RatFunc.laurent_C, RatFunc.coe_C, HahnSeries.C_apply]

private theorem coeff_const (c : F) (s : LaurentSeries F) :
    coeffMap d (HahnSeries.single 0 c * s) =
      HahnSeries.single 0 (d c) * s + HahnSeries.single 0 c * coeffMap d s := by
  ext k
  simp only [coeff_apply, HahnSeries.coeff_single_zero_mul, HahnSeries.coeff_add, d.leibniz,
    smul_eq_mul]
  ring

private theorem rule_const (c : F) : Rule d (RatFunc.C c) (RatFunc.C (d c)) := by
  intro a _ s
  simpa only [expand_const] using coeff_const d c s

private theorem single_coeff (s : LaurentSeries F) (k : ℤ) :
    (HahnSeries.single 1 (1 : F) * s).coeff k = s.coeff (k-1) := by
  simpa using HahnSeries.coeff_single_mul_add (r := (1 : F)) (x := s) (a := k-1) (b := 1)

private theorem rule_x : Rule d RatFunc.X 0 := by
  intro a ha s
  have hx : expand a RatFunc.X = HahnSeries.single 1 1 + HahnSeries.single 0 a := by
    change ((RatFunc.laurent a RatFunc.X : RatFunc F) : LaurentSeries F) = _
    rw [RatFunc.laurent_X, RatFunc.coe_add, RatFunc.coe_X, RatFunc.coe_C, HahnSeries.C_apply]
  have hm : coeffMap d (HahnSeries.single 1 1 * s) =
      HahnSeries.single 1 1 * coeffMap d s := by
    ext k
    simp only [coeff_apply, single_coeff]
  simp only [hx, map_zero, zero_mul, zero_add, add_mul, map_add, hm, coeff_const, ha]

private theorem rule_add {f g df dg : RatFunc F}
    (hf : Rule d f df) (hg : Rule d g dg) : Rule d (f+g) (df+dg) := by
  intro a ha s
  simp only [map_add, add_mul]
  rw [hf a ha, hg a ha]
  ring

private theorem rule_mul {f g df dg : RatFunc F}
    (hf : Rule d f df) (hg : Rule d g dg) : Rule d (f*g) (f*dg+g*df) := by
  intro a ha s
  rw [(expand a).map_mul, mul_assoc, hf a ha, hg a ha]
  simp only [map_add, map_mul]
  ring

private theorem rule_inv {f df : RatFunc F} (hf : Rule d f df) (h : f ≠ 0) :
    Rule d f⁻¹ (-f⁻¹^2*df) := by
  intro a ha s
  have hn : expand a f ≠ 0 := (map_ne_zero _).2 h
  have hprod := hf a ha (expand a f⁻¹ * s)
  rw [map_inv₀, ← mul_assoc, mul_inv_cancel₀ hn, one_mul] at hprod
  simp only [map_inv₀, map_mul, map_neg, map_pow]
  field_simp [hn] at hprod ⊢
  linear_combination -(expand a f) * hprod

private abbrev poly (p : Polynomial F) := algebraMap _ (RatFunc F) p

private theorem poly_exists (p : Polynomial F) : ∃ g, Rule d (poly p) g := by
  induction p using Polynomial.induction_on with
  | C c => exact ⟨_, rule_const d c⟩
  | add p q hp hq =>
    obtain ⟨u, hu⟩ := hp
    obtain ⟨v, hv⟩ := hq
    exact ⟨_, by simpa only [poly, map_add] using rule_add d hu hv⟩
  | monomial n c h =>
    obtain ⟨u, hu⟩ := h
    rw [pow_succ, ← mul_assoc]
    change ∃ g, Rule d ((algebraMap _ (RatFunc F)) (_ * Polynomial.X)) g
    rw [map_mul, RatFunc.algebraMap_X]
    exact ⟨_, rule_mul d hu (rule_x d)⟩

private theorem exists_rule (f : RatFunc F) : ∃ g, Rule d f g := by
  induction f using RatFunc.induction_on with
  | f p q hq =>
    obtain ⟨u, hu⟩ := poly_exists d p
    obtain ⟨v, hv⟩ := poly_exists d q
    rw [div_eq_mul_inv]
    exact ⟨_, rule_mul d hu (rule_inv d hv (RatFunc.algebraMap_ne_zero hq))⟩

private theorem coeff_one : coeffMap d 1 = 0 := by
  ext k
  rw [coeff_apply]
  change d ((HahnSeries.single 0 (1 : F)).coeff k) = 0
  rw [HahnSeries.coeff_single]
  split <;> simp

private theorem rule_unique {f u v : RatFunc F} (hu : Rule d f u) (hv : Rule d f v) : u = v := by
  have h := (hu 0 (map_zero d) 1).symm.trans (hv 0 (map_zero d) 1)
  simp only [coeff_one, mul_zero, add_zero, mul_one] at h
  exact (expand 0).injective h

/-- The induced derivation on the rational function field fixes the outer
indeterminate and acts on constants by the original derivation. -/
def liftDerivation : Derivation ℤ (RatFunc F) (RatFunc F) where
  toLinearMap := AddMonoidHom.toIntLinearMap {
    toFun f := (exists_rule d f).choose
    map_zero' := rule_unique d (exists_rule d _).choose_spec (by simpa using rule_const d 0)
    map_add' f g := rule_unique d (exists_rule d _).choose_spec
      (rule_add d (exists_rule d f).choose_spec (exists_rule d g).choose_spec) }
  map_one_eq_zero' := rule_unique d (exists_rule d _).choose_spec (by simpa using rule_const d 1)
  leibniz' f g := rule_unique d (exists_rule d _).choose_spec
    (rule_mul d (exists_rule d f).choose_spec (exists_rule d g).choose_spec)

theorem lift_C (c : F) : liftDerivation d (RatFunc.C c) = RatFunc.C (d c) :=
  rule_unique d (exists_rule d _).choose_spec (rule_const d c)

theorem lift_X : liftDerivation d RatFunc.X = 0 :=
  rule_unique d (exists_rule d _).choose_spec (rule_x d)

/-- At a center fixed by the coefficient derivation, expansion acts
coefficientwise on the lifted derivative, for every Laurent coefficient. -/
theorem expand_lift_coeff (a : F) (ha : d a = 0) (f : RatFunc F) (k : ℤ) :
    (expand a (liftDerivation d f)).coeff k = d ((expand a f).coeff k) := by
  have h := (exists_rule d f).choose_spec a ha 1
  simp only [coeff_one, mul_zero, add_zero, mul_one] at h
  exact congrArg (fun z : LaurentSeries F => z.coeff k) h.symm

theorem residue_lift (a : F) (ha : d a = 0) (f : RatFunc F) :
    Residue.atPoint a (liftDerivation d f) = d (Residue.atPoint a f) :=
  expand_lift_coeff d a ha f (-1)

/-- The n-variable rational function field built by adjoining one variable
at a time, outermost variable first in the coordinate indexing. -/
structure Layer (K : Type u) where
  carrier : Type u
  [field : Field carrier]
attribute [instance] Layer.field

variable (K : Type u) [Field K]

def tower : ℕ → Layer K
  | 0 => {carrier := K, field := inferInstance}
  | n+1 => {carrier := RatFunc (tower n).carrier, field := inferInstance}

/-- The n genuine coordinate derivations on the iterated rational field. -/
def coordinate : (n : ℕ) → Fin n →
    Derivation ℤ (tower K n).carrier (tower K n).carrier
  | 0, i => Fin.elim0 i
  | n+1, i => Fin.cases ((derivation (tower K n).carrier).restrictScalars ℤ)
      (fun j => liftDerivation (coordinate n j)) i

/-- Embed the coefficient field as constants through all extensions. -/
def ground : (n : ℕ) → K →+* (tower K n).carrier
  | 0 => RingHom.id K
  | n+1 => RatFunc.C.comp (ground n)

theorem coordinate_ground : ∀ (n : ℕ) (i : Fin n) (a : K),
    coordinate K n i (ground K n a) = 0 := by
  intro n
  induction n with
  | zero => intro i; exact Fin.elim0 i
  | succ n ih =>
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · intro a
      exact (derivation _).map_algebraMap (ground K n a)
    · intro a
      change liftDerivation (coordinate K n j) (RatFunc.C _) = 0
      rw [lift_C, ih, map_zero]

/-- The actual coordinate function indexed from the outermost variable. -/
def variableAt : (n : ℕ) → Fin n → (tower K n).carrier
  | 0, i => Fin.elim0 i
  | n+1, i => Fin.cases RatFunc.X (fun j => RatFunc.C (variableAt n j)) i

theorem coordinate_variable : ∀ (n : ℕ) (i j : Fin n),
    coordinate K n i (variableAt K n j) = if i=j then 1 else 0 := by
  intro n
  induction n with
  | zero => intro i; exact Fin.elim0 i
  | succ n ih =>
    intro i j
    refine Fin.cases ?_ (fun i' => ?_) i
    · refine Fin.cases ?_ (fun j' => ?_) j
      · simpa only [if_true] using (derivation_X (K := (tower K n).carrier))
      · change derivation _ (RatFunc.C _) = _
        rw [if_neg (Fin.succ_ne_zero _).symm]
        exact (derivation _).map_algebraMap _
    · refine Fin.cases ?_ (fun j' => ?_) j
      · change liftDerivation _ RatFunc.X = _
        rw [if_neg (Fin.succ_ne_zero _), lift_X]
      · change liftDerivation _ (RatFunc.C _) = _
        simp only [lift_C, ih, Fin.succ_inj]
        split <;> simp

/-- Iterated rational residue at an arbitrary tuple from the ground field. -/
def residueAt : (n : ℕ) → (Fin n → K) → (tower K n).carrier →+ K
  | 0, _ => AddMonoidHom.id _
  | n+1, centers => (residueAt n (fun i => centers i.succ)).comp
      (Residue.atPoint (ground K n (centers 0)))

theorem residueAt_coordinate : ∀ (n : ℕ) (centers : Fin n → K) (i : Fin n)
    (f : (tower K n).carrier), residueAt K n centers (coordinate K n i f) = 0 := by
  intro n
  induction n with
  | zero => intro centers i; exact Fin.elim0 i
  | succ n ih =>
    intro centers i
    refine Fin.cases ?_ (fun j => ?_) i
    · intro f
      change residueAt K n _ (Residue.atPoint _ (derivation _ f)) = 0
      rw [residue_derivative _ _ derivation_X, map_zero]
    · intro f
      change residueAt K n _ (Residue.atPoint _ (liftDerivation (coordinate K n j) f)) = 0
      rw [residue_lift _ _ (coordinate_ground K n j _)]
      exact ih _ _ _

/-- Reflection-word invariance follows from the generator chain rule and
exactness of each individual reflection defect on the specified integrand. -/
theorem residueAt_word (n : ℕ) (centers : Fin n → K)
    (R : Fin n → (tower K n).carrier →+* (tower K n).carrier) (W : (tower K n).carrier)
    (chain : ∀ i j u, R i (coordinate K n j u) =
      coordinate K n j (if j=i then -R i u else R i u))
    (single : ∀ i, ExactMovingPole.Exact (coordinate K n) (W - R i W))
    (word : List (Fin n)) :
    residueAt K n centers W = residueAt K n centers (word.foldr (fun i w => R i w) W) :=
  ExactMovingPole.residue_eq_of_defect _ _ (residueAt_coordinate K n centers)
    (ExactMovingPole.word_defect _ _ _ chain single word)

end
end GogMagog.RationalTowerResidue
