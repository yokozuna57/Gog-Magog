import GogMagog.RationalTowerResidue

/-! The involutions Xᵢ ↦ 1-Xᵢ and their chain rule on the actual rational tower. -/
namespace GogMagog.TowerReflection
open RationalTowerResidue
open scoped nonZeroDivisors
noncomputable section
variable {F G : Type*} [Field F] [Field G]

private def extend (h : Polynomial F →+* RatFunc G) (inj : Function.Injective h) :
    RatFunc F →+* RatFunc G :=
  RatFunc.liftRingHom h (fun _ hp => mem_nonZeroDivisors_iff_ne_zero.mpr fun e =>
    nonZeroDivisors.ne_zero hp (inj (e.trans (map_zero h).symm)))

private theorem extend_poly (h : Polynomial F →+* RatFunc G) (inj : Function.Injective h)
    (p : Polynomial F) : extend h inj (algebraMap _ _ p) = h p := by
  have e := RatFunc.liftRingHom_apply_div h (fun _ hp => mem_nonZeroDivisors_iff_ne_zero.mpr
    fun z => nonZeroDivisors.ne_zero hp (inj (z.trans (map_zero h).symm))) p 1
  simpa [extend] using e

private def polyFlip : Polynomial F →+* Polynomial F := Polynomial.compRingHom (1-Polynomial.X)

private theorem polyFlip_inj : Function.Injective (polyFlip (F := F)) := by
  have twice (p : Polynomial F) : polyFlip (polyFlip p) = p := by
    simp only [polyFlip, Polynomial.coe_compRingHom_apply, Polynomial.comp_assoc,
      Polynomial.sub_comp, Polynomial.one_comp, Polynomial.X_comp, sub_sub_cancel, Polynomial.comp_X]
  exact Function.LeftInverse.injective twice

/-- Flip the outer variable and keep its coefficient field fixed. -/
def outer (F : Type*) [Field F] : RatFunc F →+* RatFunc F :=
  extend ((algebraMap _ _).comp polyFlip)
    ((RatFunc.algebraMap_injective F).comp polyFlip_inj)

private theorem outer_C (c : F) : outer F (RatFunc.C c) = RatFunc.C c := by
  rw [← RatFunc.algebraMap_C, outer, extend_poly]
  simp [polyFlip, Polynomial.coe_compRingHom_apply]

private theorem outer_X : outer F RatFunc.X = 1 - RatFunc.X := by
  rw [← RatFunc.algebraMap_X, outer, extend_poly]
  simp [polyFlip, Polynomial.coe_compRingHom_apply]

/-- Extend a coefficient-field map to rational functions fixing the new variable. -/
def lift (h : F →+* G) : RatFunc F →+* RatFunc G :=
  extend ((algebraMap _ _).comp (Polynomial.mapRingHom h))
    ((RatFunc.algebraMap_injective G).comp (Polynomial.map_injective h h.injective))

theorem lift_C (h : F →+* G) (c : F) : lift h (RatFunc.C c) = RatFunc.C (h c) := by
  rw [← RatFunc.algebraMap_C, lift, extend_poly]
  simp

theorem lift_X (h : F →+* G) : lift h RatFunc.X = RatFunc.X := by
  rw [← RatFunc.algebraMap_X, lift, extend_poly]
  simp

variable (K : Type u) [Field K]

/-- Reflection of one rational coordinate, indexed from the outermost variable. -/
def reflect : (n : ℕ) → Fin n → (tower K n).carrier →+* (tower K n).carrier
  | 0, i => Fin.elim0 i
  | n+1, i => Fin.cases (outer _) (fun j => lift (reflect n j)) i

theorem reflect_ground : ∀ (n : ℕ) (i : Fin n) (a : K),
    reflect K n i (ground K n a) = ground K n a := by
  intro n
  induction n with
  | zero => intro i; exact Fin.elim0 i
  | succ n ih =>
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · intro a; exact outer_C _
    · intro a
      change lift _ (RatFunc.C _) = RatFunc.C _
      rw [lift_C, ih]

theorem reflect_variable : ∀ (n : ℕ) (i j : Fin n), reflect K n i (variableAt K n j) =
    if i=j then 1-variableAt K n j else variableAt K n j := by
  intro n
  induction n with
  | zero => intro i; exact Fin.elim0 i
  | succ n ih =>
    intro i j
    refine Fin.cases ?_ (fun i' => ?_) i
    · refine Fin.cases ?_ (fun j' => ?_) j
      · simpa only [if_true] using (outer_X (F := (tower K n).carrier))
      · rw [if_neg (Fin.succ_ne_zero _).symm]
        exact outer_C _
    · refine Fin.cases ?_ (fun j' => ?_) j
      · rw [if_neg (Fin.succ_ne_zero _)]
        exact lift_X _
      · change lift _ (RatFunc.C _) = if _ then 1-RatFunc.C _ else RatFunc.C _
        simp only [lift_C, ih, Fin.succ_inj]
        split <;> simp

/-- Ring operations and inversion generate the whole tower from K and Xᵢ. -/
theorem generators (n : ℕ) (P : (tower K n).carrier → Prop)
    (hc : ∀ a, P (ground K n a)) (hx : ∀ i, P (variableAt K n i))
    (ha : ∀ f g, P f → P g → P (f+g)) (hm : ∀ f g, P f → P g → P (f*g))
    (hi : ∀ f, P f → P f⁻¹) : ∀ f, P f := by
  induction n with
  | zero => exact hc
  | succ n ih =>
    have const (c : (tower K n).carrier) : P (RatFunc.C c) := by
      apply ih (fun c => P (RatFunc.C c)) hc (fun i => hx i.succ) ?_ ?_ ?_ c
      · intro f g hf hg; rw [map_add]; exact ha _ _ hf hg
      · intro f g hf hg; rw [map_mul]; exact hm _ _ hf hg
      · intro f hf; rw [map_inv₀]; exact hi _ hf
    have poly (p : Polynomial (tower K n).carrier) :
        P (algebraMap _ (RatFunc _) p) := by
      induction p using Polynomial.induction_on with
      | C c => exact const c
      | add p q hp hq => rw [map_add]; exact ha _ _ hp hq
      | monomial n c h =>
        rw [pow_succ, ← mul_assoc, map_mul, RatFunc.algebraMap_X]
        exact hm _ _ h (hx 0)
    intro f
    induction f using RatFunc.induction_on with
    | f p q _ => rw [div_eq_mul_inv]; exact hm _ _ (poly p) (hi _ (poly q))

/-- The affine coordinate chain rule, for every rational input. -/
theorem chain (n : ℕ) (i j : Fin n) (f : (tower K n).carrier) :
    reflect K n i (coordinate K n j f) =
      coordinate K n j (if j=i then -reflect K n i f else reflect K n i f) := by
  let R := reflect K n i
  let d := coordinate K n j
  let e := if j=i then -d else d
  have deriv (v : (tower K n).carrier) : e v = d (if j=i then -v else v) := by
    by_cases h : j=i <;> simp [e,h]
  change R (d f) = d (if j=i then -R f else R f)
  rw [← deriv]
  apply generators K n (fun u => R (d u) = e (R u)) ?_ ?_ ?_ ?_ ?_ f
  · intro a
    by_cases h : j=i <;> simp [R, d, e, h, reflect_ground, coordinate_ground]
  · intro k
    change reflect K n i (coordinate K n j (variableAt K n k)) = e (reflect K n i (variableAt K n k))
    rw [coordinate_variable, reflect_variable]
    by_cases h : j=i <;> by_cases h' : i=k <;> by_cases h'' : j=k <;>
      simp_all [e,d,coordinate_variable]
  · intro u v hu hv; simp only [map_add, hu, hv]
  · intro u v hu hv; simp only [d.leibniz, e.leibniz, smul_eq_mul, map_add, map_mul, hu, hv]
  · intro u hu
    simp only [d.leibniz_inv, e.leibniz_inv, smul_eq_mul, map_mul, map_neg, map_pow, map_inv₀, hu]

/-- For the actual coordinate reflections and iterated rational residue,
exactness of the integrand's individual defects implies orbit invariance. -/
theorem residue_word (n : ℕ) (centers : Fin n → K) (W : (tower K n).carrier)
    (single : ∀ i, ExactMovingPole.Exact (coordinate K n) (W - reflect K n i W))
    (word : List (Fin n)) :
    residueAt K n centers W =
      residueAt K n centers (word.foldr (fun i w => reflect K n i w) W) :=
  residueAt_word K n centers _ _ (chain K n) single word

end
end GogMagog.TowerReflection
