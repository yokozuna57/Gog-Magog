import GogMagog.MagogPolynomial

/-! Compare the enumerators by summing signed, fixed-order iterated
residues over the choices of centers 0 and 1. -/
namespace GogMagog.CenterComparison
open Finset RationalTowerResidue RationalResidueDerivative ParameterCoefficient
  TowerReduction ConcreteWeight ConcreteKernels Projection
noncomputable section
variable {F : Type*} [Field F]

private def changeSign (f : LaurentSeries F) : LaurentSeries F where
  coeff j := (-1:F)^j * f.coeff j
  isPWO_support' := f.isPWO_support.mono (fun j hj => by
    have h : (-1:F)^j*f.coeff j≠0 := hj
    exact right_ne_zero_of_mul h)

private theorem sign_support (f : LaurentSeries F) : (changeSign f).support = f.support := by
  ext j
  change ((-1:F)^j * f.coeff j ≠ 0) ↔ _
  exact ⟨right_ne_zero_of_mul, fun h => mul_ne_zero (zpow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) h⟩

private theorem sign_single (j : ℤ) (a : F) :
    changeSign (HahnSeries.single j a) = HahnSeries.single j ((-1:F)^j*a) := by
  ext k
  by_cases e : k=j <;> simp [changeSign,HahnSeries.coeff_single,e]

private def signHom : LaurentSeries F →+* LaurentSeries F where
  toFun := changeSign
  map_zero' := by ext j; simp [changeSign]
  map_one' := by
    change changeSign (HahnSeries.single 0 (1:F)) = _
    rw [sign_single,zpow_zero,one_mul]
    rfl
  map_add' f g := by ext j; simp [changeSign,HahnSeries.coeff_add,mul_add]
  map_mul' f g := by
    ext k
    change (-1:F)^k * (f*g).coeff k = _
    rw [HahnSeries.coeff_mul,HahnSeries.coeff_mul,mul_sum]
    have eq : addAntidiagonal (changeSign f).isPWO_support (changeSign g).isPWO_support k =
        addAntidiagonal f.isPWO_support g.isPWO_support k := by
      ext p; simp only [mem_addAntidiagonal,sign_support]
    rw [eq]
    apply sum_congr rfl
    intro ij hij
    have add := (mem_addAntidiagonal.mp hij).2.2
    rw [←add,zpow_add₀ (neg_ne_zero.mpr one_ne_zero)]
    change _ = (_*_)*(_*_)
    ring

open private expand_constant expand_variable from GogMagog.ParameterCoefficient
open private outer_X outer_C from GogMagog.TowerReflection

/-- A single rational reflection interchanges finite centers and supplies
a minus sign on the residue. -/
theorem reflect_residue (a : F) (f : RatFunc F) :
    Residue.atPoint a (TowerReflection.outer F f) = -Residue.atPoint (1-a) f := by
  have cc (c : F) : expand a (TowerReflection.outer F (RatFunc.C c)) =
      signHom (expand (1-a) (RatFunc.C c)) := by
    rw [outer_C,expand_constant,expand_constant]
    change _ = changeSign _
    simp [sign_single]
  have xx : expand a (TowerReflection.outer F RatFunc.X) = signHom (expand (1-a) RatFunc.X) := by
    rw [outer_X,map_sub,map_one,expand_variable,expand_variable,map_add]
    change _ = changeSign (HahnSeries.single 1 1)+changeSign (HahnSeries.single 0 (1-a))
    rw [sign_single,sign_single,zpow_one,zpow_zero,mul_one,one_mul]
    ext k
    by_cases e : k=0 <;> by_cases e' : k=1 <;>
      simp [HahnSeries.coeff_sub,HahnSeries.coeff_one,HahnSeries.coeff_add,HahnSeries.coeff_single,e,e']
  have poly (p : Polynomial F) : expand a (TowerReflection.outer F (algebraMap _ _ p)) =
      signHom (expand (1-a) (algebraMap _ _ p)) := by
    induction p using Polynomial.induction_on with
    | C c => exact cc c
    | add p q hp hq => simp only [map_add,hp,hq]
    | monomial n c _ => simp only [map_mul,map_pow,RatFunc.algebraMap_C,RatFunc.algebraMap_X,cc,xx]
  have eq : expand a (TowerReflection.outer F f) = signHom (expand (1-a) f) := by
    induction f using RatFunc.induction_on with
    | f p q _ => simp only [map_div₀,poly]
  change (expand a (TowerReflection.outer F f)).coeff (-1) = -(expand (1-a) f).coeff (-1)
  rw [eq]
  change (-1:F)^(-1:ℤ)*_=_
  simp

private def toggle {k : ℕ} (c : Fin k → F) (i : Fin k) (j : Fin k) :=
  if j=i then 1-c j else c j

/-- Changing one coordinate is valid at arbitrary finite center tuples,
before imposing any orbit or averaging assumption. -/
theorem residue_generator (k : ℕ) (c : Fin k → F) (i : Fin k) (f : (tower F k).carrier) :
    residueAt F k c (TowerReflection.reflect F k i f) = -residueAt F k (toggle c i) f := by
  induction k with
  | zero => exact Fin.elim0 i
  | succ k ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · change residueAt F k (fun l => c l.succ) (Residue.atPoint (ground F k (c 0))
          (TowerReflection.outer _ f)) =
        -residueAt F k (fun l => toggle c 0 l.succ) (Residue.atPoint (ground F k (toggle c 0 0)) f)
      simp only [toggle,Fin.succ_ne_zero,if_false,if_true,map_sub,map_one,reflect_residue,map_neg]
    · change residueAt F k (fun l => c l.succ) (atCoeff (ground F k (c 0)) (-1)
          (TowerReflection.lift (TowerReflection.reflect F k j) f)) =
        -residueAt F k (fun l => toggle c j.succ l.succ) (atCoeff (ground F k (toggle c j.succ 0)) (-1) f)
      have e := atCoeff_lift (TowerReflection.reflect F k j) (ground F k (c 0)) (-1) f
      rw [TowerReflection.reflect_ground] at e
      rw [e,ih]
      simp [toggle,Ne.symm (Fin.succ_ne_zero j)]
      rfl

private theorem residue_word (k : ℕ) (l : List (Fin k)) (hl : l.Nodup)
    (c : Fin k → F) (f : (tower F k).carrier) :
    residueAt F k c (l.foldr (fun i x => TowerReflection.reflect F k i x) f) =
    (-1:F)^l.length * residueAt F k (fun j => if j∈l then 1-c j else c j) f := by
  induction l generalizing c with
  | nil => simp
  | cons i l ih =>
    obtain ⟨hn,ht⟩ := List.nodup_cons.mp hl
    rw [List.foldr_cons,residue_generator,ih ht]
    have centers : (fun j => if j∈l then 1-toggle c i j else toggle c i j) =
        (fun j => if j∈i::l then 1-c j else c j) := by
      funext j
      by_cases hi : j=i
      · subst j; simp [toggle,hn]
      · simp [toggle,hi]
    rw [centers,List.length_cons,pow_succ]
    ring

open private project_word indices anti_mask from GogMagog.TowerReduction
open private degree_marked_row from GogMagog.MagogPolynomial

/-- The center tuple selected by a reflection mask. -/
def center {k : ℕ} (ε : Mask k) (j : Fin k) : ℚ := if ε j then 1 else 0

/-- The oriented mixed-center residue of the very same marked input.
Each coordinate changed from zero to one contributes a minus sign. -/
def signedCenter (k a b : ℕ) (W : Marked k) (ε : Mask k) : ℚ :=
  (-1:ℚ)^((univ.filter (fun i => ε i=true)).card) *
    residueAt ℚ k (center ε) (extract k a b W)

/-- Unconditional change of coordinates for the actual reflection action
on the marked rational function. -/
theorem mask_residue (k a b : ℕ) (W : Marked k) (ε : Mask k) :
    moment k a b (maskAction k ε W) = signedCenter k a b W ε := by
  unfold moment maskAction signedCenter
  rw [AddMonoidHom.comp_apply,project_word (extract k a b) (extract_reflect k a b),
    residue_word _ _ (by unfold indices; apply Finset.sort_nodup)]
  simp [indices,center]
  rfl

/-- The exact signed sum of the 0/1 center residues equals the unreflected
residue of the product with the alternating kernel. -/
theorem signed_sum (m w h a b : ℕ) (side : Side) :
    (∑ ε : Mask (w+1), signedCenter (w+1) a b (weight m w h * kernel side (w+1)) ε) =
      moment (w+1) a b (weight m w h * alternant (maskAction (w+1)) (kernel side (w+1))) := by
  rw [alternant,mul_sum,map_sum]
  apply sum_congr rfl
  intro ε _
  rw [←mask_residue,map_mul,anti_mask _ (reflect_weight m w h)]
  cases e : oddMask ε <;> simp [signed,e]

private theorem marked_large (side : Side) (m w h a b : ℕ) (ha : w+h+1<a) :
    markedCoeff side m w h a b = 0 := by
  apply Polynomial.coeff_eq_zero_of_natDegree_lt
  rw [Polynomial.natDegree_taylor]
  exact (degree_marked_row side m w h b).trans_lt ha

/-- A sufficient comparison principle using only the *difference* of the
two signed center averages. Both indices lie in the required finite ranges. -/
theorem conjecture_of_center_gap
    (gog : ∀ m w h a b, 0<w → a≤w+h+1 → b≤h →
      moment (w+1) a b (weight m w h * kernel .gog (w+1)) =
        residueScale w * (markedCoeff .gog m w h a b : ℚ))
    (centers : ∀ m w h a b, 0<w → a≤w+h+1 → b≤h →
      let G := weight m w h * kernel .gog (w+1)
      let M := weight m w h * kernel .magog (w+1)
      (2:ℚ)^(w+1) * (moment (w+1) a b G - moment (w+1) a b M) =
        ∑ ε : Mask (w+1), (signedCenter (w+1) a b G ε - signedCenter (w+1) a b M ε))
    (folded : ∀ w, 0<w → alternant (maskAction (w+1)) (kernel .gog (w+1)) =
      alternant (maskAction (w+1)) (kernel .magog (w+1))) : KrattenthalerConjecture := by
  apply conjecture_iff_marked_coefficients.mpr
  intro m w h a b hb
  by_cases hw : w=0
  · subst w; simp only [markedCoeff,width_one]
  by_cases ha : a≤w+h+1
  swap
  · rw [marked_large _ _ _ _ _ _ (by omega),marked_large _ _ _ _ _ _ (by omega)]
  have pw : 0<w := Nat.pos_of_ne_zero hw
  have e := centers m w h a b pw ha hb
  dsimp only at e
  rw [sum_sub_distrib,signed_sum,signed_sum,folded w pw,sub_self] at e
  have eq := sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_left (by positivity))
  rw [gog m w h a b pw ha hb,magog_residue_formula m w h a b pw] at eq
  have nz : residueScale w≠0 := by
    unfold residueScale
    exact mul_ne_zero (pow_ne_zero _ (by decide)) (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
  exact_mod_cast mul_left_cancel₀ nz eq

/-- It suffices separately on each side that the signed center sum equals
2^k times its zero-center residue. No orbit equality is required here. -/
theorem conjecture_of_center_averages
    (gog : ∀ m w h a b, 0<w → a≤w+h+1 → b≤h →
      moment (w+1) a b (weight m w h * kernel .gog (w+1)) =
        residueScale w * (markedCoeff .gog m w h a b : ℚ))
    (centers : ∀ side m w h a b, 0<w → a≤w+h+1 → b≤h →
      let U := weight m w h * kernel side (w+1)
      (∑ ε : Mask (w+1), signedCenter (w+1) a b U ε) = (2:ℚ)^(w+1)*moment (w+1) a b U)
    (folded : ∀ w, 0<w → alternant (maskAction (w+1)) (kernel .gog (w+1)) =
      alternant (maskAction (w+1)) (kernel .magog (w+1))) : KrattenthalerConjecture := by
  apply conjecture_of_center_gap gog _ folded
  intro m w h a b hw ha hb
  dsimp only
  rw [sum_sub_distrib,centers .gog m w h a b hw ha hb,centers .magog m w h a b hw ha hb,mul_sub]

/-- Signed equality at every center is a sufficient scalar replacement for
exactness of rational reflection defects. -/
theorem conjecture_of_centers
    (gog : ∀ m w h a b, 0<w → a≤w+h+1 → b≤h →
      moment (w+1) a b (weight m w h * kernel .gog (w+1)) =
        residueScale w * (markedCoeff .gog m w h a b : ℚ))
    (centers : ∀ side m w h a b, 0<w → a≤w+h+1 → b≤h → ∀ ε : Mask (w+1),
      let U := weight m w h * kernel side (w+1)
      signedCenter (w+1) a b U ε = moment (w+1) a b U)
    (folded : ∀ w, 0<w → alternant (maskAction (w+1)) (kernel .gog (w+1)) =
      alternant (maskAction (w+1)) (kernel .magog (w+1))) : KrattenthalerConjecture := by
  apply conjecture_of_center_averages gog _ folded
  intro side m w h a b hw ha hb
  dsimp only
  simp_rw [centers side m w h a b hw ha hb]
  simp [Mask,Fintype.card_pi_const]

end
end GogMagog.CenterComparison
