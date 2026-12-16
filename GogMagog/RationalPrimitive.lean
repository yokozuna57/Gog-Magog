import GogMagog.GlobalResidue
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.Tactic.FieldSimp

/-! A split-denominator rational differential is
exact after subtracting its simple-pole residues. This is the rational
primitive required in the new moving-pole certificate. -/
namespace GogMagog.RationalPrimitive
open Polynomial GogMagog.Residue
open scoped BigOperators
noncomputable section
variable {K : Type} [Field K]
local notation "L" => RatFunc K
local notation "Xr" => (RatFunc.X : L)

/-- Subtract precisely the simple-pole principal parts at the given centers. -/
def strip (S : Finset K) (f : L) : L :=
  f - ∑ a ∈ S, part a (atPoint a f) 1

theorem strip_add (S : Finset K) (f g : L) :
    strip S (f+g) = strip S f+strip S g := by
  simp only [strip, map_add, part, add_div, Finset.sum_add_distrib]
  ring

theorem strip_polynomial (S : Finset K) (p : Polynomial K) :
    strip S (algebraMap _ L p) = algebraMap _ L p := by
  simp [strip, polynomial, part]

theorem strip_part (S : Finset K) {a : K} (ha : a ∈ S) (c : K) (j : ℕ) :
    strip S (part a c j) = if j=1 then 0 else part a c j := by
  classical
  by_cases hj : j=1
  · subst j
    have eq : (∑ b ∈ S, part b (atPoint b (part a c 1)) 1) = part a c 1 := by
      rw [Finset.sum_eq_single a]
      · simp [part_same]
      · intro b hb hba
        rw [part_away hba]
        simp [part]
      · intro h; exact (h ha).elim
    simp [strip, eq]
  · have eq : (∑ b ∈ S, part b (atPoint b (part a c j)) 1) = 0 := by
      apply Finset.sum_eq_zero
      intro b hb
      rw [residue_part]
      simp [hj, part]
    simp [strip, eq, hj]

variable [CharZero K]
local instance : CharZero (RatFunc K) :=
  (RingHom.charZero_iff (RatFunc.C : K →+* RatFunc K).injective).1 inferInstance

variable (D : Derivation K (RatFunc K) (RatFunc K)) (hX : D RatFunc.X = 1)
variable (hC : ∀ c : K, D (RatFunc.C c) = 0)

include D hX hC
/-- Primitive for a polynomial, by integrating one monomial at a time. -/
theorem poly_primitive (p : Polynomial K) :
    ∃ u : L, D u = algebraMap _ L p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨u,hu⟩ := hp
    obtain ⟨v,hv⟩ := hq
    exact ⟨u+v, by simp [map_add,hu,hv]⟩
  | monomial n c =>
    let a : L := RatFunc.C c
    let d : L := (n+1 : ℕ)
    have hd : d ≠ 0 := by dsimp [d]; exact_mod_cast Nat.succ_ne_zero n
    refine ⟨(a/d)*Xr^(n+1), ?_⟩
    have da : D a = 0 := hC c
    have dd : D d = 0 := by simp [d]
    have coef : D (a/d) = 0 := by simp [D.leibniz_div,da,dd,smul_eq_mul]
    have xp : D (Xr^(n+1)) = d*Xr^n := by
      rw [D.leibniz_pow]
      simp [d,hX,nsmul_eq_mul,smul_eq_mul]
    rw [D.leibniz,coef,xp]
    simp only [smul_eq_mul,mul_zero,add_zero]
    rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, RatFunc.algebraMap_C,
      RatFunc.algebraMap_X]
    change (a/d)*(d*Xr^n) = a*Xr^n
    field_simp [hd]
    ring

/-- Primitive for a pole of order j+2, with no simple pole. -/
theorem high_primitive (a c : K) (j : ℕ) :
    ∃ u : L, D u = part a c (j+2) := by
  let t : L := Xr-RatFunc.C a
  let b : L := RatFunc.C c
  let d : L := (j+1 : ℕ)
  have hd : d ≠ 0 := by dsimp [d]; exact_mod_cast Nat.succ_ne_zero j
  have ht : D t = 1 := by simp [t,hX,hC]
  have db : D b = 0 := hC c
  have dd : D d = 0 := by simp [d]
  have cf : D (-b/d) = 0 := by simp [D.leibniz_div,db,dd,smul_eq_mul]
  refine ⟨(-b/d)*(t⁻¹)^(j+1), ?_⟩
  have H : D (t⁻¹) = -(t⁻¹)^2 := by
    rw [D.leibniz_inv, ht]; simp [smul_eq_mul]
  rw [D.leibniz,cf,D.leibniz_pow,H]
  simp only [smul_eq_mul,nsmul_eq_mul,mul_zero,add_zero]
  change (-b/d)*(d*((t⁻¹)^j* (-(t⁻¹)^2))) = b/t^(j+2)
  rw [div_eq_mul_inv b, ← inv_pow, pow_add]
  field_simp [hd]

/-- The stripped rational function is the derivative of a rational primitive. -/
def Integrable (S : Finset K) (f : L) : Prop := ∃ u : L, D u = strip S f

omit [CharZero K] hX hC in
private theorem integ_add (S : Finset K) {f g : L}
    (hf : Integrable D S f) (hg : Integrable D S g) : Integrable D S (f+g) := by
  obtain ⟨u,hu⟩ := hf
  obtain ⟨v,hv⟩ := hg
  exact ⟨u+v, by rw [map_add,hu,hv,strip_add]⟩

omit [CharZero K] hX hC in
private theorem integ_sum {ι : Type*} (S : Finset K) (s : Finset ι) (f : ι → L)
    (H : ∀ i ∈ s, Integrable D S (f i)) : Integrable D S (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0,by simp [strip,part]⟩
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact integ_add D S (H a (Finset.mem_insert_self _ _))
      (ih (fun i hi => H i (Finset.mem_insert_of_mem hi)))

private theorem integ_poly (S : Finset K) (p : Polynomial K) :
    Integrable D S (algebraMap _ L p) := by
  unfold Integrable
  rw [strip_polynomial]
  exact poly_primitive D hX hC p

private theorem integ_part (S : Finset K) {a : K} (ha : a ∈ S) (c : K) (j : ℕ) :
    Integrable D S (part a c j) := by
  unfold Integrable
  rw [strip_part S ha]
  cases j with
  | zero =>
    simp only [Nat.zero_ne_one, if_false]
    exact ⟨RatFunc.C c*Xr, by simp [D.leibniz,hX,hC,smul_eq_mul,part]⟩
  | succ j =>
    cases j with
    | zero => exact ⟨0,by simp⟩
    | succ j =>
      simp only [show j.succ.succ ≠ 1 by omega,if_false]
      exact high_primitive D hX hC a c j

private theorem integ_shifted (S : Finset K) {a : K} (ha : a ∈ S)
    (c : K) (i j : ℕ) :
    Integrable D S (RatFunc.C c*(Xr-RatFunc.C a)^i/(Xr-RatFunc.C a)^j) := by
  let t : L := Xr-RatFunc.C a
  have ht : t ≠ 0 := by
    have ne := (IsFractionRing.injective (Polynomial K) L).ne (Polynomial.X_sub_C_ne_zero a)
    simpa [t,map_sub] using ne
  change Integrable D S (RatFunc.C c*t^i/t^j)
  by_cases h : i ≤ j
  · have e : j = i+(j-i) := by omega
    rw [show RatFunc.C c*t^i/t^j = part a c (j-i) by
      change RatFunc.C c*t^i/t^j = RatFunc.C c/t^(j-i)
      conv_lhs => rw [e,pow_add]
      field_simp [ht]; ring]
    exact integ_part D hX hC S ha c _
  · have e : i=(i-j)+j := by omega
    rw [show RatFunc.C c*t^i/t^j =
        algebraMap _ L (Polynomial.C c*(Polynomial.X-Polynomial.C a)^(i-j)) by
      conv_lhs => rw [e,pow_add]
      simp [map_sub,t,←mul_assoc,ht]]
    exact integ_poly D hX hC S _

private theorem integ_one_center (S : Finset K) {a : K} (ha : a ∈ S) (j : ℕ)
    (p : Polynomial K) :
    Integrable D S (algebraMap _ L p/(Xr-RatFunc.C a)^j) := by
  have claim (q : Polynomial K) :
      Integrable D S (algebraMap _ L (q.comp (Polynomial.X-Polynomial.C a)) /
        (Xr-RatFunc.C a)^j) := by
    induction q using Polynomial.induction_on' with
    | add p q hp hq =>
      rw [Polynomial.add_comp,map_add,add_div]
      exact integ_add D S hp hq
    | monomial i c =>
      simpa [Polynomial.monomial_comp,map_sub] using integ_shifted D hX hC S ha c i j
  simpa [Polynomial.taylor_apply,Polynomial.comp_assoc,Polynomial.add_comp,
    Polynomial.X_comp,Polynomial.C_comp] using claim (Polynomial.taylor a p)

/-- Arbitrary split denominator, arbitrary multiplicities, characteristic zero.
There is no assumption about the numerator degree. -/
theorem strip_split_primitive (S : Finset K) (j : K → Nat) (p : Polynomial K) :
    Integrable D S (algebraMap _ L p / ∏ a ∈ S, (Xr-RatFunc.C a)^j a) := by
  classical
  let g (a : K) := (Polynomial.X-Polynomial.C a)^j a
  have monic (a : K) (_ : a ∈ S) : (g a).Monic := (Polynomial.monic_X_sub_C a).pow _
  have cop : Set.Pairwise (↑S : Set K) (fun a b => IsCoprime (g a) (g b)) := by
    intro a _ b _ hab
    exact (Polynomial.isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr hab).isUnit).pow
  obtain ⟨q,r,_,eq⟩ := div_eq_quo_add_sum_rem_div K L p monic cop
  simp only [g,map_pow,map_sub,RatFunc.algebraMap_X,RatFunc.algebraMap_C] at eq
  rw [eq]
  exact integ_add D S (integ_poly D hX hC S q)
    (integ_sum D S S _ (fun a ha => integ_one_center D hX hC S ha (j a) (r a)))

/-- If all finite residues vanish, the rational function itself has a rational
primitive. This is the exact input required by moving_identity. -/
theorem split_primitive (S : Finset K) (j : K → Nat) (p : Polynomial K)
    (f : L) (eq : f = algebraMap _ L p / ∏ a ∈ S, (Xr-RatFunc.C a)^j a)
    (zeroRes : ∀ a ∈ S, atPoint a f = 0) : ∃ u : L, D u = f := by
  obtain ⟨u,hu⟩ := strip_split_primitive D hX hC S j p
  change D u = strip S _ at hu
  rw [← eq] at hu
  refine ⟨u,?_⟩
  have hz : (∑ a ∈ S, part a (atPoint a f) 1) = 0 := by
    apply Finset.sum_eq_zero
    intro a ha
    simp [zeroRes a ha,part]
  simpa [strip,hz] using hu

end
end GogMagog.RationalPrimitive
