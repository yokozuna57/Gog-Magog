import GogMagog.FoldComparison
import Mathlib.Algebra.Polynomial.Roots

/-! The remaining boundary mark has degree at most the width.  At
q = 1/(1-xᵢ) the unflipped half of the orbit vanishes identically. -/
namespace GogMagog.GogFold
open Finset Polynomial
noncomputable section
variable {K : Type*} [Field K] {n : ℕ}

def boundaryArm (x : Fin (n+1) → K) (e : Projection.Mask (n+1)) (i : Fin (n+1)) :=
  if e i then 1-x i else x i

private def unmarkedTerm (x : Fin (n+1) → K) :=
  (Matrix.of (fun i j : Fin (n+1) => OrbitRows.clearEntry n j.val (x i))).det *
  (∏ i, (x i)^(n+1)) * pair x Reflection.S

private theorem splitTerm (x : Fin (n+1) → K) (q : K) :
    term x q=unmarkedTerm x*∏ i, (1-q*(1-x i)) := by
  rw [term,unmarkedTerm,prod_mul_distrib];ring

def boundaryPolynomial (x : Fin (n+1) → K) : K[X] :=
  ∑ e : Projection.Mask (n+1),
    Polynomial.C ((∏ i,(if e i then (-1:K) else 1))*unmarkedTerm (boundaryArm x e)) *
    ∏ i, (1-X*Polynomial.C (1-boundaryArm x e i))

theorem eval_boundaryPolynomial (x : Fin (n+1) → K) (q : K) :
    (boundaryPolynomial x).eval q=reflectedSum x q := by
  simp only [boundaryPolynomial,eval_finset_sum,eval_mul,eval_C,eval_prod,eval_sub,eval_one,eval_X,
    reflectedSum,splitTerm,boundaryArm,mul_assoc]
  rfl

theorem degree_boundaryPolynomial (x : Fin (n+1) → K) :
    (boundaryPolynomial x).natDegree≤n+1 := by
  apply natDegree_sum_le_of_forall_le
  intro e _
  refine (natDegree_mul_le).trans ?_
  rw [natDegree_C,zero_add]
  apply (natDegree_prod_le _ _).trans
  calc
    _ ≤ ∑ _i : Fin (n+1), 1 := by
      apply sum_le_sum;intro i _
      exact natDegree_sub_le _ _ |>.trans (max_le (by simp) ((natDegree_mul_le).trans (by simp)))
    _ = _ := by simp

/-- Any k+1 distinct tests in the boundary parameter determine the full
terminal identity at these fixed spectral coordinates. -/
theorem boundary_interpolation (x : Fin (n+1) → K) (T : K)
    (u : Fin (n+2) → K) (hu : Function.Injective u)
    (test : ∀ i, reflectedSum x (u i)=T) (q : K) : reflectedSum x q=T := by
  let p:=boundaryPolynomial x-Polynomial.C T
  have eq : p=0 := by
    apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero p hu
    · intro i;simp [p,eval_boundaryPolynomial,test]
    · rw [Fintype.card_fin]
      exact ((natDegree_sub_le _ _).trans (max_le (degree_boundaryPolynomial x) (by simp))).trans_lt (by omega)
  have v:=congrArg (Polynomial.eval q) eq
  simpa only [p,eval_sub,eval_boundaryPolynomial,eval_C,eval_zero,sub_eq_zero] using v

/-- At a spectral pole of the boundary factor only half the masks contribute.
This is an identity of polynomials evaluated at a regular field element. -/
theorem boundary_freeze (x : Fin (n+1) → K) (j : Fin (n+1)) (hx : 1-x j ≠ 0) :
    reflectedSum x (1-x j)⁻¹ =
      ∑ e ∈ univ.filter (fun e : Projection.Mask (n+1) => e j = true),
        (∏ i,(if e i then (-1:K) else 1))*term (boundaryArm x e) (1-x j)⁻¹ := by
  change (∑ e : Projection.Mask (n+1), _ * term (boundaryArm x e) _) = _
  apply (sum_subset (filter_subset _ _) ?_).symm
  intro e _ outside
  have ej : e j=false := by simpa using outside
  have z : (∏ i, (1-(1-x j)⁻¹*(1-boundaryArm x e i)))=0 := by
    apply prod_eq_zero (mem_univ j)
    simp [boundaryArm,ej,inv_mul_cancel₀ hx]
  rw [splitTerm,z,mul_zero,mul_zero]

def frozenParameter (x : Fin (n+1) → K) (j : Fin (n+1)) (b : Bool) :=
  if b then (1-x j)⁻¹ else (x j)⁻¹

def frozenSum (x : Fin (n+1) → K) (j : Fin (n+1)) (b : Bool) :=
  ∑ e ∈ univ.filter (fun e : Projection.Mask (n+1) => e j=b),
    (∏ i,(if e i then (-1:K) else 1))*term (boundaryArm x e) (frozenParameter x j b)

theorem frozen_eq (x : Fin (n+1) → K) (j : Fin (n+1)) (b : Bool)
    (hx : x j ≠ 0) (hb : 1-x j ≠ 0) :
    reflectedSum x (frozenParameter x j b)=frozenSum x j b := by
  cases b with
  | true => exact boundary_freeze x j hb
  | false =>
    change (∑ e : Projection.Mask (n+1), _ * term (boundaryArm x e) ((x j)⁻¹)) = _
    apply (sum_subset (filter_subset _ _) ?_).symm
    intro e _ outside
    have ej : e j=true := by simpa using outside
    have z : (∏ i, (1-(x j)⁻¹*(1-boundaryArm x e i)))=0 := by
      apply prod_eq_zero (mem_univ j)
      simp [boundaryArm,ej,inv_mul_cancel₀ hx]
    rw [splitTerm,z,mul_zero,mul_zero]

open ConcreteWeight TowerReduction
/-- k frozen faces and one opposite face already recover (A8) at completely
independent marks. Each input is a half-orbit sum with no free boundary mark. -/
theorem terminal_of_frozen (n : ℕ)
    (faces : ∀ j, frozenSum (z (n+1)) j true=target (n+1))
    (extra : frozenSum (z (n+1)) 0 false=target (n+1)) :
    reflectedSum (z (n+1)) (Q (n+1))=target (n+1) := by
  let x:=z (n+1)
  let u : Fin (n+1) → Marked (n+1) := fun i => (1-x i)⁻¹
  have dv {i j : Fin (n+1)} (h : i≠j) : Reflection.v (x i)≠Reflection.v (x j) :=
    (IOTZProof.two_nodes i j h).1
  have inj : Function.Injective u := by
    intro i j eq
    have ex : (1-x i)=(1-x j) := inv_injective eq
    by_contra neq
    exact dv neq (congrArg Reflection.v (sub_right_inj.mp ex))
  have fresh : (x 0)⁻¹ ∉ Set.range u := by
    rintro ⟨i,hi⟩
    have ex : 1-x i=x 0 := inv_injective hi
    by_cases e : i=0
    · subst i
      apply MarkedRegularity.reflection_denominator (0 : Fin (n+1))
      change 1-2*x 0=0
      linear_combination ex
    · apply dv e
      calc
        Reflection.v (x i) = Reflection.v (1-x i) := (Reflection.v_bar _).symm
        _ = _ := congrArg Reflection.v ex
  apply boundary_interpolation x _ (Fin.cons ((x 0)⁻¹) u) (Fin.cons_injective_of_injective fresh inj)
  apply Fin.cases
  · exact (frozen_eq x 0 false (MarkedRegularity.branch_ne_zero _ false) (MarkedRegularity.branch_ne_zero _ true)).trans extra
  · intro j
    exact (frozen_eq x j true (MarkedRegularity.branch_ne_zero _ false) (MarkedRegularity.branch_ne_zero _ true)).trans (faces j)

end
end GogMagog.GogFold
