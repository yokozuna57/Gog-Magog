import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! The rational partial fraction identity underlying Schur's Pfaffian.
In the Cayley coordinates the pair weight is (y-x)/(y+x). -/
namespace GogMagog.Schur
open Polynomial Lagrange Finset
variable {K : Type*} [Field K]
variable {I : Type*} [DecidableEq I]
def edge (x y : K) := (y-x)/(y+x)
def coeff (t : Finset I) (y : I → K) (j : I) :=
  ∏ i ∈ t.erase j, (y i + y j)/(y i - y j)

omit [DecidableEq I] in
private theorem neg_product (t : Finset I) (e : Odd t.card) (f : I → K) :
    ∏ i ∈ t, (-f i) = -(∏ i ∈ t, f i) := by
  rw [Finset.prod_congr rfl (fun i (_ : i ∈ t) => (neg_one_mul (f i)).symm)]
  rw [Finset.prod_mul_distrib]
  simp [e.neg_one_pow]

private theorem partial_fraction (t : Finset I) (y : I → K)
    (odd : Odd t.card) (distinct : Set.InjOn y t) (x : K)
    (hx : ∀ j ∈ t, x+y j ≠ 0) :
    1 + (∏ i ∈ t, edge x (y i)) =
    ∑ j ∈ t, (2*y j/(x+y j))*coeff t y j := by
  let Q := nodal t (fun j => -y j)
  let P := nodal t y
  have monic : Q.leadingCoeff = P.leadingCoeff := (nodal_monic ..).trans (nodal_monic ..).symm
  have deg : (Q-P).degree < t.card := by
    have d : Q.degree = P.degree := by simp [Q,P]
    simpa only [Q,degree_nodal] using degree_sub_lt d (nodal_ne_zero) monic
  have hinj : Set.InjOn (fun j => -y j) t := fun i hi j hj h => distinct hi hj (neg_inj.mp h)
  have hnode (j) (hj : j ∈ t) : (Q-P).eval (-y j) = ∏ i ∈ t, (y i+y j) := by
    rw [eval_sub]
    have q0 : Q.eval (-y j) = 0 := eval_nodal_at_node (v := fun i => -y i) hj
    have p0 : P.eval (-y j) = -(∏ i ∈ t, (y i+y j)) := by
      rw [show P = nodal t y from rfl,eval_nodal,←neg_product t odd]
      apply prod_congr rfl
      intro i _
      ring
    rw [q0,p0];simp
  have ip := eq_interpolate_of_eval_eq (r := fun j => ∏ i ∈ t, (y i+y j)) hinj deg hnode
  have notNode (i) (hi : i ∈ t) : x ≠ -y i := by
    intro h
    exact hx i hi (by rw [h]; simp)
  have bary := eval_interpolate_not_at_node (fun j => ∏ i ∈ t, (y i+y j)) notNode
  rw [←ip,eval_sub] at bary
  have Qx : Q.eval x = ∏ i ∈ t, (x+y i) := by simp [Q,eval_nodal]
  have Px : P.eval x = -(∏ i ∈ t, (y i-x)) := by
    rw [show P = nodal t y from rfl,eval_nodal,←neg_product t odd]
    apply prod_congr rfl;intro i _;ring
  have hden : (∏ i ∈ t, (x+y i)) ≠ 0 := prod_ne_zero_iff.mpr hx
  rw [show nodal t (fun j => -y j) = Q from rfl,Qx,Px] at bary
  have one (j : I) (hj : j ∈ t) :
      nodalWeight t (fun j => -y j) j * (x- -y j)⁻¹ * (∏ i ∈ t, (y i+y j)) =
      (2*y j/(x+y j))*coeff t y j := by
    rw [←Finset.mul_prod_erase t (fun i => y i+y j) hj]
    unfold coeff nodalWeight
    simp_rw [neg_sub_neg,sub_neg_eq_add,div_eq_mul_inv]
    rw [Finset.prod_mul_distrib]
    ring
  rw [Finset.sum_congr rfl one] at bary
  unfold edge
  rw [Finset.prod_div_distrib]
  simp_rw [add_comm (y _) x]
  apply (mul_right_inj' hden).mp
  field_simp [hden] at *
  linear_combination bary

/-- The product has the same first-row expansion as the Schur Pfaffian. -/
theorem odd_product_expansion [CharZero K] (t : Finset I) (y : I → K)
    (odd : Odd t.card) (distinct : Set.InjOn y t) (nonzero : ∀ i ∈ t, y i ≠ 0)
    (x : K) (hx : ∀ i ∈ t, x+y i ≠ 0) :
    ∏ i ∈ t, edge x (y i) = ∑ j ∈ t, edge x (y j)*coeff t y j := by
  have at0 := partial_fraction t y odd distinct 0 (by simpa using nonzero)
  have ae (i) (hi : i ∈ t) : edge 0 (y i) = 1 := by simp [edge,nonzero i hi]
  rw [Finset.prod_congr rfl ae] at at0
  simp only [Finset.prod_const_one, zero_add, mul_div_assoc, one_add_one_eq_two] at at0
  have hh (j) (hj : j ∈ t) : 2*(y j/y j)*coeff t y j = 2*coeff t y j := by simp [nonzero j hj]
  rw [Finset.sum_congr rfl hh, ←Finset.mul_sum] at at0
  have norm : ∑ j ∈ t, coeff t y j = 1  := by
    apply (mul_right_inj' (two_ne_zero : (2:K)≠0)).mp
    simpa using at0.symm
  have atx := partial_fraction t y odd distinct x hx
  have iden (j) (hj : j ∈ t) : 2*y j/(x+y j) = 1 + edge x (y j) := by
    unfold edge
    rw [add_comm (y j) x]
    field_simp [hx j hj]
    ring
  simp_rw [Finset.sum_congr rfl (fun j hj => congrArg (· * coeff t y j) (iden j hj)),
    add_mul,one_mul,Finset.sum_add_distrib,norm] at atx
  exact add_left_cancel atx

def directed (e : Nat → Nat → K) (i j : Nat) : K := if i < j then e i j else 1

/-- Product over the increasing pairs of labels. -/
def pairsProduct (t : Finset Nat) (e : Nat → Nat → K) : K :=
  ∏ i ∈ t, ∏ j ∈ t, directed e i j

/-- Cofactor sign: a factor −1 for each preceding index of the partner. -/
def cofactorSign (t : Finset Nat) (j : Nat) : K :=
  ∏ i ∈ t.erase j, (if i < j then -1 else 1)

/-- The recursive Pfaffian of a skew kernel on a naturally ordered finite
set. At each step the least remaining label is paired with each partner. -/
noncomputable def recursivePf (e : Nat → Nat → K) : Nat → Finset Nat → K
  | 0, _ => 1
  | n+1, t => if h : t.Nonempty then
      let a := t.min' h
      let u := t.erase a
      ∑ j ∈ u, cofactorSign u j * e a j * recursivePf e n (u.erase j)
    else 0

theorem pairs_delete (t : Finset Nat) (e : Nat → Nat → K) (j : Nat) (hj : j ∈ t) :
    pairsProduct t e =
    (∏ i ∈ t.erase j, (directed e j i * directed e i j))*pairsProduct (t.erase j) e := by
  have row (i) : (∏ l ∈ t, directed e i l) =
      directed e i j * ∏ l ∈ t.erase j, directed e i l :=
    (mul_prod_erase _ _ hj).symm
  unfold pairsProduct
  rw [←mul_prod_erase t (fun i => ∏ l ∈ t, directed e i l) hj,row j]
  rw [Finset.prod_congr rfl (fun i (_ : i ∈ t.erase j) => row i)]
  rw [Finset.prod_mul_distrib,Finset.prod_mul_distrib]
  simp [directed,mul_assoc]

private theorem cofactor_cancel (t : Finset Nat) (y : Nat → K)
    (distinct : Set.InjOn y t)
    (regular : ∀ i ∈ t, ∀ j ∈ t, i ≠ j → y i+y j ≠ 0)
    (j : Nat) (hj : j ∈ t) :
    (pairsProduct t (fun a b => edge (y a) (y b))) * coeff t y j =
    cofactorSign t j * pairsProduct (t.erase j) (fun a b => edge (y a) (y b)) := by
  rw [pairs_delete t _ j hj, mul_right_comm]
  unfold coeff cofactorSign
  rw [←Finset.prod_mul_distrib]
  congr 1
  apply Finset.prod_congr rfl
  intro i hi
  obtain ⟨hne, hi'⟩ := Finset.mem_erase.mp hi
  have hd : y i-y j ≠ 0 := sub_ne_zero.mpr fun h => hne (distinct hi' hj h)
  have hr := regular i hi' j hj hne
  by_cases less : i < j
  · have nl : ¬j < i := by omega
    simp [directed,less,nl,edge,add_comm (y j) (y i)]
    field_simp [hd,hr]
  · have gt : j < i := by omega
    simp [directed,less,gt,edge,add_comm (y j) (y i)]
    field_simp [hd,hr]

/-- The full Schur product formula for the first-row recursive Pfaffian,
of every even order. -/
theorem pf_schur [CharZero K] (n : Nat) (t : Finset Nat) (y : Nat → K)
    (size : t.card = 2*n) (distinct : Set.InjOn y t) (nonzero : ∀ a ∈ t, ∀ i ∈ t, a < i → y i ≠ 0)
    (regular : ∀ i ∈ t, ∀ j ∈ t, i ≠ j → y i+y j ≠ 0) :
    recursivePf (fun a b => edge (y a) (y b)) n t =
      pairsProduct t (fun a b => edge (y a) (y b)) := by
  induction n generalizing t with
  | zero =>
    have h : t = ∅ := Finset.card_eq_zero.mp (by omega)
    simp [h,recursivePf,pairsProduct]
  | succ n ih =>
    have h : t.Nonempty := Finset.card_pos.mp (by omega)
    let a := t.min' h
    let u := t.erase a
    let e := fun i j => edge (y i) (y j)
    have ha : a ∈ t := Finset.min'_mem t h
    have hu : u.card = 2*n+1 := by dsimp [u]; rw [Finset.card_erase_of_mem ha]; omega
    have sub : u ⊆ t := Finset.erase_subset _ _
    have lower (i) (hi : i ∈ u) : a < i := by
      have hne := (Finset.mem_erase.mp hi).1
      have hl := Finset.min'_le t i (sub hi)
      change a ≤ i at hl
      omega
    have hp : pairsProduct t e = (∏ j ∈ u, e a j)*pairsProduct u e := by
      rw [pairs_delete t e a ha]
      congr 1
      apply Finset.prod_congr rfl
      intro i hi
      have l := lower i hi
      have g : ¬i < a := by omega
      simp [directed,l,g]
    have he := odd_product_expansion u y (by exact ⟨n,hu⟩) (distinct.mono sub)
      (fun i hi => nonzero a ha i (sub hi) (lower i hi)) (y a)
      (fun j hj => regular a ha j (sub hj) (by have := lower j hj; omega))
    change (if h : t.Nonempty then _ else 0) = pairsProduct t e
    rw [dif_pos h,hp]
    change (∑ j ∈ u, cofactorSign u j * e a j * recursivePf e n (u.erase j)) =
      (∏ j ∈ u, e a j)*pairsProduct u e
    rw [show (∏ j ∈ u, e a j) = ∑ j ∈ u, e a j*coeff u y j from he,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j hj
    have sub' : u.erase j ⊆ t := fun _ hi => sub (Finset.mem_of_mem_erase hi)
    have ih' := ih (u.erase j) (by rw [Finset.card_erase_of_mem hj,hu];omega)
      (distinct.mono sub') (fun a ha i hi => nonzero a (sub' ha) i (sub' hi))
      (fun i hi j hj => regular i (sub' hi) j (sub' hj))
    have cc := cofactor_cancel u y (distinct.mono sub)
      (fun i hi j hj => regular i (sub hi) j (sub hj)) j hj
    change pairsProduct u e * coeff u y j = cofactorSign u j * pairsProduct (u.erase j) e at cc
    change recursivePf e n (u.erase j) = pairsProduct (u.erase j) e at ih'
    rw [ih']
    calc
      _ = e a j*(cofactorSign u j * pairsProduct (u.erase j) e) := by ring
      _ = _ := by rw [←cc]; ring

theorem rec_congr (n : Nat) (t : Finset Nat) {e f : Nat → Nat → K}
    (eq : ∀ i ∈ t, ∀ j ∈ t, i < j → e i j = f i j) :
    recursivePf e n t = recursivePf f n t := by
  induction n generalizing t with
  | zero => rfl
  | succ n ih =>
    by_cases h : t.Nonempty
    · simp only [recursivePf,dif_pos h]
      apply Finset.sum_congr rfl
      intro j hj
      have ha := Finset.min'_mem t h
      obtain ⟨hn,hjt⟩ := Finset.mem_erase.mp hj
      have hl := Finset.min'_le t j hjt
      have sub : ((t.erase (t.min' h)).erase j) ⊆ t := by
        intro i hi; exact Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hi)
      rw [eq _ ha j hjt (by omega), ih _ (fun a ha b hb => eq a (sub ha) b (sub hb))]
    · simp [recursivePf,h]

theorem pairs_congr (t : Finset Nat) {e f : Nat → Nat → K}
    (eq : ∀ i ∈ t, ∀ j ∈ t, i < j → e i j = f i j) :
    pairsProduct t e = pairsProduct t f := by
  apply Finset.prod_congr rfl
  intro i hi
  apply Finset.prod_congr rfl
  intro j hj
  by_cases h : i < j
  · simp [directed,h,eq i hi j hj h]
  · simp [directed,h]

def cayley (x : K) : K := (1+x)/(1-x)
def kernel (x y : K) : K := (y-x)/(1-x*y)

private theorem transformed_sum (x y : K) (hx : 1-x ≠ 0) (hy : 1-y ≠ 0) :
    cayley y + cayley x = 2*(1-x*y)/((1-x)*(1-y)) := by
  unfold cayley
  field_simp [hx,hy]
  ring

private theorem transformed_difference (x y : K) (hx : 1-x ≠ 0) (hy : 1-y ≠ 0) :
    cayley y - cayley x = 2*(y-x)/((1-x)*(1-y)) := by
  unfold cayley
  field_simp [hx,hy]
  ring

private theorem transformed_edge [CharZero K] (x y : K)
    (hx : 1-x ≠ 0) (hy : 1-y ≠ 0) (h : 1-x*y ≠ 0) :
    edge (cayley x) (cayley y) = kernel x y := by
  unfold edge kernel
  rw [transformed_sum x y hx hy,transformed_difference x y hx hy]
  field_simp [hx,hy,h]
  ring

/-- Schur's Pfaffian in the exact rational coordinates (y-x)/(1-xy).
Only the *least* participating label can have value -1: this allows the
standard odd-rank border, whose row of pair weights is identically 1. -/
theorem pf_kernel [CharZero K] (n : Nat) (t : Finset Nat) (z : Nat → K)
    (size : t.card = 2*n) (distinct : Set.InjOn z t)
    (h₁ : ∀ i ∈ t, 1-z i ≠ 0)
    (hm : ∀ a ∈ t, ∀ i ∈ t, a < i → 1+z i ≠ 0)
    (regular : ∀ i ∈ t, ∀ j ∈ t, i ≠ j → 1-z i*z j ≠ 0) :
    recursivePf (fun a b => kernel (z a) (z b)) n t =
      pairsProduct t (fun a b => kernel (z a) (z b)) := by
  have eq (i) (hi : i ∈ t) (j) (hj : j ∈ t) (lt : i < j) :=
    transformed_edge (z i) (z j) (h₁ i hi) (h₁ j hj) (regular i hi j hj lt.ne)
  rw [←rec_congr n t eq, ←pairs_congr t eq]
  apply pf_schur n t (fun i => cayley (z i)) size
  · intro i hi j hj h
    apply distinct hi hj
    change cayley (z i) = cayley (z j) at h
    have hz : cayley (z j)-cayley (z i) = 0 := by rw [h,sub_self]
    rw [transformed_difference _ _ (h₁ _ hi) (h₁ _ hj)] at hz
    rcases div_eq_zero_iff.mp hz with nh|dh
    · exact (sub_eq_zero.mp ((mul_eq_zero.mp nh).resolve_left two_ne_zero)).symm
    · exact ((mul_ne_zero (h₁ i hi) (h₁ j hj)) dh).elim
  · intro a ha i hi lt
    exact div_ne_zero (hm a ha i hi lt) (h₁ i hi)
  · intro i hi j hj h
    rw [transformed_sum (z j) (z i) (h₁ j hj) (h₁ i hi)]
    exact div_ne_zero (mul_ne_zero two_ne_zero (regular j hj i hi h.symm))
      (mul_ne_zero (h₁ j hj) (h₁ i hi))

/-- A value -1 in the first slot is a unit Pfaffian border. -/
theorem first_border (y : K) (h : 1+y ≠ 0) : kernel (-1) y = 1 := by
  simp [kernel, add_comm y 1,h]

end GogMagog.Schur
