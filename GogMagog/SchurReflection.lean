import GogMagog.Schur
import GogMagog.ReflectionAlgebra
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Tactic.Tauto

namespace GogMagog.SchurReflection
open Finset
open GogMagog.Schur GogMagog.Reflection
variable {K : Type*} [Field K]

def alternate (A : Finset Nat) (f : Finset Nat → K) :=
  ∑ v ∈ A.powerset, (-1:K)^v.card * f v

def reflected (v : Finset Nat) (z : Nat → K) (i : Nat) : K :=
  if i ∈ v then bar (z i) else z i

private theorem split_masks (A B : Finset Nat) (sep : Disjoint A B)
    (f : Finset Nat → K) (g : Finset Nat → K) :
    alternate (A∪B) (fun m => f (m∩A)*g (m∩B)) = alternate A f * alternate B g := by
  unfold alternate
  rw [Finset.sum_mul_sum]
  rw [←Finset.sum_product']
  apply Finset.sum_bij' (fun m _ => (m∩A,m∩B)) (fun ab _ => ab.1 ∪ ab.2)
  · intro m hm
    simp [Finset.inter_subset_right]
  · rintro ⟨u,v⟩ hh
    simp only [Finset.mem_product,mem_powerset] at hh
    exact mem_powerset.mpr (union_subset_union hh.1 hh.2)
  · intro m hm
    ext i
    have hsub := mem_powerset.mp hm
    simp only [mem_union,mem_inter]
    constructor
    · tauto
    · intro h
      have := Finset.mem_union.mp (hsub h)
      tauto
  · rintro ⟨u,v⟩ hh
    obtain ⟨hu,hv⟩ := Finset.mem_product.mp hh
    have hu' := mem_powerset.mp hu
    have hv' := mem_powerset.mp hv
    apply Prod.ext
    · ext i
      simp only [mem_inter,mem_union]
      constructor
      · rintro ⟨h|h,ha⟩
        · exact h
        · exact (Finset.disjoint_left.mp sep ha (hv' h)).elim
      · intro h; exact ⟨Or.inl h,hu' h⟩
    · ext i
      simp only [mem_inter,mem_union]
      constructor
      · rintro ⟨h|h,hb⟩
        · exact (Finset.disjoint_left.mp sep (hu' h) hb).elim
        · exact h
      · intro h; exact ⟨Or.inr h,hv' h⟩
  · intro m hm
    have h : m = (m∩A)∪(m∩B) := by
      ext i
      have hsub := mem_powerset.mp hm
      simp only [mem_union,mem_inter]
      constructor
      · intro hi;have := Finset.mem_union.mp (hsub hi);tauto
      · tauto
    have cd : m.card = (m∩A).card + (m∩B).card := by
      nth_rw 1 [h]
      exact Finset.card_union_of_disjoint (sep.mono inter_subset_right inter_subset_right)
    dsimp
    rw [cd,pow_add]
    ring

def folded (A : Finset Nat) (e : Nat → Nat → K → K → K) (z : Nat → K) (i j : Nat) : K :=
  alternate (A∩{i,j}) (fun m => e i j (reflected m z i) (reflected m z j))

/-- Reflect any subset of the active labelled vertices of the recursive
Pfaffian, including the case of a fixed dummy border index. -/
theorem recursive_reflection (n : Nat) (t A : Finset Nat)
    (size : t.card = 2*n) (active : A ⊆ t) (e : Nat → Nat → K → K → K) (z : Nat → K) :
    alternate A (fun m => recursivePf (fun i j => e i j (reflected m z i) (reflected m z j)) n t) =
      recursivePf (folded A e z) n t := by
  induction n generalizing t A with
  | zero =>
    have ht : t = ∅ := card_eq_zero.mp (by omega)
    have ha : A = ∅ := by simpa [ht] using active
    simp [ha,alternate,recursivePf]
  | succ n ih =>
    have ht : t.Nonempty := card_pos.mp (by omega)
    let a := t.min' ht
    let u := t.erase a
    have ha : a ∈ t := min'_mem _ _
    have cu : u.card = 2*n+1 := by dsimp [u];rw [card_erase_of_mem ha];omega
    simp only [alternate,recursivePf,dif_pos ht]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j hj
    change ∑ m ∈ A.powerset, (-1:K)^m.card *
        (cofactorSign u j * e a j (reflected m z a) (reflected m z j) *
          recursivePf (fun i j => e i j (reflected m z i) (reflected m z j)) n (u.erase j)) =
        cofactorSign u j * folded A e z a j * recursivePf (folded A e z) n (u.erase j)
    set d := u.erase j
    let L := A∩{a,j}
    let R := A∩d
    have ch : d.card = 2*n := by dsimp [d];rw [card_erase_of_mem hj,cu];omega
    have hj' : j ≠ a := (mem_erase.mp hj).1
    have union_eq : L∪R = A := by
      ext v
      simp only [L,R,d,u,mem_union,mem_inter,mem_insert,mem_singleton,mem_erase]
      constructor
      · tauto
      · intro hv
        have := active hv
        tauto
    have sep : Disjoint L R := by
      apply Finset.disjoint_left.mpr
      intro i hl hr
      simp only [L,R,d,u,mem_inter,mem_insert,mem_singleton,mem_erase] at hl hr
      tauto
    let g (m : Finset Nat) := recursivePf (fun i j => e i j (reflected m z i) (reflected m z j)) n d
    let f (m : Finset Nat) := e a j (reflected m z a) (reflected m z j)
    have local_eq (m : Finset Nat) (hm : m ⊆ A) :
        f (m∩L) = f m ∧ g (m∩R) = g m := by
      have hl_mem (i : Nat) (hi : i=a ∨ i=j) : i ∈ m∩L ↔ i ∈ m := by
        simp [L,hi];tauto
      have hr_mem (i : Nat) (hi : i ∈ d) : i ∈ m∩R ↔ i ∈ m := by
        simp [R,hi];tauto
      constructor
      · simp [f,reflected,hl_mem a (Or.inl rfl),hl_mem j (Or.inr rfl)]
      · apply rec_congr
        intro i hi j hj _
        simp [reflected,hr_mem i hi,hr_mem j hj]
    have rest_eq : alternate R g = recursivePf (folded A e z) n d := by
      rw [show alternate R g = recursivePf (folded R e z) n d from
        ih d R ch inter_subset_right]
      apply rec_congr
      intro i hi j hj _
      have eq : R∩{i,j} = A∩{i,j} := by
        ext b
        simp only [R,mem_inter,mem_insert,mem_singleton]
        constructor
        · tauto
        · rintro ⟨ha,rfl|rfl⟩
          · exact ⟨⟨ha,hi⟩,Or.inl rfl⟩
          · exact ⟨⟨ha,hj⟩,Or.inr rfl⟩
      unfold folded; rw [eq]
    calc
      _ = cofactorSign u j * alternate A (fun m => f (m∩L)*g (m∩R)) := by
        unfold alternate
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro m hm
        change (-1:K)^m.card * (cofactorSign u j * f m * g m) = cofactorSign u j * ((-1:K)^m.card*(f (m∩L)*g (m∩R)))
        rw [(local_eq m (mem_powerset.mp hm)).1,(local_eq m (mem_powerset.mp hm)).2]
        dsimp [f,g]
        ring
      _ = _ := by
        nth_rw 1 [←union_eq]
        rw [split_masks L R sep f g,rest_eq]
        change _ = cofactorSign u j * alternate (A∩{a,j}) f * _
        exact (mul_assoc _ _ _).symm

/-- Extract a vertex factor from each vertex of the recursive Pfaffian. -/
theorem vertex_factors (n : Nat) (t : Finset Nat) (size : t.card = 2*n)
    (u : Nat → K) (e : Nat → Nat → K) :
    recursivePf (fun i j => u i*u j*e i j) n t =
      (∏ i ∈ t, u i)*recursivePf e n t := by
  induction n generalizing t with
  | zero =>
    have h : t=∅ := card_eq_zero.mp (by omega)
    simp [h,recursivePf]
  | succ n ih =>
    have ht : t.Nonempty := card_pos.mp (by omega)
    let a := t.min' ht
    let v := t.erase a
    have ha : a ∈ t := min'_mem _ _
    have cv : v.card = 2*n+1 := by dsimp [v];rw [card_erase_of_mem ha];omega
    simp only [recursivePf,dif_pos ht]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    change cofactorSign v j * (u a*u j*e a j) *
      recursivePf _ n (v.erase j) = (∏ i ∈ t,u i)*
      (cofactorSign v j*e a j*recursivePf e n (v.erase j))
    rw [ih _ (by rw [card_erase_of_mem hj];change v.card-1=2*n;omega)]
    have m := (mul_prod_erase t u ha).symm
    change (∏ i ∈ t, u i) = u a*(∏ i ∈ v, u i) at m
    rw [m,←mul_prod_erase v u hj]
    ring

/-- Reflect the actual product of Schur pair factors and arbitrary one-body
weights, with no Pfaffian on the input side. Hypotheses impose no relation
between the input and the asserted output: they only exclude collisions and
poles in the finitely many reflected configurations. -/
theorem weighted_product_reflection [CharZero K] (n : Nat) (t A : Finset Nat)
    (size : t.card = 2*n) (active : A ⊆ t) (z : Nat → K) (u : Nat → K → K)
    (distinct : ∀ m ⊆ A, Set.InjOn (reflected m z) t)
    (one : ∀ m ⊆ A, ∀ i ∈ t, 1-reflected m z i ≠ 0)
    (minus : ∀ m ⊆ A, ∀ a ∈ t, ∀ i ∈ t, a < i → 1+reflected m z i ≠ 0)
    (regular : ∀ m ⊆ A, ∀ i ∈ t, ∀ j ∈ t, i ≠ j →
      1-reflected m z i*reflected m z j ≠ 0) :
    alternate A (fun m => (∏ i ∈ t, u i (reflected m z i)) *
        pairsProduct t (fun i j => kernel (reflected m z i) (reflected m z j))) =
      recursivePf (folded A (fun i j x y => u i x*u j y*kernel x y) z) n t := by
  rw [←recursive_reflection n t A size active]
  apply Finset.sum_congr rfl
  intro m hm
  have sub := mem_powerset.mp hm
  dsimp only
  rw [←pf_kernel n t _ size (distinct m sub) (one m sub) (minus m sub) (regular m sub),
      vertex_factors n t size]

end GogMagog.SchurReflection
