import GogMagog.SchurReflection
import GogMagog.MatchingSum

open Finset GogMagog.Reflection GogMagog.SchurReflection GogMagog.MatchingSum
namespace GogMagog.MagogKernel
open GogMagog.Schur
variable {K : Type*} [Field K]
private theorem sum_single_mask (v : Nat) (f : Finset Nat → K) :
    ∑ m ∈ ({v} : Finset Nat).powerset, f m = f ∅ + f {v} := by
  change ∑ m ∈ (insert v (∅ : Finset Nat)).powerset, f m = _
  rw [sum_powerset_insert (by simp : v ∉ (∅ : Finset Nat))]
  simp

private theorem both_active (A : Finset Nat) (u v : Nat) (hu : u ∈ A) (hv : v ∈ A) (hne : u ≠ v)
    (e : Nat → Nat → K → K → K) (z : Nat → K) :
 folded A e z u v = edgeAlt (e u v) (z u) (z v) := by
 have eq : A∩{u,v} = {u,v} := inter_eq_right.mpr (by intro x hx; simp only [mem_insert,mem_singleton] at hx; rcases hx with rfl|rfl; exact hu; exact hv)
 simp [folded, alternate,eq, Finset.sum_powerset_insert, sum_single_mask, hne,Ne.symm hne,
      GogMagog.SchurReflection.reflected,edgeAlt]
 ring
private theorem right_active (A : Finset Nat) (u v : Nat) (hu : u ∉ A) (hv : v ∈ A) (hne : u ≠ v)
    (e : Nat → Nat → K → K → K) (z : Nat → K) :
 folded A e z u v = e u v (z u) (z v) - e u v (z u) (bar (z v)) := by
 have eq : A∩{u,v} = {v} := by ext l;by_cases h:l=u <;> simp_all
 simp [folded, alternate,eq, Finset.sum_powerset_insert, sum_single_mask, hne,Ne.symm hne,
      GogMagog.SchurReflection.reflected]
 ring

private def aug (p x : K) := invariantWeight p x*(x-p*v x)
private def factor (p x : K) := (2*x-1)*invariantWeight p x

private theorem one_vertex (p x : K) : aug p x - aug p (bar x) = factor p x := by
  unfold aug factor invariantWeight
  rw [v_bar]
  unfold bar
  ring

private theorem two_vertices (p x y : K) (h : V (v x) (v y) ≠ 0) :
    edgeAlt (fun a b => aug p a * aug p b * kernel a b) x y =
      factor p x*factor p y*orbitEdge p x y := by
  rw [← reflected_denominators] at h
  simp only [mul_ne_zero_iff] at h
  have hE₁ : E (bar x) y = D y x := by unfold E D bar; ring
  have hE₂ : E x (bar y) = D x y := by unfold E D bar; ring
  have hE₃ : E (bar x) (bar y) = S x y := by unfold E S bar; ring
  have hr : edgeAlt (fun a b => rawEdge p (a,b)) x y = reducedEdge p (x,y) := by
    simp only [edgeAlt,rawEdge,reducedEdge,hE₁,hE₂,hE₃]
    exact magog_edge p x y h.1.1.1 h.1.1.2 h.1.2 h.2
  have f (a b : K) : aug p a * aug p b * kernel a b =
      (invariantWeight p a*invariantWeight p b)*rawEdge p (a,b) := by
    unfold aug rawEdge edgeNumerator kernel E; ring
  have invb (a : K) : invariantWeight p (bar a) = invariantWeight p a := by
    simp [invariantWeight,v_bar]
  calc
    _ = (invariantWeight p x*invariantWeight p y) *
          edgeAlt (fun a b => rawEdge p (a,b)) x y := by
      simp only [edgeAlt,f,invb]
      ring
    _ = _ := by rw [hr];unfold factor orbitEdge reducedEdge;ring

/-- An unreflected auxiliary vertex supplies a unit border. For the even
case set A=t. For odd rank insert a first dummy label with z=-1 and leave
only this label outside A. -/
def outputEdge (A : Finset Nat) (p : K) (z : Nat → K) (i j : Nat) : K :=
  if i ∈ A ∧ j ∈ A then orbitEdge p (z i) (z j) else 1

/-- The full Magog-side reflection formula of (A9), with the actual
pair product on the input side and a first-row recursive Pfaffian on the
output side, simultaneously in arbitrary even and bordered odd rank. -/
theorem folded_product [CharZero K] (n : Nat) (t A : Finset Nat)
    (size : t.card = 2*n) (active : A ⊆ t) (z : Nat → K) (p : K)
    (border : ∀ i ∈ t, i ∉ A → z i = -1 ∧ ∀ j ∈ t, i ≠ j → i < j)
    (vertices : ∀ i ∈ A, v (z i) ≠ 0 ∧ boundary p (v (z i)) ≠ 0)
    (pairs : ∀ i ∈ A, ∀ j ∈ A, i ≠ j → V (v (z i)) (v (z j)) ≠ 0)
    (distinct : ∀ m ⊆ A, Set.InjOn (SchurReflection.reflected m z) t)
    (one : ∀ m ⊆ A, ∀ i ∈ t, 1-SchurReflection.reflected m z i ≠ 0)
    (minus : ∀ m ⊆ A, ∀ a ∈ t, ∀ i ∈ t, a < i → 1+SchurReflection.reflected m z i ≠ 0)
    (regular : ∀ m ⊆ A, ∀ i ∈ t, ∀ j ∈ t, i ≠ j →
      1-SchurReflection.reflected m z i*SchurReflection.reflected m z j ≠ 0) :
    alternate A (fun m => (∏ i ∈ A, magogWeight p (SchurReflection.reflected m z i)) *
      pairsProduct t (fun i j =>
        kernel (SchurReflection.reflected m z i) (SchurReflection.reflected m z j))) =
    (∏ i ∈ A, ((2*z i-1)/((v (z i))^2*boundary p (v (z i))))) *
      recursivePf (outputEdge A p z) n t := by
  let U (i : Nat) (x : K) := if i ∈ A then aug p x else 1
  let O (i : Nat) := if i ∈ A then factor p (z i) else 1
  have products (g : Nat → K) :
      (∏ i ∈ t, (if i ∈ A then g i else 1)) = ∏ i ∈ A, g i := by
    rw [← Finset.prod_filter]
    congr 1
    ext i
    simp only [mem_filter]
    exact ⟨And.right, fun h => ⟨active h,h⟩⟩
  calc
    _ = alternate A (fun m => (∏ i ∈ t, U i (SchurReflection.reflected m z i)) *
        pairsProduct t (fun i j =>
          kernel (SchurReflection.reflected m z i) (SchurReflection.reflected m z j))) := by
      apply Finset.sum_congr rfl
      intro m _
      dsimp [U]
      rw [products]
      congr 2
      apply Finset.prod_congr rfl
      intro i hi
      have vh := vertices i hi
      by_cases h : i ∈ m <;> simp only [SchurReflection.reflected,h,if_true,if_false]
      · apply weight_factor
        · simpa [v_bar] using vh.1
        · simpa [v_bar] using vh.2
      · exact weight_factor p (z i) vh.1 vh.2
    _ = recursivePf (fun i j => O i*O j*outputEdge A p z i j) n t := by
      rw [weighted_product_reflection n t A size active z U distinct one minus regular]
      apply rec_congr
      intro i hi j hj hlt
      have hjA : j ∈ A := by
        by_contra h
        have := (border j hj h).2 i hi hlt.ne.symm
        omega
      by_cases hiA : i ∈ A
      · rw [both_active A i j hiA hjA hlt.ne]
        simp only [U,O,outputEdge,hiA,hjA,if_true, and_self]
        exact two_vertices p _ _ (pairs i hiA j hjA hlt.ne)
      · rw [right_active A i j hiA hjA hlt.ne]
        have zb := (border i hi hiA).1
        have hplus : 1+z j ≠ 0 := by
          simpa [SchurReflection.reflected] using minus ∅ (empty_subset _) i hi j hj hlt
        have hplus' : 1+bar (z j) ≠ 0 := by
          have hsub : ({j} : Finset Nat) ⊆ A := Finset.singleton_subset_iff.mpr hjA
          simpa [SchurReflection.reflected] using minus {j} hsub i hi j hj hlt
        simp [U,O,outputEdge,hiA,hjA,zb,first_border _ hplus,first_border _ hplus',
          one_vertex]
    _ = _ := by
      rw [vertex_factors n t size]
      unfold O;rw [products]
      congr 1
      apply Finset.prod_congr rfl
      intro i _
      unfold factor invariantWeight;ring

end GogMagog.MagogKernel
