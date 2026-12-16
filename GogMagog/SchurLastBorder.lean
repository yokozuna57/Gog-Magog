import GogMagog.IOTZPfUpdate

/-! Odd Schur product with its unit border in the last physical column. -/
namespace GogMagog.SchurLastBorder
open Finset Schur IOTZProof
open private cofactor_cancel transformed_edge transformed_difference transformed_sum from GogMagog.Schur
noncomputable section
variable {K : Type*} [Field K] [CharZero K]

private theorem odd_sum (t : Finset ℕ) (y : ℕ → K) (odd : Odd t.card)
    (hinj : Set.InjOn y t) (hn : ∀ i∈t,y i≠0) : ∑ j ∈ t,Schur.coeff t y j=1 := by
  have h := odd_product_expansion t y odd hinj hn 0 (by simpa using hn)
  have e (i) (hi : i∈t) : Schur.edge 0 (y i)=1 := by simp [Schur.edge,hn i hi]
  rw [prod_congr rfl e,prod_const_one] at h
  simpa only [sum_congr rfl (fun i hi => congrArg (· * Schur.coeff t y i) (e i hi)),one_mul] using h.symm

theorem schur_odd (r : ℕ) (t : Finset ℕ) (s : ℕ) (y : ℕ → K) (size : t.card=2*r+1)
    (last : ∀ i∈t,i<s) (hi : Set.InjOn y t) (hn : ∀ i∈t,y i≠0)
    (hr : ∀ i∈t,∀ j∈t,i≠j → y i+y j≠0) :
    recursivePf (lastEdge s (fun i j => Schur.edge (y i) (y j)) (fun _ => 1)) (r+1) (insert s t) =
      pairsProduct t (fun i j => Schur.edge (y i) (y j)) := by
  rw [last_column r t size s last,del]
  have h := odd_sum t y ⟨r,size⟩ hi hn
  calc
    _ = ∑ j∈t, pairsProduct t (fun i l => Schur.edge (y i) (y l)) * Schur.coeff t y j := by
      apply sum_congr rfl; intro j hj
      rw [mul_one,cofactor_cancel t y hi hr _ hj]
      congr 1
      exact pf_schur r (t.erase j) y (by rw [card_erase_of_mem hj,size];omega)
        (hi.mono (erase_subset j t)) (fun _ _ i hit _ => hn i (mem_of_mem_erase hit))
        (fun i hil l hlt => hr i (mem_of_mem_erase hil) l (mem_of_mem_erase hlt))
    _ = _ := by rw [←mul_sum,h,mul_one]

/-- The kernel (y−x)/(1−xy) and the physical convention of a last column of ones. -/
theorem kernel_odd (r : ℕ) (t : Finset ℕ) (s : ℕ) (z : ℕ → K) (size : t.card=2*r+1)
    (last : ∀ i∈t,i<s) (distinct : Set.InjOn z t) (h₁ : ∀ i∈t,1-z i≠0)
    (hm : ∀ i∈t,1+z i≠0) (regular : ∀ i∈t,∀ j∈t,i≠j → 1-z i*z j≠0) :
    recursivePf (lastEdge s (fun i j => kernel (z i) (z j)) (fun _ => 1)) (r+1) (insert s t) =
      pairsProduct t (fun i j => kernel (z i) (z j)) := by
  let y := fun i => cayley (z i)
  have eq (i) (hi : i∈t) (j) (hj : j∈t) (lt : i<j) :=
    transformed_edge (z i) (z j) (h₁ i hi) (h₁ j hj) (regular i hi j hj lt.ne)
  have eqb (i) (hi : i∈insert s t) (j) (hj : j∈insert s t) (lt : i<j) :
      lastEdge s (fun a b => Schur.edge (y a) (y b)) (fun _ => 1) i j =
        lastEdge s (fun a b => kernel (z a) (z b)) (fun _ => 1) i j := by
    by_cases js : j=s
    · simp [lastEdge,js]
    rw [mem_insert] at hi hj
    have jmem := hj.resolve_left js
    have imem := hi.resolve_left (by have := last _ jmem;omega)
    simpa [lastEdge,js] using eq _ imem _ jmem lt
  rw [←rec_congr _ _ eqb, ←pairs_congr t eq]
  apply schur_odd r t s y size last
  · intro i hi j hj h
    apply distinct hi hj
    change cayley (z i) = cayley (z j) at h
    have hz : cayley (z j)-cayley (z i) = 0 := by rw [h,sub_self]
    rw [transformed_difference _ _ (h₁ _ hi) (h₁ _ hj)] at hz
    rcases div_eq_zero_iff.mp hz with nh|dh
    · exact (sub_eq_zero.mp ((mul_eq_zero.mp nh).resolve_left two_ne_zero)).symm
    · exact ((mul_ne_zero (h₁ i hi) (h₁ j hj)) dh).elim
  · intro i hi; exact div_ne_zero (hm i hi) (h₁ i hi)
  · intro i hi j hj h
    dsimp [y]
    rw [transformed_sum (z j) (z i) (h₁ j hj) (h₁ i hi)]
    exact div_ne_zero (mul_ne_zero two_ne_zero (regular j hj i hi h.symm))
      (mul_ne_zero (h₁ j hj) (h₁ i hi))

end
end GogMagog.SchurLastBorder
