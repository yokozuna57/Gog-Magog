import GogMagog.IOTZPfUpdate

/-! Laplace expansion at an arbitrary vertex and Pfaffian contractions
used in the Fischer–Höngesberg deletion recurrence. -/
namespace GogMagog.GogFacePfContraction
open Finset Schur IOTZProof
open private sign_remove twice_zero from GogMagog.IOTZPfUpdate
noncomputable section
variable {K : Type*} [Field K] [CharZero K]

/-- Expansion at any vertex, with its cofactor sign in the original order. -/
theorem at_vertex (r : ℕ) (t : Finset ℕ) (ht : t.card=2*(r+1))
    (e : ℕ → ℕ → K) (sk : ∀ i j,e i j= -e j i) (a : ℕ) (ha : a∈t) :
    recursivePf e (r+1) t = cofactorSign t a * del (e a) (recursivePf e r) (t.erase a) := by
  let u : ℕ → K := fun j => if j=a then 0 else 1
  let g : ℕ → ℕ → K := fun i j => u i*u j*e i j
  let d : ℕ → K := fun j => if j=a then 1 else 0
  let f := fun i j => g i j + (d i*e a j-e a i*d j)
  have en : recursivePf f (r+1) t = recursivePf e (r+1) t := by
    apply rec_congr
    intro i _ j _ ij
    by_cases h : i=a
    · subst i
      simp [f,g,d,u,ij.ne.symm]
    · by_cases k : j=a
      · subst j
        simp [f,g,d,u,h,sk i a]
      · simp [f,g,d,u,h,k]
  have update := pf_rank_two r t ht g d (e a)
  change recursivePf f (r+1) t = _ at update
  rw [en,show recursivePf g (r+1) t=(∏ j∈t,u j)*recursivePf e (r+1) t from
    SchurReflection.vertex_factors _ _ ht _ _,prod_eq_zero ha (by simp [u]),zero_mul,zero_add] at update
  rw [update,del,sum_eq_single a]
  · simp only [d,if_pos rfl,mul_one]
    congr 1
    unfold del
    apply sum_congr rfl
    intro j hj
    congr 1
    apply rec_congr
    intro i hi l hl _
    have hia := (mem_erase.mp (mem_of_mem_erase hi)).1
    have hla := (mem_erase.mp (mem_of_mem_erase hl)).1
    simp [g,u,hia,hla]
  · intro b _ ne
    simp [d,ne]
  · simp [ha]

omit [CharZero K] in
private theorem signs_exchange (t : Finset ℕ) {i a : ℕ} (hi : i∈t) (ha : a∈t) (ne : i≠a) :
    (cofactorSign t i:K)*cofactorSign (t.erase i) a =
      -(cofactorSign t a*cofactorSign (t.erase a) i) := by
  rw [sign_remove (K:=K) ha ne.symm,sign_remove (K:=K) hi ne]
  by_cases h : i<a
  · simp [h,not_lt_of_ge h.le]
    ring
  · have l : a < i := by omega
    simp [h,l]
    ring

/-- The vector of odd Pfaffian cofactors is in the kernel of the skew matrix. -/
theorem odd_kernel (r : ℕ) (t : Finset ℕ) (ht : t.card=2*r+1)
    (e : ℕ → ℕ → K) (sk : ∀ i j,e i j= -e j i) (a : ℕ) (ha : a∈t) :
    del (e a) (recursivePf e r) t = 0 := by
  have diag : e a a=0 := by
    apply mul_left_cancel₀ (two_ne_zero : (2:K)≠0)
    linear_combination sk a a
  cases r with
  | zero =>
    obtain ⟨l, el⟩ := card_eq_one.mp (show t.card=1 by omega)
    have al : a=l := by simpa [el] using ha
    have eq : t={a} := by rw [el,al]
    simp [eq,del,diag]
  | succ r =>
    have oz := congrFun (twice_zero (e a) (recursivePf e r)) (t.erase a)
    change del (e a) (del (e a) (recursivePf e r)) (t.erase a)=0 at oz
    rw [del,←add_sum_erase t _ ha,diag,mul_zero,zero_mul,zero_add]
    calc
      _ = (-cofactorSign t a)*del (e a) (del (e a) (recursivePf e r)) (t.erase a) := by
        conv_rhs => rw [del,mul_sum]
        apply sum_congr rfl
        intro j hj
        obtain ⟨ja,hjt⟩ := mem_erase.mp hj
        have ev := at_vertex r (t.erase j) (by rw [card_erase_of_mem hjt];omega) e sk a
          (mem_erase.mpr ⟨ja.symm,ha⟩)
        rw [ev,erase_right_comm (s:=t) (a:=j) (b:=a)]
        linear_combination e a j * del (e a) (recursivePf e r) ((t.erase a).erase j) *
          signs_exchange (K:=K) t hjt ha ja
      _ = 0 := by rw [oz,mul_zero]

/-- Contraction with a fixed column of an even skew matrix, with an arbitrary
second border, evaluates to the chosen boundary entry times the Pfaffian. -/
theorem even_contract (r : ℕ) (t : Finset ℕ) (ht : t.card=2*(r+1))
    (e : ℕ → ℕ → K) (sk : ∀ i j,e i j= -e j i) (v : ℕ → K) (a : ℕ) (ha : a∈t) :
    del (e a) (del v (recursivePf e r)) t= -(v a*recursivePf e (r+1) t) := by
  rw [deletion_anticommutes,neg_inj,del,sum_eq_single a,at_vertex r t ht e sk a ha]
  · ring
  · intro b hb ne
    rw [odd_kernel r (t.erase b) (by rw [card_erase_of_mem hb];omega) e sk a (mem_erase.mpr ⟨ne.symm,ha⟩),
      mul_zero]
  · simp [ha]

end
end GogMagog.GogFacePfContraction
