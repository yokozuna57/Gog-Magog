import GogMagog.IOTZOddUnmarked

/-! Transport across the increasing deletion of one label. -/
namespace GogMagog.IOTZProof
open Finset Schur EvenDeterminants Reflection
noncomputable section
variable {K : Type*} [Field K]

def skipLabel (i : ℕ) : ℕ ↪o ℕ :=
  OrderEmbedding.ofStrictMono (fun j => if j < i then j else j+1)
    (by intro a b ab; dsimp only; split_ifs <;> omega)

theorem skip_range {n i : ℕ} (h : i≤n) :
    (range n).map (skipLabel i).toEmbedding=(range (n+1)).erase i := by
  ext j
  simp only [mem_map,mem_range,mem_erase,Function.Embedding.coeFn_mk]
  change (∃ a<n, (if a < i then a else a+1)=j) ↔ _
  constructor
  · rintro ⟨a,ha,hj⟩; split_ifs at hj <;> omega
  · rintro ⟨ne,lt⟩; by_cases l : j < i
    · exact ⟨j,by omega,if_pos l⟩
    · refine ⟨j-1,by omega,?_⟩; rw [if_neg (by omega)];omega

theorem pairs_map_order (s : ℕ ↪o ℕ) (t : Finset ℕ) (e : ℕ → ℕ → K) :
    pairsProduct (t.map s.toEmbedding) e = pairsProduct t (fun i j => e (s i) (s j)) := by
  simp [pairsProduct,Finset.prod_map,directed]

theorem pf_map_order (s : ℕ ↪o ℕ) (t : Finset ℕ) (e : ℕ → ℕ → K) (r : ℕ) :
    recursivePf e r (t.map s.toEmbedding) = recursivePf (fun i j => e (s i) (s j)) r t := by
  induction r generalizing t with
  | zero => rfl
  | succ r ih =>
    by_cases hn : t.Nonempty
    · have hn' : (t.map s.toEmbedding).Nonempty := hn.map
      let a := t.min' hn
      have least : (t.map s.toEmbedding).min' hn' = s a := by
        apply le_antisymm (min'_le _ _ (mem_map.mpr ⟨a,min'_mem t hn,rfl⟩))
        apply le_min'; intro i hi; obtain ⟨j,hj,rfl⟩ := mem_map.mp hi
        exact s.monotone (t.min'_le j hj)
      have er (u : Finset ℕ) (j : ℕ) : (u.map s.toEmbedding).erase (s j) = (u.erase j).map s.toEmbedding :=
        (Finset.map_erase s.toEmbedding u j).symm
      simp only [recursivePf,dif_pos hn',dif_pos hn,least,er,Finset.sum_map]
      apply sum_congr rfl; intro j hj
      have sg : cofactorSign ((t.erase a).map s.toEmbedding) (s j) = (cofactorSign (t.erase a) j : K) := by
        unfold cofactorSign; rw [er,prod_map]; apply prod_congr rfl; intro l _
        change (if s l < s j then (-1:K) else 1) = _
        simp only [s.lt_iff_lt]
      change cofactorSign _ (s j)*e (s a) (s j)*recursivePf e r (((t.erase a).map s.toEmbedding).erase (s j))=_
      rw [sg,er,ih]
    · have h := Finset.not_nonempty_iff_eq_empty.mp hn
      simp [h,recursivePf]

/-- The physical odd initial factor on all labels except i, in increasing
order. Its last border is the same dummy index used by the full Pfaffian. -/
theorem deleted_initial (r : ℕ) (z : ℕ → K) (i : Fin (2*(r+1))) :
    let n := 2*r+1
    let k := n+1
    let u := (range k).erase i.val
    let b := fun j l => (z l-z j)/ConcreteKernels.C (z j) (z l)
    ConcreteKernels.initialFactor (fun j : Fin n => z (skipLabel i j)) 0 =
      pairsProduct u (fun j l => ConcreteKernels.C (z j) (z l)) /
        pairsProduct u (fun j l => z l-z j) *
        recursivePf (lastEdge k b (fun _ => 1)) (r+1) (insert k u) := by
  intro n k u b
  let s := skipLabel i.val
  have le : i.val ≤ n := Nat.le_of_lt_succ i.isLt
  have sn : s n=k := if_neg (Nat.not_lt.mpr le)
  have un : (range n).map s.toEmbedding=u := skip_range le
  have ins : (range (n+1)).map s.toEmbedding=insert k u := by rw [range_succ,map_insert,un];exact congrArg (fun j => insert j u) sn
  have h := pf_map_order s (range (n+1)) (lastEdge k b (fun _ => 1)) (r+1)
  rw [ins] at h
  have e : recursivePf (ConcreteKernels.initialEdge (fun j : Fin n => z (s j)) 0) (r+1) (range (n+1)) =
      recursivePf (fun a j => lastEdge k b (fun _ => 1) (s a) (s j)) (r+1) (range (n+1)) := by
    apply rec_congr; intro a ha j hj aj
    have al : a<n := by have := mem_range.mp hj; omega
    by_cases eq : j=n
    · subst j; simp [lastEdge,sn,ConcreteKernels.initialEdge,al,ConcreteKernels.correction]
    · have jl : j<n := by have := mem_range.mp hj; omega
      have hne : s j ≠ k := fun q => eq (s.injective (q.trans sn.symm))
      simp [lastEdge,hne,ConcreteKernels.initialEdge,al,jl,ConcreteKernels.correction,b]
  have nr : (n+1)/2=r+1 := by dsimp [n];omega
  have sz : 2*(r+1)=n+1 := by dsimp [n];omega
  rw [←h] at e
  simp only [ConcreteKernels.initialFactor,nr,sz,zero_mul,sub_zero,prod_const_one,mul_one,e]
  rw [←un,pairs_map_order,pairs_map_order]
  change _ = pairProd n _ /pairProd n _ * _
  rw [pair_fin,pair_fin]
  congr 1
  simpa only [←un] using e

/-- A permutation that moves the selected row to the front, preserving
the order of the other labels. -/
def moveLabel {n : ℕ} (i : Fin (n+1)) : Equiv.Perm (Fin (n+1)) :=
  (finSuccEquiv' 0).trans (finSuccEquiv' i).symm

theorem move_first {n : ℕ} (i : Fin (n+1)) : moveLabel i 0=i := by simp [moveLabel]

theorem move_other {n : ℕ} (i : Fin (n+1)) (a : Fin n) :
    (moveLabel i a.succ).val=skipLabel i.val a.val := by
  have eq : moveLabel i a.succ=i.succAbove a := by
    change (finSuccEquiv' i).symm (finSuccEquiv' 0 a.succ)=_
    have h : finSuccEquiv' 0 a.succ = some a := finSuccEquiv'_succAbove 0 a
    rw [h,finSuccEquiv'_symm_some]
  rw [eq]
  by_cases h : a.castSucc < i
  · rw [Fin.succAbove_of_castSucc_lt _ _ h]
    exact (if_pos h).symm
  · rw [Fin.succAbove_of_le_castSucc _ _ (not_lt.mp h)]
    exact (if_neg h).symm
end
end GogMagog.IOTZProof
