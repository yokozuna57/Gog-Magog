import GogMagog.IOTZPolynomial

/-! Interpolation at every collision node gives the Pfaffian recurrence. -/
namespace GogMagog.IOTZProof
open Finset Matrix Schur
noncomputable section
variable {K : Type*} [Field K]

private def listRows (t : Finset ℕ) (r : ℕ) (h : t.card = 2*r) : Col r ≃ ↥t :=
  Fintype.equivOfCardEq (by simp [Col,h]; omega)

private def joinRows {r : ℕ} {t : Finset ℕ} (m j : ℕ) (hm : m ∈ t) (hj : j ∈ t.erase m)
    (s : Col r ≃ ↥((t.erase m).erase j)) : (Fin 2 ⊕ Col r) ≃ ↥t := by
  classical
  let f : (Fin 2 ⊕ Col r) → ↥t := Sum.elim
    (fun i => ![⟨m,hm⟩, ⟨j,mem_of_mem_erase hj⟩] i)
    (fun u => ⟨(s u).val, mem_of_mem_erase (mem_of_mem_erase (s u).property)⟩)
  apply Equiv.ofBijective f
  have uniq (u : Col r) : (s u).val ≠ j ∧ (s u).val ≠ m :=
    ⟨(mem_erase.mp (s u).property).1, (mem_erase.mp (mem_erase.mp (s u).property).2).1⟩
  have jm := (mem_erase.mp hj).1
  constructor
  · rintro (p|p) (q|q) h
    · fin_cases p <;> fin_cases q <;> simp_all [f,Subtype.ext_iff]
    · have := congrArg Subtype.val h
      fin_cases p <;> simp_all [f, (uniq q).1.symm,(uniq q).2.symm]
    · have := congrArg Subtype.val h
      fin_cases q <;> simp_all [f,(uniq p).1,(uniq p).2]
    · have eq := congrArg (fun z : ↥t => z.val) h
      exact congrArg Sum.inr (s.injective (Subtype.ext eq))
  · intro i
    by_cases im : i.val=m
    · exact ⟨.inl 0, Subtype.ext im.symm⟩
    by_cases ij : i.val=j
    · exact ⟨.inl 1, Subtype.ext ij.symm⟩
    let v : ↥((t.erase m).erase j) := ⟨i.val,mem_erase.mpr ⟨ij,mem_erase.mpr ⟨im,i.property⟩⟩⟩
    exact ⟨.inr (s.symm v), Subtype.ext (congrArg (fun z : ↥((t.erase m).erase j) => z.val) (s.apply_symm_apply v))⟩

theorem vand_delete (x : ℕ → K) (u : Finset ℕ) (j : ℕ) (hj : j ∈ u) :
    cofactorSign u j * pairsProduct u (fun i l => x l-x i) =
      (∏ l ∈ u.erase j, (x l-x j))*pairsProduct (u.erase j) (fun i l => x l-x i) := by
  rw [pairs_delete u _ j hj,←mul_assoc,cofactorSign,←Finset.prod_mul_distrib]
  congr 1
  apply prod_congr rfl
  intro l hl
  have ne := (mem_erase.mp hl).1
  by_cases lt : l < j
  · simp [directed, lt, Nat.not_lt.mpr lt.le]
  · have gt : j < l := by omega
    simp [directed,lt,gt]

private theorem cancel_entry (x : ℕ → K) (m j : ℕ) (u : Finset ℕ) (hj : j ∈ u)
    (different : x j≠x m) (inj : Set.InjOn x u) (A B : K) :
    (cofactorSign u j * (A/(x j-x m)) * B) *
        ((∏ l ∈ u, (x l-x m))*pairsProduct u (fun i l => x l-x i)) =
      (A*(∏ l ∈ u.erase j, (x l-x j))^2 * (B*pairsProduct (u.erase j) (fun i l => x l-x i))) *
        ∏ l ∈ u.erase j, ((x l-x m)/(x l-x j)) := by
  let T := u.erase j
  let U := ∏ l ∈ T, (x l-x m)
  let V := ∏ l ∈ T, (x l-x j)
  have v0 : V ≠ 0 := prod_ne_zero_iff.mpr fun i hi => sub_ne_zero.mpr fun h =>
    (mem_erase.mp hi).1 (inj (mem_of_mem_erase hi) hj h)
  have d0 : x j-x m ≠ 0 := sub_ne_zero.mpr different
  rw [←mul_prod_erase u (fun l => x l-x m) hj, Finset.prod_div_distrib]
  change _ = (A*V^2*(B*_))*(U/V)
  have h := vand_delete x u j hj
  change cofactorSign u j * _ = V * _ at h
  calc
    _ = A * B * U * (cofactorSign u j * pairsProduct u (fun i l => x l-x i)) := by
      change (_*(A/(x j-x m))*B)*(((_)*U)*_) = _
      field_simp [d0]
      ring
    _ = _ := by rw [h]; field_simp [v0]; ring

/-- The homogeneous IOTZ Pfaffian identity on arbitrary ordered finite label sets. -/
theorem iotz_set (r : ℕ) (t : Finset ℕ) (size : t.card=2*r) (s : Col r ≃ ↥t)
    (x a b c d : ℕ → K) (distinct : Set.InjOn x t) :
    recursivePf (fun i j => (a i*b j-b i*a j)*(c i*d j-d i*c j)/(x j-x i)) r t *
      pairsProduct t (fun i j => x j-x i) = pairDet (fun i => (s i).val) x a b c d := by
  classical
  induction r generalizing t with
  | zero =>
    have ht : t=∅ := card_eq_zero.mp (by omega)
    simp [ht, recursivePf, pairsProduct, pairDet]
  | succ r ih =>
    have hn : t.Nonempty := card_pos.mp (by omega)
    let m := t.min' hn
    have hm : m ∈ t := t.min'_mem hn
    let u := t.erase m
    have sub : u ⊆ t := erase_subset _ _
    have us : u.card=2*r+1 := by dsimp [u]; rw [card_erase_of_mem hm]; omega
    let w : ℕ → ℕ → K := fun i j => (a i*b j-b i*a j)*(c i*d j-d i*c j)/(x j-x i)
    let D : ℕ → ℕ → K := fun i j => x j-x i
    let labels := fun i => (s i).val
    let p := s.symm ⟨m,hm⟩
    have lp : labels p=m := congrArg Subtype.val (s.apply_symm_apply _)
    have lower (l) (hl : l ∈ u) : m<l := by
      have h1 := (mem_erase.mp hl).1
      have h2 : m≤l := t.min'_le l (sub hl)
      omega
    have Vt : pairsProduct t D=(∏ l ∈ u, (x l-x m))*pairsProduct u D := by
      rw [pairs_delete t D m hm]
      congr 1
      apply prod_congr rfl
      intro l hl
      have h := lower l hl
      simp [D,directed,h,Nat.not_lt.mpr h.le]
    have interp := pair_interpolate labels (Subtype.val_injective.comp s.injective) p x a b c d u us
      (distinct.mono sub)
    rw [lp] at interp
    change recursivePf w (r+1) t * pairsProduct t D = pairDet labels x a b c d
    rw [interp,Vt]
    change (if h : t.Nonempty then _ else 0)*_ = _
    rw [dif_pos hn, Finset.sum_mul]
    apply sum_congr rfl
    intro j hj
    let T := u.erase j
    have Tsize : T.card=2*r := by dsimp [T]; rw [card_erase_of_mem hj,us]; omega
    let v := listRows T r Tsize
    let rest := fun i => (v i).val
    let join := joinRows m j hm hj v
    let e := join.trans s.symm
    have lab (i) : labels (e i)=(join i).val := congrArg Subtype.val (s.apply_symm_apply _)
    have head0 : labels (e (.inl 0)) = m := lab _
    have head1 : labels (e (.inl 1)) = j := lab _
    have tail (i) : labels (e (.inr i))=rest i := lab _
    have hcol := collision_pair labels e (Function.update x m (x j)) a b c d (x j) (by
      intro i; fin_cases i
      · change Function.update x m (x j) (labels (e (.inl 0))) = _
        rw [head0,Function.update_self]
      · change Function.update x m (x j) (labels (e (.inl 1))) = _
        rw [head1,Function.update_of_ne (mem_erase.mp hj).1])
    dsimp only at hcol
    rw [head0,head1] at hcol
    simp_rw [tail] at hcol
    have st (i) : Function.update x m (x j) (rest i)=x (rest i) :=
      Function.update_of_ne (mem_erase.mp (mem_erase.mp (v i).property).2).1 _ _
    have stable : pairDet rest (Function.update x m (x j)) a b c d = pairDet rest x a b c d := by
      simp only [pairDet,mat,st]
    rw [stable] at hcol
    have prodEq : (∏ i, (Function.update x m (x j) (labels (e (.inr i))) - x j)) =
        ∏ i ∈ T, (x i-x j) := by
      calc
        _ = ∏ i, (x (rest i)-x j) := by
          apply prod_congr rfl; intro i _; rw [tail,st]
        _ = ∏ i : ↥T, (x i.val-x j) :=
          Fintype.prod_equiv v (fun i => x (rest i)-x j) (fun i : ↥T => x i.val-x j) (fun _ => rfl)
        _ = _ := Finset.prod_attach T (fun i => x i-x j)
    rw [prodEq] at hcol
    have ts : T ⊆ t := (erase_subset _ _).trans sub
    have ih' := ih T Tsize v (distinct.mono ts)
    change recursivePf w r T * pairsProduct T D = pairDet rest x a b c d at ih'
    rw [←ih'] at hcol
    rw [hcol]
    exact cancel_entry x m j u hj (fun eq => (mem_erase.mp hj).1 (distinct (sub hj) hm eq))
      (distinct.mono sub) _ _
end
end GogMagog.IOTZProof
