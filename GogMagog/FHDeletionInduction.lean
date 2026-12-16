import GogMagog.FHSmall

/-! Transport of the unrestricted antisymmetrization along deletion of any
label. Finite subsets retain their increasing order throughout the induction. -/
namespace GogMagog.FHDeletionInduction
open Finset Schur Reflection IOTZProof
noncomputable section
variable {K : Type*} [Field K] {n : ℕ}

def factor (x : ℕ → K) (t : Finset ℕ) :=
  pairsProduct t (fun i j => S (x i) (x j)) / ∏i∈t,(1-x i)

def entry (x : ℕ → K) (t : Finset ℕ) (i : ℕ) :=
  (1-x i)/(x i)*∏j∈t.erase i,D (x i) (x j)/S (x i) (x j)

private theorem factor_erase (x : ℕ → K) (t : Finset ℕ) (i : ℕ) (hi : i∈t)
    (h0 : x i≠0) (h1 : ∀ j∈t,1-x j≠0)
    (hs : ∀ j∈t.erase i,S (x i) (x j)≠0) :
    (∏j∈t.erase i,x j*D (x i) (x j))*factor x (t.erase i) =
      (∏ j∈t,x j)*factor x t*entry x t i := by
  let e := fun i j => S (x i) (x j)
  have pair := pairs_delete t e i hi
  have comp (j : ℕ) (hj : j∈t.erase i) : directed e i j*directed e j i=S (x i) (x j) := by
    rcases lt_or_gt_of_ne (mem_erase.mp hj).1 with h|h
    · simp only [directed,if_neg (not_lt_of_gt h),if_pos h,one_mul,e]; unfold S;ring
    · simp [directed,h,(not_lt_of_gt h),e]
  rw [prod_congr rfl comp] at pair
  have rest0 : (∏ j∈t.erase i,(1-x j))≠0 := prod_ne_zero_iff.mpr (fun j hj => h1 j (mem_of_mem_erase hj))
  have ed : (∏ j∈t.erase i,S (x i) (x j))≠0 := prod_ne_zero_iff.mpr hs
  have t1 := h1 i hi
  unfold factor entry
  rw [show pairsProduct t _=_ from pair,←mul_prod_erase t x hi,←mul_prod_erase t (fun j => 1-x j) hi]
  simp only [prod_div_distrib,prod_mul_distrib]
  field_simp [h0,t1,rest0,ed]
  ring

private def labels (l : Fin n → ℕ) := univ.image l

private theorem del_labels (l : Fin (n+1) → ℕ) (hl : StrictMono l) (i : Fin (n+1)) :
    labels (l ∘ i.succAbove)=(labels l).erase (l i) := by
  ext a
  simp only [labels,mem_image,mem_univ,true_and,mem_erase,Function.comp_apply]
  constructor
  · rintro ⟨j,rfl⟩
    exact ⟨fun eq => Fin.succAbove_ne _ _ (hl.injective eq),_,rfl⟩
  · rintro ⟨ne,j,rfl⟩
    obtain ⟨v,hv⟩:=Fin.exists_succAbove_eq (by intro eq;subst j;exact ne rfl : j≠i)
    exact ⟨v,congrArg l hv⟩

private theorem prod_labels (l : Fin n → ℕ) (hl : StrictMono l) (f : ℕ → K) :
    ∏ j∈labels l,f j=∏ j,f (l j) := by
  unfold labels;rw [prod_image (fun _ _ _ _ eq => hl.injective eq)]

private theorem signs (l : Fin n → ℕ) (hl : StrictMono l) (i : Fin n) :
    cofactorSign (labels l) (l i)=(-1:K)^i.val := by
  have hi : l i∈labels l := mem_image_of_mem _ (mem_univ _)
  unfold cofactorSign
  rw [←show (∏ j∈labels l,if j<l i then (-1:K) else 1)=
      ∏ j∈(labels l).erase (l i),if j<l i then (-1:K) else 1 by
    rw [←mul_prod_erase (labels l) (fun j => if j<l i then (-1:K) else 1) hi]
    simp]
  rw [prod_labels l hl]
  simp only [hl.lt_iff_lt]
  rw [prod_ite]
  simp only [prod_const_one,mul_one,prod_const]
  have sf : (univ : Finset (Fin n)).filter (fun j => j < i) = Iio i := by
    ext j; simp
  rw [sf,Fin.card_Iio]

/-- A matching normalized Pfaffian deletion recurrence on subsets identifies
the unrestricted geometric antisymmetrization on any finite ordered alphabet. -/
theorem identify (x : ℕ → K) (V : Finset ℕ → K) (base : V ∅=1)
    (T : Finset ℕ) (unit0 : ∀ i∈T,x i≠0) (unit1 : ∀ i∈T,1-x i≠0)
    (pairs : ∀ i∈T,∀ j∈T,i≠j → S (x i) (x j)≠0)
    (prod1 : ∀ t⊆T,t.Nonempty → 1-∏i∈t,x i ≠0)
    (rec : ∀ t⊆T,t.Nonempty → del (entry x t) V t=((∏i∈t,x i)⁻¹-1)*V t)
    (l : Fin n → ℕ) (hl : StrictMono l) (sub : labels l⊆T) :
    FH.U (x ∘ l)=factor x (labels l)*V (labels l) := by
  induction n with
  | zero => simp [FH.U,FH.asym,FH.scatter,FH.geom,FH.sign,labels,factor,pairsProduct,base]
  | succ n ih =>
    let t:=labels l
    have im (i : Fin (n+1)) : l i∈t := mem_image_of_mem _ (mem_univ _)
    have hn : t.Nonempty := ⟨_,im 0⟩
    have one := prod1 t sub hn
    have zero : (∏i∈t,x i)≠0 := prod_ne_zero_iff.mpr (fun i hi => unit0 i (sub hi))
    have R:=rec t sub hn
    rw [FH.deletion]
    simp only [Function.comp_apply]
    rw [←prod_labels l hl x]
    apply (div_eq_iff one).mpr
    have piece (i : Fin (n+1)) :
        (-1:K)^i.val*(∏ j : Fin n,(x ∘ l) (i.succAbove j)*D ((x ∘ l) i) ((x ∘ l) (i.succAbove j)))*
           FH.U ((x ∘ l) ∘ i.succAbove) =
        ((∏j∈t,x j)*factor x t)*(cofactorSign t (l i)*entry x t (l i)*V (t.erase (l i))) := by
      let s:=l ∘ i.succAbove
      have h : StrictMono s := hl.comp i.strictMono_succAbove
      have ds : labels s=t.erase (l i) := del_labels l hl i
      have su : labels s⊆T := ds ▸ (erase_subset _ _).trans sub
      have IH:=ih s h su
      rw [ds] at IH
      change (-1:K)^i.val*(∏ j : Fin n,x (s j)*D (x (l i)) (x (s j)))*FH.U (x ∘ s)=_
      rw [IH,←prod_labels s h (fun j => x j*D (x (l i)) (x j)),ds,←signs l hl i]
      have a:=factor_erase x t (l i) (im i) (unit0 _ (sub (im i))) (fun j hj => unit1 j (sub hj))
        (fun j hj => pairs _ (sub (im i)) _ (sub (mem_of_mem_erase hj)) (mem_erase.mp hj).1.symm)
      linear_combination cofactorSign t (l i)*V (t.erase (l i))*a
    simp only [Function.comp_apply] at piece
    rw [sum_congr (s₁:=univ) rfl (fun i _ => piece i),←mul_sum]
    have ds : (∑ i : Fin (n+1),cofactorSign t (l i)*entry x t (l i)*V (t.erase (l i)))=
        del (entry x t) V t := by
      unfold del
      rw [show ∑i∈t,cofactorSign t i*entry x t i*V (t.erase i)=_ from
        sum_image (f:=fun i => cofactorSign t i*entry x t i*V (t.erase i)) (fun _ _ _ _ h => hl.injective h)]
    rw [ds,R]
    change (∏j∈t,x j)*factor x t*(((∏j∈t,x j)⁻¹-1)*V t)=(factor x t*V t)*(1-∏j∈t,x j)
    field_simp [zero]
    ring

end
end GogMagog.FHDeletionInduction
