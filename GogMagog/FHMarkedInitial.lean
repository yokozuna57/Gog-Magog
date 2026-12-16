import GogMagog.FHMarkedExpansion
import GogMagog.FHPhysicalCoordinates

/-! Unrestricted first-row marking as the original unrestricted FH sum plus
one fixed first vertex. The formula applies before reflection in every arm. -/
namespace GogMagog.FHMarkedInitial
open Finset Schur Reflection IOTZProof ConcreteKernels GogFaceFHReduction FHDeletionInduction
  GogGeneralRepresentation
open private labels del_labels prod_labels signs from GogMagog.FHDeletionInduction
open private finite_labels from GogMagog.FHGeneralIdentity
open private pairs from GogMagog.ConcreteKernels
noncomputable section
variable {K : Type*} [Field K] [CharZero K] {n : ℕ}

def singletonWeight (y : Fin (n+1) → K) (p : K) (i : Fin (n+1)) :=
  p/(1-p*(1-y i))*∏ h : Fin n, D (y i) (y (i.succAbove h))

def unrestricted (y : Fin (n+1) → K) (p q : K) (e : ℤ) :=
  (∏ i, y i^e*(1-q*y i)*(1-y i)) * GogFold.pair y E *
    (FH.U y+∑ i : Fin (n+1), (-1:K)^i.val*singletonWeight y p i*FH.U (y ∘ i.succAbove))

omit [CharZero K] in
private theorem prefactor (x : ℕ → K) (i : Fin (n+1)) (p : K)
    (h1 : ∀ j∈range (n+1),1-x j≠0)
    (hs : ∀ j∈(range (n+1)).erase i.val,S (x i) (x j)≠0) :
    FHDeletionInduction.factor x (range (n+1))*FHMarkedExpansion.mark (n+1) x p i =
      singletonWeight (fun j : Fin (n+1) => x j) p i*
        FHDeletionInduction.factor x ((range (n+1)).erase i.val) := by
  let t:=range (n+1)
  let l:=fun j : Fin (n+1) => j.val
  let s:=l ∘ i.succAbove
  have hl : StrictMono l := fun _ _ h => h
  have ds : labels s=t.erase i.val := by
    rw [show t=labels l from (finite_labels _).symm];exact del_labels l hl i
  have pj (f : ℕ → K) : (∏ j : Fin n, f (i.succAbove j))=∏ j∈t.erase i.val,f j := by
    rw [←ds];exact (prod_labels s (hl.comp i.strictMono_succAbove) f).symm
  have pe (f : ℕ → K) : (∏ j∈univ.erase i,f j.val)=∏ j∈t.erase i.val,f j := by
    rw [←pj]
    conv_lhs => rw [Fin.univ_succAbove n i]
    simp
  have hi : i.val∈t := mem_range.mpr i.isLt
  let edge:=fun j k => S (x j) (x k)
  have rat:=pairs_delete t edge i.val hi
  have sym (j : ℕ) (hj : j∈t.erase i.val) : directed edge i.val j*directed edge j i.val=S (x i) (x j) := by
    rcases lt_or_gt_of_ne (mem_erase.mp hj).1 with h|h
    · simp only [directed,if_neg (not_lt_of_gt h),if_pos h,one_mul,edge];unfold S;ring
    · simp [directed,h,not_lt_of_gt h,edge]
  rw [prod_congr rfl sym] at rat
  have on : (∏j∈t.erase i.val,(1-x j))≠0 := prod_ne_zero_iff.mpr (fun j hj => h1 j (mem_of_mem_erase hj))
  have ed : (∏j∈t.erase i.val,S (x i) (x j))≠0 := prod_ne_zero_iff.mpr hs
  change FHDeletionInduction.factor x t*FHMarkedExpansion.mark (n+1) x p i=singletonWeight _ p i*_
  unfold FHDeletionInduction.factor FHMarkedExpansion.mark singletonWeight
  rw [dif_pos i.isLt,correction,show pairsProduct t _=_ from rat,←mul_prod_erase t (fun j => 1-x j) hi,
    pe (fun j => D (x i) (x j)/S (x i) (x j)),pj (fun j => D (x i) (x j)),prod_div_distrib]
  have hi1:=h1 i hi
  dsimp only [t,edge] at on ed ⊢
  generalize 1-p*(1-x i)=g
  by_cases hg : g=0
  · simp [hg]
  · field_simp [hi1,on,ed,hg]
    ring

theorem general (n : ℕ) (x : ℕ → K) (hi : Set.InjOn x (range (n+1)))
    (h0 : ∀ i∈range (n+1),x i≠0) (h1 : ∀ i∈range (n+1),1-x i≠0)
    (hc : ∀ i∈range (n+1),1-2*x i≠0)
    (hs : ∀ i∈range (n+1),∀ j∈range (n+1),i≠j → S (x i) (x j)≠0)
    (he : ∀ i∈range (n+1),∀ j∈range (n+1),i≠j → E (x i) (x j)≠0)
    (hp : ∀ t⊆range (n+1),t.Nonempty → 1-∏i∈t,x i≠0) (p q : K) (e : ℤ) :
    initialTerm (fun i : Fin (n+1) => x i) p q e =
      unrestricted (fun i : Fin (n+1) => x i) p q e := by
  let T:=range (n+1)
  let l:=fun i : Fin (n+1) => i.val
  let y:=x ∘ l
  let V:=vertexPf x
  let F:=FHDeletionInduction.factor x
  have hl : StrictMono l := fun _ _ h => h
  have base : V ∅=1 := by simp [V,vertexPf,recursivePf]
  have rec (t : Finset ℕ) (ht : t⊆T) (hn : t.Nonempty) :
      del (entry x t) V t=((∏i∈t,x i)⁻¹-1)*V t :=
    normalized_deletion t x hn (hi.mono ht) (fun i h => h0 i (ht h)) (fun i h => h1 i (ht h))
      (fun i h => hc i (ht h)) (fun i h j hj => hs i (ht h) j (ht hj))
      (fun i h j hj => he i (ht h) j (ht hj))
  have full : FH.U y=F T*V T := by
    have v:=identify x V base T h0 h1 hs hp rec l hl ((finite_labels _).le)
    rwa [finite_labels] at v
  have deleted (i : Fin (n+1)) : FH.U (y ∘ i.succAbove)=F (T.erase i.val)*V (T.erase i.val) := by
    have ds : labels (l ∘ i.succAbove)=T.erase i.val := (del_labels l hl i).trans (by rw [finite_labels])
    have v:=identify x V base T h0 h1 hs hp rec (l ∘ i.succAbove) (hl.comp i.strictMono_succAbove) (ds ▸ erase_subset _ _)
    rwa [ds] at v
  have expanded :
      F T*(V T+del (FHMarkedExpansion.mark (n+1) x p) V T) =
        FH.U y+∑ i : Fin (n+1),(-1:K)^i.val*singletonWeight y p i*FH.U (y ∘ i.succAbove) := by
    rw [mul_add,←full,del,mul_sum,←Fin.sum_univ_eq_sum_range]
    congr 1
    apply sum_congr rfl; intro i _
    rw [deleted]
    have sg : cofactorSign T (l i)=(-1:K)^i.val := by
      rw [show T=labels l from (finite_labels _).symm];exact signs l hl i
    have pre:=prefactor x i p h1 (fun j hj => hs i (mem_range.mpr i.isLt) j (mem_of_mem_erase hj) (mem_erase.mp hj).1.symm)
    change F T*FHMarkedExpansion.mark (n+1) x p i=singletonWeight y p i*F (T.erase i.val) at pre
    change F T*(cofactorSign T (l i)*FHMarkedExpansion.mark _ x p i*V (T.erase i.val))=_
    rw [sg]
    linear_combination (-1:K)^i.val*V (T.erase i.val)*pre
  have ed : pairs y ConcreteKernels.C=GogFold.pair y E*GogFold.pair y S := by
    simp [pairs,ConcreteKernels.C,GogFold.pair,prod_mul_distrib]
  have Fform : F T=GogFold.pair y S/(∏i,(1-y i)) := by
    unfold F T FHDeletionInduction.factor
    rw [show pairsProduct (range (n+1)) (fun i j => S (x i) (x j))=GogFold.pair y S from pair_fin (n+1) (fun i j => S (x i) (x j)),←Fin.prod_univ_eq_prod_range]
    rfl
  have ny : (∏ i,(1-y i))≠0 := prod_ne_zero_iff.mpr (fun i _ => h1 i (mem_range.mpr i.isLt))
  change initialTerm y p q e=unrestricted y p q e
  unfold unrestricted initialTerm
  have px : recursivePf (initialEdge y p) ((n+1+1)/2) (range (2*((n+1+1)/2)))=
      V T+del (FHMarkedExpansion.mark (n+1) x p) V T := FHMarkedExpansion.expand (n+1) x p
  rw [ed,px,←expanded,Fform]
  simp only [prod_mul_distrib]
  field_simp [ny]
  ring

theorem physical {N n : ℕ} (ι : Fin (n+1) ↪ Fin N) (ε : Projection.Mask (n+1))
    (p q : TowerReduction.Marked N) (e : ℤ) :
    initialTerm (FHPhysicalCoordinates.arm ι ε) p q e=unrestricted (FHPhysicalCoordinates.arm ι ε) p q e := by
  letI : CharZero (TowerReduction.Marked N) := charZero_of_injective_ringHom
    (((MarkedRegularity.embed N).comp (RationalTowerResidue.ground ℚ N)).injective)
  exact FHPhysicalCoordinates.specialize ι ε (fun z => initialTerm z p q e=unrestricted z p q e)
    (fun x hi h0 h1 hc hs he hp => general n x hi h0 h1 hc hs he hp p q e)

end
end GogMagog.FHMarkedInitial
