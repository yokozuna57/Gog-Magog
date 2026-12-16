import GogMagog.FHDeletionInduction
import GogMagog.GogFaceFHReduction

/-! Fischer–Höngesberg unrestricted Pfaffian identity at every rank.
The antisymmetrization and the Pfaffian are the original project definitions. -/
namespace GogMagog.FHGeneralIdentity
open Finset Schur Reflection IOTZProof GogFaceFHReduction FHDeletionInduction
open private labels from GogMagog.FHDeletionInduction
noncomputable section
variable {K : Type*} [Field K] [CharZero K]

private theorem finite_labels (n : ℕ) : labels (fun i : Fin n => i.val)=range n := by
  ext a
  simp only [labels,mem_image,mem_univ,true_and,mem_range]
  exact ⟨fun ⟨i,e⟩ => e ▸ i.isLt,fun h => ⟨⟨a,h⟩,rfl⟩⟩

omit [CharZero K] in
private theorem cap (n : ℕ) (x : ℕ → K) :
    vertexPf x (range n) = recursivePf (ConcreteKernels.initialEdge (fun i : Fin n => x i) 0)
      ((n+1)/2) (range (2*((n+1)/2))) := by
  let e:=ConcreteKernels.initialEdge (fun i : Fin n => x i) 0
  have interior {i j : ℕ} (hi : i<n) (hj : j<n) : e i j=GogFaceFHReduction.kernel x i j := by
    simp [e,ConcreteKernels.initialEdge,ConcreteKernels.correction,hi,hj,GogFaceFHReduction.kernel,
      ConcreteKernels.C,E,S,mul_comm (1-x i*x j) (x i+x j-x i*x j)]
  have border {i : ℕ} (hi : i<n) : e i n=1 := by
    simp [e,ConcreteKernels.initialEdge,ConcreteKernels.correction,hi]
  rcases Nat.even_or_odd n with ⟨r,nr⟩|⟨r,nr⟩
  · have h : Even n := ⟨r,nr⟩
    have d : n/2=r := by omega
    have d' : (n+1)/2=r := by omega
    simp only [vertexPf,card_range,if_pos h,d,d',show 2*r=n by omega]
    apply rec_congr
    intro i hi j hj _
    exact (interior (mem_range.mp hi) (mem_range.mp hj)).symm
  · have h : ¬Even n := by rintro ⟨u,hu⟩;omega
    have d : n/2=r := by omega
    have d' : (n+1)/2=r+1 := by omega
    have sz : (range n).card=2*r+1 := by rw [card_range];omega
    rw [vertexPf,card_range,if_neg h,d,d',show 2*(r+1)=n+1 by omega]
    rw [←last_column r (range n) sz n (fun i hi => mem_range.mp hi) (GogFaceFHReduction.kernel x) (fun _ => (1:K)),←range_succ]
    apply rec_congr
    intro i hi j hj ij
    have al : i<n := by have b:=mem_range.mp hj; omega
    by_cases eq : j=n
    · subst j;rw [lastEdge,if_pos rfl];exact (border al).symm
    · have jl : j<n := by have :=mem_range.mp hj;omega
      rw [lastEdge,if_neg eq];exact (interior al jl).symm

theorem general (n : ℕ) (x : ℕ → K) (hi : Set.InjOn x (range n))
    (h0 : ∀ i∈range n,x i≠0) (h1 : ∀ i∈range n,1-x i≠0)
    (hc : ∀ i∈range n,1-2*x i≠0)
    (hs : ∀ i∈range n,∀ j∈range n,i≠j → S (x i) (x j)≠0)
    (he : ∀ i∈range n,∀ j∈range n,i≠j → E (x i) (x j)≠0)
    (hp : ∀ t⊆range n,t.Nonempty → 1-∏i∈t,x i≠0) :
    FH.U (fun i : Fin n => x i)=FH.pfSide (fun i : Fin n => x i) := by
  let l:=fun i : Fin n => i.val
  have hl : StrictMono l := fun _ _ h => h
  have base : vertexPf x ∅=1 := by simp [vertexPf,recursivePf]
  have rec (t : Finset ℕ) (ht : t⊆range n) (hn : t.Nonempty) :
      del (entry x t) (vertexPf x) t=((∏i∈t,x i)⁻¹-1)*vertexPf x t :=
    normalized_deletion t x hn (hi.mono ht) (fun i h => h0 i (ht h)) (fun i h => h1 i (ht h))
      (fun i h => hc i (ht h)) (fun i h j hj => hs i (ht h) j (ht hj))
      (fun i h j hj => he i (ht h) j (ht hj))
  have idn := identify x (vertexPf x) base (range n) h0 h1 hs hp rec l hl ((finite_labels n).le)
  rw [finite_labels n] at idn
  change FH.U (x ∘ l)=_
  rw [idn,cap,FH.pfSide]
  congr 1
  unfold FHDeletionInduction.factor
  rw [show pairsProduct (range n) (fun i j => S (x i) (x j))=GogFold.pair (fun i : Fin n => x i) S from
    pair_fin n (fun i j => S (x i) (x j)),←Fin.prod_univ_eq_prod_range]

end
end GogMagog.FHGeneralIdentity
