import GogMagog.FHGeneralIdentity
import GogMagog.GogGeneralRepresentation

/-! In every parity the mark in the initial Pfaffian contributes exactly
one deleted vertex. -/
namespace GogMagog.FHMarkedExpansion
open Finset Schur IOTZProof ConcreteKernels Reflection GogFaceFHReduction
noncomputable section
variable {K : Type*} [Field K] [CharZero K]

def mark (n : ℕ) (x : ℕ → K) (p : K) (j : ℕ) :=
  if h : j<n then correction (fun i : Fin n => x i) p ⟨j,h⟩ else 0

/-- The exact one-vertex expansion, including the odd last-column sign. -/
theorem expand (n : ℕ) (x : ℕ → K) (p : K) :
    recursivePf (initialEdge (fun i : Fin n => x i) p) ((n+1)/2) (range (2*((n+1)/2))) =
    vertexPf x (range n)+del (mark n x p) (vertexPf x) (range n) := by
  let a:=mark n x p
  let E0:=GogFaceFHReduction.kernel x
  have edge {i j : ℕ} (hi : i<n) (hj : j<n) :
      initialEdge (fun i : Fin n => x i) p i j=E0 i j+(if Even n then a i-a j else 0) := by
    simp [initialEdge,a,mark,hi,hj,E0,GogFaceFHReduction.kernel,ConcreteKernels.C,E,S,
      mul_comm (1-x i*x j) (x i+x j-x i*x j)]
  have border {i : ℕ} (hi : i<n) :
      initialEdge (fun i : Fin n => x i) p i n=1+a i := by
    simp [initialEdge,a,mark,hi]
  rcases Nat.even_or_odd n with ⟨s,hs⟩|⟨r,hr⟩
  · have evenN : Even n := ⟨s,hs⟩
    cases s with
    | zero => obtain rfl : n=0 := by omega
              simp [vertexPf,recursivePf,del]
    | succ r =>
      have size : (range n).card=2*(r+1) := by rw [card_range];omega
      have half : (n+1)/2=r+1 := by omega
      have hp : recursivePf (initialEdge (fun i : Fin n => x i) p) (r+1) (range n)=
          recursivePf (fun i j => E0 i j+(a i*1-1*a j)) (r+1) (range n) := by
        apply rec_congr;intro i hi j hj _
        simp only [edge (mem_range.mp hi) (mem_range.mp hj),if_pos evenN,mul_one,one_mul]
      rw [half,show 2*(r+1)=n by omega,hp,pf_rank_two r _ size E0 a (fun _ => 1)]
      simp only [vertexPf,card_range,if_pos evenN,show n/2=r+1 by omega,E0]
      congr 1
      unfold del
      apply sum_congr rfl
      intro j hj
      have sz : ((range n).erase j).card=2*r+1 := by have e:=card_erase_add_one hj;omega
      have odd : ¬Even ((range n).erase j).card := by rintro ⟨v,hv⟩;omega
      rw [vertexPf,if_neg odd,show ((range n).erase j).card/2=r by omega]
      rfl
  · have oddN : ¬Even n := by rintro ⟨v,hv⟩;omega
    have sz : (range n).card=2*r+1 := by rw [card_range];omega
    have half : (n+1)/2=r+1 := by omega
    have hp : recursivePf (initialEdge (fun i : Fin n => x i) p) (r+1) (range (n+1))=
        recursivePf (lastEdge n E0 (fun i => 1+a i)) (r+1) (range (n+1)) := by
      apply rec_congr;intro i hi j hj ij
      have al : i<n := by have :=mem_range.mp hj;omega
      by_cases eq : j=n
      · subst j;rw [lastEdge,if_pos rfl,border al]
      · have jl : j<n := by have :=mem_range.mp hj;omega
        rw [lastEdge,if_neg eq,edge al jl,if_neg oddN,add_zero]
    rw [half,show 2*(r+1)=n+1 by omega,hp,range_succ,last_column r (range n) sz n (fun j h => mem_range.mp h)]
    simp only [vertexPf,card_range,if_neg oddN,show n/2=r by omega,E0]
    unfold del
    rw [←sum_add_distrib]
    apply sum_congr rfl
    intro j hj
    have js : ((range n).erase j).card=2*r := by have e:=card_erase_add_one hj;omega
    have jp : Even ((range n).erase j).card := ⟨r,by omega⟩
    rw [vertexPf,if_pos jp,show ((range n).erase j).card/2=r by omega]
    dsimp only [a]
    ring

end
end GogMagog.FHMarkedExpansion
