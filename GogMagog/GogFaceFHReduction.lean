import GogMagog.GogFaceFHInterpolation
import GogMagog.GogFacePfContraction

/-! The normalized Pfaffian satisfies the all-width single-vertex deletion
recurrence for the Fischer–Höngesberg unrestricted strict-row sum. -/
namespace GogMagog.GogFaceFHReduction
open Finset Schur IOTZProof GogFaceFHInterpolation GogFacePfContraction
open private twice_zero from GogMagog.IOTZPfUpdate
noncomputable section
variable {K : Type*} [Field K] [CharZero K]

def kernel (x : ℕ → K) (i j : ℕ) :=
  (x j-x i)/((x i+x j-x i*x j)*(1-x i*x j))

def d (x : ℕ → K) (t : Finset ℕ) (i : ℕ) :=
  (1-x i)/(x i)* ∏ j∈t.erase i,(1-x i+x i*x j)/(x i+x j-x i*x j)

def vertexPf (x : ℕ → K) (t : Finset ℕ) :=
  if Even t.card then recursivePf (kernel x) (t.card/2) t
  else del (fun _ => (1:K)) (recursivePf (kernel x) (t.card/2)) t

omit [CharZero K] in
private theorem skew (x : ℕ → K) (i j : ℕ) : kernel x i j = -kernel x j i := by
  unfold kernel
  rw [add_comm (x j) (x i),mul_comm (x j) (x i),←neg_div]
  ring

omit [CharZero K] [Field K] in
private theorem erase_image [DecidableEq K] (t : Finset ℕ) (x : ℕ → K) (hi : Set.InjOn x t) {j : ℕ} (hj : j∈t) :
    (t.image x).erase (x j) = (t.erase j).image x := by
  ext u
  constructor
  · intro h
    obtain ⟨un,hu⟩:=mem_erase.mp h
    obtain ⟨v,hv,rfl⟩:=mem_image.mp hu
    exact mem_image.mpr ⟨v,mem_erase.mpr ⟨fun eq => un (congrArg x eq),hv⟩,rfl⟩
  · intro h
    obtain ⟨v,hv,rfl⟩:=mem_image.mp h
    obtain ⟨vn,vt⟩:=mem_erase.mp hv
    exact mem_erase.mpr ⟨fun eq => vn (hi vt hj eq),mem_image_of_mem x vt⟩

omit [CharZero K] in
private theorem contraction (t : Finset ℕ) (x : ℕ → K) (hi : Set.InjOn x t)
    (h0 : ∀ i∈t,x i≠0) (h1 : ∀ i∈t,1-x i≠0) (hc : ∀ i∈t,1-2*x i≠0)
    (hs : ∀ i∈t,∀ j∈t,i≠j → x i+x j-x i*x j≠0)
    (he : ∀ i∈t,∀ j∈t,i≠j → 1-x i*x j≠0) (i : ℕ) (hit : i∈t) :
    d x t i = (-1:K)^t.card + (∏ j∈t,x j)⁻¹ -
      (-1:K)^t.card * (∑ j∈t, kernel x i j * GogFaceFHInterpolation.coeff t x j) := by
  classical
  let T:=t.image x
  have m0 : ∀ u∈T,u≠0 := by intro u h;obtain ⟨j,hj,rfl⟩:=mem_image.mp h;exact h0 _ hj
  have m1 : ∀ u∈T,1-u≠0 := by intro u h;obtain ⟨j,hj,rfl⟩:=mem_image.mp h;exact h1 _ hj
  have ux (u : K) (hu : u∈T.erase (x i)) : ∃ j∈t, i≠j ∧ x j=u := by
    obtain ⟨un,ut⟩:=mem_erase.mp hu
    obtain ⟨j,hj,rfl⟩:=mem_image.mp ut
    exact ⟨j,hj,fun h => un (congrArg x h.symm),rfl⟩
  have sv : ∀ u∈T.erase (x i),x i+u-x i*u≠0 := by
    intro u hu;obtain ⟨j,hj,n,rfl⟩:=ux u hu;exact hs _ hit _ hj n
  have ev : ∀ u∈T.erase (x i),1-x i*u≠0 := by
    intro u hu;obtain ⟨j,hj,n,rfl⟩:=ux u hu;exact he _ hit _ hj n
  have eq := kernel_column T (x i) (mem_image_of_mem _ hit) m0 m1 (hc _ hit) sv ev
  have wt (j : ℕ) (hj : j∈t) :
      GogFaceFHInterpolation.coeff T id (x j) = GogFaceFHInterpolation.coeff t x j := by
    unfold GogFaceFHInterpolation.coeff T
    rw [erase_image t x hi hj,prod_image (hi.mono (erase_subset j t))]
    rfl
  dsimp only [T] at eq
  rw [card_image_of_injOn hi,prod_image hi,sum_image hi,erase_image t x hi hit,
    prod_image (hi.mono (erase_subset i t))] at eq
  have se : (∑ j∈t,(x j-x i)/((x i+x j-x i*x j)*(1-x i*x j))*GogFaceFHInterpolation.coeff T id (x j)) =
      ∑ j∈t,kernel x i j*GogFaceFHInterpolation.coeff t x j := by
    apply sum_congr rfl;intro j hj;rw [wt j hj];rfl
  rw [se] at eq
  unfold d
  linear_combination eq

omit [CharZero K] in
private theorem del_contract (t : Finset ℕ) (x : ℕ → K) (A : Finset ℕ → K)
    (c p : K) (idn : ∀ i∈t,d x t i=c+p-c*(∑ j∈t,kernel x i j*GogFaceFHInterpolation.coeff t x j)) :
    del (d x t) A t = (c+p)*del (fun _ => 1) A t +
      c*(∑ j∈t,GogFaceFHInterpolation.coeff t x j * del (kernel x j) A t) := by
  unfold del
  simp only [mul_one,mul_sum]
  -- Distribute the column sum, then interchange its two finite indices.
  have eq :
      (∑ j∈t, ∑ i∈t,c*(GogFaceFHInterpolation.coeff t x j*(cofactorSign t i*kernel x j i*A (t.erase i)))) =
       ∑ i∈t, ∑ j∈t,c*(GogFaceFHInterpolation.coeff t x j*(cofactorSign t i*kernel x j i*A (t.erase i))) :=
    sum_comm
  rw [eq,←sum_add_distrib]
  apply sum_congr rfl;intro i hi
  rw [idn i hi]
  have below : (∑ j∈t,c*(GogFaceFHInterpolation.coeff t x j*(cofactorSign t i*kernel x j i*A (t.erase i)))) =
      -(cofactorSign t i*c*A (t.erase i))*(∑ j∈t,kernel x i j*GogFaceFHInterpolation.coeff t x j) := by
    rw [mul_sum]
    apply sum_congr rfl;intro j _
    rw [skew x j i]
    ring
  rw [below]
  ring

/-- The Pfaffian half of the deletion induction in both parities. -/
theorem normalized_deletion (t : Finset ℕ) (x : ℕ → K) (hn : t.Nonempty)
    (hi : Set.InjOn x t) (h0 : ∀ i∈t,x i≠0) (h1 : ∀ i∈t,1-x i≠0) (hc : ∀ i∈t,1-2*x i≠0)
    (hs : ∀ i∈t,∀ j∈t,i≠j → x i+x j-x i*x j≠0)
    (he : ∀ i∈t,∀ j∈t,i≠j → 1-x i*x j≠0) :
    del (d x t) (vertexPf x) t = ((∏ i∈t,x i)⁻¹-1)*vertexPf x t := by
  let p := (∏ i∈t,x i)⁻¹
  let c := (-1:K)^t.card
  have ct := del_contract t x (c:=c) (p:=p)
  have e := contraction t x hi h0 h1 hc hs he
  have st := column_sum t x hi h0 h1
  rcases Nat.even_or_odd t.card with ⟨s,sz⟩|⟨r,sz⟩
  · obtain ⟨r,rfl⟩ : ∃ r,s=r+1 := ⟨s-1,by have := hn.card_pos;omega⟩
    have size : t.card=2*(r+1) := by omega
    have par : Even t.card := ⟨r+1,by omega⟩
    have cs : c=1 := par.neg_one_pow
    let A := del (fun _ => (1:K)) (recursivePf (kernel x) r)
    have rest (j : ℕ) (hj : j∈t) : vertexPf x (t.erase j)=A (t.erase j) := by
      have n := card_erase_add_one hj
      have no : ¬Even (t.erase j).card := by rintro ⟨a,h⟩;omega
      simp only [vertexPf,if_neg no,show (t.erase j).card/2=r by omega];rfl
    have δ : del (d x t) (vertexPf x) t=del (d x t) A t := by
      unfold del;apply sum_congr rfl;intro j hj;rw [rest j hj]
    rw [δ,ct A e,cs,vertexPf,if_pos par,show t.card/2=r+1 by omega]
    have zero := congrFun (twice_zero (fun _ => (1:K)) (recursivePf (kernel x) r)) t
    change del (fun _ => (1:K)) A t=0 at zero
    rw [zero,mul_zero,zero_add,one_mul]
    have term (j : ℕ) (hj : j∈t) : GogFaceFHInterpolation.coeff t x j * del (kernel x j) A t =
        -GogFaceFHInterpolation.coeff t x j * recursivePf (kernel x) (r+1) t := by
      rw [show del (kernel x j) A t= -(1*recursivePf (kernel x) (r+1) t) from
        even_contract r t size (kernel x) (skew x) _ j hj]
      ring
    rw [sum_congr rfl term,←sum_mul,sum_neg_distrib]
    change (∑ j∈t,GogFaceFHInterpolation.coeff t x j)+c*p=1 at st
    rw [cs,one_mul] at st
    change _= (p-1)*_
    linear_combination -(recursivePf (kernel x) (r+1) t)*st
  · have size : t.card=2*r+1 := by omega
    have no : ¬Even t.card := by rintro ⟨a,h⟩;omega
    have cs : c= -1 := (show Odd t.card from ⟨r,size⟩).neg_one_pow
    let A := recursivePf (kernel x) r
    have rest (j : ℕ) (hj : j∈t) : vertexPf x (t.erase j)=A (t.erase j) := by
      have n := card_erase_add_one hj
      have yes : Even (t.erase j).card := ⟨r,by omega⟩
      simp only [vertexPf,if_pos yes,show (t.erase j).card/2=r by omega];rfl
    have δ : del (d x t) (vertexPf x) t=del (d x t) A t := by
      unfold del;apply sum_congr rfl;intro j hj;rw [rest j hj]
    rw [δ,ct A e,cs,vertexPf,if_neg no,show t.card/2=r by omega]
    have zs : (∑ j∈t,GogFaceFHInterpolation.coeff t x j*del (kernel x j) A t)=0 :=
      sum_eq_zero (fun j hj => by rw [show del (kernel x j) A t=0 from odd_kernel r t size (kernel x) (skew x) j hj,mul_zero])
    rw [zs,mul_zero,add_zero]
    change (-1+p)*_= (p-1)*_
    ring

end
end GogMagog.GogFaceFHReduction
