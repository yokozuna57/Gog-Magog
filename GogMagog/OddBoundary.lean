import GogMagog.IOTZOddCoordinates

/-! Append a physical vertex of coordinate one. The even boundary factor
reduces to the odd one after eliminating a rank-two update. -/
namespace GogMagog.IOTZProof
open Finset Schur EvenDeterminants Reflection ConcreteKernels
noncomputable section
variable {K : Type*} [Field K]

open private del_congr del_add twice_zero from GogMagog.IOTZPfUpdate
open private pairs from GogMagog.ConcreteKernels

theorem border_update [CharZero K] (r : ℕ) (e : ℕ → ℕ → K) (b : ℕ → K) :
    let n:=2*r+1
    recursivePf (lastEdge n (fun i j => e i j+(b i-b j)) b) (r+1) (range (n+1)) =
      recursivePf (lastEdge n e b) (r+1) (range (n+1)) := by
  intro n
  rw [range_succ,last_column r _ (card_range n) n (fun _ hi => mem_range.mp hi),
    last_column r _ (card_range n) n (fun _ hi => mem_range.mp hi)]
  cases r with
  | zero => rfl
  | succ r =>
    let t := range n
    let P := recursivePf e (r+1)
    let B := del b (del (fun _ => 1) (recursivePf e r))
    have eq (j : ℕ) (hj : j∈t) := pf_rank_two r (t.erase j)
      (by rw [card_erase_of_mem hj]; dsimp [t,n];simp) e b (fun _ => 1)
    have h := del_congr t b (B:=fun s => P s+B s) (fun j hj => by simpa only [mul_one,one_mul] using eq j hj)
    rw [del_add] at h
    have zero : del b B t=0 := congrFun (twice_zero b (del (fun _ => 1) (recursivePf e r))) t
    simpa only [zero,add_zero] using h

def withLast (n : ℕ) (z : ℕ → K) (x : K) (i : ℕ) := if i=n then x else z i

private theorem erase_to_if {ι : Type*} [Fintype ι] [DecidableEq ι] (j : ι) (f : ι → K) :
    (∏ i ∈ univ.erase j, f i) = ∏ i, (if i=j then 1 else f i) := by
  rw [←prod_erase_mul (s:=univ) (fun i => if i=j then (1:K) else f i) (mem_univ j)]
  simp only [if_pos rfl,if_true,mul_one]
  apply prod_congr rfl; intro i hi; rw [if_neg (mem_erase.mp hi).1]

theorem correction_last (n : ℕ) (z : ℕ → K) (p : K) (j : Fin n) :
    correction (fun i : Fin (n+1) => withLast n z 1 i) p j.castSucc =
      correction (fun i : Fin n => z i) p j := by
  let F := fun q : Fin (n+1) =>
    D (z j) (withLast n z 1 q.val) / S (z j) (withLast n z 1 q.val)
  have fj : withLast n z 1 j.castSucc.val=z j := if_neg j.isLt.ne
  have hne : Fin.last n≠j.castSucc := fun e => j.isLt.ne (congrArg Fin.val e.symm)
  have last : F (Fin.last n)=1 := by simp [F,withLast,D,S]
  rw [correction,correction,fj]
  congr 1
  change (∏ i ∈ univ.erase j.castSucc, F i)=_
  rw [erase_to_if,erase_to_if,Fin.prod_univ_castSucc,if_neg hne,last,mul_one]
  apply prod_congr rfl; intro i _
  simp [F,withLast,i.isLt.ne]

theorem pf_remove_last [CharZero K] (r : ℕ) (z : ℕ → K) (p : K)
    (h1 : ∀ i<2*r+1, 1-z i≠0) :
    let n := 2*r+1
    recursivePf (initialEdge (fun i : Fin (n+1) => withLast n z 1 i) p) (r+1) (range (n+1)) =
    recursivePf (initialEdge (fun i : Fin n => z i) p) (r+1) (range (n+1)) := by
  intro n
  let e := fun i j => (z j-z i)/ConcreteKernels.C (z i) (z j)
  let d := fun i => if h:i<n then correction (fun j : Fin n => z j) p ⟨i,h⟩ else 0
  let b := fun i => 1+d i
  have pos : Even (n+1) := ⟨r+1,by dsimp [n];omega⟩
  have neg : ¬Even n := by rintro ⟨s,hs⟩; dsimp [n] at hs;omega
  have co (i : ℕ) (hi : i<n) : correction (fun j : Fin (n+1) => withLast n z 1 j) p ⟨i,by omega⟩ = d i :=
    by rw [show d i = correction (fun j : Fin n => z j) p ⟨i,hi⟩ from dif_pos hi]; exact correction_last n z p ⟨i,hi⟩
  have last : correction (fun j : Fin (n+1) => withLast n z 1 j) p (Fin.last n)=0 := by
    simp [correction,withLast]
  calc
    _ = recursivePf (lastEdge n (fun i j => e i j+(b i-b j)) b) (r+1) (range (n+1)) := by
      apply rec_congr; intro i hi j hj ij
      have jj : j<n+1 := mem_range.mp hj
      have ii : i<n := by omega
      simp only [initialEdge,dif_pos (show i<n+1 by omega),dif_pos jj,pos,if_true,
        co i ii,lastEdge,b,e]
      rw [show withLast n z 1 i=z i from if_neg ii.ne]
      by_cases jn : j=n
      · subst j
        change _ + (d i-correction _ p (Fin.last n)) = _
        rw [last]; simp [withLast,ConcreteKernels.C,E,S,div_self (h1 i ii)]
      · have jl : j<n := by omega
        rw [show withLast n z 1 j=z j from if_neg jn,if_neg jn]
        rw [co j jl]
        ring
    _ = _ := (border_update r e b).trans (by
      apply rec_congr; intro i hi j hj ij
      have jj := mem_range.mp hj
      have ii : i<n := by omega
      by_cases jn : j=n
      · subst j; simp [lastEdge,initialEdge,ii,d,b,n]
      · have jl : j<n := by omega
        simp only [lastEdge,show j≠2*r+1 from jn,if_false,initialEdge,dif_pos ii,dif_pos jl,neg,if_neg,add_zero,e])
theorem initial_natural (n : ℕ) (z : ℕ → K) (p : K) :
    initialFactor (fun i : Fin n => z i) p =
      pairProd n (fun i j => ConcreteKernels.C (z i) (z j)) /
        (vand n z * ∏ i ∈ range n, (1-p*z i)) *
        recursivePf (initialEdge (fun i : Fin n => z i) p) ((n+1)/2) (range (2*((n+1)/2))) := by
  simp only [initialFactor,pairs,MagogDeterminant.delta,vand,pair_fin,←Fin.prod_univ_eq_prod_range]

theorem initial_remove_last [CharZero K] (r : ℕ) (z : ℕ → K) (p : K)
    (h1 : ∀ i<2*r+1,1-z i≠0) :
    let n := 2*r+1
    initialFactor (fun i : Fin (n+1) => withLast n z 1 i) p =
      initialFactor (fun i : Fin n => z i) p / (1-p) := by
  intro n
  let x:=withLast n z 1
  let U:=∏ i ∈ range n, (1-z i)
  have un : U≠0 := prod_ne_zero_iff.mpr (fun i hi => h1 i (mem_range.mp hi))
  have at_i (i : ℕ) (hi : i<n) : x i=z i := if_neg hi.ne
  have last : x n=1 := if_pos rfl
  have pc : pairProd (n+1) (fun i j => ConcreteKernels.C (x i) (x j)) =
      U*pairProd n (fun i j => ConcreteKernels.C (z i) (z j)) := by
    rw [pair_succ]; congr 1
    · apply prod_congr rfl; intro i hi; rw [at_i i (mem_range.mp hi),last]; simp [ConcreteKernels.C,E,S]
    · apply pairs_congr; intro i hi j hj _; rw [at_i i (mem_range.mp hi),at_i j (mem_range.mp hj)]
  have vd : vand (n+1) x = U*vand n z := by
    rw [vand,pair_succ]; congr 1
    · apply prod_congr rfl; intro i hi; rw [at_i i (mem_range.mp hi),last]
    · apply pairs_congr; intro i hi j hj _; rw [at_i i (mem_range.mp hi),at_i j (mem_range.mp hj)]
  have pp : (∏ i ∈ range (n+1), (1-p*x i)) = (∏ i ∈ range n, (1-p*z i))*(1-p) := by
    rw [prod_range_succ,last,mul_one]; congr 1
    apply prod_congr rfl; intro i hi; rw [at_i i (mem_range.mp hi)]
  rw [initial_natural,initial_natural]
  change pairProd (n+1) (fun i j => ConcreteKernels.C (x i) (x j)) / (vand (n+1) x * _) * _ = _
  rw [pc,vd,pp]
  have lo : (n+1)/2=r+1 := by dsimp [n];omega
  have hi : (n+1+1)/2=r+1 := by dsimp [n];omega
  have sz : 2*(r+1)=n+1 := by dsimp [n];omega
  rw [lo,hi,sz,pf_remove_last r z p h1]
  rw [show ∀ B C : K, U*B*(C*(1-p))=U*((B*C)*(1-p)) from fun _ _ => by ring]
  rw [mul_div_mul_left _ _ un,←div_div]
  ring

theorem numerator_remove_last [CharZero K] (r : ℕ) (z : ℕ → K) (p : K)
    (h1 : ∀ i<2*r+1,1-z i≠0) (hp : 1-p≠0) :
    let n := 2*r+1
    initialNumerator (fun i : Fin (n+1) => withLast n z 1 i) p =
      initialNumerator (fun i : Fin n => z i) p := by
  intro n
  unfold initialNumerator
  rw [initial_remove_last r z p h1, Fin.prod_univ_castSucc]
  have small (i : Fin n) : withLast n z 1 i.castSucc.val=z i := if_neg i.isLt.ne
  have last : withLast n z 1 (Fin.last n).val = 1 := if_pos rfl
  simp_rw [small,last]
  simp [v,bar,Reflection.boundary,div_eq_mul_inv,mul_left_comm,mul_comm,mul_assoc,hp]
  exact Or.inl rfl

end
end GogMagog.IOTZProof
