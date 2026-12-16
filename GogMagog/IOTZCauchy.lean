import GogMagog.IOTZ
import GogMagog.MagogDeterminant

/-! Cauchy–Pfaffian specialization of the unmarked even-rank determinant. -/
namespace GogMagog.IOTZProof
open Finset Matrix EvenDeterminants Schur
noncomputable section
variable {K : Type*} [Field K]

private def interleave (r : ℕ) : Equiv.Perm (Fin (2*r)) where
  toFun i := ⟨if i.val<r then 2*i.val else 2*(i.val-r)+1, by have := i.isLt; split <;> omega⟩
  invFun i := ⟨if i.val%2=0 then i.val/2 else r+i.val/2, by have := i.isLt; split <;> omega⟩
  left_inv i := by apply Fin.ext; dsimp; split <;> split <;> omega
  right_inv i := by apply Fin.ext; dsimp; split <;> split <;> omega

private theorem interleave_sign (r : ℕ) :
    Equiv.Perm.sign (interleave r) = (-1 : ℤˣ)^(r*(r-1)/2) := by
  let e : Col r ≃ Fin (2*r) := finSumFinEquiv.trans (finCongr (by omega))
  let h (i j : Fin (2*r)) : ℤˣ :=
    if i < j then (if interleave r i < interleave r j then 1 else -1) else 1
  have le (i : Fin r) : (e (.inl i)).val=i.val := rfl
  have re (i : Fin r) : (e (.inr i)).val=r+i.val := rfl
  have even (i : Fin r) : ((interleave r) (e (.inl i))).val=2*i.val := by
    change (if i.val<r then _ else _) = _; rw [if_pos i.isLt]; rfl
  have odd (i : Fin r) : ((interleave r) (e (.inr i))).val=2*i.val+1 := by
    change (if r+i.val<r then _ else _) = _
    rw [if_neg (by omega)]; simp [re]
  have ll (i j : Fin r) : h (e (.inl i)) (e (.inl j))=1 := by
    simp only [h,Fin.lt_def,le,even]; split_ifs <;> first | rfl | omega
  have rr (i j : Fin r) : h (e (.inr i)) (e (.inr j))=1 := by
    simp only [h,Fin.lt_def,re,odd]; split_ifs <;> first | rfl | omega
  have rl (i j : Fin r) : h (e (.inr i)) (e (.inl j))=1 := by
    simp only [h,Fin.lt_def,re,le,even,odd]; rw [if_neg (by have := j.isLt; omega)]
  have lr (i j : Fin r) : h (e (.inl i)) (e (.inr j)) = if j < i then -1 else 1 := by
    simp only [h,Fin.lt_def,re,le,even,odd]; rw [if_pos (by have := i.isLt; omega)]
    split_ifs <;> first | rfl | omega
  have cnt (i : Fin r) : (∏ j : Fin r, if j < i then (-1:ℤˣ) else 1) = (-1)^i.val := by
    rw [←prod_filter]
    have eq : (univ.filter fun j : Fin r => j < i) = Iio i := by ext; simp
    simp [eq,Fin.card_Iio]
  rw [Equiv.Perm.sign_eq_prod_prod_Ioi]
  have expand (i : Fin (2*r)) :
      (∏ j ∈ Ioi i, (if interleave r i < interleave r j then (1:ℤˣ) else -1)) =
        ∏ j, h i j := by
    change _ = ∏ j, (if i < j then _ else 1)
    rw [←prod_filter]
    congr 1; ext; simp
  simp_rw [expand]
  rw [←Equiv.prod_comp e]
  simp_rw [←Equiv.prod_comp e (h _),Fintype.prod_sum_type]
  simp only [ll,rr,rl,lr,cnt,prod_const_one,one_mul,mul_one,Finset.prod_pow_eq_pow_sum]
  congr 1
  calc
    _ = ∑ j ∈ range r, j := Fin.sum_univ_eq_sum_range id r
    _ = _ := sum_range_id r

theorem pair_fin (n : ℕ) (g : ℕ → ℕ → K) :
    pairProd n g = ∏ i : Fin n, ∏ j ∈ Ioi i, g i j := by
  unfold pairProd pairsProduct
  rw [← Fin.prod_univ_eq_prod_range]
  apply prod_congr rfl
  intro i _
  rw [← Fin.prod_univ_eq_prod_range]
  unfold directed
  change (∏ j : Fin n, if i < j then g i j else 1) = _
  rw [←prod_filter]
  congr 1; ext; simp

private theorem square_alternant (r : ℕ) (x : ℕ → K) :
    alternant r (fun i => x i^2) (fun _ => 1) x =
       (-1:K)^(r*(r-1)/2)*vand (2*r) x := by
  let V := vandermonde (fun i : Fin (2*r) => x i)
  have mat : (fun i j : Fin (2*r) => if j.val<r then (1:K)*(x i^2)^j.val
    else x i*(x i^2)^(j.val-r)) = V.submatrix id (interleave r) := by
    ext i j
    change (if _ then _ else _) = x i^(if j.val<r then 2*j.val else 2*(j.val-r)+1)
    split_ifs <;> simp only [←pow_mul,one_mul,pow_succ] <;> ring
  rw [alternant,mat,det_permute',interleave_sign,vand,pair_fin]
  simp [V,det_vandermonde]

/-- All even orders of the Cauchy–Pfaffian evaluation, in squared
spectral coordinates. -/
theorem cauchy_pf (r : ℕ) (x b : ℕ → K)
    (inj : ∀ i < 2*r, ∀ j<2*r, i≠j → x i^2 ≠ x j^2) :
    recursivePf (fun i j => (b j-b i)/(x j+x i)) r (range (2*r)) *
      pairProd (2*r) (fun i j => x j+x i) =
      (-1:K)^(r*(r-1)/2)*alternant r (fun i => x i^2) (fun _ => 1) b := by
  have h := iotz r (fun i => x i^2) (fun _ => 1) x (fun _ => 1) b inj
  have ne (i j : ℕ) (hi : i<2*r) (hj : j<2*r) (diff : i≠j) : x j-x i≠0 := by
    intro he; exact inj i hi j hj diff (by rw [sub_eq_zero.mp he])
  have sm (i j : ℕ) (hi : i<2*r) (hj : j<2*r) (diff : i≠j) : x j+x i≠0 := by
    intro he
    have n := eq_neg_of_add_eq_zero_left he
    exact inj i hi j hj diff (by rw [n]; ring)
  have dg : vand (2*r) x ≠ 0 := by
    rw [vand,pair_fin]
    exact prod_ne_zero_iff.mpr fun i _ => prod_ne_zero_iff.mpr fun j hj =>
      ne i j i.isLt j.isLt ((fun h => (show i<j from mem_Ioi.mp hj).ne (Fin.ext h)))
  have pf := rec_congr r (range (2*r)) (e:=fun i j =>
      ((1:K)*x j-x i*1)*(1*b j-b i*1)/(x j^2-x i^2)) (f:=fun i j => (b j-b i)/(x j+x i))
      (by
        intro i hi j hj lt
        have d0 := ne i j (mem_range.mp hi) (mem_range.mp hj) lt.ne
        have s0 := sm i j (mem_range.mp hi) (mem_range.mp hj) lt.ne
        dsimp only
        rw [sq_sub_sq]
        field_simp [d0,s0]; ring)
  have vd : vand (2*r) (fun i => x i^2) = vand (2*r) x * pairProd (2*r) (fun i j => x j+x i) := by
    simp only [vand,pair_fin,sq_sub_sq,Finset.prod_mul_distrib]; ring
  rw [pf,vd,square_alternant] at h
  apply (mul_right_inj' dg).mp
  linear_combination h
end
end GogMagog.IOTZProof
