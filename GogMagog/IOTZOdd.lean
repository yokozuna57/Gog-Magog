import GogMagog.IOTZNodePf

/-! Odd Cauchy–Pfaffian: a reciprocal change of coordinates puts the
auxiliary spectral point at zero, so its cofactor is taken inside K. -/
namespace GogMagog.IOTZProof
open Matrix Finset Schur EvenDeterminants
noncomputable section
variable {K : Type*} [Field K]

private theorem reverse_sign (m : ℕ) : Equiv.Perm.sign (Fin.revPerm (n:=m)) =
    (-1:ℤˣ)^(m*(m-1)/2) := by
  rw [Equiv.Perm.sign_eq_prod_prod_Ioi]
  have f (i : Fin m) : (∏ j ∈ Ioi i, if Fin.revPerm i < Fin.revPerm j then (1:ℤˣ) else -1) =
      (-1)^i.rev.val := by
    calc
      _ = ∏ _j ∈ Ioi i, (-1:ℤˣ) := by
        apply prod_congr rfl; intro j hj
        have h : ¬i.rev < j.rev := by
          have l : i.val < j.val := (show i < j from mem_Ioi.mp hj)
          change ¬ i.rev.val < j.rev.val
          simp only [Fin.val_rev]; have := i.isLt; have := j.isLt; omega
        exact if_neg h
      _ = _ := by simp only [prod_const,Fin.card_Ioi,Fin.val_rev]; congr 1; omega
  simp only [f,prod_pow_eq_pow_sum]
  congr 1
  calc
    _ = ∑ i : Fin m,i.val := Equiv.sum_comp Fin.revPerm (fun i : Fin m => i.val)
    _ = ∑ j ∈ range m,j := Fin.sum_univ_eq_sum_range id m
    _ = _ := sum_range_id m

private def reverseBoth (r : ℕ) : Equiv.Perm (OddCol r) := Equiv.Perm.sumCongr Fin.revPerm Fin.revPerm

private theorem reverseBoth_sign (r : ℕ) : Equiv.Perm.sign (reverseBoth r)=(-1:ℤˣ)^r := by
  simp only [reverseBoth,Equiv.Perm.sign_sumCongr,reverse_sign,Nat.add_sub_cancel]
  have h : (r+1)*r/2 = r*(r-1)/2+r := by
    simpa [Nat.choose_two_right,Nat.add_comm] using Nat.choose_succ_succ r 1
  rw [h,pow_add,←mul_assoc,←mul_pow]; simp

def oddAlternant (r : ℕ) (x b : ℕ → K) : K :=
  (of fun (i : OddCol r) => Sum.elim (fun j : Fin r => x (oddIndex r i)^j.val)
    (fun j : Fin (r+1) => b (oddIndex r i)*x (oddIndex r i)^j.val)).det

private def invNode (n : ℕ) (x : ℕ → K) (i : ℕ) := if i=n then 0 else (x i)⁻¹
private def endZero (n : ℕ) (b : ℕ → K) (i : ℕ) := if i=n then 0 else b i

private theorem reduce_dummy_det (r : ℕ) (x b : ℕ → K) (nz : ∀ i<2*r+1,x i≠0) :
    let n := 2*r+1
    (∏ i ∈ range n,x i)^(2*r)*
      alternant (r+1) (fun i => (invNode n x i)^2) (fun _ => 1) (endZero n b) =
        -((-1:K)^r)*oddAlternant r (fun i => x i^2) b := by
  intro n
  let A : Matrix (Fin (n+1)) (Fin (n+1)) K := of fun i j =>
    if j.val<r+1 then 1*((invNode n x i)^2)^j.val else endZero n b i*((invNode n x i)^2)^(j.val-(r+1))
  change _*A.det=_
  have last : A.det = -(A.submatrix Fin.castSucc Fin.succ).det := by
    rw [det_succ_row A (Fin.last n),sum_eq_single 0]
    · have od : Odd n := ⟨r,rfl⟩
      simp [A,invNode,Fin.succAbove_zero,od.neg_one_pow]
    · intro j _ j0
      have jv : j.val≠0 := fun h => j0 (Fin.ext h)
      simp [A,invNode,endZero,jv]
    · simp
  rw [last,mul_neg]
  let e := oddIndex r
  let M := (A.submatrix Fin.castSucc Fin.succ).submatrix e e
  let O : Matrix (OddCol r) (OddCol r) K := of fun i => Sum.elim
    (fun j : Fin r => (x (e i)^2)^j.val) (fun j : Fin (r+1) => b (e i)*(x (e i)^2)^j.val)
  have xx (i : Fin n) (j : ℕ) (hj : j≤r) :
      (x i)^(2*r)*(((x i)⁻¹)^2)^j = (x i^2)^(r-j) := by
    rw [←pow_mul,inv_pow,←div_eq_mul_inv,←pow_mul]
    apply (div_eq_iff (pow_ne_zero _ (nz _ i.isLt))).mpr
    rw [←pow_add]; congr 1; omega
  have scaled : of (fun i j => (x (e i))^(2*r)*M i j) = O.submatrix id (reverseBoth r) := by
    ext i j
    have ix : (e i).val≠n := (e i).isLt.ne
    rcases j with j|j
    · change (x (e i))^(2*r)*(if j.val+1<r+1 then 1*(invNode n x (e i)^2)^(j.val+1) else _) =
        (x (e i)^2)^j.rev.val
      rw [if_pos (by have := j.isLt; omega),one_mul,invNode,if_neg ix,xx _ _ (by have := j.isLt; omega)]
      simp [Fin.val_rev]
    · change (x (e i))^(2*r)*(if r+j.val+1<r+1 then _ else endZero n b (e i)*
        (invNode n x (e i)^2)^(r+j.val+1-(r+1))) = b (e i)*(x (e i)^2)^j.rev.val
      rw [if_neg (by omega),endZero,if_neg ix,invNode,if_neg ix,show r+j.val+1-(r+1)=j.val by omega,
        mul_left_comm,xx _ _ (Nat.le_of_lt_succ j.isLt)]
      simp [Fin.val_rev]
  have h := congrArg det scaled
  rw [det_mul_column,det_permute',reverseBoth_sign] at h
  have p : (∏ i : OddCol r,(x (e i))^(2*r))=(∏ i ∈ range n,x i)^(2*r) := by
    rw [Finset.prod_pow,Equiv.prod_comp e (fun i : Fin n => x i.val),Fin.prod_univ_eq_prod_range]
  rw [p,show M.det=(A.submatrix Fin.castSucc Fin.succ).det from det_submatrix_equiv_self ..] at h
  simp [h,O,e,oddAlternant]

/-- Odd-order Cauchy–Pfaffian with unmarked border bᵢ and precisely the
ordered two-block determinant delivered by the (A5) reduction. -/
theorem cauchy_pf_odd (r : ℕ) (x b : ℕ → K) (nz : ∀ i<2*r+1,x i≠0)
    (distinct : ∀ i<2*r+1, ∀ j<2*r+1, i≠j → x i^2≠x j^2) :
    let n := 2*r+1
    recursivePf (lastEdge n (fun i j => (b j-b i)/(x j+x i)) b) (r+1) (range (n+1)) *
      pairProd n (fun i j => x j+x i) =
        (-1:K)^(r*(r-1)/2)*oddAlternant r (fun i => x i^2) b := by
  intro n
  let y := invNode n x
  let v := endZero n b
  let e := lastEdge n (fun i j => (b j-b i)/(x j+x i)) b
  let u := fun j => if j=n then (-1:K) else x j
  let W := ∏ i ∈ range n,x i
  let B := pairProd n (fun i j => x j+x i)
  let P := recursivePf e (r+1) (range (n+1))
  let O := oddAlternant r (fun i => x i^2) b
  have w0 : W≠0 := prod_ne_zero_iff.mpr (fun i hi => nz i (mem_range.mp hi))
  have i0 (j : ℕ) (hj : j<n) : y j^2≠0 := by simp [y,invNode,hj.ne,nz _ hj]
  have inj : ∀ i<2*(r+1), ∀ j<2*(r+1), i≠j → y i^2≠y j^2 := by
    intro i hi j hj ij
    change i<n+1 at hi; change j<n+1 at hj
    by_cases ie : i=n
    · subst i; have jl : j<n := by omega
      simpa [y,invNode, jl.ne] using (i0 j jl).symm
    by_cases je : j=n
    · subst j; have il : i<n := by omega
      simpa [y,invNode, il.ne] using i0 i il
    have il : i<n := by omega
    have jl : j<n := by omega
    simp only [y,invNode,if_neg ie,if_neg je,inv_pow]
    exact fun h => distinct i il j jl ij (inv_inj.mp h)
  have c := cauchy_pf (r+1) y v inj
  have edge := rec_congr (r+1) (range (n+1))
    (e:=fun i j => (v j-v i)/(y j+y i)) (f:=fun i j => u i*u j*e i j) (by
      intro i hi j hj lt
      have ie : i<n := by have := mem_range.mp hj; omega
      by_cases jn : j=n
      · subst j; simp [u,e,lastEdge,y,invNode,v,endZero,ie.ne]; ring
      · have je : j<n := by have := mem_range.mp hj; omega
        have bne : x j+x i≠0 := by
          intro z; exact distinct i ie j je lt.ne (by rw [eq_neg_of_add_eq_zero_left z]; ring)
        have xi := nz i ie
        have xj := nz j je
        simp only [u,e,lastEdge,y,invNode,v,endZero,if_neg ie.ne,if_neg jn]
        rw [inv_add_inv xj xi]
        field_simp [xi,xj,bne]; ring)
  rw [SchurReflection.vertex_factors (r+1) _ (by simp [n];omega)] at edge
  have Pu : (∏ i ∈ range (n+1),u i)= -W := by
    rw [prod_range_succ]; simp only [u,if_pos rfl,mul_neg_one]
    congr 1; apply prod_congr rfl; intro i hi; rw [if_neg (mem_range.mp hi).ne]
  rw [Pu] at edge
  have sums : pairProd (n+1) (fun i j => y j+y i) = B/W^n := by
    rw [pair_succ]
    have a : (∏ i ∈ range n, (y n+y i))=W⁻¹ := by
      dsimp [W]; rw [←prod_inv_distrib]; apply prod_congr rfl; intro i hi
      simp [y,invNode,(mem_range.mp hi).ne]
    have b' : pairProd n (fun i j => y j+y i) = B/W^(n-1) := by
      have hh : pairProd n (fun i j => y j+y i) =
          pairProd n (fun i j => (x j+x i)/(x i*x j)) := by
        apply pairs_congr; intro i hi j hj _
        have xi := nz _ (mem_range.mp hi)
        have xj := nz _ (mem_range.mp hj)
        simp [y,invNode,(mem_range.mp hi).ne,(mem_range.mp hj).ne]
        field_simp; ring
      rw [hh,←pair_vertices n x]; simp [B,pair_fin,prod_div_distrib]
    rw [a,b',show W^n=W^(n-1)*W by rw [←pow_succ]; congr 1]
    simp [div_eq_mul_inv,mul_comm,mul_left_comm,mul_assoc]
  have alt := reduce_dummy_det r x b nz
  change W^(2*r)*alternant (r+1) (fun i => y i^2) (fun _ => 1) v = -((-1:K)^r)*O at alt
  change recursivePf (fun i j => (v j-v i)/(y j+y i)) (r+1) (range (n+1)) * pairProd (n+1) (fun i j => y j+y i) = _ at c
  rw [edge,sums] at c
  change (-W)*P*(B/W^n)=_ at c
  have sig : (-1:K)^((r+1)*(r+1-1)/2)=(-1)^(r*(r-1)/2)*(-1)^r := by
    rw [←pow_add]
    congr 1
    simpa [Nat.choose_two_right,Nat.add_comm] using Nat.choose_succ_succ r 1
  rw [sig] at c
  have pe : W^n=W^(2*r)*W := pow_succ _ _
  rw [pe] at c
  field_simp [w0] at c
  change P*B = (-1:K)^(r*(r-1)/2)*O
  have ss : (-1:K)^r*(-1)^r=1 := by rw [←mul_pow]; simp
  obtain c' := (mul_right_inj' w0).mp (show W*(-(P*B)) =
      W*(((-1:K)^(r*(r-1)/2)*(-1)^r)*(W^(2*r)*alternant (r+1) (fun i => y i^2) (fun _ => 1) v)) by
    linear_combination c)
  rw [alt] at c'
  linear_combination -c' + ((-1:K)^(r*(r-1)/2)*O)*ss
end
end GogMagog.IOTZProof
