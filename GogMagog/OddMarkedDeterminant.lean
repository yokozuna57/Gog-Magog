import GogMagog.OddMarkedPfaffian

/-! The homogeneous even determinant at the extra vertex, including its
nonzero cofactor which is exactly the odd marked determinant. -/
namespace GogMagog.OddSpecialization
open Finset Matrix Schur IOTZProof Reflection EvenDeterminants ConcreteKernels
noncomputable section
variable {K : Type*} [Field K] [CharZero K]

private def rowPower (r j : ℕ) (u : K) := (1-u)^(3*j)*u^(2*(r-j))
private def cleared (r j : ℕ) (t u : K) :=
  if j<r+1 then (1-t*u^2)*rowPower r j u else u*rowPower r (j-(r+1)) u

private def bigMatrix (r : ℕ) (t : K) (y : ℕ → K) : Matrix (Fin (2*r+1+1)) (Fin (2*r+1+1)) K :=
  of fun i j => cleared r j.val t (y i.val)

/-- The r ordinary columns followed by r+1 marked boundary columns in the
odd determinant of (A3). The spectral variable of a row is y, and t=P(P−1). -/
def oddH (r : ℕ) (t : K) (y : ℕ → K) : K :=
  (of fun (i j : Fin (2*r+1)) => if j.val<r then (1-t*(y i)^2)*J (y i)^j.val
      else y i*J (y i)^(j.val-r)).det

omit [CharZero K] in
private theorem rowPower_eq {r j : ℕ} (hj : j≤r) (u : K) (hu : u≠0) :
    rowPower r j u=u^(2*r)*(J u)^j := by
  unfold rowPower J
  rw [div_pow,←pow_mul,←pow_mul,←mul_div_assoc]
  apply (eq_div_iff (pow_ne_zero _ hu)).mpr
  rw [mul_assoc,←pow_add,show 2*(r-j)+2*j=2*r by omega,mul_comm]

omit [CharZero K] in
private theorem big_eq (r : ℕ) (t : K) (y : ℕ → K) (nz : ∀ i<2*(r+1),y i≠0) :
    (bigMatrix r t y).det = (∏ i ∈ range (2*(r+1)),y i)^(2*r)*H (r+1) t y := by
  let M : Matrix (Fin (2*(r+1))) (Fin (2*(r+1))) K := fun i j =>
    if j.val<r+1 then (1-t*(y i)^2)*J (y i)^j.val else y i*J (y i)^(j.val-(r+1))
  have eq : bigMatrix r t y = of (fun i j => y i.val^(2*r)* M i j) := by
    ext i j
    change cleared r j.val t (y i.val) = _ * (if j.val<r+1 then _ else _)
    unfold cleared
    have ne := nz i i.isLt
    by_cases e : j.val<r+1
    · rw [if_pos e,if_pos e,rowPower_eq (by omega) _ ne];ring
    · rw [if_neg e,if_neg e,rowPower_eq (by have := j.isLt; omega) _ ne];ring
  calc
    _ = (of (fun i j : Fin (2*(r+1)) => y i.val^(2*r)*M i j)).det := congrArg Matrix.det eq
    _ = (∏ i : Fin (2*(r+1)), y i.val^(2*r))*M.det := det_mul_column _ M
    _ = _ := by rw [Finset.prod_pow,Fin.prod_univ_eq_prod_range];rfl

omit [CharZero K] in
private theorem big_last (r : ℕ) (t : K) (y : ℕ → K) (nz : ∀ i<2*r+1,y i≠0) :
    let n:=2*r+1
    let Y:=withLast n y 0
    (bigMatrix r t Y).det = (-1:K)^(n+r) * ((∏ i ∈ range n,y i)^(2*r)) * oddH r t y := by
  intro n Y
  let A:=bigMatrix r t Y
  let c : Fin (n+1) := ⟨r,by dsimp [n];omega⟩
  have last : Y n=0 := if_pos rfl
  have at_i (i : Fin n) : Y i.val=y i := if_neg i.isLt.ne
  have ac : A (Fin.last n) c=1 := by simp [A,bigMatrix,cleared,rowPower,c,last]
  have aj (j : Fin (n+1)) (ne : j≠c) : A (Fin.last n) j=0 := by
    have jn : j.val≠r := fun e => ne (Fin.ext e)
    change cleared r j.val t (Y n)=0
    rw [last]; unfold cleared; split_ifs with h
    · simp [rowPower,zero_pow (show 2*(r-j.val)≠0 by omega)]
    · simp
  have co : A.det = (-1:K)^(n+r)*(A.submatrix Fin.castSucc c.succAbove).det := by
    rw [det_succ_row A (Fin.last n),sum_eq_single c]
    · rw [ac,mul_one,Fin.succAbove_last]; rfl
    · intro j _ ne; rw [aj j ne,mul_zero,zero_mul]
    · simp
  let B : Matrix (Fin n) (Fin n) K := of fun i j =>
    if j.val<r then (1-t*(y i)^2)*J (y i)^j.val else y i*J (y i)^(j.val-r)
  have sub : A.submatrix Fin.castSucc c.succAbove = of (fun i j => y i.val^(2*r)*B i j) := by
    ext i j
    change cleared r (c.succAbove j).val t (Y i.val) = _ * (if j.val<r then _ else _)
    rw [at_i]
    by_cases l : j.val<r
    · have lc : j.castSucc<c := l
      rw [Fin.succAbove_of_castSucc_lt _ _ lc,if_pos l]
      change cleared r j.val t (y i) = _
      rw [cleared,if_pos (by omega),rowPower_eq (by omega) _ (nz i i.isLt)]
      ring
    · have lc : c≤j.castSucc := Nat.le_of_not_gt l
      rw [Fin.succAbove_of_le_castSucc _ _ lc,if_neg l]
      change cleared r (j.val+1) t (y i)=_
      rw [cleared,if_neg (by omega),show j.val+1-(r+1)=j.val-r by omega,rowPower_eq (by have := j.isLt; dsimp [n] at *; omega) _ (nz _ i.isLt)]
      ring
  rw [co,sub,det_mul_column,Finset.prod_pow,Fin.prod_univ_eq_prod_range]
  change _=_;rw [mul_assoc];rfl

omit [CharZero K] in
private theorem big_spec (r : ℕ) {t : LaurentSeries K} {a : K} {u : ℕ → LaurentSeries K} {b : ℕ → K}
    (ht : Specializes t a) (h : ∀ i,Specializes (u i) (b i)) :
    Specializes (bigMatrix r t u).det (bigMatrix r a b).det := by
  apply Specializes.det; intro i j
  have pw (d : ℕ) : Specializes (rowPower r d (u i.val)) (rowPower r d (b i.val)) :=
    ((Specializes.one.sub (h i)).pow _).mul ((h i).pow _)
  change Specializes (cleared r j.val t _) (cleared r j.val a _)
  unfold cleared; split_ifs
  · exact (Specializes.one.sub (ht.mul ((h i).pow 2))).mul (pw _)
  · exact (h i).mul (pw _)

theorem A3_odd {r : ℕ} {z : ℕ → K} {p : K} (R : Regular (2*r+1) z p) :
    let n:=2*r+1
    let y:=fun i => v (z i)
    let t:=p*(p-1)
    let W:=∏ i ∈ range n,y i
    initialNumerator (fun i : Fin n => z i) p =
      (-1:K)^(r*(r-1)/2)*W^(2*r)/(W*vand n y)*oddH r t y := by
  intro n y t W
  let x:=deform n z
  let u:=limit n z
  let Y:=fun i => v (x i)
  let b:=fun i => v (u i)
  let q:=scalar p
  let T:=q*(q-1)
  have E:=deform_regular R
  have A3:=A3_marked_even (r+1) (by omega) x q E.nz E.xz E.dv E.cr E.dj
    (fun i => E.hm _ i.isLt) (fun i => E.hp _ i.isLt)
  have eq : initialNumerator (fun i : Fin (n+1) => x i) q =
      (-1:LaurentSeries K)^((r+1)*r/2)*(bigMatrix r T Y).det / vand (n+1) Y := by
    rw [big_eq r T Y E.nz]
    dsimp only at A3
    rw [Nat.add_sub_cancel] at A3
    change _=(-1:LaurentSeries K)^((r+1)*r/2)*(∏ i ∈ range (n+1),Y i)^(2*r) / vand (n+1) Y * H (r+1) T Y at A3
    exact A3.trans (by rw [show 2*(r+1)=n+1 by dsimp [n];omega];ring)
  have sy (i : ℕ) : Specializes (Y i) (b i) := (deform_spec n z i).v
  have sq:=Specializes.scalar p
  obtain ⟨_,_,_,_,diff,_⟩ := limit_regular R
  have right:=(((Specializes.one.neg (K:=K)).pow ((r+1)*r/2)).mul
    (big_spec r (sq.mul (sq.sub Specializes.one)) sy)).div (Specializes.vand (n+1) (fun i _ => sy i))
    (vand_nonzero _ _ diff)
  have spe := (initial_limit R).2.unique (eq ▸ right)
  have beq : b=withLast n y 0 := by funext i; dsimp only [b,u,y,limit,withLast];split_ifs <;> simp [v,bar]
  rw [beq,big_last r t y R.nz] at spe
  have vs : vand (n+1) (withLast n y 0) = -W*vand n y := by
    rw [vand,pair_succ];congr 1
    · calc
        _ = ∏ i ∈ range n,-y i := by apply prod_congr rfl; intro i hi; simp [withLast,(mem_range.mp hi).ne]
        _ = _ := by rw [prod_neg,card_range,Odd.neg_one_pow (show Odd n from ⟨r,rfl⟩),neg_one_mul]
    · apply pairs_congr; intro i hi j hj _; simp [withLast,(mem_range.mp hi).ne,(mem_range.mp hj).ne]
  have parity : (-1:K)^((r+1)*r/2)=(-1)^ (r*(r-1)/2)*(-1)^r := by
    rw [←pow_add]; congr 1; simpa [Nat.choose_two_right,Nat.add_comm] using Nat.choose_succ_succ r 1
  rw [vs,parity,pow_add,Odd.neg_one_pow (show Odd n from ⟨r,rfl⟩)] at spe
  rw [spe]
  have sq2 : (-1:K)^r*(-1)^r=1 := by rw [←mul_pow];simp
  simp only [neg_mul,div_neg,neg_div,mul_neg,neg_neg,one_mul,div_eq_mul_inv,_root_.mul_inv_rev,inv_neg]
  linear_combination (norm := ring) ((-1:K)^(r*(r-1)/2)*W^(2*r)*oddH r t y/(W*vand n y))*sq2

end
end GogMagog.OddSpecialization
