import GogMagog.GeneralCollision

/-! Collision of two final rows in the ordinary column ordering of (A3). -/
namespace GogMagog.GeneralCollision
open Matrix Finset
noncomputable section
variable {K : Type*} [Field K]

def twoBlock (n r : ℕ) (x a b : ℕ → K) : K :=
  (Matrix.of fun (i j : Fin n) =>
    if j.val < r then a i * x i ^ j.val else b i * x i ^ (j.val-r)).det

private theorem as_mat (r s : ℕ) (x a b : ℕ → K) :
    (mat (fun i : Cols r s => (finSumFinEquiv i).val) x a b).det =
      twoBlock (r+s) r x a b := by
  let A := Matrix.of fun (i j : Fin (r+s)) =>
    if j.val < r then a i * x i ^ j.val else b i * x i ^ (j.val-r)
  have eq : mat (fun i : Cols r s => (finSumFinEquiv i).val) x a b =
      A.submatrix finSumFinEquiv finSumFinEquiv := by
    ext i j
    rcases j with j|j
    · simp [mat,row,A,j.isLt]
    · simp [mat,row,A,Fin.natAdd]
  rw [eq, det_submatrix_equiv_self]
  rfl

private def lastPair (r s : ℕ) : (Fin 2 ⊕ Cols r s) ≃ Cols (r+1) (s+1) :=
  ((Equiv.sumComm _ _).trans
    ((Equiv.sumCongr finSumFinEquiv (Equiv.refl _)).trans
    (finSumFinEquiv.trans ((finCongr (by omega)).trans finSumFinEquiv.symm))))

theorem twoBlock_collision (r s : ℕ) (x a b : ℕ → K)
    (meet : x (r+s+1) = x (r+s)) :
    (twoBlock (r+s+2) (r+1) x a b)^2 =
    ((a (r+s)*b (r+s+1) - b (r+s)*a (r+s+1)) *
      (∏ i ∈ range (r+s), (x i-x (r+s))) * twoBlock (r+s) r x a b)^2 := by
  let e := lastPair r s
  let f := fun i : Cols (r+1) (s+1) => (finSumFinEquiv i).val
  let z := x (r+s)
  let M := mat f x a b
  let D := fromBlocks (IOTZProof.bidiag r z) 0 0 (IOTZProof.bidiag s z)
  have eh (i : Fin 2) : f (e (.inl i)) = r+s+i.val := by
    simp [f,e,lastPair,Fin.natAdd]
  have et (i : Cols r s) : f (e (.inr i)) = (finSumFinEquiv i).val := by
    simp [f,e,lastPair]
  have same (i : Fin 2) : x (f (e (.inl i))) = z := by
    rw [eh]
    fin_cases i <;> simp [z, meet]
  have h := collision_one f e x a b z same
  dsimp only at h
  change ((M*D).submatrix e (splitCol r s)).det = _ at h
  simp only [eh,et,Fin.val_zero,Nat.add_zero,Fin.val_one] at h
  rw [as_mat] at h
  have prod_eq : (∏ i : Cols r s, (x (finSumFinEquiv i).val-z)) =
      ∏ i ∈ range (r+s), (x i-z) := by
    rw [← Fin.prod_univ_eq_prod_range]
    exact finSumFinEquiv.prod_comp (fun i : Fin (r+s) => x i.val-z)
  rw [prod_eq] at h
  have re := IOTZProof.pair_reindex (M*D) (M*D) e (splitCol r s)
  have hd : D.det=1 := by simp [D,det_fromBlocks_zero₂₁,IOTZProof.det_bidiag]
  rw [h,det_mul,hd,mul_one] at re
  have hm : M.det = twoBlock (r+s+2) (r+1) x a b := by
    change (mat f x a b).det = _
    rw [show r+s+2=(r+1)+(s+1) by omega]
    exact as_mat _ _ _ _ _
  simpa only [hm,pow_two] using re.symm

/-- The determinant H_k(t) in the manuscript, for both parities. -/
def H (n : ℕ) (t : K) (u : ℕ → K) :=
  twoBlock n (n/2) (fun i => EvenDeterminants.J (u i)) (fun i => 1-t*(u i)^2) u

theorem H_collision (n : ℕ) (t : K) (u : ℕ → K)
    (meet : EvenDeterminants.J (u (n+1)) = EvenDeterminants.J (u n)) :
    H (n+2) t u ^ 2 = ((u (n+1)-u n)*(1+t*u n*u (n+1)) *
      (∏ i ∈ range n, (EvenDeterminants.J (u i)-EvenDeterminants.J (u n))) *
      H n t u)^2 := by
  let r := n/2
  let s := n-r
  have rs : r+s=n := by dsimp [s,r]; omega
  have h := twoBlock_collision r s (fun i => EvenDeterminants.J (u i))
    (fun i => 1-t*(u i)^2) u (by simpa only [rs] using meet)
  simp only [rs] at h
  rw [show (1-t*u n^2)*u (n+1)-u n*(1-t*u (n+1)^2)=
    (u (n+1)-u n)*(1+t*u n*u (n+1)) by ring] at h
  simpa only [H,show (n+2)/2=r+1 by dsimp [r]; omega] using h

end
end GogMagog.GeneralCollision
