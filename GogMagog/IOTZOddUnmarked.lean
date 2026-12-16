import GogMagog.IOTZOdd

/-! Evaluation of the concrete odd unmarked initial Pfaffian. -/
namespace GogMagog.IOTZProof
open Matrix Finset Schur EvenDeterminants Reflection Polynomial
noncomputable section
variable {K : Type*} [Field K]

private theorem odd_translate (r : ℕ) (x b : ℕ → K) (t : K) :
    oddAlternant r (fun i => x i+t) b = oddAlternant r x b := by
  let P (j : ℕ) : K[X] := (X+C t)^j
  have deg (j : ℕ) : (P j).natDegree=j := by simp [P,natDegree_pow,natDegree_X_add_C]
  let T (n : ℕ) : Matrix (Fin n) (Fin n) K := of fun i j => (P j.val).coeff i.val
  have detT (n) : (T n).det=1 := by
    have tri : (T n).BlockTriangular id := fun i j h =>
      coeff_eq_zero_of_natDegree_lt (p:=P j.val) (by rw [deg]; exact h)
    have diag (i : Fin n) : T n i i=1 := by
      change (P i.val).coeff i.val=1; nth_rw 2 [←deg i.val]
      exact ((monic_X_add_C t).pow _).coeff_natDegree
    rw [det_of_upperTriangular tri]; simp [diag]
  let S := fromBlocks (T r) 0 0 (T (r+1))
  let M (x : ℕ → K) : Matrix (OddCol r) (OddCol r) K := of fun i => Sum.elim
    (fun j : Fin r => x (oddIndex r i)^j.val)
    (fun j : Fin (r+1) => b (oddIndex r i)*x (oddIndex r i)^j.val)
  have eval1 (n : ℕ) (z : K) (j : Fin n) : (∑ l, z^l.val*T n l j) = (z+t)^j.val := by
    have q := eval_eq_sum_range' (p:=P j.val) (n:=n) (by rw [deg]; exact j.isLt) z
    rw [←Fin.sum_univ_eq_sum_range] at q
    simpa [P,T,mul_comm] using q.symm
  have eq : M x * S = M (fun i => x i+t) := by
    ext i j; rcases j with j|j
    · simp [S,M,mul_apply,Fintype.sum_sum_type,eval1]
    · simp [S,M,mul_apply,Fintype.sum_sum_type,mul_assoc,←Finset.mul_sum,eval1]
  change (M (fun i => x i+t)).det=(M x).det
  rw [←eq,det_mul,show S.det=1 by simp [S,det_fromBlocks_zero₂₁,detT],mul_one]

/-- The odd-rank (A3) evaluation at P=0 for the concrete initial (A1)
Pfaffian, including width one. -/
theorem A3_zero_odd [CharZero K] (r : ℕ) (z : ℕ → K)
    (nz : ∀ i<2*r+1, v (z i)≠0) (xz : ∀ i<2*r+1,spectral (z i)≠0)
    (dv : ∀ i<2*r+1, ∀ j<2*r+1, i≠j → v (z i)≠v (z j))
    (cr : ∀ i<2*r+1, ∀ j<2*r+1, i≠j → ConcreteKernels.C (z i) (z j)≠0)
    (dj : ∀ i<2*r+1, ∀ j<2*r+1, i≠j → J (v (z i))≠J (v (z j))) :
    let n := 2*r+1
    let y := fun i => v (z i)
    ConcreteKernels.initialFactor (fun i : Fin n => z i) 0 =
      (-1:K)^(r*(r-1)/2)*(∏ i ∈ range n,y i)^(2*r) /
        ((∏ i ∈ range n,y i)*vand n y) *
        oddUnmarked r (fun i => y (oddIndex r i)) := by
  intro n y
  let X := fun i => spectral (z i)
  let A := fun i j => ConcreteKernels.C (z i) (z j)
  let f := lastEdge n (fun i j => (z j-z i)/A i j) (fun _ => 1)
  let g := lastEdge n (fun i j => (y j-y i)/(X j+X i)) y
  let W := ∏ i ∈ range n,y i
  let B := pairProd n (fun i j => X j+X i)
  let pf := fun (e : ℕ → ℕ → K) => recursivePf e (r+1) (range (n+1))
  let sig : K := (-1)^(r*(r-1)/2)
  let sg : K := (-1)^r
  let u := fun j => if j=n then (-1:K) else y j
  have ni (i) (hi : i<n) (j) (hj : j<n) (d : i≠j) : X i^2≠X j^2 := by
    intro h
    exact dj i hi j hj d (by rw [←square_spectral _ (nz _ hi),←square_spectral _ (nz _ hj)];exact congrArg (·+27/4) h)
  have sm (i j : ℕ) (hi : i<n) (hj : j<n) (d : i≠j) : X j+X i≠0 := by
    intro h; exact ni i hi j hj d (by rw [eq_neg_of_add_eq_zero_left h];ring)
  have z0 := vand_nonzero n z (fun i hi j hj d h => dv i hi j hj d (congrArg v h))
  have y0 := vand_nonzero n y dv
  have w0 : W≠0 := prod_ne_zero_iff.mpr fun i hi => nz _ (mem_range.mp hi)
  have re := rec_congr (r+1) (range (n+1)) (e:=fun i j => u i*u j*f i j)
    (f:=fun i j => (-1:K)*g i j) (by
      intro i hi j hj ij
      have il : i<n := by have := mem_range.mp hj; omega
      by_cases jn : j=n
      · subst j; simp [u,f,g,lastEdge,il.ne]
      · have jl : j<n := by have := mem_range.mp hj; omega
        have h := spectral_edge (z i) (z j) (nz i il) (nz j jl)
        change (z j-z i)*(y i*y j)*(X j+X i) = -(y j-y i)*A i j at h
        simp only [u,f,g,lastEdge,if_neg il.ne,if_neg jn]
        have nq : A i j≠0 := cr i il j jl ij.ne
        field_simp [nq,sm i j il jl ij.ne]
        linear_combination h)
  rw [SchurReflection.vertex_factors _ _ (by simp [n]; omega),pf_scalar] at re
  have UW : (∏ i ∈ range (n+1),u i)= -W := by
    rw [prod_range_succ]; simp only [u,if_pos rfl,mul_neg_one]
    congr 1; apply prod_congr rfl; intro i hi; rw [if_neg (mem_range.mp hi).ne]
  rw [UW,pow_succ] at re
  have edge : W*pf f=sg*pf g := by change W*recursivePf _ _ _ = _; linear_combination -re
  have fact : vand n z*W^(n-1)*B=(-1:K)^(n.choose 2)*vand n y*pairProd n A := by
    have h : pairProd n (fun i j => ((z j-z i)*(y i*y j))*(X j+X i)) =
        pairProd n (fun i j => ((-1)*(y j-y i))*A i j) := by
      apply pairs_congr; intro i hi j hj _
      simpa only [neg_one_mul] using spectral_edge (z i) (z j) (nz i (mem_range.mp hi)) (nz j (mem_range.mp hj))
    rw [pair_mul,pair_mul,pair_vertices] at h; rw [pair_mul,pair_mul,pair_const] at h; exact h
  have par : (-1:K)^(n.choose 2)=sg := by
    have odd : Odd n := ⟨r,rfl⟩
    have c : n.choose 2=n*r := by
      rw [Nat.choose_two_right]; change (2*r+1)*(2*r+1-1)/2=(2*r+1)*r
      simp only [Nat.add_sub_cancel]; rw [Nat.mul_left_comm,Nat.mul_div_cancel_left _ (by decide : 0<2)]
    rw [c,pow_mul,odd.neg_one_pow]
  rw [par] at fact
  have ss : sg*sg=1 := by simp [sg,←mul_pow]
  have ps : pairProd n A*vand n y=sg*(vand n z*W^(n-1)*B) := by
    rw [fact]; linear_combination -(pairProd n A*vand n y)*ss
  have od := cauchy_pf_odd r X y xz ni
  change pf g*B=sig*oddAlternant r (fun i => X i^2) y at od
  have hd : oddAlternant r (fun i => X i^2) y = oddUnmarked r (fun i => y (oddIndex r i)) := by
    rw [←odd_translate r (fun i => X i^2) y (27/4)]
    unfold oddAlternant oddUnmarked; apply congrArg det; ext i j
    dsimp only [of_apply]; rcases j with j|j <;> simp only [Sum.elim_inl,Sum.elim_inr] <;>
      rw [show X (oddIndex r i)^2+27/4=J (y (oddIndex r i)) from square_spectral _ (nz _ (oddIndex r i).isLt)]
  rw [hd] at od
  have data : ConcreteKernels.initialFactor (fun i : Fin n => z i) 0 = pairProd n A/vand n z*pf f := by
    have nr : (n+1)/2=r+1 := by dsimp [n]; omega
    have sz : 2*(r+1)=n+1 := by dsimp [n]; omega
    simp only [ConcreteKernels.initialFactor,nr,sz,zero_mul,sub_zero,prod_const_one,mul_one]
    rw [pair_fin,vand,pair_fin]
    congr 1
    apply rec_congr; intro i hi j hj ij
    have il : i<n := by have := mem_range.mp hj; omega
    have odd : Odd n := ⟨r,rfl⟩
    by_cases jn : j=n
    · subst j; simp [f,lastEdge,ConcreteKernels.initialEdge,ConcreteKernels.correction,il,il.ne]
    · have jl : j<n := by have := mem_range.mp hj; omega
      simp [f,A,lastEdge,ConcreteKernels.initialEdge,ConcreteKernels.correction,il,jl,jn]
  rw [data]
  change _ = sig*W^(2*r)/(W*vand n y)*_
  field_simp [w0,z0,y0]
  calc
    _ = (pairProd n A*vand n y)*(W*pf f) := by ring
    _ = (sg*sg)*(vand n z*W^(2*r))*(pf g*B) := by
      rw [ps,edge,show n-1=2*r by simp [n]]; ring
    _ = _ := by rw [ss,od];ring
end
end GogMagog.IOTZProof
