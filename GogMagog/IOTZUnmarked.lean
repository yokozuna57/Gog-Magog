import GogMagog.IOTZCauchy
import GogMagog.ConcreteKernels

/-! The unmarked even-order (A3) evaluation of the concrete initial factor. -/
namespace GogMagog.IOTZProof
open Matrix Finset EvenDeterminants Schur Reflection
noncomputable section
variable {K : Type*} [Field K]

/-- Translation in the one-variable polynomial basis preserves both column blocks. -/
theorem alternant_translate (r : ℕ) (x a b : ℕ → K) (t : K) :
    alternant r (fun i => x i+t) a b = alternant r x a b := by
  open Polynomial in
  let P (j : Fin r) : K[X] := (X+C t)^j.val
  have deg (j : Fin r) : (P j).natDegree=j.val := by
    simp [P,Polynomial.natDegree_pow,Polynomial.natDegree_X_add_C]
  let T : Matrix (Fin r) (Fin r) K := of fun i j => (P j).coeff i.val
  have tri : T.BlockTriangular id := fun i j h =>
    Polynomial.coeff_eq_zero_of_natDegree_lt (p:=P j) (by rw [deg]; exact h)
  have diag (i : Fin r) : T i i=1 := by
    change (P i).coeff i.val = _
    rw [←deg i]
    exact ((Polynomial.monic_X_add_C t).pow i.val).coeff_natDegree
  have detT : T.det=1 := by rw [det_of_upperTriangular tri]; simp [diag]
  let S := fromBlocks T 0 0 T
  let s := fun i => ((rangeRows r) i).val
  have entries (z a : K) (j : Fin r) :
      (∑ l : Fin r, (a*z^l.val)*T l j)=a*(z+t)^j.val := by
    have eq := Polynomial.eval_eq_sum_range' (p:=P j) (n:=r) (by rw [deg]; exact j.isLt) z
    rw [←Fin.sum_univ_eq_sum_range] at eq
    have ev : (P j).eval z = (z+t)^j.val := by simp [P]
    rw [←ev,eq,Finset.mul_sum]
    apply sum_congr rfl; intro i _; change (a*z^i.val)*(P j).coeff i.val = _; ring
  have modif : mat s x a b * S = mat s (fun i => x i+t) a b := by
    ext i j; rcases j with j|j
    · simp [mul_apply,S,mat,row,Fintype.sum_sum_type,entries]
    · simp [mul_apply,S,mat,row,Fintype.sum_sum_type,entries]
  rw [←det_alternant,←det_alternant]
  change (mat s (fun i => x i+t) a b).det = (mat s x a b).det
  rw [←modif,det_mul,show S.det=1 by simp [S,det_fromBlocks_zero₂₁,detT],mul_one]

def spectral (z : K) : K := z - 1/2 + (2*z-1)/v z

theorem square_spectral [CharZero K] (z : K) (h : v z ≠ 0) :
    spectral z^2 + 27/4 = J (v z) := by
  unfold spectral J
  field_simp [h]
  unfold v bar
  ring

theorem spectral_edge [CharZero K] (a b : K) (ha : v a ≠ 0) (hb : v b ≠ 0) :
    (b-a)*(v a*v b)*(spectral b+spectral a) =
      -(v b-v a)*ConcreteKernels.C a b := by
  unfold spectral
  field_simp [ha,hb]
  unfold ConcreteKernels.C E S v bar
  ring

theorem pf_scalar (r : ℕ) (t : Finset ℕ) (c : K) (f : ℕ → ℕ → K) :
    recursivePf (fun i j => c*f i j) r t = c^r*recursivePf f r t := by
  induction r generalizing t with
  | zero => simp [recursivePf]
  | succ r ih =>
    by_cases hn : t.Nonempty
    · simp only [recursivePf,dif_pos hn,pow_succ,mul_sum]
      apply sum_congr rfl; intro j _
      rw [ih]; ring
    · simp [recursivePf,hn]

theorem vand_nonzero (k : ℕ) (x : ℕ → K)
    (h : ∀ i<k, ∀ j<k, i≠j → x i ≠ x j) : vand k x ≠ 0 := by
  rw [vand,pair_fin]
  exact prod_ne_zero_iff.mpr fun i _ => prod_ne_zero_iff.mpr fun j hj => sub_ne_zero.mpr
    (h i i.isLt j j.isLt (fun d => (show i < j from mem_Ioi.mp hj).ne (Fin.ext d))).symm

/-- Even rank, P=0 case of (A3), with the initial Pfaffian defined in (A1). -/
theorem A3_zero [CharZero K] (r : ℕ) (hr : 0<r) (z : ℕ → K)
    (nz : ∀ i<2*r, v (z i)≠0)
    (dv : ∀ i<2*r, ∀ j<2*r, i≠j → v (z i) ≠ v (z j))
    (reg : ∀ i<2*r, ∀ j<2*r, i≠j → ConcreteKernels.C (z i) (z j)≠0)
    (distinct : ∀ i<2*r, ∀ j<2*r, i≠j → J (v (z i)) ≠ J (v (z j))) :
    ConcreteKernels.initialFactor (fun i : Fin (2*r) => z i) 0 =
      (-1:K)^(r*(r-1)/2) * (∏ i ∈ range (2*r),v (z i))^(2*r-2) /
        vand (2*r) (fun i => v (z i)) * H r 0 (fun i => v (z i)) := by
  let y := fun i => v (z i)
  let X := fun i => spectral (z i)
  let A := fun i j => ConcreteKernels.C (z i) (z j)
  let f := fun i j => (z j-z i)/A i j
  let g := fun i j => (y j-y i)/(X j+X i)
  let S := range (2*r)
  let V := ∏ i ∈ S, y i
  let B := pairProd (2*r) (fun i j => X j+X i)
  let sig : K := (-1)^(r*(r-1)/2)
  let sgn : K := (-1)^r
  have ni : ∀ i<2*r, ∀ j<2*r, i≠j → X i^2 ≠ X j^2 := by
    intro i hi j hj ne he
    exact distinct i hi j hj ne (by rw [←square_spectral _ (nz _ hi),←square_spectral _ (nz _ hj)]; exact congrArg (·+27/4) he)
  have wn (i j : ℕ) (hi : i<2*r) (hj : j<2*r) (d : i≠j) : X j+X i ≠ 0 := by
    intro h; exact ni i hi j hj d (by rw [eq_neg_of_add_eq_zero_left h]; ring)
  have z0 := vand_nonzero (2*r) z (fun i hi j hj hn h => dv i hi j hj hn (congrArg v h))
  have y0 := vand_nonzero (2*r) y dv
  have pv := SchurReflection.vertex_factors r S (by simp [S]) y f
  have re := rec_congr r S (e:=fun i j => y i*y j*f i j) (f:=fun i j => (-1:K)*g i j) (by
    intro i hi j hj lt
    have hi' := mem_range.mp hi
    have hj' := mem_range.mp hj
    have h := spectral_edge (z i) (z j) (nz i hi') (nz j hj')
    change (z j-z i)*(y i*y j)*(X j+X i) = -(y j-y i)*A i j at h
    change y i*y j*((z j-z i)/A i j) = -1*((y j-y i)/(X j+X i))
    have hnA : A i j ≠ 0 := reg _ hi' _ hj' lt.ne
    field_simp [hnA,wn _ _ hi' hj' lt.ne]
    linear_combination h)
  rw [pf_scalar] at re
  have edge : V * recursivePf f r S = sgn * recursivePf g r S := pv.symm.trans re
  have pairs : vand (2*r) z * V^(2*r-1) * B =
    (-1:K)^((2*r).choose 2)*vand (2*r) y*pairProd (2*r) A := by
    have h : pairProd (2*r) (fun i j => ((z j-z i)*(y i*y j))*(X j+X i)) =
        pairProd (2*r) (fun i j => ((-1)*(y j-y i))*A i j) := by
      apply pairs_congr
      intro i hi j hj _
      simpa only [neg_one_mul] using spectral_edge (z i) (z j) (nz i (mem_range.mp hi)) (nz j (mem_range.mp hj))
    rw [pair_mul,pair_mul,pair_vertices] at h
    rw [pair_mul,pair_mul,pair_const] at h
    exact h
  have sg : (-1:K)^((2*r).choose 2)=sgn := by
    rw [Nat.choose_two_right]
    have e : 2*r*(2*r-1)/2=r*(2*r-1) := by rw [Nat.mul_assoc,Nat.mul_div_cancel_left _ (by decide : 0<2)]
    rw [e,Nat.mul_comm,pow_mul]
    have odd : Odd (2*r-1) := ⟨r-1,by omega⟩
    rw [odd.neg_one_pow]
  rw [sg] at pairs
  have sc : sgn*sgn=1 := by simp [sgn,←mul_pow]
  have ps : pairProd (2*r) A * vand (2*r) y = sgn*(vand (2*r) z*V^(2*r-1)*B) := by
    rw [pairs]; linear_combination -(pairProd (2*r) A*vand (2*r) y)*sc
  have cp := cauchy_pf r X y ni
  change recursivePf g r S * B = sig * alternant r (fun i => X i^2) (fun _ => 1) y at cp
  have ht : H r 0 y = alternant r (fun i => X i^2) (fun _ => 1) y := by
    unfold H
    simp only [zero_mul,sub_zero]
    rw [←alternant_translate r (fun i => X i^2) (fun _ => 1) y (27/4)]
    unfold alternant; apply congrArg det; ext i j
    dsimp only
    rw [show X i.val^2+27/4=J (y i.val) from square_spectral _ (nz _ i.isLt)]
  have data : ConcreteKernels.initialFactor (fun i : Fin (2*r) => z i) 0 =
      pairProd (2*r) A / vand (2*r) z * recursivePf f r S := by
    have sz : (2*r+1)/2=r := by omega
    simp only [ConcreteKernels.initialFactor,sz,zero_mul,sub_zero,prod_const_one,mul_one]
    rw [pair_fin,vand,pair_fin]
    congr 1
    apply rec_congr
    intro i hi j hj _
    simp [ConcreteKernels.initialEdge,ConcreteKernels.correction,mem_range.mp hi,mem_range.mp hj,f,A]
  rw [data]
  change _ = sig * V^(2*r-2)/vand (2*r) y * H r 0 y
  have pe : V^(2*r-1)=V^(2*r-2)*V := by rw [←pow_succ]; congr 1; omega
  field_simp [z0,y0]
  calc
    _ = (pairProd (2*r) A * vand (2*r) y) * recursivePf f r S := by ring
    _ = (sgn*sgn)*(vand (2*r) z*V^(2*r-2))*(recursivePf g r S*B) := by
      rw [ps,pe]; linear_combination (sgn*vand (2*r) z*V^(2*r-2)*B)*edge
    _ = _ := by rw [sc,cp,ht]; ring
/-- (A6) for the actual unmarked initial factor; only the marked
determinant evaluation remains as a structural hypothesis. -/
theorem A6_even_of_marked_A3 [CharZero K] (r : ℕ) (hr : 0<r) (z : ℕ → K) (t N : K)
    (nz : ∀ i<2*r, v (z i)≠0)
    (dv : ∀ i<2*r, ∀ j<2*r, i≠j → v (z i) ≠ v (z j))
    (creg : ∀ i<2*r, ∀ j<2*r, i≠j → ConcreteKernels.C (z i) (z j)≠0)
    (distinct : ∀ i<2*r, ∀ j<2*r, i≠j → J (v (z i)) ≠ J (v (z j)))
    (vreg : ∀ i<2*r, ∀ j<2*r, i≠j → Reflection.V (v (z i)) (v (z j))≠0)
    (marked : N = (-1:K)^(r*(r-1)/2)*(∏ i ∈ range (2*r),v (z i))^(2*r-2) /
      vand (2*r) (fun i => v (z i)) * H r t (fun i => v (z i))) :
    (-1:K)^((2*r).choose 2) * pairProd (2*r) (fun i j => Reflection.V (v (z i)) (v (z j))) /
      vand (2*r) (fun i => v (z i)) *
        recursivePf (fun i j => L t (v (z i)) (v (z j))) r (range (2*r)) =
        ConcreteKernels.initialFactor (fun i : Fin (2*r) => z i) 0 * N :=
  A6_even_of_A3 r hr t _ _ _ nz distinct vreg (vand_nonzero _ _ dv)
    (A3_zero r hr z nz dv creg distinct) marked

end
end GogMagog.IOTZProof
