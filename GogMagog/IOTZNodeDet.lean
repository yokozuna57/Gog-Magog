import GogMagog.IOTZMarkedDegree

/-! Determinant cofactor at a nonzero interpolation node in (A5). -/
namespace GogMagog.IOTZProof
open Matrix Finset Schur EvenDeterminants Reflection
noncomputable section
variable {K : Type*} [Field K]

private theorem swap_blocks_det (m : ℕ) :
    (fromBlocks 0 (1 : Matrix (Fin m) (Fin m) K) 1 0).det = (-1:K)^m := by
  let I := (1 : Matrix (Fin m) (Fin m) K)
  let U := fromBlocks I I 0 I
  let L := fromBlocks I 0 (-I) I
  let D := fromBlocks (-I) 0 0 I
  have eq : U*L*U*D = fromBlocks 0 I I 0 := by
    simp [U,L,D,I,fromBlocks_multiply]
  rw [←eq,det_mul,det_mul,det_mul]
  simp [U,L,D,I,det_fromBlocks_zero₁₂,det_fromBlocks_zero₂₁,det_neg]

abbrev OddCol (r : ℕ) := Fin r ⊕ Fin (r+1)

/-- First scalar column, followed by the odd block system. -/
def cut (r : ℕ) : (Fin 1 ⊕ OddCol r) ≃ Col (r+1) where
  toFun := Sum.elim (fun _ => .inl 0) (Sum.elim (fun j => .inl j.succ) Sum.inr)
  invFun := Sum.elim (Fin.cases (.inl 0) (fun i => .inr (.inl i))) (fun j => .inr (.inr j))
  left_inv := by rintro (i|(i|i)); fin_cases i; rfl; rfl; rfl
  right_inv := by rintro (i|i); exact Fin.cases rfl (fun _ => rfl) i; rfl

/-- Odd unmarked determinant with r columns of powers of J, followed by
r+1 columns of v times powers of J. -/
def oddUnmarked (r : ℕ) (y : OddCol r → K) : K :=
  (of (fun i => Sum.elim (fun j : Fin r => J (y i)^j.val)
    (fun j : Fin (r+1) => y i*J (y i)^j.val)) : Matrix (OddCol r) (OddCol r) K).det

def nodeFac (a y : K) := a*(v a-y)*((1-a)+a^2*y)/(y^2*(v a)^2)

private theorem special_row (a y : K) (ha : a≠0) (hu : 1-a≠0) (hy : y≠0) :
    let t := a/(1-a)^2
    (1/y-t*y)-(1/v a-t*v a) = nodeFac a y*y ∧
    (J y-J (v a))-(1-a)^2/a*((1/y-t*y)-(1/v a-t*v a)) = nodeFac a y := by
  dsimp only
  have h1 : (1/y-(a/(1-a)^2)*y)-(1/v a-(a/(1-a)^2)*v a) = nodeFac a y*y := by
    unfold nodeFac v bar
    field_simp [ha,hu,hy]; ring
  refine ⟨h1,?_⟩
  have hv : v a≠0 := mul_ne_zero ha hu
  have hD : y^2*(v a)^2≠0 := mul_ne_zero (pow_ne_zero _ hy) (pow_ne_zero _ hv)
  have e : J y-J (v a) = ((v a-y)*(a+(1-a)^2*y)*((1-a)+a^2*y))/(y^2*(v a)^2) := by
    apply (eq_div_iff hD).mpr
    calc
      _ = (1-y)^3*(v a)^2-(1-v a)^3*y^2 := by
        unfold J; field_simp [hy,hv]; ring
      _ = _ := by rw [orbit_difference,orbit_specialization]; unfold bar; ring
  rw [h1,e]
  unfold nodeFac
  let D := y^2*(v a)^2
  change ((v a-y)*(a+(1-a)^2*y)*((1-a)+a^2*y))/D -
    (1-a)^2/a*((a*(v a-y)*((1-a)+a^2*y)/D)*y) = a*(v a-y)*((1-a)+a^2*y)/D
  have hD' : D≠0 := hD
  field_simp [ha,hD']; ring

private theorem times_shift {r : ℕ} (g : Fin (r+1) → K) (c : K) (j : Fin (r+1)) :
    (∑ i, g i*shift r c i j)=Fin.cases 0 (fun i => g i.castSucc*c) j := by
  refine Fin.cases ?_ (fun i => ?_) j <;> simp [shift,mul_ite]

private theorem times_bidiag {r : ℕ} (g : Fin (r+1) → K) (c : K) (j : Fin (r+1)) :
    (∑ i, g i*bidiag r c i j)=g j-Fin.cases 0 (fun i => g i.castSucc*c) j := by
  simp only [bidiag,sub_apply,mul_sub,sum_sub_distrib,one_apply,mul_ite,mul_one,mul_zero,
    sum_ite_eq',mem_univ,if_true,times_shift]

/-- Evaluating the moving even determinant at P=(1-a)⁻¹ removes its row
at v₀=a(1-a) and produces the explicitly ordered odd unmarked determinant. -/
theorem H_at_node (r : ℕ) (y : ℕ → K) (a : K)
    (ha : a≠0) (hu : 1-a≠0) (head : y 0=v a) (nz : ∀ i<2*(r+1), y i≠0) :
    let s := fun i => ((rangeRows (r+1)) i).val
    let tail := fun i => y (s (cut r (.inr i)))
    H (r+1) (a/(1-a)^2) y =
      (-1:K)^(r+1) * (∏ i ∈ range (2*(r+1)),y i) *
        (∏ j, nodeFac a (tail j)) * oddUnmarked r tail := by
  classical
  intro s tail
  let I := (1 : Matrix (Fin (r+1)) (Fin (r+1)) K)
  let t := a/(1-a)^2
  let h := fun (q : K) => 1/q-t*q
  let h0 := h (v a)
  let x0 := J (v a)
  let c := (1-a)^2/a
  let M : Matrix (Col (r+1)) (Col (r+1)) K := of fun i => row (J (y (s i))) (h (y (s i))) 1
  let U := fromBlocks I 0 ((-h0) • I) I
  let W := fromBlocks 0 I I 0
  let T := fromBlocks (bidiag r x0) 0 (-shift r c) I
  have dU : U.det=1 := by simp [U,I,det_fromBlocks_zero₁₂]
  have dW : W.det=(-1:K)^(r+1) := swap_blocks_det _
  have dT : T.det=1 := by simp [T,I,det_fromBlocks_zero₁₂,det_bidiag]
  have M1 (i : Col (r+1)) (j : Fin (r+1)) :
      (M*U) i (.inl j)=(h (y (s i))-h0)*J (y (s i))^j.val ∧
      (M*U) i (.inr j)=J (y (s i))^j.val := by
    constructor <;>
      simp [M,U,I,row,mul_apply,Fintype.sum_sum_type,one_apply,mul_ite,smul_eq_mul,ite_mul]; ring
  have M2 (i : Col (r+1)) (j : Fin (r+1)) :
      (M*U*W) i (.inl j)=J (y (s i))^j.val ∧
      (M*U*W) i (.inr j)=(h (y (s i))-h0)*J (y (s i))^j.val := by
    constructor <;> rw [mul_apply,Fintype.sum_sum_type] <;> simp only [W,I,
      fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂, zero_apply,
      one_apply,mul_zero,mul_ite,mul_one,sum_ite_eq',mem_univ,if_true,sum_const_zero,add_zero,zero_add]
    · exact (M1 i j).2
    · exact (M1 i j).1
  let B := M*U*W*T
  have first (i : Col (r+1)) (j : Fin (r+1)) :
      B i (.inl j) = (J (y (s i))^j.val - Fin.cases 0 (fun k => J (y (s i))^k.val*x0) j) -
        Fin.cases 0 (fun k => ((h (y (s i))-h0)*J (y (s i))^k.val)*c) j := by
    change ((M*U*W)*T) i (.inl j) = _
    rw [mul_apply,Fintype.sum_sum_type]
    simp only [T,fromBlocks_apply₁₁,fromBlocks_apply₂₁,(fun k => (M2 i k).1),(fun k => (M2 i k).2),
      neg_apply,mul_neg,Finset.sum_neg_distrib, ←sub_eq_add_neg,times_bidiag,times_shift]
    rfl
  have second (i : Col (r+1)) (j : Fin (r+1)) :
      B i (.inr j)=(h (y (s i))-h0)*J (y (s i))^j.val := by
    change ((M*U*W)*T) i (.inr j) = _
    rw [mul_apply,Fintype.sum_sum_type]
    simp only [T,I,fromBlocks_apply₁₂,fromBlocks_apply₂₂,zero_apply,one_apply,mul_zero,
      mul_ite,mul_one,sum_ite_eq',mem_univ,if_true,sum_const_zero,zero_add]
    exact (M2 i j).2
  have hF (q : Col (r+1)) := special_row a (y (s q)) ha hu (nz _ (mem_range.mp ((rangeRows _) q).property))
  let O : Matrix (OddCol r) (OddCol r) K := of fun i => Sum.elim
    (fun j : Fin r => J (tail i)^j.val) (fun j : Fin (r+1) => tail i*J (tail i)^j.val)
  let D : Matrix (OddCol r) (OddCol r) K := of fun i j => nodeFac a (tail i)*O i j
  have s0 : s (Sum.inl 0)=0 := rfl
  have block : B.submatrix (cut r) (cut r) =
      fromBlocks (1 : Matrix (Fin 1) (Fin 1) K) 0 (of fun _ _ => 1) D := by
    ext i j
    rcases i with i|i <;> rcases j with j|j
    · fin_cases i; fin_cases j
      change B (.inl 0) (.inl 0) = 1
      rw [first]; simp
    · fin_cases i; rcases j with j|j
      · change B (.inl 0) (.inl j.succ) = 0
        rw [first]; simp [s0,head,h0,x0,pow_succ]
      · change B (.inl 0) (.inr j) = 0
        rw [second,s0,head]; simp [h0]
    · fin_cases j
      change B _ (.inl 0) = 1
      rw [first]; simp
    · rcases j with j|j
      · change B (cut r (.inr i)) (.inl j.succ) = nodeFac a (tail i)*J (tail i)^j.val
        rw [first]
        simp only [Fin.cases_succ,Fin.val_succ,pow_succ]
        have h' := (hF (cut r (.inr i))).2
        change (J (tail i)-x0)-c*(h (tail i)-h0)=nodeFac a (tail i) at h'
        change (J (tail i)^j.val * J (tail i)-J (tail i)^j.val*x0) -
          ((h (tail i)-h0)*J (tail i)^j.val)*c=_
        linear_combination J (tail i)^j.val*h'
      · change B (cut r (.inr i)) (.inr j) = nodeFac a (tail i)*(tail i*J (tail i)^j.val)
        rw [second]
        have h' := (hF (cut r (.inr i))).1
        change h (tail i)-h0=nodeFac a (tail i)*tail i at h'
        change (h (tail i)-h0)*J (tail i)^j.val=_
        rw [h']; ring
  have eq := congrArg det block
  rw [det_submatrix_equiv_self,det_fromBlocks_zero₁₂,det_one,one_mul,
    show D.det=_ from det_mul_column _ O] at eq
  change (M*U*W*T).det=(∏ i,nodeFac a (tail i))*oddUnmarked r tail at eq
  rw [det_mul,det_mul,det_mul,dU,dW,dT,mul_one,mul_one] at eq
  have sign2 : ((-1:K)^(r+1))*((-1:K)^(r+1))=1 := by rw [←mul_pow]; simp
  have sc : (∏ i : Col (r+1), y (s i))=∏ i ∈ range (2*(r+1)), y i := by
    calc
      _ = ∏ i : ↥(range (2*(r+1))),y i.val :=
        Fintype.prod_equiv (rangeRows _) _ (fun i => y i.val) (fun _ => rfl)
      _ = _ := prod_attach _ _
  have orig : H (r+1) t y = (∏ i ∈ range (2*(r+1)),y i)*M.det := by
    rw [H,←det_alternant,←sc,←det_mul_column]
    apply congrArg det; ext i j
    have yn := nz (s i) (mem_range.mp ((rangeRows _) i).property)
    rcases j with j|j
    · change (1-t*y (s i)^2)*_ = y (s i)*(h (y (s i))*_)
      unfold h; field_simp [yn]; ring
    · change y (s i)*_ = y (s i)*(1*_); rw [one_mul]
  rw [orig]
  calc
    _ = ((-1:K)^(r+1))*(∏ i ∈ range (2*(r+1)),y i)*(M.det*(-1)^(r+1)) := by
      linear_combination -(∏ i ∈ range (2*(r+1)),y i)*M.det*sign2
    _ = _ := by rw [eq]; ring
def oddIndex (r : ℕ) : OddCol r ≃ Fin (2*r+1) := finSumFinEquiv.trans (finCongr (by omega))

private theorem tail_label (r : ℕ) (q : OddCol r) :
    ((rangeRows (r+1)) (cut r (.inr q))).val = (oddIndex r q).val+1 := by
  rcases q with q|q
  · rfl
  · change (r+1)+q.val=(r+q.val)+1; omega

private theorem vand_first (n : ℕ) (y : ℕ → K) : vand (n+1) y =
    (∏ j ∈ range n,(y (j+1)-y 0))*vand n (fun i => y (i+1)) := by
  simp [vand,pairProd,pairsProduct,directed,prod_range_succ',mul_comm]

private theorem row_factor (a y : K) (ha : a≠0) (hu : 1-a≠0) (hy : y≠0) :
    (y^2*v a)*nodeFac a y = -(y-v a)*(1+(a/(1-a)^2)*v a*y) := by
  unfold nodeFac v bar
  field_simp [ha,hu,hy]; ring

/-- The even determinant side of (A5), normalized by its Vandermonde.
The odd normalizing power is written as a quotient so the formula also
covers the passage from order two to order one. -/
theorem normalized_H_at_node (r : ℕ) (y : ℕ → K) (a : K)
    (ha : a≠0) (hu : 1-a≠0) (head : y 0=v a)
    (nz : ∀ i<2*(r+1), y i≠0)
    (distinct : ∀ i<2*(r+1), ∀ j<2*(r+1), i≠j → y i≠y j) :
    let n := 2*r+1
    let t := a/(1-a)^2
    let yr := fun i => y (i+1)
    let tail := fun q => yr (oddIndex r q).val
    (-1:K)^((r+1)*r/2) * (∏ i ∈ range (n+1),y i)^(2*r) / vand (n+1) y *
        H (r+1) t y =
      ((-1:K)^(r*(r-1)/2) * (∏ i ∈ range n,yr i)^(2*r) /
          ((∏ i ∈ range n,yr i)*vand n yr) * oddUnmarked r tail) *
          ∏ i ∈ range n, (1+t*v a*yr i) := by
  intro n t yr tail
  let W := ∏ i ∈ range n, yr i
  let E := ∏ i ∈ range n, nodeFac a (yr i)
  let G := ∏ i ∈ range n, (1+t*v a*yr i)
  let D := ∏ i ∈ range n,(yr i-v a)
  let V := vand n yr
  let H₀ := oddUnmarked r tail
  let s : K := (-1)^(r*(r-1)/2)
  have sz : 2*(r+1)=n+1 := by dsimp [n]; omega
  have positive (i) (hi : i ∈ range n) : i+1<2*(r+1) := by rw [sz]; exact Nat.succ_lt_succ (mem_range.mp hi)
  have nzW : W≠0 := prod_ne_zero_iff.mpr fun i hi => nz (i+1) (positive i hi)
  have nzD : D≠0 := prod_ne_zero_iff.mpr fun i hi => sub_ne_zero.mpr (by
    change y (i+1)≠v a; rw [←head]; exact distinct _ (positive i hi) 0 (by omega) (by omega))
  have nzV : V≠0 := by
    change vand n yr ≠ 0; rw [vand,pair_fin]
    apply prod_ne_zero_iff.mpr; intro i _
    apply prod_ne_zero_iff.mpr; intro j hj
    apply sub_ne_zero.mpr
    exact distinct _ (positive _ (mem_range.mpr j.isLt)) _ (positive _ (mem_range.mpr i.isLt))
      (by have hl : i.val<j.val := (show i < j from mem_Ioi.mp hj); omega)
  have splitW : (∏ i ∈ range (n+1),y i)=W*v a := by rw [prod_range_succ',head]
  have splitV : vand (n+1) y=D*V := by rw [vand_first,head]
  have h := H_at_node r y a ha hu head nz
  dsimp only at h
  simp_rw [tail_label] at h
  have facs : (∏ q : OddCol r, nodeFac a (yr (oddIndex r q).val))=E := by
    calc
      _ = ∏ i : Fin n,nodeFac a (yr i.val) :=
        Fintype.prod_equiv (oddIndex r) _ (fun i : Fin n => nodeFac a (yr i.val)) (fun _ => rfl)
      _ = _ := Fin.prod_univ_eq_prod_range (fun i => nodeFac a (yr i)) n
  change H (r+1) t y = (-1)^(r+1)*(∏ i ∈ range (2*(r+1)),y i)*
    (∏ q : OddCol r, nodeFac a (yr (oddIndex r q).val))*H₀ at h
  rw [sz,splitW,facs] at h
  have per := prod_congr (s₁:=range n) rfl (fun i hi => row_factor a (yr i) ha hu (nz _ (positive i hi)))
  have raw : W^2*(v a)^n*E= -D*G := by
    have sg (i : ℕ) : -(yr i-v a)=(-1)*(yr i-v a) := (neg_one_mul _).symm
    simp only [sg,Finset.prod_mul_distrib,Finset.prod_pow,Finset.prod_const,card_range] at per
    have odd : Odd n := ⟨r,rfl⟩
    simpa only [odd.neg_one_pow,neg_one_mul] using per
  have sign : (-1:K)^((r+1)*r/2)*(-1)^(r+1)= -s := by
    have sum : (r+1)*r/2=r*(r-1)/2+r := by
      have e := Nat.choose_succ_succ r 1
      simpa [Nat.choose_two_right, Nat.add_comm] using e
    rw [sum,pow_add,pow_succ]
    have e : ((-1:K)^r)*((-1)^r)=1 := by rw [←mul_pow];simp
    change (s*_)*(_*(-1))= -s
    linear_combination -s*e
  rw [splitW,splitV,h]
  change _ = (s*W^(2*r)/(W*V)*H₀)*G
  field_simp [nzW,nzD,nzV]
  rw [mul_pow]
  have powv : (v a)^(2*r)*v a=(v a)^n := (pow_succ _ _).symm
  calc
    _ = (((-1:K)^((r+1)*r/2)*(-1)^(r+1)) * W^(2*r)*H₀*V) *
      (W^2*(v a)^n*E) := by rw [←powv]; ring
    _ = _ := by rw [sign,raw]; ring

/-- Relabel the matrix rows, keeping a natural-number index for the existing
determinant and product definitions. -/
def permuteNodes {k : ℕ} (π : Equiv.Perm (Fin k)) (y : ℕ → K) (i : ℕ) :=
  if h : i<k then y (π ⟨i,h⟩) else y i

omit [Field K] in
private theorem permute_at {k : ℕ} (π : Equiv.Perm (Fin k)) (y : ℕ → K) (i : Fin k) :
    permuteNodes π y i.val=y (π i) := dif_pos i.isLt

theorem normalized_permute (m : ℕ) (π : Equiv.Perm (Fin (2*m))) (y : ℕ → K) (t : K) :
    (∏ i ∈ range (2*m),permuteNodes π y i)^(2*m-2) / vand (2*m) (permuteNodes π y) *
      H m t (permuteNodes π y) = (∏ i ∈ range (2*m),y i)^(2*m-2) / vand (2*m) y * H m t y := by
  let S : K := (Equiv.Perm.sign π : ℤ)
  have vander (x : ℕ → K) : vand (2*m) x = (vandermonde (fun i : Fin (2*m) => x i)).det := by
    rw [vand,pair_fin,det_vandermonde]
  have pp : (∏ i ∈ range (2*m),permuteNodes π y i) = ∏ i ∈ range (2*m),y i := by
    simp_rw [←Fin.prod_univ_eq_prod_range,permute_at]
    exact Equiv.prod_comp π (fun i : Fin (2*m) => y i.val)
  have vd : vand (2*m) (permuteNodes π y)=S*vand (2*m) y := by
    rw [vander,vander,←det_permute π (vandermonde (fun i : Fin (2*m) => y i))]
    apply congrArg det; ext i j; simp [vandermonde,permute_at]
  have Hd : H m t (permuteNodes π y)=S*H m t y := by
    unfold H alternant
    rw [←det_permute]
    apply congrArg det; ext i j
    simp [permute_at,submatrix_apply]
  rw [pp,vd,Hd]
  rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h|h <;> simp [S,h,div_neg]

end
end GogMagog.IOTZProof
