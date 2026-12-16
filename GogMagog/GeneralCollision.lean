import GogMagog.IOTZDet

/-! Rank-two specialization of the two-block determinant in (A3).
The block lengths are independent, hence include both parities. -/
namespace GogMagog.GeneralCollision
open Matrix Finset
open IOTZProof (bidiag det_bidiag shift)
noncomputable section
variable {K : Type*} [Field K]

abbrev Cols (r t : ℕ) := Fin r ⊕ Fin t

def row {r t : ℕ} (x a b : K) : Cols r t → K :=
  Sum.elim (fun j => a*x^j.val) (fun j => b*x^j.val)

def mat {r t : ℕ} (s : Cols r t → ℕ) (x a b : ℕ → K) : Matrix (Cols r t) (Cols r t) K :=
  of fun i => row (x (s i)) (a (s i)) (b (s i))

def splitCol (r s : ℕ) : (Fin 2 ⊕ Cols r s) ≃ Cols (r+1) (s+1) where
  toFun := Sum.elim (Fin.cases (.inl 0) (fun _ => .inr 0))
    (Sum.elim (fun j => .inl j.succ) (fun j => .inr j.succ))
  invFun := Sum.elim (Fin.cases (.inl 0) (fun j => .inr (.inl j)))
    (Fin.cases (.inl 1) (fun j => .inr (.inr j)))
  left_inv := by
    rintro (i | (i | i))
    · fin_cases i <;> rfl
    · rfl
    · rfl
  right_inv := by
    rintro (i | i) <;> refine Fin.cases ?_ (fun _ => ?_) i <;> rfl

private theorem next_col {r t : ℕ} (B : Matrix (Cols (r+1) (t+1)) (Cols (r+1) (t+1)) K) (z : K)
    (i : Cols (r+1) (t+1)) (j : Fin (r+1)) (g : Fin (r+1) → K)
    (part : ∀ k, B i (.inl k)=g k) :
    (B * fromBlocks (bidiag r z) 0 0 (bidiag t z)) i (.inl j) =
      g j - Fin.cases 0 (fun k => g k.castSucc*z) j := by
  simp only [mul_apply, Fintype.sum_sum_type, fromBlocks_apply₁₁, fromBlocks_apply₂₁,
    zero_apply, mul_zero, sum_const_zero, add_zero, bidiag, sub_apply,
    mul_sub, sum_sub_distrib, part, one_apply, mul_ite, mul_one, mul_zero,
    sum_ite_eq', mem_univ, if_true]
  congr 1
  refine Fin.cases ?_ (fun k => ?_) j <;> simp [shift,mul_ite]

private theorem next_col' {r t : ℕ} (B : Matrix (Cols (r+1) (t+1)) (Cols (r+1) (t+1)) K) (z : K)
    (i : Cols (r+1) (t+1)) (j : Fin (t+1)) (g : Fin (t+1) → K)
    (part : ∀ k, B i (.inr k)=g k) :
    (B * fromBlocks (bidiag r z) 0 0 (bidiag t z)) i (.inr j) =
      g j - Fin.cases 0 (fun k => g k.castSucc*z) j := by
  simp only [mul_apply, Fintype.sum_sum_type, fromBlocks_apply₁₂, fromBlocks_apply₂₂,
    zero_apply, mul_zero, sum_const_zero, zero_add, bidiag, sub_apply,
    mul_sub, sum_sub_distrib, part, one_apply, mul_ite, mul_one, mul_zero,
    sum_ite_eq', mem_univ, if_true]
  congr 1
  refine Fin.cases ?_ (fun k => ?_) j <;> simp [shift,mul_ite]

/-- At a collision of row coordinates, two constants give a 2×2 minor.
All remaining rows contribute one factor xᵢ−z and the smaller alternant. -/
theorem collision_one {r t : ℕ} (s : Cols (r+1) (t+1) → ℕ) (e : (Fin 2 ⊕ Cols r t) ≃ Cols (r+1) (t+1))
    (x a b : ℕ → K) (z : K) (same : ∀ i : Fin 2, x (s (e (.inl i)))=z) :
    let i := s (e (.inl 0))
    let j := s (e (.inl 1))
    let rest := fun u => s (e (.inr u))
    let D := fromBlocks (bidiag r z) 0 0 (bidiag t z)
    ((mat s x a b * D).submatrix e (splitCol r t)).det =
      (a i*b j-b i*a j)*(∏ u, (x (rest u)-z))*(mat rest x a b).det := by
  dsimp only
  let M := mat s x a b
  let D := fromBlocks (bidiag r z) 0 0 (bidiag t z)
  let rest := fun u : Cols r t => s (e (.inr u))
  let head := fun u : Fin 2 => s (e (.inl u))
  let A : Matrix (Fin 2) (Fin 2) K := of fun i => ![a (head i), b (head i)]
  let C : Matrix (Cols r t) (Fin 2) K := of fun i => ![a (rest i), b (rest i)]
  let T : Matrix (Cols r t) (Cols r t) K := of fun i j => (x (rest i)-z)*mat rest x a b i j
  have first (i : Cols (r+1) (t+1)) (j : Fin 2) :
      (M*D) i (splitCol r t (.inl j)) = ![a (s i), b (s i)] j := by
    fin_cases j
    · change (M*D) i (.inl 0) = a (s i)
      rw [next_col M z _ _ (fun k => a (s i)*x (s i)^k.val) (fun _ => rfl)]
      simp
    · change (M*D) i (.inr 0) = b (s i)
      rw [next_col' M z _ _ (fun k => b (s i)*x (s i)^k.val) (fun _ => rfl)]
      simp
  have tail (i : Cols (r+1) (t+1)) (j : Cols r t) :
      (M*D) i (splitCol r t (.inr j)) = (x (s i)-z)*row (r:=r) (t:=t) (x (s i)) (a (s i)) (b (s i)) j := by
    rcases j with j|j
    · change (M*D) i (.inl j.succ) = _ * (a (s i)*x (s i)^j.val)
      rw [next_col M z _ _ (fun k => a (s i)*x (s i)^k.val) (fun _ => rfl)]
      simp only [Fin.cases_succ,Fin.val_succ,Fin.coe_castSucc,pow_succ]; ring
    · change (M*D) i (.inr j.succ) = _ * (b (s i)*x (s i)^j.val)
      rw [next_col' M z _ _ (fun k => b (s i)*x (s i)^k.val) (fun _ => rfl)]
      simp only [Fin.cases_succ,Fin.val_succ,Fin.coe_castSucc,pow_succ]; ring
  have block : (M*D).submatrix e (splitCol r t) = fromBlocks A 0 C T := by
    ext i j
    rcases i with i|i <;> rcases j with j|j
    · exact first _ _
    · simp [submatrix_apply,tail,same]
    · exact first _ _
    · exact tail _ _
  change ((M*D).submatrix e (splitCol r t)).det = _
  rw [block,det_fromBlocks_zero₁₂, show T.det = _ from det_mul_column _ (mat rest x a b)]
  simp [A,head,rest,det_fin_two]; ring

end
end GogMagog.GeneralCollision
