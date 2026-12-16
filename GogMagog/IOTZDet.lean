import GogMagog.Interpolation
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Data.Matrix.Notation
import Mathlib.Data.Fin.Tuple.Basic

/-! Determinant factors for the interpolation proof of the IOTZ identity. -/
namespace GogMagog.IOTZProof
open Matrix Finset Polynomial
noncomputable section
variable {K : Type*} [Field K]

abbrev Col (r : ℕ) := Fin r ⊕ Fin r

/-- Each row is a pair of geometric progressions with independent amplitudes. -/
def row {r : ℕ} (x a b : K) : Col r → K :=
  Sum.elim (fun j => a*x^j.val) (fun j => b*x^j.val)

def mat {r : ℕ} (s : Col r → ℕ) (x a b : ℕ → K) : Matrix (Col r) (Col r) K :=
  of fun i => row (x (s i)) (a (s i)) (b (s i))

def pairDet {r : ℕ} (s : Col r → ℕ) (x a b c d : ℕ → K) : K :=
  (mat s x a b).det * (mat s x c d).det

/-- Row and column permutations have identical signs on both factors. -/
theorem pair_reindex {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (M N : Matrix κ κ K) (e f : ι ≃ κ) :
    (M.submatrix e f).det*(N.submatrix e f).det = M.det*N.det := by
  let p := e.symm.trans f
  have rearr (A : Matrix κ κ K) : A.submatrix e f = (A.submatrix id p).submatrix e e := by
    ext i j
    simp [p]
  rw [rearr M,rearr N,det_submatrix_equiv_self,det_submatrix_equiv_self,det_permute',det_permute']
  have hsign : (((Equiv.Perm.sign p : ℤˣ) : ℤ) : K) *
      (((Equiv.Perm.sign p : ℤˣ) : ℤ) : K) = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign p) with h | h <;> simp [h]
  change _ * _ * (_ * _) = _
  calc
    _ = ((((Equiv.Perm.sign p : ℤˣ) : ℤ) : K) * (((Equiv.Perm.sign p : ℤˣ) : ℤ) : K)) *
      (M.det*N.det) := by ring
    _ = _ := by rw [hsign,one_mul]

/-- Column ordering: constants from both blocks, then positive powers. -/
def splitCol (r : ℕ) : (Fin 2 ⊕ Col r) ≃ Col (r+1) where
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

def shift (r : ℕ) (z : K) : Matrix (Fin (r+1)) (Fin (r+1)) K :=
  of fun i j => Fin.cases 0 (fun k => if i=k.castSucc then z else 0) j

def bidiag (r : ℕ) (z : K) : Matrix (Fin (r+1)) (Fin (r+1)) K := 1-shift r z

theorem det_bidiag (r : ℕ) (z : K) : (bidiag r z).det=1 := by
  have diag (i : Fin (r+1)) : shift r z i i=0 := by
    refine Fin.cases ?_ (fun j => ?_) i
    · rfl
    · have h : j.succ ≠ j.castSucc := by intro eq; have := congrArg Fin.val eq; change j.val+1 = j.val at this; omega
      simp [shift,h]
  have tri : (bidiag r z).BlockTriangular id := by
    intro i j h
    have ij : i≠j := ne_of_gt h
    change (1 : Matrix _ _ K) i j - shift r z i j = 0
    rw [one_apply_ne ij, zero_sub, neg_eq_zero]
    revert h ij
    refine Fin.cases ?_ (fun j => ?_) j
    · intros; rfl
    · intro h _
      have ne : i≠j.castSucc := by intro eq; subst i; change j.val+1<j.val at h; omega
      simp [shift,ne]
  rw [det_of_upperTriangular tri]
  simp [bidiag,diag]

private theorem next_col {r : ℕ} (B : Matrix (Col (r+1)) (Col (r+1)) K) (z : K)
    (i : Col (r+1)) (j : Fin (r+1)) (g : Fin (r+1) → K)
    (part : ∀ k, B i (.inl k)=g k) :
    (B * fromBlocks (bidiag r z) 0 0 (bidiag r z)) i (.inl j) =
      g j - Fin.cases 0 (fun k => g k.castSucc*z) j := by
  simp only [mul_apply, Fintype.sum_sum_type, fromBlocks_apply₁₁, fromBlocks_apply₂₁,
    zero_apply, mul_zero, sum_const_zero, add_zero, bidiag, sub_apply,
    mul_sub, sum_sub_distrib, part, one_apply, mul_ite, mul_one, mul_zero,
    sum_ite_eq', mem_univ, if_true]
  congr 1
  refine Fin.cases ?_ (fun k => ?_) j <;> simp [shift,mul_ite]

private theorem next_col' {r : ℕ} (B : Matrix (Col (r+1)) (Col (r+1)) K) (z : K)
    (i : Col (r+1)) (j : Fin (r+1)) (g : Fin (r+1) → K)
    (part : ∀ k, B i (.inr k)=g k) :
    (B * fromBlocks (bidiag r z) 0 0 (bidiag r z)) i (.inr j) =
      g j - Fin.cases 0 (fun k => g k.castSucc*z) j := by
  simp only [mul_apply, Fintype.sum_sum_type, fromBlocks_apply₁₂, fromBlocks_apply₂₂,
    zero_apply, mul_zero, sum_const_zero, zero_add, bidiag, sub_apply,
    mul_sub, sum_sub_distrib, part, one_apply, mul_ite, mul_one, mul_zero,
    sum_ite_eq', mem_univ, if_true]
  congr 1
  refine Fin.cases ?_ (fun k => ?_) j <;> simp [shift,mul_ite]

/-- At a collision of row coordinates, two constants give a 2×2 minor.
All remaining rows contribute one factor xᵢ−z and the smaller alternant. -/
theorem collision_one {r : ℕ} (s : Col (r+1) → ℕ) (e : (Fin 2 ⊕ Col r) ≃ Col (r+1))
    (x a b : ℕ → K) (z : K) (same : ∀ i : Fin 2, x (s (e (.inl i)))=z) :
    let i := s (e (.inl 0))
    let j := s (e (.inl 1))
    let rest := fun u => s (e (.inr u))
    let D := fromBlocks (bidiag r z) 0 0 (bidiag r z)
    ((mat s x a b * D).submatrix e (splitCol r)).det =
      (a i*b j-b i*a j)*(∏ u, (x (rest u)-z))*(mat rest x a b).det := by
  dsimp only
  let M := mat s x a b
  let D := fromBlocks (bidiag r z) 0 0 (bidiag r z)
  let rest := fun u : Col r => s (e (.inr u))
  let head := fun u : Fin 2 => s (e (.inl u))
  let A : Matrix (Fin 2) (Fin 2) K := of fun i => ![a (head i), b (head i)]
  let C : Matrix (Col r) (Fin 2) K := of fun i => ![a (rest i), b (rest i)]
  let T : Matrix (Col r) (Col r) K := of fun i j => (x (rest i)-z)*mat rest x a b i j
  have first (i : Col (r+1)) (j : Fin 2) :
      (M*D) i (splitCol r (.inl j)) = ![a (s i), b (s i)] j := by
    fin_cases j
    · change (M*D) i (.inl 0) = a (s i)
      rw [next_col M z _ _ (fun k => a (s i)*x (s i)^k.val) (fun _ => rfl)]
      simp
    · change (M*D) i (.inr 0) = b (s i)
      rw [next_col' M z _ _ (fun k => b (s i)*x (s i)^k.val) (fun _ => rfl)]
      simp
  have tail (i : Col (r+1)) (j : Col r) :
      (M*D) i (splitCol r (.inr j)) = (x (s i)-z)*row (x (s i)) (a (s i)) (b (s i)) j := by
    rcases j with j|j
    · change (M*D) i (.inl j.succ) = _ * (a (s i)*x (s i)^j.val)
      rw [next_col M z _ _ (fun k => a (s i)*x (s i)^k.val) (fun _ => rfl)]
      simp only [Fin.cases_succ,Fin.val_succ,Fin.coe_castSucc,pow_succ]; ring
    · change (M*D) i (.inr j.succ) = _ * (b (s i)*x (s i)^j.val)
      rw [next_col' M z _ _ (fun k => b (s i)*x (s i)^k.val) (fun _ => rfl)]
      simp only [Fin.cases_succ,Fin.val_succ,Fin.coe_castSucc,pow_succ]; ring
  have block : (M*D).submatrix e (splitCol r) = fromBlocks A 0 C T := by
    ext i j
    rcases i with i|i <;> rcases j with j|j
    · exact first _ _
    · simp [submatrix_apply,tail,same]
    · exact first _ _
    · exact tail _ _
  change ((M*D).submatrix e (splitCol r)).det = _
  rw [block,det_fromBlocks_zero₁₂, show T.det = _ from det_mul_column _ (mat rest x a b)]
  simp [A,head,rest,det_fin_two]; ring

theorem collision_pair {r : ℕ} (s : Col (r+1) → ℕ) (e : (Fin 2 ⊕ Col r) ≃ Col (r+1))
    (x a b c d : ℕ → K) (z : K) (same : ∀ i : Fin 2, x (s (e (.inl i)))=z) :
    let i := s (e (.inl 0))
    let j := s (e (.inl 1))
    let rest := fun u => s (e (.inr u))
    pairDet s x a b c d = (a i*b j-b i*a j)*(c i*d j-d i*c j)*
      (∏ u, (x (rest u)-z))^2*pairDet rest x a b c d := by
  dsimp only
  let D := fromBlocks (bidiag r z) 0 0 (bidiag r z)
  have hd : D.det=1 := by simp [D,det_fromBlocks_zero₂₁,det_bidiag]
  have both := pair_reindex (mat s x a b*D) (mat s x c d*D) e (splitCol r)
  rw [det_mul,det_mul,hd,mul_one,mul_one] at both
  change _ = (mat s x a b).det*(mat s x c d).det at both
  rw [pairDet,←both,collision_one s e x a b z same,collision_one s e x c d z same,pairDet]
  ring
end
end GogMagog.IOTZProof
