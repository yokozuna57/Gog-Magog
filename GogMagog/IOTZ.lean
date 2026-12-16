import GogMagog.IOTZRecurrence

/-! The Ishikawa–Okada–Tagawa–Zeng identity in the precise coordinates
required by the even-rank Gog–Magog determinant reduction. -/
namespace GogMagog.IOTZProof
open Matrix Finset EvenDeterminants
noncomputable section
variable {K : Type*} [Field K]

private def colIndex (r : ℕ) : Col r ≃ Fin (2*r) :=
  finSumFinEquiv.trans (finCongr (by omega))

def rangeRows (r : ℕ) : Col r ≃ ↥(range (2*r)) :=
  (colIndex r).trans {
    toFun := fun i => ⟨i.val,mem_range.mpr i.isLt⟩
    invFun := fun i => ⟨i.val,mem_range.mp i.property⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
  }

theorem det_alternant (r : ℕ) (x a b : ℕ → K) :
    (mat (fun i => ((rangeRows r) i).val) x a b).det = alternant r x a b := by
  let B : Matrix (Fin (2*r)) (Fin (2*r)) K := of fun i j =>
    if j.val < r then a i * x i ^ j.val else b i * x i ^ (j.val-r)
  have eq : mat (fun i => ((rangeRows r) i).val) x a b = B.submatrix (colIndex r) (colIndex r) := by
    ext i j
    rcases j with j|j
    · change a _ * x _^j.val = if j.val < r then _ else _
      rw [if_pos j.isLt]
      rfl
    · change b _ * x _^j.val = if r+j.val < r then _ else _
      rw [if_neg (by omega)]
      change b _ * x _^j.val = b _ * x _^(r+j.val-r)
      rw [Nat.add_sub_cancel_left]
      rfl
  rw [eq,det_submatrix_equiv_self]
  rfl

/-- All-rank IOTZ over every field, with distinct nodes as in the original definition. -/
theorem iotz (r : ℕ) : IOTZ r K := by
  intro x a b c d inj
  let s := rangeRows r
  have h := iotz_set r (range (2*r)) (by simp) s x a b c d
    (fun i hi j hj e => by
      by_contra ne
      exact inj i (mem_range.mp hi) j (mem_range.mp hj) ne e)
  unfold pairDet at h
  rw [det_alternant,det_alternant] at h
  exact h

/-- Even-rank (A6), using only the two indicated (A3) determinant evaluations
and the regularity conditions on the specialization. -/
theorem A6_even_of_A3 (r : Nat) (positive : 0 < r)
    (t : K) (v : Nat → K) (F₀ Nₚ : K)
    (nonzero : ∀ i < 2*r, v i ≠ 0)
    (distinct : ∀ i < 2*r, ∀ j < 2*r, i ≠ j → J (v i) ≠ J (v j))
    (regular : ∀ i < 2*r, ∀ j < 2*r, i ≠ j → Reflection.V (v i) (v j) ≠ 0)
    (dv : vand (2*r) v ≠ 0)
    (A3_zero : F₀ = (-1:K)^(r*(r-1)/2) * (∏ i ∈ range (2*r),v i)^(2*r-2) /
                    vand (2*r) v * H r 0 v)
    (A3_deformed : Nₚ = (-1:K)^(r*(r-1)/2) * (∏ i ∈ range (2*r),v i)^(2*r-2) /
                    vand (2*r) v * H r t v) :
    (-1:K)^((2*r).choose 2) * pairProd (2*r) (fun i j => Reflection.V (v i) (v j)) /
      vand (2*r) v * Schur.recursivePf (fun i j => L t (v i) (v j)) r (range (2*r))
      = F₀*Nₚ :=
  A6_even r positive (iotz r) t v F₀ Nₚ nonzero distinct regular dv A3_zero A3_deformed

end
end GogMagog.IOTZProof
