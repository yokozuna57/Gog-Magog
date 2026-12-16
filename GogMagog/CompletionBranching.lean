import GogMagog.TerminalCompletion

/-! Branching by the whole first row below a prescribed top row, for
arbitrary integral entries. Padding is canonical on both sides. -/
namespace GogMagog.TerminalCompletion
open TerminalClipping
noncomputable section

/-- Strictness of the active entries of an integer row of length k. -/
def RowStrict (k : ℕ) (p : ℕ → ℤ) : Prop :=
  ∀ j, j+1<k → p j<p (j+1)

/-- All strictly increasing rows interlacing p, with zero padding. -/
abbrev NextRow (k : ℕ) (p : ℕ → ℤ) :=
  { q : ℕ → ℤ // RowStrict k q ∧
    (∀ j, j<k → p j ≤ q j ∧ q j ≤ p (j+1)) ∧ ∀ j, k≤j → q j=0 }

instance nextRowFinite (k : ℕ) (p : ℕ → ℤ) : Finite (NextRow k p) := by
  let enc (q : NextRow k p) (j : Fin k) : ↥(Finset.Icc (p j) (p (j.val+1))) :=
    ⟨q.val j, Finset.mem_Icc.mpr (q.property.2.1 j j.isLt)⟩
  apply Finite.of_injective enc
  intro x y h
  apply Subtype.ext
  funext j
  by_cases hj : j<k
  · exact congrArg Subtype.val (congrFun h ⟨j,hj⟩)
  · rw [x.property.2.2 j (by omega),y.property.2.2 j (by omega)]

instance nextRowFintype (k : ℕ) (p : ℕ → ℤ) : Fintype (NextRow k p) := Fintype.ofFinite _

private def firstBelow {k : ℕ} {p : ℕ → ℤ} (A : Completion (k+1) p) : NextRow k p := by
  refine ⟨A.val 1, ?_,?_,?_⟩
  · intro j h; exact A.property.1.1 1 j (by omega)
  · intro j h
    rw [←A.property.2.1 j (by omega), ←A.property.2.1 (j+1) (by omega)]
    exact ⟨A.property.1.2.1 0 j (by omega), A.property.1.2.2 0 j (by omega)⟩
  · intro j h; exact A.property.2.2 1 j (by omega)

private def tailGrid {k : ℕ} {p : ℕ → ℤ} (A : Completion (k+1) p) :
    Completion k (firstBelow A).val := by
  refine ⟨fun i => A.val (i+1), ⟨?_,?_,?_⟩, ?_, ?_⟩
  · intro i j h; exact A.property.1.1 (i+1) j (by omega)
  · intro i j h; exact A.property.1.2.1 (i+1) j (by omega)
  · intro i j h; exact A.property.1.2.2 (i+1) j (by omega)
  · intro j _; rfl
  · intro i j h; exact A.property.2.2 (i+1) j (by omega)

private def joinGrid (k : ℕ) (p : ℕ → ℤ) (A : Grid) : Grid
  | 0,j => if j<k+1 then p j else 0
  | i+1,j => A i j

private def addTop {k : ℕ} {p : ℕ → ℤ} (sp : RowStrict (k+1) p)
    (q : NextRow k p) (A : Completion k q.val) : Completion (k+1) p := by
  refine ⟨joinGrid k p A.val, ⟨?_,?_,?_⟩, ?_, ?_⟩
  · intro i j h
    cases i with
    | zero => simpa [joinGrid,show j<k+1 by omega,show j+1<k+1 by omega] using sp j (by omega)
    | succ i => exact A.property.1.1 i j (by omega)
  · intro i j h
    cases i with
    | zero => simpa [joinGrid,show j<k+1 by omega,A.property.2.1 j (by omega)] using (q.property.2.1 j (by omega)).1
    | succ i => exact A.property.1.2.1 i j (by omega)
  · intro i j h
    cases i with
    | zero => simpa [joinGrid,show j+1<k+1 by omega,A.property.2.1 j (by omega)] using (q.property.2.1 j (by omega)).2
    | succ i => exact A.property.1.2.2 i j (by omega)
  · intro j h; simp [joinGrid,h]
  · intro i j h
    cases i with
    | zero => simp [joinGrid,show ¬j<k+1 by omega]
    | succ i => exact A.property.2.2 i j (by omega)

/-- Delete the top row; the inverse adds the prescribed row. -/
def rowBranchEquiv {k : ℕ} {p : ℕ → ℤ} (sp : RowStrict (k+1) p) :
    Completion (k+1) p ≃ Σ q : NextRow k p, Completion k q.val where
  toFun A := ⟨firstBelow A,tailGrid A⟩
  invFun B := addTop sp B.1 B.2
  left_inv A := by
    apply Subtype.ext
    funext i j
    cases i with
    | zero =>
      change (if j<k+1 then p j else 0) = A.val 0 j
      split_ifs with hj
      · exact (A.property.2.1 j hj).symm
      · exact (A.property.2.2 0 j (by omega)).symm
    | succ i => rfl
  right_inv := by
    rintro ⟨q,A⟩
    have eq : firstBelow (addTop sp q A) = q := by
      apply Subtype.ext; funext j
      change A.val 0 j=q.val j
      by_cases h : j<k
      · exact A.property.2.1 j h
      · rw [A.property.2.2 0 j (by omega),q.property.2.2 j (by omega)]
    apply Sigma.ext eq
    change HEq (tailGrid (addTop sp q A)) A
    apply (Subtype.heq_iff_coe_eq (by intro x; rw [eq])).mpr
    rfl

theorem count_empty (p : ℕ → ℤ) : Nat.card (Completion 0 p) = 1 := by
  let z : Completion 0 p := ⟨fun _ _ => 0, ⟨by omega,by omega,by omega⟩,by omega, by simp⟩
  letI : Unique (Completion 0 p) :=
    ⟨⟨z⟩,fun A => Subtype.ext (funext fun i => funext fun j => A.property.2.2 i j (by omega))⟩
  simp

end
end GogMagog.TerminalCompletion
