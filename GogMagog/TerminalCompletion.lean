import GogMagog.TerminalFibreCard
import Mathlib.Data.Int.Interval
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! The finite terminal-completion formula (B4).
The cells of an integer triangle are the pairs with i+j < k. Canonical zero
padding makes equality of completed triangles coincide with equality on cells. -/
namespace GogMagog.TerminalCompletion
open GogMagog.TerminalClipping Finset
noncomputable section

abbrev Completion (k : ℕ) (p : ℕ → ℤ) :=
  { A : Grid // Interlaces k A ∧ (∀ j, j < k → A 0 j = p j) ∧
    ∀ i j, k ≤ i+j → A i j = 0 }

def shiftTop (p : ℕ → ℤ) (d j : ℕ) : ℤ :=
  if j=0 then 1-(d:ℤ) else p j

private theorem col_le {A : Grid} {k : ℕ} (hA : Interlaces k A)
    (a b j : ℕ) (hab : a≤b) (h : b+j<k) : A a j ≤ A b j := by
  induction b with
  | zero =>
    have e : a=0 := by omega
    subst a
    rfl
  | succ b ih =>
    by_cases e : a=b+1
    · subst a; rfl
    · exact le_trans (ih (by omega) (by omega)) (hA.2.1 b j (by omega))

private theorem top_bounds {k : ℕ} {p : ℕ → ℤ} (A : Completion k p) (i j : ℕ)
    (h : i+j<k) : p j ≤ A.val i j ∧ A.val i j ≤ p (i+j) := by
  constructor
  · rw [← A.property.2.1 j (by omega)]
    exact col_le A.property.1 0 i j (by omega) h
  · induction i generalizing j with
    | zero => simp [A.property.2.1 j (by omega)]
    | succ i ih =>
      have hu := le_trans (A.property.1.2.2 i j (by omega)) (ih (j+1) (by omega))
      simpa only [Nat.succ_add, Nat.add_succ] using hu

private abbrev Cell (k : ℕ) := {c : Fin k × Fin k // c.1.val+c.2.val < k}

instance completionFinite (k : ℕ) (p : ℕ → ℤ) : Finite (Completion k p) := by
  let encode (A : Completion k p) (c : Cell k) :
      ↥(Finset.Icc (p c.val.2.val) (p (c.val.1.val+c.val.2.val))) :=
    ⟨A.val c.val.1.val c.val.2.val, Finset.mem_Icc.mpr (top_bounds A _ _ c.property)⟩
  apply Finite.of_injective encode
  intro A B e
  apply Subtype.ext
  funext i j
  by_cases h : i+j<k
  · let c : Cell k := ⟨(⟨i,by omega⟩,⟨j,by omega⟩),h⟩
    exact congrArg Subtype.val (congrFun e c)
  · rw [A.property.2.2 i j (by omega), B.property.2.2 i j (by omega)]

noncomputable instance completionFintype (k : ℕ) (p : ℕ → ℤ) : Fintype (Completion k p) :=
  Fintype.ofFinite _

section
variable {k : ℕ} {p : ℕ → ℤ} (hk : 0 < k) (hp : p 0=1)

include hk hp in
private theorem leftPositive (B : Completion k p) (i j : ℕ) (h : i+j<k) :
    1 ≤ B.val i j := by
  have h00 : B.val 0 0=1 := (B.property.2.1 0 hk).trans hp
  have hc : 1 ≤ B.val i 0 := h00 ▸ col_le B.property.1 0 i 0 (by omega) (by omega)
  induction j with
  | zero => exact hc
  | succ j ih => exact le_trans (ih (by omega)) (le_of_lt (B.property.1.1 i j (by omega)))

private def ones (B : Completion k p) := (Finset.range k).filter (fun i => B.val i 0 = 1)

include hk hp in
private theorem ones_nonempty (B : Completion k p) : (ones B).Nonempty := by
  refine ⟨0, mem_filter.mpr ⟨mem_range.mpr hk, (B.property.2.1 0 hk).trans hp⟩⟩

/-- Number of first-column ones strictly below the prescribed top row. -/
def radius (B : Completion k p) : Fin k :=
  let m := (ones B).max' (ones_nonempty hk hp B)
  ⟨m, mem_range.mp (mem_filter.mp ((ones B).max'_mem _)).1⟩

theorem radius_spec (B : Completion k p) : Prefix k (radius hk hp B).val B.val := by
  let m := (ones B).max' (ones_nonempty hk hp B)
  have hm := mem_filter.mp ((ones B).max'_mem (ones_nonempty hk hp B))
  intro i h
  constructor
  · intro e
    exact (ones B).le_max' i (mem_filter.mpr ⟨mem_range.mpr h,e⟩)
  · intro hi
    have hu := col_le B.property.1 i m 0 hi (by have := mem_range.mp hm.1; omega)
    have hl := leftPositive hk hp B i 0 (by omega)
    exact le_antisymm (hm.2 ▸ hu) hl

end

private def clipped (k : ℕ) (A : Grid) : Grid :=
  fun i j => if i+j<k then max 1 (A i j) else A i j

variable {k : ℕ} {p : ℕ → ℤ} (hk : 0<k) (hp : p 0=1)
    (ht : ∀ j, 0<j → j<k → 1<p j)

include ht in
private theorem strictTail (d : ℕ) (A : Completion k (shiftTop p d)) (i j : ℕ)
    (hj : 0<j) (h : i+j<k) : 1<A.val i j := by
  have hlo := (top_bounds A i j h).1
  apply lt_of_lt_of_le (ht j hj (by omega))
  simpa [shiftTop, Nat.ne_of_gt hj] using hlo

/-- Clamp all cells at one. Strictness of rows survives because every column
after column zero lies above one already. -/
def clip (d : ℕ) (A : Completion k (shiftTop p d)) : Completion k p := by
  refine ⟨clipped k A.val, ⟨?_,?_,?_⟩, ?_, ?_⟩
  · intro i j h
    have ht' := strictTail ht d A i (j+1) (by omega) (by omega)
    simp only [clipped, if_pos (show i+j<k by omega), if_pos (show i+(j+1)<k by omega)]
    rw [max_eq_right (le_of_lt ht')]
    exact max_lt ht' (A.property.1.1 i j h)
  · intro i j h
    simp only [clipped, if_pos (show i+j<k by omega), if_pos (show i+1+j<k by omega)]
    exact max_le_max_left _ (A.property.1.2.1 i j h)
  · intro i j h
    simp only [clipped, if_pos (show i+1+j<k by omega), if_pos (show i+(j+1)<k by omega)]
    exact max_le_max_left _ (A.property.1.2.2 i j h)
  · intro j h
    simp only [clipped, Nat.zero_add, if_pos h, A.property.2.1 j h]
    by_cases e : j=0
    · subst j; simp [shiftTop,hp]
    · simp [shiftTop,e,max_eq_right (le_of_lt (ht j (by omega) h))]
  · intro i j h
    simp [clipped, Nat.not_lt.mpr h, A.property.2.2 i j h]

/-- The set-theoretic fibre of the between-completions map agrees with the
local fibre used for the stars-and-bars count. -/
def clipFibreEquiv (d : ℕ) (B : Completion k p) :
    {A : Completion k (shiftTop p d) // clip hp ht d A = B} ≃ Fibre k d B.val where
  toFun x := by
    let A := x.val
    have e (i j : ℕ) : clipped k A.val i j = B.val i j :=
      congrArg (fun C : Completion k p => C.val i j) x.property
    refine ⟨A.val, A.property.1, ?_, ?_, ?_⟩
    · simpa [shiftTop] using A.property.2.1 0 hk
    · intro i j h
      simpa [clipped,h] using e i j
    · intro i j h
      simpa [clipped,Nat.not_lt.mpr h] using e i j
  invFun A := by
    have ha (j : ℕ) (hj : j<k) : A.val 0 j = shiftTop p d j := by
      by_cases e : j=0
      · subst j; simpa [shiftTop] using A.property.2.1
      · have he := fibre_eq_outside k (radius hk hp B).val d B.val B.property.1
          (leftPositive hk hp B) (radius_spec hk hp B) A 0 j (by simp [e])
        simpa [shiftTop,e,B.property.2.1 j hj] using he
    let C : Completion k (shiftTop p d) := ⟨A.val, A.property.1, ha,
      fun i j h => (A.property.2.2.2 i j h).trans (B.property.2.2 i j h)⟩
    refine ⟨C,Subtype.ext ?_⟩
    funext i j
    change clipped k A.val i j = B.val i j
    by_cases h : i+j<k
    · simpa [clipped,h] using A.property.2.2.1 i j h
    · simpa [clipped,h] using A.property.2.2.2 i j (by omega)
  left_inv _ := rfl
  right_inv _ := rfl

include ht in
/-- Count all integer completions after lowering the first entry of the top
row. This statement sums over actual positive completions with top row p. -/
theorem completion_count (d : ℕ) :
    Nat.card (Completion k (shiftTop p d)) =
      ∑ B : Completion k p, (d+(radius hk hp B).val).choose (radius hk hp B).val := by
  classical
  rw [← Nat.card_congr (Equiv.sigmaFiberEquiv (clip hp ht d)), Nat.card_sigma]
  apply sum_congr rfl
  intro B _
  rw [Nat.card_congr (clipFibreEquiv hk hp ht d B)]
  exact TerminalFibreCard.fibre_card k (radius hk hp B).val d (radius hk hp B).isLt
    B.val B.property.1 (leftPositive hk hp B) (radius_spec hk hp B)

end
end GogMagog.TerminalCompletion
