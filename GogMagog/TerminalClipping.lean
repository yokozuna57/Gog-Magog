import Mathlib.Data.Int.Order.Basic
import Mathlib.Logic.Equiv.Defs

/-! The fibres of the terminal left-wall clipping map. The triangle has cells
i+j<k and fixed exterior values. The statistic omits the prescribed top row. -/
namespace GogMagog.TerminalClipping

abbrev Grid := ℕ → ℕ → ℤ

def Interlaces (k : ℕ) (A : Grid) : Prop :=
  (∀ i j, i+j+1 < k → A i j < A i (j+1)) ∧
  (∀ i j, i+j+1 < k → A i j ≤ A (i+1) j) ∧
  (∀ i j, i+j+1 < k → A (i+1) j ≤ A i (j+1))

/-- The first column of a positive triangle is nondecreasing. Thus the
ones form a prefix. Here r counts the ones strictly below the top row. -/
def Prefix (k r : ℕ) (B : Grid) : Prop :=
  ∀ i, i < k → (B i 0 = 1 ↔ i ≤ r)

def Fibre (k d : ℕ) (B : Grid) :=
  { A : Grid // Interlaces k A ∧ A 0 0 = 1-(d:ℤ) ∧
    (∀ i j, i+j < k → max 1 (A i j) = B i j) ∧
    (∀ i j, k ≤ i+j → A i j = B i j) }

/-- The r lower entries, together with their fixed top entry. Adjacent
inequalities are used rather than requiring a particular sorted-list API. -/
def PrefixValues (r d : ℕ) :=
  { f : Fin (r+1) → ℤ // f ⟨0,by omega⟩ = 1-(d:ℤ) ∧
    (∀ i, f i ≤ 1) ∧
    (∀ (i : ℕ) (hi : i+1 ≤ r),
      f ⟨i,by omega⟩ ≤ f ⟨i+1,by omega⟩) }

def liftGrid (r : ℕ) (B : Grid) (f : Fin (r+1) → ℤ) : Grid :=
  fun i j => if h : i ≤ r ∧ j = 0 then f ⟨i,by omega⟩ else B i j

private theorem lift_le (k r : ℕ) (hr : r < k) (B : Grid)
    (hpref : Prefix k r B) (f : Fin (r+1) → ℤ) (hf : ∀ i, f i ≤ 1)
    (i j : ℕ) : liftGrid r B f i j ≤ B i j := by
  unfold liftGrid
  split
  next h =>
    obtain ⟨hi,hj⟩ := h
    subst j
    rw [(hpref i (by omega)).mpr hi]
    exact hf _
  next h => exact le_rfl

private theorem above_one (k r : ℕ) (B : Grid) (hB : Interlaces k B)
    (pos : ∀ i j, i+j<k → 1≤B i j) (hpref : Prefix k r B)
    (i j : ℕ) (hij : i+j<k) (hout : ¬(i≤r ∧ j=0)) : 1 < B i j := by
  cases j with
  | zero =>
    have hne : B i 0 ≠ 1 := fun h => hout ⟨(hpref i (by omega)).mp h,rfl⟩
    have hpos := pos i 0 (by omega)
    omega
  | succ j =>
    have hrow := hB.1 i j (by omega)
    have hpos := pos i j (by omega)
    omega

/-- A completion with negative entries allowed differs from its clamped
completion only on the first-column prefix. -/
theorem fibre_eq_outside (k r d : ℕ) (B : Grid) (hB : Interlaces k B)
    (pos : ∀ i j, i+j<k → 1≤B i j) (hpref : Prefix k r B)
    (A : Fibre k d B) (i j : ℕ) (hout : ¬(i≤r ∧ j=0)) : A.val i j = B i j := by
  by_cases h : i+j<k
  · have hgt := above_one k r B hB pos hpref i j h hout
    have he := A.property.2.2.1 i j h
    by_cases ha : A.val i j ≤ 1
    · rw [max_eq_left ha] at he
      omega
    · rw [max_eq_right (by omega : 1 ≤ A.val i j)] at he
      exact he
  · exact A.property.2.2.2 i j (by omega)

/-- Arbitrary replacement of the prefix by a weakly increasing chain
with the correct fixed top value produces a legal clamped completion. -/
def ofPrefix (k r d : ℕ) (hr : r<k) (B : Grid) (hB : Interlaces k B)
    (pos : ∀ i j, i+j<k → 1≤B i j) (hpref : Prefix k r B)
    (f : PrefixValues r d) : Fibre k d B := by
  let A := liftGrid r B f.val
  have hle := lift_le k r hr B hpref f.val f.property.2.1
  have heq (i j : ℕ) (hj : j≠0) : A i j = B i j := by
    simp [A,liftGrid,hj]
  refine ⟨A,⟨?_,?_,?_⟩,?_,?_,?_⟩
  · intro i j hij
    rw [heq i (j+1) (by omega)]
    exact lt_of_le_of_lt (hle i j) (hB.1 i j hij)
  · intro i j hij
    by_cases hj : j=0
    · subst j
      by_cases hi : i+1≤r
      · simpa [A,liftGrid,hi,show i≤r by omega] using f.property.2.2 i hi
      · by_cases hi' : i≤r
        · have hf := f.property.2.1 ⟨i,by omega⟩
          have hp := pos (i+1) 0 (by omega)
          simpa [A,liftGrid,hi,hi'] using le_trans hf hp
        · simpa [A,liftGrid,hi,hi'] using hB.2.1 i 0 hij
    · rw [heq i j hj,heq (i+1) j hj]
      exact hB.2.1 i j hij
  · intro i j hij
    rw [heq i (j+1) (by omega)]
    exact le_trans (hle (i+1) j) (hB.2.2 i j hij)
  · simpa [A,liftGrid] using f.property.1
  · intro i j hij
    by_cases h : i≤r ∧ j=0
    · obtain ⟨hi,hj⟩ := h
      subst j
      have hval := f.property.2.1 ⟨i,by omega⟩
      simp [A,liftGrid,hi,max_eq_left hval,(hpref i (by omega)).mpr hi]
    · simp [A,liftGrid,h,max_eq_right (pos i j hij)]
  · intro i j hij
    have h : ¬(i≤r ∧ j=0) := by omega
    simp [A,liftGrid,h]

/-- Read the prefix back from a clamped completion. -/
def toPrefix (k r d : ℕ) (hr : r<k) (B : Grid) (hpref : Prefix k r B)
    (A : Fibre k d B) : PrefixValues r d := by
  refine ⟨fun i => A.val i.val 0, A.property.2.1, ?_, ?_⟩
  · intro i
    have hlt : i.val<k := by have := i.isLt; omega
    have he := A.property.2.2.1 i.val 0 (by omega)
    rw [(hpref i.val hlt).mpr (by have := i.isLt; omega)] at he
    exact le_trans (le_max_right 1 (A.val i.val 0)) (le_of_eq he)
  · intro i hi
    exact A.property.1.2.1 i 0 (by omega)

/-- Bijection between the clipping fibre and the free prefix entries. -/
def fibreEquiv (k r d : ℕ) (hr : r<k) (B : Grid) (hB : Interlaces k B)
    (pos : ∀ i j, i+j<k → 1≤B i j) (hpref : Prefix k r B) :
    Fibre k d B ≃ PrefixValues r d where
  toFun := toPrefix k r d hr B hpref
  invFun := ofPrefix k r d hr B hB pos hpref
  left_inv A := by
    apply Subtype.ext
    funext i j
    by_cases h : i≤r ∧ j=0
    · obtain ⟨hi,hj⟩ := h
      subst j
      simp [ofPrefix,toPrefix,liftGrid,hi]
    · change liftGrid r B (toPrefix k r d hr B hpref A).val i j = A.val i j
      rw [liftGrid,dif_neg h]
      exact (fibre_eq_outside k r d B hB pos hpref A i j h).symm
  right_inv f := by
    apply Subtype.ext
    funext i
    change liftGrid r B f.val i.val 0 = f.val i
    simp [liftGrid,show i.val≤r by have := i.isLt; omega]

end GogMagog.TerminalClipping
