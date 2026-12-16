import GogMagog.Counts

/-!
# Physical and normalized coordinates

Zero-based (i,j) is a Gog cell in row i and column j. The Magog cell in the
same normalized position is physically in row j and column i. We use total
integer arrays, imposing conditions only on the trapezoid. Thus arbitrary
values outside the shape are irrelevant to the statements about entries.
The size parameters are exactly those of GogMagog.count: k=w+1, n=w+h+1.
-/

namespace GogMagog.Coordinates

abbrev Grid := Nat → Nat → Int

def Cell (w h i j : Nat) : Prop := j ≤ w ∧ i+j < w+h+1

structure PhysicalGog (m w h : Nat) (a : Grid) : Prop where
  positive : ∀ i j, Cell w h i j → 1 ≤ a i j
  row : ∀ i j, Cell w h i (j+1) → a i j < a i (j+1)
  down : ∀ i j, Cell w h (i+1) j → a i j ≤ a (i+1) j
  northeast : ∀ i j, Cell w h (i+1) j → Cell w h i (j+1) → a (i+1) j ≤ a i (j+1)
  right : ∀ i, Cell w h i w → a i w ≤ (m:Int)+i+w+1

structure PhysicalMagog (m w h : Nat) (b : Grid) : Prop where
  positive : ∀ i j, Cell w h i j → 1 ≤ b j i
  row : ∀ i j, Cell w h (i+1) j → b j i ≤ b j (i+1)
  down : ∀ i j, Cell w h i (j+1) → b (j+1) i ≤ b j i
  top : ∀ i, Cell w h i 0 → b 0 i ≤ (m:Int)+i+1

def Physical (side : Side) :=
  match side with
  | .gog => PhysicalGog
  | .magog => PhysicalMagog

structure Normal (side : Side) (m w h : Nat) (u : Grid) : Prop where
  nonnegative : ∀ i j, Cell w h i j → 0 ≤ u i j
  row : ∀ i j, Cell w h i (j+1) → u i j ≤ u i (j+1)
  down : ∀ i j, Cell w h (i+1) j →
    match side with
    | .gog => u i j ≤ u (i+1) j
    | .magog => u (i+1) j ≤ u i j+1
  northeast : side = .gog → ∀ i j, Cell w h (i+1) j → Cell w h i (j+1) →
    u (i+1) j ≤ u i (j+1)+1
  right : ∀ i, Cell w h i w → u i w ≤ (m:Int)+i

def encode (side : Side) (m : Nat) (a : Grid) : Grid :=
  match side with
  | .gog => fun i j => a i j - j - 1
  | .magog => fun i j => (m:Int) + i + 1 - a j i

def decode (side : Side) (m : Nat) (u : Grid) : Grid :=
  match side with
  | .gog => fun i j => u i j + j + 1
  | .magog => fun j i => (m:Int) + i + 1 - u i j

theorem encode_decode (side : Side) (m : Nat) (u : Grid) :
    encode side m (decode side m u) = u := by
  funext i j
  cases side <;> simp [decode,encode] <;> omega

/-- The lower bound needed to subtract j+1 follows from strict rows. -/
theorem gog_lower {m w h : Nat} {a : Grid} (A : PhysicalGog m w h a)
    (i j : Nat) (hc : Cell w h i j) : (j:Int)+1 ≤ a i j := by
  induction j with
  | zero => simpa using A.positive i 0 hc
  | succ j ih =>
    have hc' : Cell w h i j := by unfold Cell at *; omega
    have := ih hc'
    have := A.row i j hc
    omega

/-- The top-row bound propagates down every physical Magog column. -/
theorem magog_upper {m w h : Nat} {b : Grid} (B : PhysicalMagog m w h b)
    (i j : Nat) (hc : Cell w h i j) : b j i ≤ (m:Int)+i+1 := by
  induction j with
  | zero => exact B.top i hc
  | succ j ih =>
    have hc' : Cell w h i j := by unfold Cell at *; omega
    exact Int.le_trans (B.down i j hc) (ih hc')

private theorem top_le_right {side : Side} {m w h : Nat} {u : Grid}
    (N : Normal side m w h u) (j : Nat) (hj : j ≤ w) : u 0 j ≤ u 0 w := by
  have chain : ∀ b : Nat, b ≤ w → ∀ a, a ≤ b → u 0 a ≤ u 0 b := by
    intro b
    induction b with
    | zero =>
      intro _ a ha
      have eq0 : a=0 := by omega
      subst a
      exact Int.le_refl _
    | succ b ih =>
      intro hb a ha
      by_cases e : a=b+1
      · subst a; omega
      · have hc : Cell w h 0 (b+1) := by unfold Cell; omega
        exact Int.le_trans (ih (by omega) a (by omega)) (N.row 0 b hc)
  exact chain w (Nat.le_refl _) j hj

/-- This is the justification for the cap max(wall)+i used by rowExtensions.
The statement works for every upper bound B on the wall. -/
theorem interior_cap {side : Side} {m w h : Nat} {u : Grid}
    (N : Normal side m w h u) (B : Int)
    (wallCap : ∀ r, Cell w h r w → u r w ≤ B)
    (i j : Nat) (hc : Cell w h i j) : u i j ≤ B+i := by
  induction i generalizing j with
  | zero =>
    have := top_le_right N j hc.1
    have := wallCap 0 (by unfold Cell; omega)
    omega
  | succ i ih =>
    by_cases e : j=w
    · subst j
      have := wallCap (i+1) hc
      omega
    · cases side with
      | gog =>
        have hr : Cell w h i (j+1) := by unfold Cell at *; omega
        have := N.northeast rfl i j hc hr
        have := ih (j+1) hr
        omega
      | magog =>
        have ht : Cell w h i j := by unfold Cell at *; omega
        have hdown : u (i+1) j ≤ u i j+1 := N.down i j hc
        have := ih j ht
        omega

/-- The normalized cap needed to recover positivity of every Magog cell.
It follows from the top wall and the successive north bounds. -/
theorem normal_magog_upper {m w h : Nat} {u : Grid} (N : Normal .magog m w h u)
    (i j : Nat) (hc : Cell w h i j) : u i j ≤ (m:Int)+i := by
  induction i with
  | zero =>
    have := top_le_right N j hc.1
    have := N.right 0 (by unfold Cell; omega)
    omega
  | succ i ih =>
    have ht : Cell w h i j := by unfold Cell at *; omega
    have := ih ht
    have hdown : u (i+1) j ≤ u i j+1 := N.down i j hc
    omega

theorem normalize (side : Side) {m w h : Nat} {a : Grid} (A : Physical side m w h a) :
    Normal side m w h (encode side m a) := by
  cases side with
  | gog =>
    change PhysicalGog m w h a at A
    constructor
    · intro i j hc
      have := gog_lower A i j hc
      simp [encode]; omega
    · intro i j hc
      have := A.row i j hc
      simp [encode]; omega
    · intro i j hc
      exact Int.sub_le_sub_right (Int.sub_le_sub_right (A.down i j hc) _) _
    · intro _ i j hd hr
      have := A.northeast i j hd hr
      simp [encode]; omega
    · intro i hc
      have := A.right i hc
      simp [encode]; omega
  | magog =>
    change PhysicalMagog m w h a at A
    constructor
    · intro i j hc
      have := magog_upper A i j hc
      simp [encode]; omega
    · intro i j hc
      have := A.down i j hc
      simp [encode]; omega
    · intro i j hc
      have := A.row i j hc
      simp [encode]; omega
    · intro h; cases h
    · intro i hc
      have := A.positive i w hc
      simp [encode]; omega

theorem denormalize (side : Side) {m w h : Nat} {u : Grid} (N : Normal side m w h u) :
    Physical side m w h (decode side m u) := by
  cases side with
  | gog =>
    change PhysicalGog m w h _
    constructor
    · intro i j hc
      have := N.nonnegative i j hc
      simp [decode]; omega
    · intro i j hc
      have := N.row i j hc
      simp [decode]; omega
    · intro i j hc
      have hd : u i j ≤ u (i+1) j := N.down i j hc
      simp [decode]; omega
    · intro i j hd hr
      have := N.northeast rfl i j hd hr
      simp [decode]; omega
    · intro i hc
      have := N.right i hc
      simp [decode]; omega
  | magog =>
    change PhysicalMagog m w h _
    constructor
    · intro i j hc
      have := normal_magog_upper N i j hc
      simp [decode]; omega
    · intro i j hc
      have hd : u (i+1) j ≤ u i j+1 := N.down i j hc
      simp [decode]; omega
    · intro i j hc
      have := N.row i j hc
      simp [decode]; omega
    · intro i hc
      have := N.nonnegative i 0 hc
      simp [decode]; omega

/-- The left zero in the normalized grid is a physical Gog minimum or a
physical Magog top-row maximum. -/
theorem zero_iff (side : Side) (m i : Nat) (a : Grid) :
    encode side m a i 0 = 0 ↔
      match side with
      | .gog => a i 0 = 1
      | .magog => a 0 i = (m:Int)+i+1 := by
  cases side <;> simp [encode] <;> omega

/-- A normalized wall hit is a physical Gog right-column maximum or a
physical Magog bottom-row minimum. -/
theorem wall_iff (side : Side) (m w i : Nat) (a : Grid) :
    encode side m a i w = (m:Int)+i ↔
      match side with
      | .gog => a i w = (m:Int)+i+w+1
      | .magog => a w i = 1 := by
  cases side <;> simp [encode] <;> omega

end GogMagog.Coordinates
