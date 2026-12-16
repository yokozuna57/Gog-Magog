import GogMagog.GogHistories

/-! Direct decomposition of the physical Gog trapezoid at its full-width
rows, ending with the genuine completion triangle. Exterior padding is zero. -/
namespace GogMagog.GogPhysicalSplit
open Coordinates GogMarkedRows TerminalCompletion RowBranching GogHistories
noncomputable section

def Good (w : ℕ) (B : ℤ) (p : Row) : Prop :=
  RowStrict (w+1) p ∧ (∀ j, j≤w → 1≤p j) ∧ p w ≤ B ∧ ∀ j, w<j → p j=0

structure Valid (w h : ℕ) (B : ℤ) (A : Coordinates.Grid) : Prop where
  positive : ∀ i j, Cell w h i j → 1 ≤ A i j
  row : ∀ i j, Cell w h i (j+1) → A i j < A i (j+1)
  down : ∀ i j, Cell w h (i+1) j → A i j ≤ A (i+1) j
  northeast : ∀ i j, Cell w h (i+1) j → Cell w h i (j+1) → A (i+1) j ≤ A i (j+1)
  right : ∀ i, Cell w h i w → A i w ≤ B+i
  pad : ∀ i j, ¬Cell w h i j → A i j=0

abbrev Board (w h : ℕ) (B : ℤ) (p : Row) :=
  {A : Coordinates.Grid // Valid w h B A ∧ A 0=p}

theorem valid_physical (m w h : ℕ) (A : Coordinates.Grid) :
    Valid w h ((m:ℤ)+w+1) A ↔ PhysicalGog m w h A ∧ ∀ i j, ¬Cell w h i j → A i j=0 := by
  constructor
  · intro hA
    refine ⟨⟨hA.positive,hA.row,hA.down,hA.northeast,fun i c => ?_⟩,hA.pad⟩
    have e := hA.right i c; omega
  · rintro ⟨V,S⟩
    exact ⟨V.positive,V.row,V.down,V.northeast,fun i c => by have e:=V.right i c;omega,S⟩

theorem next_good (w : ℕ) (B : ℤ) (p : Row) (gp : Good w B p)
    (q : NextRow (w+1) (cap (w+1) p (B+1))) : Good w (B+1) q.val := by
  refine ⟨q.property.1,?_,?_,fun j hj => q.property.2.2 j (by omega)⟩
  · intro j hj
    have e := (q.property.2.1 j (by omega)).1
    have v := gp.2.1 j hj
    simpa [cap,show j≠w+1 by omega] using le_trans v (by simpa [cap,show j≠w+1 by omega] using e)
  · simpa [cap] using (q.property.2.1 w (by omega)).2

private theorem cell_succ {w h i j : ℕ} : Cell w (h+1) (i+1) j ↔ Cell w h i j := by
  unfold Cell;omega

private def next {w h : ℕ} {B : ℤ} {p : Row} (a : Board w (h+1) B p) :
    NextRow (w+1) (cap (w+1) p (B+1)) := by
  let V := a.property.1
  have top := congrFun a.property.2
  refine ⟨a.val 1,?_,?_,?_⟩
  · intro j h
    exact V.row 1 j (by unfold Cell;omega)
  · intro j h
    have low := V.down 0 j (by unfold Cell;omega)
    rw [top] at low
    have capj : cap (w+1) p (B+1) j = p j := by simp [cap,show j≠w+1 by omega]
    rw [capj]
    refine ⟨low,?_⟩
    by_cases eq : j=w
    · subst j; simpa [cap] using V.right 1 (by unfold Cell;omega)
    · have e := V.northeast 0 j (by unfold Cell;omega) (by unfold Cell;omega)
      simpa [cap,show j≠w by omega,top] using e
  · intro j h
    exact V.pad 1 j (by unfold Cell;omega)

private def tail {w h : ℕ} {B : ℤ} {p : Row} (a : Board w (h+1) B p) :
    Board w h (B+1) (next a).val := by
  let V := a.property.1
  refine ⟨fun i j => a.val (i+1) j,⟨?_,?_,?_,?_,?_,?_⟩,rfl⟩
  · exact fun i j c => V.positive (i+1) j (cell_succ.mpr c)
  · exact fun i j c => V.row (i+1) j (cell_succ.mpr c)
  · exact fun i j c => V.down (i+1) j (cell_succ.mpr c)
  · exact fun i j d c => V.northeast (i+1) j (cell_succ.mpr d) (cell_succ.mpr c)
  · intro i c; have e := V.right (i+1) (cell_succ.mpr c); push_cast at e; omega
  · exact fun i j c => V.pad (i+1) j (fun h => c (cell_succ.mp h))

private def consGrid (p : Row) (A : Coordinates.Grid) : Coordinates.Grid
  | 0 => p
  | i+1 => A i

private def cons {w h : ℕ} {B : ℤ} {p : Row} (gp : Good w B p)
    (q : NextRow (w+1) (cap (w+1) p (B+1))) (a : Board w h (B+1) q.val) :
    Board w (h+1) B p := by
  let V := a.property.1
  have top := congrFun a.property.2
  refine ⟨consGrid p a.val,⟨?_,?_,?_,?_,?_,?_⟩,rfl⟩
  · intro i j c; cases i with
    | zero => exact gp.2.1 j c.1
    | succ i => exact V.positive i j (cell_succ.mp c)
  · intro i j c; cases i with
    | zero => exact gp.1 j (by have := c.1;omega)
    | succ i => exact V.row i j (cell_succ.mp c)
  · intro i j c; cases i with
    | zero =>
      have e := (q.property.2.1 j (by have := c.1;omega)).1
      change p j≤a.val 0 j; rw [top]
      simpa [cap,show j≠w+1 by have := c.1;omega] using e
    | succ i => exact V.down i j (cell_succ.mp c)
  · intro i j d c; cases i with
    | zero =>
      have e := (q.property.2.1 j (by have := c.1;omega)).2
      change a.val 0 j≤p (j+1); rw [top]
      simpa [cap,show j≠w by have := c.1;omega] using e
    | succ i => exact V.northeast i j (cell_succ.mp d) (cell_succ.mp c)
  · intro i c; cases i with
    | zero => simpa [consGrid] using gp.2.2.1
    | succ i =>
      change a.val i w≤B+↑(i+1)
      have e := V.right i (cell_succ.mp c); push_cast; omega
  · intro i j c; cases i with
    | zero => exact gp.2.2.2 j (by unfold Cell at c;omega)
    | succ i => exact V.pad i j (fun h => c (cell_succ.mpr h))

def step {w h : ℕ} {B : ℤ} {p : Row} (gp : Good w B p) :
    Board w (h+1) B p ≃ Σ q : NextRow (w+1) (cap (w+1) p (B+1)), Board w h (B+1) q.val where
  toFun a := ⟨next a,tail a⟩
  invFun t := cons gp t.1 t.2
  left_inv a := by
    apply Subtype.ext; funext i j; cases i with
    | zero => exact (congrFun a.property.2 j).symm
    | succ i => rfl
  right_inv t := by
    rcases t with ⟨⟨q,hq⟩,⟨a,ha,top⟩⟩
    change a 0=q at top
    subst q
    rfl

open private col_le from GogMagog.TerminalCompletion

def finish {w : ℕ} {B : ℤ} {p : Row} (gp : Good w B p) :
    Board w 0 B p ≃ Completion (w+1) p where
  toFun a := ⟨a.val,by
    let V:=a.property.1
    refine ⟨⟨?_,?_,?_⟩,fun j _ => congrFun a.property.2 j,?_⟩
    · intro i j c; exact V.row i j (by unfold Cell;omega)
    · intro i j c; exact V.down i j (by unfold Cell;omega)
    · intro i j c; exact V.northeast i j (by unfold Cell;omega) (by unfold Cell;omega)
    · intro i j c; exact V.pad i j (by unfold Cell;omega)⟩
  invFun a := ⟨a.val,by
    refine ⟨⟨?_,?_,?_,?_,?_,?_⟩,?_⟩
    · intro i j c
      have c' := c.2
      have e := col_le a.property.1 0 i j (by omega) (by omega)
      rw [a.property.2.1 j (by have := c.1;omega)] at e
      exact (gp.2.1 j c.1).trans e
    · intro i j c; exact a.property.1.1 i j (by have := c.2;omega)
    · intro i j c; exact a.property.1.2.1 i j (by have := c.2;omega)
    · intro i j d c; exact a.property.1.2.2 i j (by have := c.2;omega)
    · intro i c
      have hi : i=0 := by have := c.2;omega
      subst i; simpa [a.property.2.1 w (by omega)] using gp.2.2.1
    · intro i j c; exact a.property.2.2 i j (by unfold Cell at c;omega)
    · funext j; by_cases h : j≤w
      · exact a.property.2.1 j (by omega)
      · rw [a.property.2.2 0 j (by omega),gp.2.2.2 j (by omega)]⟩
  left_inv _ := rfl
  right_inv _ := rfl

end
end GogMagog.GogPhysicalSplit
