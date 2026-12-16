import GogMagog.GogPhysicalSplit
import GogMagog.MagogFiniteCT

/-! The transfer of the actual finite Gog trapezoids with both boundary
statistics; the terminal function counts the genuine marked completions. -/
namespace GogMagog.GogPhysicalTransfer
open Finset GogPhysicalSplit Coordinates GogHistories GogMarkedRows TerminalCompletion RowBranching
open private next tail from GogMagog.GogPhysicalSplit
noncomputable section
variable {K : Type*} [Field K]

theorem top_good {w h : ℕ} {B : ℤ} {A : Coordinates.Grid} (v : Valid w h B A) : Good w B (A 0) := by
  refine ⟨fun j hj => v.row 0 j (by unfold Cell;omega), fun j hj => v.positive 0 j (by unfold Cell;omega),?_,
    fun j hj => v.pad 0 j (by unfold Cell;omega)⟩
  simpa using v.right 0 (by unfold Cell;omega)

instance boardFinite (w h : ℕ) (B : ℤ) (p : Row) : Finite (Board w h B p) := by
  classical
  by_cases gp : Good w B p
  · induction h generalizing B p with
    | zero => exact Finite.of_equiv _ (finish gp).symm
    | succ h ih =>
      letI := fun (q : NextRow (w+1) (cap (w+1) p (B+1))) => ih (B+1) q.val (next_good w B p gp q)
      exact Finite.of_equiv _ (step gp).symm
  · letI : IsEmpty (Board w h B p) := ⟨fun a => gp (a.property.2 ▸ top_good a.property.1)⟩
    infer_instance
instance boardFintype (w h : ℕ) (B : ℤ) (p : Row) : Fintype (Board w h B p) := Fintype.ofFinite _

def left (w h : ℕ) (A : Coordinates.Grid) : ℕ := ∑ i : Fin (w+h+1), if A i 0=1 then 1 else 0
def right (w h : ℕ) (B : ℤ) (A : Coordinates.Grid) : ℕ := ∑ i : Fin (h+1), if A i w=B+i then 1 else 0

private theorem range_count (n : ℕ) (pred : ℕ → Bool) :
    (List.range n).countP pred = ∑ i : Fin n, if pred i then 1 else 0 := by
  rw [Fin.sum_univ_eq_sum_range (fun j : ℕ => if pred j then (1:ℕ) else 0)];induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ,List.countP_append,Finset.sum_range_succ,←ih];simp

theorem physical_left (m w h : ℕ) (A : Coordinates.Grid) : PhysicalEnumeration.leftStat .gog m w h A=left w h A := by
  rw [PhysicalEnumeration.leftStat,range_count];simp [left]

theorem physical_right (m w h : ℕ) (A : Coordinates.Grid) :
    PhysicalEnumeration.rightStat .gog m w h A=right w h ((m:ℤ)+w+1) A := by
  rw [PhysicalEnumeration.rightStat,range_count];simp only [decide_eq_true_eq,right]
  apply sum_congr rfl;intro i _;rw [show (m:ℤ)+i+w+1 = (m:ℤ)+w+1+i by ring]

def initialWeight (P Q : K) (w : ℕ) (B : ℤ) (p : Row) := leftMark P p * rightMark Q (p w) B

def boardWeight (P Q : K) (w h : ℕ) (B : ℤ) (A : Coordinates.Grid) := P^left w h A*Q^right w h B A

def value (P Q : K) (w h : ℕ) (B : ℤ) (p : Row) :=
  ∑ A : Board w h B p, boardWeight P Q w h B A.val

def terminal (P : K) (w : ℕ) (p : Row) := ∑ A : Completion (w+1) p, P^leftOnes A

private theorem initial_eq (P Q : K) (w : ℕ) (B : ℤ) (p : Row) :
    initialWeight P Q w B p=P^(if p 0=1 then 1 else 0 : ℕ)*Q^(if p w=B then 1 else 0 : ℕ) := by
  by_cases hs : p 0=1 <;> by_cases ht : p w=B <;> simp [hs,ht,initialWeight,leftMark,GogMarkedRows.rightMark]

private theorem drop_weight (P Q : K) (w h : ℕ) (B : ℤ) (A : Coordinates.Grid) :
    boardWeight P Q w (h+1) B A =
      initialWeight P Q w B (A 0)*boardWeight P Q w h (B+1) (fun i => A (i+1)) := by
  have l : left w (h+1) A = (if A 0 0=1 then 1 else 0)+left w h (fun i => A (i+1)) := by
    unfold left;rw [show w+(h+1)+1=(w+h+1)+1 by omega,Fin.sum_univ_succ];rfl
  have r : right w (h+1) B A = (if A 0 w=B then 1 else 0)+right w h (B+1) (fun i => A (i+1)) := by
    unfold right;rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero,Nat.cast_zero,add_zero,Fin.val_succ,Nat.cast_add,Nat.cast_one]
    congr 1; apply sum_congr rfl; intro i _
    rw [show B+(((i:ℕ):ℤ)+1)=B+1+((i:ℕ):ℤ) by ring]
  simp only [boardWeight,l,r,pow_add,initial_eq];ring

private theorem triangle_weight (P Q : K) (w : ℕ) (B : ℤ) (p : Row) (gp : Good w B p)
    (A : Board w 0 B p) :
    boardWeight P Q w 0 B A.val = initialWeight P Q w B p*P^leftOnes (finish gp A) := by
  have l : left w 0 A.val=(if p 0=1 then 1 else 0)+leftOnes (finish gp A) := by
    unfold left leftOnes; simp only [Nat.add_zero,card_filter]
    rw [Fin.sum_univ_succ,Fin.sum_univ_succ]
    simp [finish,A.property.2]
  have r : right w 0 B A.val=(if p w=B then 1 else 0) := by simp [right,A.property.2]
  simp only [boardWeight,initial_eq,l,r,pow_add];ring

theorem value_zero (P Q : K) (w : ℕ) (B : ℤ) (p : Row) (gp : Good w B p) :
    value P Q w 0 B p = initialWeight P Q w B p * terminal P w p := by
  rw [value,terminal,mul_sum]
  exact Fintype.sum_equiv (finish gp) _ _ (triangle_weight P Q w B p gp)

theorem value_succ (P Q : K) (w h : ℕ) (B : ℤ) (p : Row) (gp : Good w B p) :
    value P Q w (h+1) B p = initialWeight P Q w B p *
      ∑ q : NextRow (w+1) (cap (w+1) p (B+1)), value P Q w h (B+1) q.val := by
  let T := NextRow (w+1) (cap (w+1) p (B+1))
  let G := fun (t : Σ q : T, Board w h (B+1) q.val) => initialWeight P Q w B p * boardWeight P Q w h (B+1) t.2.val
  calc
    _ = ∑ t, G t := Fintype.sum_equiv (step gp) _ _ (fun a => by
      rw [drop_weight,a.property.2];rfl)
    _ = _ := by rw [Fintype.sum_sigma];simp only [G,value,mul_sum];rfl

/-- Physical two-statistic count for a prescribed first row, factored into
all real full-width transitions and the boundary-weighted terminal triangle. -/
theorem physical_history_sum (P Q : K) (w h : ℕ) (B : ℤ) (p : Row) (gp : Good w B p) :
    value P Q w h B p = initialWeight P Q w B p * scan P Q w h B p (terminal P w) := by
  induction h generalizing B p with
  | zero => simp [value_zero _ _ _ _ _ gp,scan_zero]
  | succ h ih => rw [value_succ _ _ _ _ _ _ gp,scan_succ]
                 congr 1;apply sum_congr rfl;intro q _
                 exact ih _ _ (next_good w B p gp q)

end
end GogMagog.GogPhysicalTransfer
