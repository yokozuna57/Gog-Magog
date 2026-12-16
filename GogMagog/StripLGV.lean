import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-! Weighted nonintersecting paths in the Magog strip by time layers.
On a diagonal x+y=t, a north step preserves x and an east step increases it
by one. An ordered tuple therefore either stays ordered or hits an equal
vertex on the very next diagonal. -/
namespace GogMagog.StripLGV
open Matrix
open scoped BigOperators Matrix

variable {R : Type*} [CommRing R] {k : Nat}
abbrev EdgeWeight (R : Type*) := Nat → Nat → Bool → R

/-- One path, parametrized by its time and x-coordinate. -/
def one (W : EdgeWeight R) (t : Nat) : Nat → Nat → Nat → R
  | 0, a, b => if a=b then 1 else 0
  | n+1, a, b => ∑ d : Bool, W t a d * one W (t+1) n (a+d.toNat) b

def next (a : Fin k → Nat) (d : Fin k → Bool) := fun i => a i+(d i).toNat

private theorem next_order {a : Fin k → Nat} (A : StrictMono a) (d : Fin k → Bool) :
    Monotone (next a d) := by
  intro i j hij
  rcases hij.eq_or_lt with e|e
  · subst j; rfl
  · have := A e; have := Bool.toNat_le (d i)
    simp only [next]; omega

/-- The direct weighted sum of all synchronized nonintersecting ordered tuples. -/
noncomputable def many (W : EdgeWeight R) (t : Nat) : Nat → (Fin k → Nat) → (Fin k → Nat) → R
  | 0, a, b => if a=b then 1 else 0
  | n+1, a, b => by
    classical
    exact ∑ d : Fin k → Bool, if StrictMono (next a d) then
      (∏ i, W t (a i) (d i)) * many W (t+1) n (next a d) b else 0

private theorem base_det (a b : Fin k → Nat) (A : StrictMono a) (B : StrictMono b) :
    (Matrix.of (fun i j => if a i=b j then (1:R) else 0)).det = if a=b then 1 else 0 := by
  classical
  split
  · rename_i h; subst b
    have e : Matrix.of (fun i j => if a i=a j then (1:R) else 0) = 1 := by
      ext i j; simp only [of_apply,one_apply,A.injective.eq_iff]
    rw [e,det_one]
  · rename_i ne
    rw [det_apply']
    apply Finset.sum_eq_zero
    intro σ _
    obtain ⟨j, bad⟩ : ∃ j, a (σ j) ≠ b j := by
      by_contra! h
      have s : StrictMono σ := by
        intro x y hl
        apply A.lt_iff_lt.mp
        simpa only [h] using B hl
      have r : StrictMono σ.symm := by
        intro x y hl
        apply s.lt_iff_lt.mp
        simpa
      have fixed (i : Fin k) : σ i=i := by
        apply le_antisymm _ (s.id_le i)
        simpa using r.id_le (σ i)
      exact ne (funext (fun i => by simpa [fixed] using h i))
    have van : (∏ j, of (fun i j => if a i=b j then (1:R) else 0) (σ j) j) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ j) (by simp [bad])
    rw [van,mul_zero]

/-- At the first collision, both possible continuation assignments are paired
by a transposition, yielding a zero minor. The noncolliding decisions exhaust
the many-path sum. -/
theorem weighted_lgv (W : EdgeWeight R) (t n : Nat) (a b : Fin k → Nat)
    (A : StrictMono a) (B : StrictMono b) :
    (Matrix.of (fun i j => one W t n (a i) (b j))).det = many W t n a b := by
  induction n generalizing t a with
  | zero => exact base_det a b A B
  | succ n ih =>
    classical
    let v (i : Fin k) (d : Bool) := fun j : Fin k => W t (a i) d *
        one W (t+1) n (a i+d.toNat) (b j)
    have exp := (Matrix.detRowAlternating (n:=Fin k) (R:=R)).toMultilinearMap.map_sum v
    calc
      _ = ∑ d : Fin k → Bool, (Matrix.of (fun i j => v i (d i) j)).det := by
        simpa only [one,← Finset.sum_apply] using exp
      _ = _ := by
        rw [many]
        apply Finset.sum_congr rfl
        intro d _
        change (Matrix.of (fun i j => W t (a i) (d i) *
          (Matrix.of fun p q => one W (t+1) n (next a d p) (b q)) i j)).det = _
        rw [Matrix.det_mul_column]
        by_cases sm : StrictMono (next a d)
        · simp [sm,ih (t+1) _ sm]
        · rw [if_neg sm]
          obtain ⟨i,j,lt,eq⟩ : ∃ i j, i<j ∧ next a d i = next a d j := by
            unfold StrictMono at sm
            push_neg at sm
            obtain ⟨i,j,lt,ge⟩ := sm
            exact ⟨i,j,lt,le_antisymm (next_order A d lt.le) ge⟩
          rw [Matrix.det_zero_of_row_eq (ne_of_lt lt) (by
            apply funext; intro q; simp [eq]),mul_zero]

/-- In the strip before x=N, every horizontal edge at the floor y=1 earns Q
and every such edge at the ceiling y=x+m+k earns P. Once x=N is reached
the canonical east continuation has weight one; every original final edge is
horizontal. `rank` is the actual diagonal x+y, so the common start rank is k. -/
def stripWeight (m k N : Nat) (P Q : R) (rank x : Nat) (east : Bool) : R :=
  let y : Int := (rank : Int)-x
  if N ≤ x then (if east then 1 else 0)
  else if y<1 ∨ (x:Int)+m+k < y then 0
  else if east then (if y=(x:Int)+m+k then P else 1) * (if y=1 then Q else 1)
  else if y < (x:Int)+m+k then 1 else 0

/-- Weighted fixed-endpoint determinant in the physical strip, with endpoints
specified by their x-coordinates on the common last diagonal after the east
continuations. For an endpoint of height Y this coordinate is k+time-Y. -/
theorem fixed_endpoint_strip (m k N time : Nat) (P Q : R) (endX : Fin k → Nat)
    (ordered : StrictMono endX) :
    (Matrix.of (fun (i j : Fin k) => one (stripWeight m k N P Q) k time i.val (endX j))).det =
      many (stripWeight m k N P Q) k time (fun i : Fin k => i.val) endX :=
  weighted_lgv _ _ _ _ _ (fun _ _ h => h) ordered

end GogMagog.StripLGV
