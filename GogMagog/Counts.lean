import Std

/-! Krattenthaler's Conjecture 5. Coordinates are zero based. A Gog cell
    stores `a[i,j] - (j+1)`, a transposed Magog cell stores `m+i+1 - b[j,i]`.
    Thus the two boundary statistics are identical predicates on stored cells.
    `w = k-1`, `h = n-k`; the actual size is `(m, w+h+1, w+1)`. -/
namespace GogMagog

inductive Side where | gog | magog
  deriving DecidableEq, Repr

/-- The indicator for hitting successive wall bounds `cap, cap+1, ...`. -/
def hits (cap : Nat) : List Nat → Nat
  | [] => 0
  | x :: xs => (if x = cap then 1 else 0) + hits (cap+1) xs

/-- Sum over 0, …, l−1. -/
def sumN (l : Nat) (f : Nat → Nat) : Nat :=
  match l with
  | 0 => 0
  | j+1 => sumN j f + f j

theorem sumN_succ (l : Nat) (f : Nat → Nat) : sumN (l+1) f = sumN l f + f l := rfl

theorem sumN_congr (l : Nat) {f g : Nat → Nat}
    (fg : ∀ j, j < l → f j = g j) : sumN l f = sumN l g := by
  induction l with
  | zero => rfl
  | succ l ih => rw [sumN, sumN, ih (fun j hj => fg j (by omega)), fg l (by omega)]

theorem sumN_zero (l : Nat) : sumN l (fun _ => 0) = 0 := by
  induction l with
  | zero => rfl
  | succ l ih => simp [sumN, ih]

/-- Choose the right wall from top to bottom. The continuation is arbitrary. -/
def sumWalls (cap : Nat) (height : Nat) (f : List Nat → Nat) : Nat :=
  match height with
  | 0 => f []
  | r+1 => sumN (cap+1) fun x => sumWalls (cap+1) r (fun xs => f (x :: xs))

theorem sumWalls_zero (cap r : Nat) : sumWalls cap r (fun _ => 0) = 0 := by
  induction r generalizing cap with
  | zero => rfl
  | succ r ih => simp [sumWalls, ih, sumN_zero]

/-- Removing all wall hits is exactly lowering every bound by one. -/
theorem noHits_lowerWall (cap r : Nat) (f : List Nat → Nat) :
    sumWalls (cap+1) r (fun xs => if hits (cap+1) xs = 0 then f xs else 0) =
      sumWalls cap r f := by
  induction r generalizing cap f with
  | zero => simp [sumWalls, hits]
  | succ r ih =>
    simp only [sumWalls]
    rw [sumN_succ (cap+1)]
    have last : sumWalls (cap+1+1) r (fun xs =>
        if hits (cap+1) ((cap+1)::xs) = 0 then f ((cap+1)::xs) else 0) = 0 := by
      simp [hits, sumWalls_zero]
    rw [last, Nat.add_zero]
    apply sumN_congr
    intro x hx
    have hne : x ≠ cap+1 := Nat.ne_of_lt hx
    simpa [hits, hne] using ih (cap+1) (fun xs => f (x::xs))

/-- For positive height the first wall entry at m=0 is forced to hit. -/
theorem noHits_zeroWall (r : Nat) (f : List Nat → Nat) :
    sumWalls 0 (r+1) (fun xs => if hits 0 xs = 0 then f xs else 0) = 0 := by
  simp [sumWalls, sumN, hits, sumWalls_zero]

/-- Possible rows given the preceding row and a fixed wall. `right` is the
    already constructed suffix, and `j` is the next column to prepend. -/
def rowExtensions (side : Side) (w i : Nat) (wall prev : List Nat)
    (cols : Nat) (right : List Nat) : List (List Nat) :=
  match cols with
  | 0 => [right]
  | j+1 =>
    let upper := wall.foldl max 0 + i
    let xs := if j = w then [wall[i]!] else List.range (upper+1)
    xs.flatMap fun x =>
      let rowOK := right.head?.all (x ≤ ·)
      let otherOK := i = 0 || (match side with
        | .gog => decide (prev[j]! ≤ x) && (j = w || decide (x ≤ prev[j+1]! + 1))
        | .magog => decide (x ≤ prev[j]! + 1))
      if rowOK && otherOK then rowExtensions side w i wall prev j (x::right) else []

/-- Complete the interior with a fixed right wall. At `j=0` both left
    statistics are represented by a zero. `seen` counts these cells so far. -/
def completeRows (side : Side) (w : Nat) (wall : List Nat) (s : Nat)
    (remaining i seen : Nat) (prev : List Nat) : Nat :=
  match remaining with
  | 0 => if seen = s then 1 else 0
  | r+1 => ((rowExtensions side w i wall prev (min (w+1) (r+1)) []).map fun row =>
      completeRows side w wall s r (i+1) (seen + (if row.head? = some 0 then 1 else 0)) row).sum

/-- `w+h+1` rows, `w+1` columns. For either side every valid normalized
    entry of row `i` is ≤ `max(wall)+i`. Indeed this holds at the wall,
    in row 0 by row monotonicity, and otherwise by the NE bound (Gog)
    or the north bound (Magog). Thus the enumeration cap omits no arrays. -/
def interior (side : Side) (w h s : Nat) (wall : List Nat) : Nat :=
  completeRows side w wall s (w+h+1) 0 0 []

def count (side : Side) (m w h s t : Nat) : Nat :=
  sumWalls m (h+1) (fun wall =>
    if hits m wall = t then interior side w h s wall else 0)

def marginal (side : Side) (m w h s : Nat) : Nat :=
  sumWalls m (h+1) (interior side w h s)

/-- Coefficient of `P^s` in `F_{m+1,n,k}(P,0)=F_{m,n,k}(P,1)`. -/
theorem at_zero_succ (side : Side) (m w h s : Nat) :
    count side (m+1) w h s 0 = marginal side m w h s :=
  noHits_lowerWall m (h+1) _

theorem at_zero_initial (side : Side) (w h s : Nat) :
    count side 0 w h s 0 = 0 := noHits_zeroWall h _

/-- The full two-statistic equinumerosity, all admissible triples. -/
def GeneralizedGogMagog : Prop :=
  ∀ m w h s t : Nat, count .gog m w h s t = count .magog m w h s t

end GogMagog
