import GogMagog.Counts
import GogMagog.WidthOne

namespace GogMagog.WidthOneCount
open WidthOne

def bounded (cap : Nat) : List Nat → Prop
  | [] => True
  | x::xs => x ≤ cap ∧ bounded (cap+1) xs

def stepOK (side : Side) (prev : Option Nat) (x : Nat) : Bool :=
  prev.all (fun p => match side with
    | .gog => decide (p ≤ x)
    | .magog => decide (x ≤ p+1))

def ordered (side : Side) (p : Option Nat) : List Nat → Bool
  | [] => true
  | x::xs => stepOK side p x && ordered side (some x) xs

theorem rowOne (side : Side) (wall prev : List Nat) (i : Nat) :
    rowExtensions side 0 i wall prev 1 [] =
    if stepOK side (if i = 0 then none else some prev[0]!) wall[i]!
      then [[wall[i]!]] else [] := by
  cases side <;> by_cases hi : i=0 <;> simp [rowExtensions, stepOK, hi]

theorem interior_aux (side : Side) (wall : List Nat) (s : Nat)
    (xs : List Nat) (prev : List Nat) (i seen : Nat) (hs : wall.drop i = xs) :
    completeRows side 0 wall s xs.length i seen prev =
    if ordered side (if i=0 then none else some prev[0]!) xs &&
        decide (seen + xs.count 0 = s) then 1 else 0 := by
  induction xs generalizing prev i seen with
  | nil => simp [completeRows, ordered]
  | cons x xs ih =>
    have hx : wall[i]! = x := by
      have e := congrArg (fun (l : List Nat) => l[0]?) hs
      simpa [List.getElem?_drop, List.getElem!_eq_getElem?_getD] using
        congrArg (fun u : Option Nat => u.getD 0) e
    have hs' : wall.drop (i+1) = xs := by
      simpa [List.drop_drop, Nat.add_comm] using congrArg (List.drop 1) hs
    simp only [List.length_cons, completeRows, Nat.zero_add, Nat.min_def]
    simp only [List.getElem!_eq_getElem?_getD] at hx ⊢
    by_cases hstep : stepOK side (if i=0 then none else some (prev[0]?.getD default)) x = true
    · simp [rowOne, hx, hstep, ordered, ih [x] (i+1) _ hs', List.count_cons,
        Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
    · simp [rowOne, hx, hstep, ordered]

theorem interior_one (side : Side) (h s : Nat) (xs : List Nat) (len : xs.length=h+1) :
    interior side 0 h s xs =
      if ordered side none xs && decide (xs.count 0 = s) then 1 else 0 := by
  simpa [interior, len] using interior_aux side xs s xs [] 0 0 (by simp)

def select (side : Side) (m s t : Nat) (xs : List Nat) : Bool :=
  ordered side none xs && decide (xs.count 0 = s) && decide (hits m xs = t)

theorem walls_congr (m n : Nat) {f g : List Nat → Nat}
    (e : ∀ xs, bounded m xs → xs.length=n → f xs = g xs) :
    sumWalls m n f = sumWalls m n g := by
  induction n generalizing m f g with
  | zero => exact e [] trivial rfl
  | succ n ih =>
    apply sumN_congr
    intro j hj
    apply ih
    intro xs bx lx
    exact e (j::xs) ⟨by omega,bx⟩ (by simp [lx])

theorem count_one (side : Side) (m h s t : Nat) :
    count side m 0 h s t = sumWalls m (h+1) (fun xs =>
      if select side m s t xs then 1 else 0) := by
  apply walls_congr
  intro xs _ len
  simp [interior_one side h s xs len, select]
  split <;> simp_all

def value (side : Side) (cap x : Nat) :=
  match side with | .gog => x+1 | .magog => cap+1-x

def norm (side : Side) (cap a : Nat) :=
  match side with | .gog => a-1 | .magog => cap+1-a

def convert (f : Nat → Nat → Nat) (cap : Nat) : List Nat → List Nat
  | [] => []
  | x::xs => f cap x :: convert f (cap+1) xs

@[simp] theorem convert_len (f : Nat→Nat→Nat) (cap : Nat) (xs : List Nat) :
    (convert f cap xs).length = xs.length := by
  induction xs generalizing cap <;> simp [convert, *]

def low (side : Side) (cap : Nat) : Option Nat → Nat
  | none => 1
  | some p => match side with | .gog => p+1 | .magog => cap-p

theorem val_ok (side : Side) (cap x : Nat) (p : Option Nat)
    (hp : ∀ a, p=some a → a<cap) (hx : x≤cap) :
    stepOK side p x = true ↔ low side cap p ≤ value side cap x := by
  cases p with
  | none => cases side <;> simp [value, low, stepOK] <;> omega
  | some a =>
    have := hp a rfl
    cases side <;> simp [low, stepOK, value] <;> omega

theorem valid_convert (side : Side) (cap : Nat) (xs : List Nat) (p : Option Nat)
    (hp : ∀ a, p=some a → a<cap) (b : bounded cap xs) :
    Valid (low side cap p) (cap+1) (convert (value side) cap xs) ↔ ordered side p xs := by
  induction xs generalizing cap p with
  | nil => simp [Valid, convert, ordered]
  | cons x xs ih =>
    have hx := b.1
    have hp' : ∀ a, some x = some a → a < cap+1 := by intro a e; simp at e; omega
    have vcap : value side cap x ≤ cap+1 := by cases side <;> simp [value] <;> omega
    have seq : value side cap x = low side (cap+1) (some x) := by cases side <;> rfl
    simp only [convert, Valid, vcap, true_and, ordered, Bool.and_eq_true]
    rw [← val_ok side cap x p hp hx, seq, ih (cap+1) (some x) hp' b.2]

theorem norm_convert (side : Side) (cap : Nat) (xs : List Nat) (b : bounded cap xs) :
    convert (norm side) cap (convert (value side) cap xs) = xs := by
  induction xs generalizing cap with
  | nil => rfl
  | cons x xs ih =>
    have := b.1
    simp [convert, ih _ b.2]
    cases side <;> simp [norm,value] <;> omega

theorem convert_norm (side : Side) (cap lo : Nat) (xs : List Nat) (hlo : 0<lo)
    (v : Valid lo (cap+1) xs) :
    bounded cap (convert (norm side) cap xs) ∧
    convert (value side) cap (convert (norm side) cap xs) = xs := by
  induction xs generalizing cap lo with
  | nil => exact ⟨trivial,rfl⟩
  | cons x xs ih =>
    have h₁ := v.1
    have h₂ := v.2.1
    obtain ⟨b,e⟩ := ih (cap+1) _ (by omega) v.2.2
    simp only [convert, bounded, b, and_true, e, List.cons.injEq, true_and]
    cases side <;> simp [norm,value] <;> omega

theorem val_stats (side : Side) (cap : Nat) (xs : List Nat) (bx : bounded cap xs) :
    let a := convert (value side) cap xs
    a.count 1 = (match side with | .gog => xs.count 0 | .magog => hits cap xs) ∧
    maxima (cap+1) a = (match side with | .gog => hits cap xs | .magog => xs.count 0) := by
  induction xs generalizing cap with
  | nil => cases side <;> exact ⟨rfl,rfl⟩
  | cons x xs ih =>
    have hx := bx.1
    have ⟨l,r⟩ := ih (cap+1) bx.2
    cases side <;> simp [value, convert, List.count_cons, maxima, hits] at l r ⊢ <;>
      (repeat' split) <;> simp_all <;> omega

def other : Side → Side | .gog => .magog | .magog => .gog

@[simp] theorem other_other (d : Side) : other (other d) = d := by cases d <;> rfl

def transfer (side : Side) (m : Nat) (xs : List Nat) :=
  convert (norm (other side)) m (swap m (convert (value side) m xs))

theorem transfer_spec (side : Side) (m s t : Nat) (xs : List Nat)
    (bx : bounded m xs) (sel : select side m s t xs = true) :
    let ys := transfer side m xs
    bounded m ys ∧ ys.length = xs.length ∧ select (other side) m s t ys = true ∧
    transfer (other side) m ys = xs := by
  obtain ⟨⟨ord,zero⟩,wall⟩ : (ordered side none xs = true ∧ xs.count 0 = s) ∧
    hits m xs = t := by simpa [select] using sel
  have eq' (side : Side) (cap : Nat) (xs : List Nat) (b : bounded cap xs) :
      Valid 1 (cap+1) (convert (value side) cap xs) ↔ ordered side none xs :=
    valid_convert side cap xs none (by simp) b
  let a := convert (value side) m xs
  have va : Valid 1 (m+1) a := (eq' _ _ _ bx).mpr ord
  obtain ⟨vb, ls, mi, ma, inv⟩ := swap_spec va
  obtain ⟨byw, rev⟩ := convert_norm (other side) m 1 (swap m a) (by decide) vb
  let ys := transfer side m xs
  change bounded m ys at byw
  change convert (value (other side)) m ys = swap m a at rev
  refine ⟨byw, ?_, ?_, ?_⟩
  · simpa [ys,transfer,a] using ls
  · have ordy := (eq' (other side) m ys byw).mp (rev ▸ vb)
    obtain ⟨iA,aA⟩ := val_stats side m xs bx
    obtain ⟨iB,aB⟩ := val_stats (other side) m ys byw
    rw [rev] at iB aB
    change select (other side) m s t ys = true
    simp [select, ordy]
    change a.count 1 = _ at iA
    change maxima (m+1) a = _ at aA
    cases side <;> simp only [other] at * <;> omega
  · change convert (norm (other (other side))) m (swap m (convert (value (other side)) m ys)) = xs
    rw [other_other, rev, inv]
    exact norm_convert _ _ _ bx

/-- Finite summations commute. -/
private theorem sumN_add (n : Nat) (f g : Nat→Nat) :
    sumN n (fun x => f x+g x) = sumN n f + sumN n g := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sumN_succ, ih]; omega

private theorem walls_add (m n : Nat) (f g : List Nat → Nat) :
    sumWalls m n (fun xs => f xs+g xs) = sumWalls m n f + sumWalls m n g := by
  induction n generalizing m f g with
  | zero => rfl
  | succ n ih => simp only [sumWalls, ih, sumN_add]

private theorem sumN_walls (d m n : Nat) (f : Nat → List Nat → Nat) :
    sumN d (fun x => sumWalls m n (f x)) =
      sumWalls m n (fun y => sumN d (fun x => f x y)) := by
  induction d with
  | zero => simp [sumN, sumWalls_zero]
  | succ d ih => simp only [sumN_succ, ih, walls_add]

private theorem comm (m n p q : Nat) (f : List Nat → List Nat → Nat) :
    sumWalls m n (fun x => sumWalls p q (f x)) =
      sumWalls p q (fun y => sumWalls m n (fun x => f x y)) := by
  induction n generalizing m f with
  | zero => rfl
  | succ n ih => simp only [sumWalls, ih, sumN_walls]

private theorem sumN_delta (n x z : Nat) :
    sumN n (fun y => if x = y then z else 0) = if x<n then z else 0 := by
  induction n with
  | zero => simp [sumN]
  | succ n ih => simp only [sumN_succ, ih]; split <;> split <;> split <;> omega

private theorem walls_delta (m n : Nat) (x : List Nat) (bx : bounded m x) (len : x.length=n) :
    sumWalls m n (fun y => if x=y then 1 else 0) = 1 := by
  induction x generalizing m n with
  | nil => simp at len; subst n; rfl
  | cons a x ih =>
    subst n
    change sumN (m+1) (fun b => sumWalls (m+1) x.length (fun y =>
      if a::x=b::y then 1 else 0)) = 1
    have each (b : Nat) : sumWalls (m+1) x.length (fun y =>
        if a::x=b::y then 1 else 0) = if a=b then 1 else 0 := by
      by_cases e : a=b
      · subst b; simp [ih _ _ bx.2 rfl]
      · simp [e, sumWalls_zero]
    have hb := bx.1
    rw [sumN_congr _ (fun j _ => each j)]
    rw [sumN_delta, if_pos (by omega)]

private def paired (side : Side) (m s t : Nat) (xs ys : List Nat) :=
  if select side m s t xs && decide (transfer side m xs = ys) then 1 else 0

private theorem paired_sum (side : Side) (m n s t : Nat) (xs : List Nat)
    (bx : bounded m xs) (len : xs.length=n) :
    sumWalls m n (paired side m s t xs) = if select side m s t xs then 1 else 0 := by
  change sumWalls m n (fun ys => paired side m s t xs ys) = _
  by_cases hs : select side m s t xs = true
  · obtain ⟨byw,lb,_⟩ := transfer_spec _ _ _ _ _ bx hs
    simpa [paired,hs] using walls_delta m n _ byw (lb.trans len)
  · simp [paired,hs,sumWalls_zero]

private theorem paired_imp (side : Side) (m s t : Nat) (xs ys : List Nat)
    (bx : bounded m xs) (h : select side m s t xs = true ∧ transfer side m xs = ys) :
    select (other side) m s t ys = true ∧ transfer (other side) m ys = xs := by
  obtain ⟨_,_,hz,inv⟩ := transfer_spec _ _ _ _ _ bx h.1
  simpa [← h.2] using And.intro hz inv

private theorem paired_symm (m s t : Nat) (xs ys : List Nat)
    (bx : bounded m xs) (byw : bounded m ys) :
    paired .gog m s t xs ys = paired .magog m s t ys xs := by
  have e : (select .gog m s t xs = true ∧ transfer .gog m xs = ys) ↔
       (select .magog m s t ys = true ∧ transfer .magog m ys = xs) :=
    ⟨paired_imp .gog _ _ _ _ _ bx, paired_imp .magog _ _ _ _ _ byw⟩
  simp [paired, e]

/-- Width one as an equality of the very same counting functions used by
`GeneralizedGogMagog`, for arbitrary offset, height and both statistics. -/
theorem widthOneCount (m h s t : Nat) :
    count .gog m 0 h s t = count .magog m 0 h s t := by
  rw [count_one,count_one]
  let n := h+1
  calc
    _ = sumWalls m n (fun xs => sumWalls m n (paired .gog m s t xs)) :=
      walls_congr m n (fun xs b l => (paired_sum _ _ _ _ _ _ b l).symm)
    _ = sumWalls m n (fun ys => sumWalls m n (fun xs => paired .gog m s t xs ys)) :=
      comm m n m n _
    _ = sumWalls m n (fun ys => sumWalls m n (paired .magog m s t ys)) :=
      walls_congr m n (fun ys bys _ => walls_congr m n
        (fun xs bx _ => paired_symm _ _ _ _ _ bx bys))
    _ = _ := walls_congr m n (fun ys bys len => paired_sum _ _ _ _ _ _ bys len)

end GogMagog.WidthOneCount
