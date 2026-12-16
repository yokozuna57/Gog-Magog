import GogMagog.Counts

/-! Correctness of the executable enumeration. A row is specified by
pointwise inequalities and its fixed suffix. A complete board is a list
of successive rows satisfying those inequalities. -/
namespace GogMagog.Enumeration

/-- Admissible value in the fixed wall, or in the finite interior range. -/
def InRange (w i : Nat) (wall : List Nat) (j x : Nat) : Prop :=
  if j=w then x=wall[i]! else x ≤ wall.foldl max 0 + i

/-- The east, north and northeast inequalities applied at one position. -/
def Local (side : Side) (w i : Nat) (prev : List Nat) (j x : Nat) (next : Option Nat) : Prop :=
  (∀ y, next = some y → x ≤ y) ∧
  (i=0 ∨ match side with
    | .gog => prev[j]! ≤ x ∧ (j=w ∨ x ≤ prev[j+1]!+1)
    | .magog => x ≤ prev[j]!+1)

/-- Pointwise specification for prepending exactly c cells to a suffix. -/
def RowSpec (side : Side) (w i : Nat) (wall prev : List Nat)
    (c : Nat) (right row : List Nat) : Prop :=
  row.length=c+right.length ∧ row.drop c=right ∧ ∀ j, j<c →
  InRange w i wall j row[j]! ∧ Local side w i prev j row[j]! row[j+1]?

private def choices (w i : Nat) (wall : List Nat) (j : Nat) :=
  if j=w then [wall[i]!] else List.range (wall.foldl max 0+i+1)

private def ok (side : Side) (w i : Nat) (prev : List Nat) (j x : Nat) (next : Option Nat) :=
  next.all (x ≤ ·) && (i=0 || (match side with
    | .gog => decide (prev[j]! ≤ x) && (j=w || decide (x ≤ prev[j+1]!+1))
    | .magog => decide (x ≤ prev[j]!+1)))

private theorem choices_mem {w i j x : Nat} {wall : List Nat} :
    x ∈ choices w i wall j ↔ InRange w i wall j x := by
  by_cases h : j=w <;> simp [choices, InRange, h, Nat.lt_succ_iff]

private theorem ok_iff (side : Side) (w i : Nat) (prev : List Nat)
    (j x : Nat) (next : Option Nat) :
    ok side w i prev j x next = true ↔ Local side w i prev j x next := by
  cases side <;> cases next <;> simp [ok, Local, Option.all]

private theorem row_step {side : Side} {w i c : Nat} {wall prev right row : List Nat} :
    RowSpec side w i wall prev (c+1) right row ↔
    ∃ x, InRange w i wall c x ∧ Local side w i prev c x right.head? ∧
      RowSpec side w i wall prev c (x::right) row := by
  constructor
  · rintro ⟨len, rest, cells⟩
    have hc : c < row.length := by omega
    have hd : row.drop c=row[c]! :: right := by
      rw [List.drop_eq_getElem_cons hc, rest, getElem!_pos row c hc]
    have hr : right.head? = row[c+1]? := by rw [← rest, List.head?_drop]
    exact ⟨row[c]!, (cells c (by omega)).1, hr ▸ (cells c (by omega)).2,
      by simp at *; omega, hd, fun j hj => cells j (by omega)⟩
  · rintro ⟨x, bound, localOK, len, rest, cells⟩
    have hc : c < row.length := by simp at len; omega
    have rc := rest
    rw [List.drop_eq_getElem_cons hc, List.cons.injEq] at rc
    obtain ⟨val, suf⟩ := rc
    have rv : row[c]! = x := by rwa [getElem!_pos row c hc]
    have hr : row[c+1]? = right.head? := by rw [← List.head?_drop, suf]
    refine ⟨by simp at len; omega, suf, fun j hj => ?_⟩
    by_cases h : j=c
    · subst j; simpa [rv, hr] using And.intro bound localOK
    · exact cells j (by omega)

/-- A row occurs precisely when all of its entries satisfy the structural specification. -/
theorem mem_rowExtensions {side : Side} {w i : Nat} {wall prev row : List Nat}
    (c : Nat) (right : List Nat) :
    row ∈ rowExtensions side w i wall prev c right ↔ RowSpec side w i wall prev c right row := by
  induction c generalizing right with
  | zero => simp [rowExtensions, RowSpec]; exact fun e => congrArg List.length e
  | succ c ih =>
    change row ∈ (choices w i wall c).flatMap (fun x =>
      if ok side w i prev c x right.head? then rowExtensions side w i wall prev c (x::right)
      else []) ↔ _
    rw [List.mem_flatMap, row_step]
    constructor
    · rintro ⟨x, xc, xr⟩
      split at xr
      · rename_i hv
        exact ⟨x, choices_mem.mp xc, (ok_iff ..).mp hv, (ih _).mp xr⟩
      · simp at xr
    · rintro ⟨x, xc, xv, xr⟩
      refine ⟨x, choices_mem.mpr xc, ?_⟩
      rw [if_pos ((ok_iff ..).mpr xv)]
      exact (ih _).mpr xr

private theorem nodup_flatMap {α β : Type} {l : List α} {f : α → List β}
    (nl : l.Nodup) (nf : ∀ a, a ∈ l → (f a).Nodup)
    (disj : ∀ a b, a ≠ b → ∀ y, y ∈ f a → y ∉ f b) : (l.flatMap f).Nodup := by
  apply List.pairwise_flatMap.mpr
  refine ⟨nf, nl.imp ?_⟩
  intro a b ab x hx y hy
  change x ≠ y
  intro e
  subst y
  exact disj a b ab x hx hy

theorem nodup_rowExtensions (side : Side) (w i : Nat) (wall prev : List Nat)
    (c : Nat) (right : List Nat) : (rowExtensions side w i wall prev c right).Nodup := by
  induction c generalizing right with
  | zero => simp [rowExtensions]
  | succ c ih =>
    change ((choices w i wall c).flatMap (fun x =>
      if ok side w i prev c x right.head? then rowExtensions side w i wall prev c (x::right)
      else [])).Nodup
    apply nodup_flatMap
    · unfold choices; split
      · simp
      · exact List.nodup_range
    · intro x _; split
      · exact ih _
      · simp
    · intro a b ne y ha hb
      split at ha <;> try simp at ha
      split at hb <;> try simp at hb
      have x := ((mem_rowExtensions c _).mp ha).2.1
      have z := ((mem_rowExtensions c _).mp hb).2.1
      exact ne (List.cons.inj (x.symm.trans z)).1

/-- Row lists counted by completeRows, retaining the underlying arrays. -/
def boards (side : Side) (w : Nat) (wall : List Nat) (s : Nat) :
    Nat → Nat → Nat → List Nat → List (List (List Nat))
  | 0, _, seen, _ => if seen=s then [[]] else []
  | r+1, i, seen, prev =>
    (rowExtensions side w i wall prev (min (w+1) (r+1)) []).flatMap fun row =>
      (boards side w wall s r (i+1) (seen + if row.head?=some 0 then 1 else 0) row).map
        (List.cons row)

/-- Independent list-of-rows specification, including the staircase boundary
and the total number of zeros on the left. -/
def BoardSpec (side : Side) (w : Nat) (wall : List Nat) (s : Nat) :
    Nat → Nat → Nat → List Nat → List (List Nat) → Prop
  | 0, _, seen, _, rows => rows=[] ∧ seen=s
  | _+1, _, _, _, [] => False
  | r+1, i, seen, prev, row::rows =>
    RowSpec side w i wall prev (min (w+1) (r+1)) [] row ∧
    BoardSpec side w wall s r (i+1) (seen + if row.head?=some 0 then 1 else 0) row rows

theorem mem_boards (side : Side) (w : Nat) (wall : List Nat) (s r i seen : Nat)
    (prev : List Nat) (rows : List (List Nat)) :
    rows ∈ boards side w wall s r i seen prev ↔ BoardSpec side w wall s r i seen prev rows := by
  induction r generalizing i seen prev rows with
  | zero => by_cases e : seen=s <;> simp [boards, BoardSpec, e]
  | succ r ih =>
    cases rows with
    | nil => simp [boards, BoardSpec]
    | cons row rows => simp [boards, BoardSpec, mem_rowExtensions, ih]

private theorem nodup_map_inj {α β : Type} {l : List α} {f : α → β}
    (h : l.Nodup) (inj : ∀ x y, f x=f y → x=y) : (l.map f).Nodup := by
  apply List.pairwise_map.mpr
  exact h.imp (fun {x y} ne e => ne (inj x y e))

theorem nodup_boards (side : Side) (w : Nat) (wall : List Nat) (s r i seen : Nat)
    (prev : List Nat) : (boards side w wall s r i seen prev).Nodup := by
  induction r generalizing i seen prev with
  | zero => unfold boards; split <;> simp
  | succ r ih =>
    apply nodup_flatMap (nodup_rowExtensions ..)
    · intro a _
      exact nodup_map_inj (ih ..) (fun _ _ e => (List.cons.inj e).2)
    · intro a b ne y p q
      obtain ⟨u, _, eu⟩ := List.mem_map.mp p
      obtain ⟨v, _, ev⟩ := List.mem_map.mp q
      exact ne (List.cons.inj (eu.trans ev.symm)).1

theorem length_boards (side : Side) (w : Nat) (wall : List Nat) (s r i seen : Nat)
    (prev : List Nat) : (boards side w wall s r i seen prev).length =
    completeRows side w wall s r i seen prev := by
  induction r generalizing i seen prev with
  | zero => by_cases e : seen=s <;> simp [boards,completeRows,e]
  | succ r ih => simp [boards, completeRows, List.length_flatMap, ih]

/-- Each wall is an ordered vector with bounds cap, cap+1, … . -/
def walls (cap : Nat) : Nat → List (List Nat)
  | 0 => [[]]
  | r+1 => (List.range (cap+1)).flatMap fun x => (walls (cap+1) r).map (List.cons x)

def WallSpec (cap : Nat) : Nat → List Nat → Prop
  | 0, wall => wall=[]
  | _+1, [] => False
  | r+1, x::wall => x ≤ cap ∧ WallSpec (cap+1) r wall

theorem mem_walls (cap r : Nat) (wall : List Nat) :
    wall ∈ walls cap r ↔ WallSpec cap r wall := by
  induction r generalizing cap wall with
  | zero => simp [walls,WallSpec]
  | succ r ih =>
    cases wall with
    | nil => simp [walls,WallSpec]
    | cons a xs => simp [walls,WallSpec,ih,Nat.lt_succ_iff]

theorem nodup_walls (cap r : Nat) : (walls cap r).Nodup := by
  induction r generalizing cap with
  | zero => simp [walls]
  | succ r ih =>
    apply nodup_flatMap List.nodup_range
    · intro x _; exact nodup_map_inj (ih _) (fun _ _ e => (List.cons.inj e).2)
    · intro a b ne y p q
      obtain ⟨u, _, eu⟩ := List.mem_map.mp p
      obtain ⟨v, _, ev⟩ := List.mem_map.mp q
      exact ne (List.cons.inj (eu.trans ev.symm)).1

private theorem sum_append_nat (a b : List Nat) : (a++b).sum = a.sum + b.sum := by
  induction a with
  | nil => simp
  | cons x a ih => simp [ih,Nat.add_assoc]

private theorem sumN_range (n : Nat) (f : Nat → Nat) :
    ((List.range n).map f).sum = sumN n f := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.range_succ, sumN, sum_append_nat, ih]

private theorem sum_map_flatMap {α β : Type} (xs : List α) (g : α → List β) (f : β → Nat) :
    ((xs.flatMap g).map f).sum = (xs.map (fun x => ((g x).map f).sum)).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [sum_append_nat, ih]

theorem sum_walls (cap r : Nat) (f : List Nat → Nat) :
    ((walls cap r).map f).sum = sumWalls cap r f := by
  induction r generalizing cap f with
  | zero => simp [walls,sumWalls]
  | succ r ih => simp [walls, sumWalls, sum_map_flatMap, List.map_map, Function.comp_def, ih, sumN_range]

/-- Each member contains its right wall and the corresponding array. -/
def objects (side : Side) (m w h s t : Nat) : List (List Nat × List (List Nat)) :=
  (walls m (h+1)).flatMap fun wall =>
    if hits m wall=t then (boards side w wall s (w+h+1) 0 0 []).map (Prod.mk wall)
    else []

theorem mem_objects (side : Side) (m w h s t : Nat) (wall : List Nat) (rows : List (List Nat)) :
    (wall,rows) ∈ objects side m w h s t ↔
    WallSpec m (h+1) wall ∧ hits m wall=t ∧
      BoardSpec side w wall s (w+h+1) 0 0 [] rows := by
  unfold objects
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨v, hv, mem⟩
    split at mem
    · rename_i hitsOk
      obtain ⟨b, h, e⟩ := List.mem_map.mp mem
      cases e
      exact ⟨(mem_walls ..).mp hv,hitsOk,(mem_boards ..).mp h⟩
    · simp at mem
  · rintro ⟨hw,hit,hr⟩
    refine ⟨wall, (mem_walls ..).mpr hw, ?_⟩
    rw [if_pos hit]
    exact List.mem_map.mpr ⟨rows,(mem_boards ..).mpr hr,rfl⟩

theorem nodup_objects (side : Side) (m w h s t : Nat) :
    (objects side m w h s t).Nodup := by
  apply nodup_flatMap (nodup_walls ..)
  · intro a _; split
    · exact nodup_map_inj (nodup_boards ..) (fun _ _ e => (Prod.mk.inj e).2)
    · simp
  · intro a b ne y p q
    split at p <;> simp at p
    split at q <;> simp at q
    obtain ⟨u, _, eu⟩ := p
    obtain ⟨v, _, ev⟩ := q
    exact ne (Prod.mk.inj (eu.trans ev.symm)).1

theorem count_eq_length (side : Side) (m w h s t : Nat) :
    count side m w h s t = (objects side m w h s t).length := by
  rw [objects, List.length_flatMap, count, ← sum_walls]
  congr 1
  apply List.map_congr_left
  intro wall _
  by_cases e : hits m wall=t <;> simp [e, length_boards, interior]

end GogMagog.Enumeration
