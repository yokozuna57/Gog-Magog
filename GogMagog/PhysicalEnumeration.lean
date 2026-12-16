import GogMagog.Enumeration
import GogMagog.Coordinates

namespace GogMagog.PhysicalEnumeration
open Coordinates Enumeration

/-- Number of leftmost zeros in a list of rows. -/
def leftHits : List (List Nat) → Nat
  | [] => 0
  | row::rs => (if row.head?=some 0 then 1 else 0) + leftHits rs

theorem board_iff (side : Side) (w : Nat) (wall : List Nat) (s r i seen : Nat)
    (prev : List Nat) (rows : List (List Nat)) :
    BoardSpec side w wall s r i seen prev rows ↔
    rows.length=r ∧ seen+leftHits rows=s ∧ ∀ k, k<r →
      RowSpec side w (i+k) wall (prev::rows)[k]! (min (w+1) (r-k)) [] rows[k]! := by
  induction r generalizing i seen prev rows with
  | zero => cases rows <;> simp [BoardSpec,leftHits]
  | succ r ih =>
    cases rows with
    | nil => simp [BoardSpec]
    | cons row rows =>
      simp only [BoardSpec, ih, List.length_cons, Nat.add_right_cancel_iff, leftHits]
      have de (k : Nat) : r+1-(k+1)=r-k := by omega
      constructor
      · rintro ⟨first,len,cnt,other⟩
        refine ⟨len,by omega,?_⟩
        intro k hk
        cases k with
        | zero => simpa using first
        | succ k => simpa [de,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using other k (by omega)
      · rintro ⟨len,cnt,all⟩
        refine ⟨by simpa using all 0 (by omega),len,by omega,?_⟩
        intro k hk
        simpa [de,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using all (k+1) (by omega)

theorem wall_iff_bounds (m r : Nat) (wall : List Nat) :
    WallSpec m r wall ↔ wall.length=r ∧ ∀ j, j<r → wall[j]!≤m+j := by
  induction r generalizing m wall with
  | zero => cases wall <;> simp [WallSpec]
  | succ r ih =>
    cases wall with
    | nil => simp [WallSpec]
    | cons a xs =>
      simp only [WallSpec,ih,List.length_cons,Nat.add_right_cancel_iff]
      constructor
      · rintro ⟨first,len,other⟩
        refine ⟨len,?_⟩
        intro j hj
        cases j with
        | zero => simpa using first
        | succ j => simpa [Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using other j (by omega)
      · rintro ⟨len,all⟩
        refine ⟨by simpa using all 0 (by omega),len,?_⟩
        intro j hj
        simpa [Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using all (j+1) (by omega)

abbrev Rows := List (List Nat)

/-- Rectangular dummy coordinates are read only as a harmless total-function
extension. Each member of the finite enumeration has exactly the shape rows. -/
def read (rows : Rows) (i j : Nat) : Int := ((rows[i]!)[j]! : Nat)

private theorem specInfo {side : Side} {m w h s t : Nat} {wall : List Nat} {rows : Rows}
    (mem : (wall, rows) ∈ objects side m w h s t) :
    rows.length=w+h+1 ∧ leftHits rows=s ∧
      ∀ i, i<w+h+1 → RowSpec side w i wall ( ([]:List Nat)::rows)[i]!
        (min (w+1) (w+h+1-i)) [] rows[i]! := by
  have H := (mem_objects ..).mp mem
  simpa using (board_iff ..).mp H.2.2

private theorem cell_len {side : Side} {m w h s t : Nat} {wall : List Nat} {rows : Rows}
    (mem : (wall,rows) ∈ objects side m w h s t) {i j : Nat} (H : Cell w h i j) :
    j < rows[i]!.length := by
  have hw := (specInfo mem).2.2 i (by unfold Cell at H; omega)
  have len := hw.1
  unfold Cell at H
  simp only [List.length_nil, Nat.add_zero] at len
  rw [len]; omega

theorem wall_entry {side : Side} {m w h s t : Nat} {wall : List Nat} {rows : Rows}
    (mem : (wall,rows) ∈ objects side m w h s t) {i : Nat} (hi : i<h+1) :
    (rows[i]!)[w]! = wall[i]! := by
  have S := (specInfo mem).2.2 i (by omega)
  have := (S.2.2 w (by omega)).1
  simpa [InRange] using this

private theorem localAt {side : Side} {m w h s t : Nat} {wall : List Nat} {rows : Rows}
    (mem : (wall,rows) ∈ objects side m w h s t) {i j : Nat} (hc : Cell w h i j) :
    Local side w i (([]:List Nat)::rows)[i]! j (rows[i]!)[j]! (rows[i]!)[j+1]? := by
  unfold Cell at hc
  exact (((specInfo mem).2.2 i (by omega)).2.2 j (by omega)).2

/-- Every enumerated board decodes to a true physical trapezoid. -/
theorem sound_normal {side : Side} {m w h s t : Nat} {wall : List Nat} {rows : Rows}
    (mem : (wall,rows) ∈ objects side m w h s t) : Normal side m w h (read rows) := by
  constructor
  · intro i j hc; unfold read; omega
  · intro i j hc
    have hc' : Cell w h i j := by unfold Cell at *; omega
    have eq : (rows[i]!)[j+1]? = some ((rows[i]!)[j+1]!) := by
      have h := cell_len mem hc
      rw [List.getElem?_eq_getElem h, getElem!_pos _ (j+1) h]
    have a := (localAt mem hc').1 _ eq
    unfold read; omega
  · intro i j hc
    have a := (localAt mem hc).2
    simp only [Nat.add_one_ne_zero, false_or,List.getElem!_cons_succ] at a
    cases side with
    | gog => have h := a.1; change (read rows i j) ≤ (read rows (i+1) j); unfold read; omega
    | magog => change (read rows (i+1) j) ≤ (read rows i j)+1; unfold read; omega
  · intro hs i j hc hr
    subst side
    have a := (localAt mem hc).2
    have h : j≠w := by unfold Cell at hr; omega
    simp only [Nat.add_one_ne_zero,false_or,List.getElem!_cons_succ,h] at a
    unfold read; omega
  · intro i hc
    have hi : i<h+1 := by unfold Cell at hc; omega
    have e := wall_entry mem hi
    have b := ((wall_iff_bounds ..).mp ((mem_objects ..).mp mem).1).2 i hi
    unfold read; omega

theorem sound_physical {side : Side} {m w h s t : Nat} {wall : List Nat} {rows : Rows}
    (mem : (wall,rows) ∈ objects side m w h s t) :
    Physical side m w h (decode side m (read rows)) := denormalize side (sound_normal mem)

private def tab {α : Type} (n : Nat) (f : Nat → α) := (List.range n).map f

private theorem tab_len {α : Type} (n : Nat) (f : Nat → α) : (tab n f).length=n := by
  simp [tab]

private theorem tab_at {α : Type} [Inhabited α] {n j : Nat} (f : Nat → α) (h : j<n) :
    (tab n f)[j]! = f j := by
  have hh : j < (tab n f).length := by rwa [tab_len]
  rw [getElem!_pos _ j hh]
  simp [tab]

def packRow (u : Grid) (w h i : Nat) :=
  tab (min (w+1) (w+h+1-i)) (fun j => (u i j).toNat)

def packRows (u : Grid) (w h : Nat) : Rows := tab (w+h+1) (packRow u w h)

def packWall (u : Grid) (w h : Nat) := tab (h+1) (fun i => (u i w).toNat)

private theorem row_at (u : Grid) {w h i : Nat} (hi : i<w+h+1) :
    (packRows u w h)[i]! = packRow u w h i := tab_at _ hi

private theorem entry_at (u : Grid) {w h i j : Nat} (hc : Cell w h i j) :
    (packRow u w h i)[j]! = (u i j).toNat := by
  apply tab_at
  unfold Cell at hc; omega

private theorem wall_at (u : Grid) {w h i : Nat} (hc : i<h+1) :
    (packWall u w h)[i]! = (u i w).toNat := tab_at _ hc

private theorem fold_ge (l : List Nat) (a : Nat) : a≤l.foldl max a := by
  induction l generalizing a with
  | nil => simp
  | cons x xs ih => exact Nat.le_trans (Nat.le_max_left ..) (ih (max a x))

private theorem fold_mem (l : List Nat) (a x : Nat) (hx : x ∈ l) : x ≤ l.foldl max a := by
  induction l generalizing a with
  | nil => simp at hx
  | cons y ys ih =>
    rcases List.mem_cons.mp hx with e|he
    · subst x; exact Nat.le_trans (Nat.le_max_right ..) (fold_ge ys (max a y))
    · exact ih _ he

private theorem cap {side : Side} {u : Grid} {m w h i j : Nat} (N : Normal side m w h u)
    (hc : Cell w h i j) : (u i j).toNat ≤ (packWall u w h).foldl max 0+i := by
  have top (q : Nat) (hq : Cell w h q w) : u q w ≤ ((packWall u w h).foldl max 0 : Nat) := by
    have qi : q<h+1 := by unfold Cell at hq; omega
    have length : q < (packWall u w h).length := by unfold packWall; rw [tab_len]; exact qi
    have v := wall_at (w:=w) u qi
    rw [getElem!_pos _ q length] at v
    have hh := fold_mem (packWall u w h) 0 _ (List.getElem_mem length)
    rw [v] at hh
    omega
  have bound := Coordinates.interior_cap N ((packWall u w h).foldl max 0 : Nat) top i j hc
  omega

private theorem local_packed {side : Side} {u : Grid} {m w h i j : Nat}
    (N : Normal side m w h u) (hc : Cell w h i j) :
    Local side w i (([]:List Nat)::packRows u w h)[i]! j (u i j).toNat
       (packRow u w h i)[j+1]? := by
  constructor
  · intro y hy
    obtain ⟨le,e⟩ := List.getElem?_eq_some_iff.mp hy
    have len := tab_len (min (w+1) (w+h+1-i)) (fun b => (u i b).toNat)
    change (packRow u w h i).length = _ at len
    rw [len] at le
    have hc' : Cell w h i (j+1) := by unfold Cell; omega
    have ey := entry_at u hc'
    rw [getElem!_pos _ (j+1) (by rwa [len]), e] at ey
    have ee := N.row i j hc'
    omega
  · cases i with
    | zero => exact Or.inl rfl
    | succ i =>
      apply Or.inr
      have hc₀ : Cell w h i j := by unfold Cell at *; omega
      have hi : i<w+h+1 := by unfold Cell at hc; omega
      simp only [List.getElem!_cons_succ, row_at u hi]
      cases side with
      | gog =>
        constructor
        · rw [entry_at u hc₀]
          have e : u i j ≤ u (i+1) j := N.down i j hc
          omega
        · by_cases eq : j=w
          · exact Or.inl eq
          · right
            have hn : Cell w h i (j+1) := by unfold Cell at *; omega
            rw [entry_at u hn]
            have e := N.northeast rfl i j hc hn
            omega
      | magog =>
        rw [entry_at u hc₀]
        have e : u (i+1) j ≤ u i j+1 := N.down i j hc
        omega

/-- Every valid normalized grid generates a member of precisely its two
boundary-statistic fiber. Only actual shape cells are used by packRows. -/
theorem complete_normal {side : Side} {m w h : Nat} {u : Grid} (N : Normal side m w h u) :
    (packWall u w h,packRows u w h) ∈ objects side m w h
      (leftHits (packRows u w h)) (hits m (packWall u w h)) := by
  apply (mem_objects ..).mpr
  refine ⟨(wall_iff_bounds ..).mpr ⟨tab_len ..,?_⟩,rfl,(board_iff ..).mpr ⟨tab_len ..,by omega,?_⟩⟩
  · intro q hq
    rw [wall_at u hq]
    have hh : Cell w h q w := by unfold Cell; omega
    have e := N.right q hh
    omega
  · intro i hi
    rw [Nat.zero_add, row_at u hi]
    have len : (packRow u w h i).length=min (w+1) (w+h+1-i) := tab_len ..
    refine ⟨by simpa using len, List.drop_eq_nil_iff.mpr (by omega),?_⟩
    intro j hj
    have hc : Cell w h i j := by unfold Cell; omega
    rw [entry_at u hc]
    refine ⟨?_,local_packed N hc⟩
    by_cases eq : j=w
    · subst j
      simpa only [InRange, if_pos rfl] using (wall_at (w:=w) u (show i<h+1 by unfold Cell at hc; omega)).symm
    · simpa only [InRange,if_neg eq] using cap N hc

/-- Store the physical array after normalizing its shape coordinates. -/
theorem complete_physical {side : Side} {m w h : Nat} {a : Grid} (A : Physical side m w h a) :
    let u := encode side m a
    (packWall u w h,packRows u w h) ∈ objects side m w h
      (leftHits (packRows u w h)) (hits m (packWall u w h)) :=
  complete_normal (normalize side A)

/-- Restrict/extend is inverse at every cell of the physical shape. -/
theorem read_pack {side : Side} {m w h : Nat} {u : Grid}
    (N : Normal side m w h u) {i j : Nat} (hc : Cell w h i j) :
    read (packRows u w h) i j = u i j := by
  unfold read
  rw [row_at u (by unfold Cell at hc; omega), entry_at u hc, Int.toNat_of_nonneg (N.nonnegative i j hc)]

/-- Conversely the canonical restriction retains all the finite array data. -/
theorem pack_read {side : Side} {m w h s t : Nat} {wall : List Nat} {rows : Rows}
    (mem : (wall,rows) ∈ objects side m w h s t) :
    (packWall (read rows) w h,packRows (read rows) w h)=(wall,rows) := by
  have blen := (specInfo mem).1
  have wlen := ((wall_iff_bounds ..).mp ((mem_objects ..).mp mem).1).1
  apply Prod.ext
  · change packWall (read rows) w h = wall
    apply List.ext_getElem (by change (tab _ _).length = _; rw [tab_len,wlen])
    intro i ha hb
    have step := wall_at (w:=w) (read rows) (show i<h+1 by omega)
    change (packWall (read rows) w h)[i]=wall[i]
    rw [← getElem!_pos _ i ha, ← getElem!_pos _ i hb, step]
    simpa [read] using wall_entry mem (show i<h+1 by omega)
  · change packRows (read rows) w h = rows
    apply List.ext_getElem (by change (tab _ _).length = _; rw [tab_len, blen])
    intro i ha hb
    have hi : i<w+h+1 := by omega
    change (packRows (read rows) w h)[i] = rows[i]
    rw [← getElem!_pos _ i ha, ← getElem!_pos _ i hb, row_at _ hi]
    have sl := ((specInfo mem).2.2 i hi).1
    simp only [List.length_nil,Nat.add_zero] at sl
    apply List.ext_getElem (by change (tab _ _).length = _; rw [tab_len,sl])
    intro j ja jb
    have hc : Cell w h i j := by unfold Cell; rw [sl] at jb; omega
    rw [← getElem!_pos _ j ja, ← getElem!_pos _ j jb, entry_at _ hc]
    simp [read]

/-- The original left statistic: ones in the first Gog column, or top
row maxima in Magog. -/
def leftStat (side : Side) (m w h : Nat) (a : Grid) :=
  (List.range (w+h+1)).countP (fun i => match side with
    | .gog => decide (a i 0 = 1)
    | .magog => decide (a 0 i = (m:Int)+i+1))

/-- The original right statistic: maximal right-column entries in Gog,
or bottom-row ones in Magog. -/
def rightStat (side : Side) (m w h : Nat) (a : Grid) :=
  (List.range (h+1)).countP (fun i => match side with
    | .gog => decide (a i w = (m:Int)+i+w+1)
    | .magog => decide (a w i = 1))

private theorem hits_range (wall : List Nat) (m : Nat) : hits m wall =
    (List.range wall.length).countP (fun i => decide (wall[i]! = m+i)) := by
  induction wall generalizing m with
  | nil => simp [hits]
  | cons x xs ih =>
    rw [hits, ih, List.length_cons,List.range_succ_eq_map,List.countP_cons,List.countP_map]
    simp only [Function.comp_def,List.getElem!_cons_succ,List.getElem!_cons_zero,Nat.add_zero,decide_eq_true_eq]
    simp only [Nat.add_comm,Nat.add_assoc,Nat.add_left_comm]

private theorem left_range (rows : Rows) : leftHits rows =
    (List.range rows.length).countP (fun i => decide (rows[i]!.head? = some 0)) := by
  induction rows with
  | nil => simp [leftHits]
  | cons row rows ih =>
    rw [leftHits, ih, List.length_cons,List.range_succ_eq_map,List.countP_cons,List.countP_map]
    simp only [Function.comp_def,List.getElem!_cons_zero,List.getElem!_cons_succ,decide_eq_true_eq,Nat.add_comm]

theorem physical_left {side : Side} {m w h : Nat} {a : Grid} (A : Physical side m w h a) :
    leftHits (packRows (encode side m a) w h) = leftStat side m w h a := by
  let u := encode side m a
  have N := normalize side A
  rw [left_range]
  change (List.range (packRows u w h).length).countP _ = _
  rw [show (packRows u w h).length=w+h+1 from tab_len ..]
  apply List.countP_congr
  intro i hi
  have bound := List.mem_range.mp hi
  have cell : Cell w h i 0 := by unfold Cell; omega
  have rowlen : 0 < (packRow u w h i).length := by unfold packRow; rw [tab_len]; omega
  have zero : (packRow u w h i).head? = some 0 ↔ u i 0 = 0 := by
    rw [List.head?_eq_getElem?, List.getElem?_eq_getElem rowlen, Option.some.injEq,
      ← getElem!_pos _ 0 rowlen,entry_at u cell]
    have nn : 0≤u i 0 := N.nonnegative i 0 cell
    omega
  change decide ((packRows u w h)[i]!.head? = some 0) = true ↔ _
  rw [decide_eq_true_eq, row_at u bound, zero]
  cases side <;> simpa [u] using Coordinates.zero_iff _ m i a

theorem physical_right {side : Side} {m w h : Nat} {a : Grid} (A : Physical side m w h a) :
    hits m (packWall (encode side m a) w h) = rightStat side m w h a := by
  let u := encode side m a
  have N := normalize side A
  rw [hits_range]
  change (List.range (packWall u w h).length).countP _ = _
  rw [show (packWall u w h).length=h+1 from tab_len ..]
  apply List.countP_congr
  intro i hi
  have bound := List.mem_range.mp hi
  have cell : Cell w h i w := by unfold Cell; omega
  have nn : 0≤u i w := N.nonnegative i w cell
  change decide ((packWall u w h)[i]! = m+i) = true ↔ _
  rw [decide_eq_true_eq, wall_at u bound]
  have eu : (u i w).toNat = m+i ↔ u i w=(m:Int)+i := by omega
  rw [eu]
  cases side <;> simpa [u] using Coordinates.wall_iff _ m w i a

/-- Membership with the two raw physical boundary counts, with no hypothesis
of count equality or of an analytic generating function. -/
theorem complete_with_statistics {side : Side} {m w h : Nat} {a : Grid}
    (A : Physical side m w h a) :
    (packWall (encode side m a) w h,packRows (encode side m a) w h) ∈
      objects side m w h (leftStat side m w h a) (rightStat side m w h a) := by
  rw [← physical_left A, ← physical_right A]
  exact complete_physical A

theorem sound_with_statistics {side : Side} {m w h s t : Nat} {wall : List Nat} {rows : Rows}
    (mem : (wall,rows) ∈ objects side m w h s t) :
    let a := decode side m (read rows)
    Physical side m w h a ∧ leftStat side m w h a=s ∧ rightStat side m w h a=t := by
  let A := sound_physical mem
  refine ⟨A, ?_, ?_⟩
  · rw [← physical_left A, encode_decode, (Prod.mk.inj (pack_read mem)).2]
    exact (specInfo mem).2.1
  · rw [← physical_right A, encode_decode, (Prod.mk.inj (pack_read mem)).1]
    exact ((mem_objects ..).mp mem).2.1

end GogMagog.PhysicalEnumeration
