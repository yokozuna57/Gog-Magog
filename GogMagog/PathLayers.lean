import GogMagog.MagogPaths
import Mathlib.Data.Nat.Find
import Mathlib.Order.Fin.Basic

/-! Synchronizing the actual horizontal-edge-height arrays by lattice diagonal.
Beyond x=N the east extension preserves the final height. -/
namespace GogMagog.PathLayers
open Coordinates MagogPaths

/-- The final diagonal rank spent at abscissa x. -/
def departure (w h : Nat) (H : Grid) (j x : Nat) : Int :=
  (x:Int) + H j (min x (w+h) - j)

private theorem leave_strict {m w h H} (P : PathBounds m w h H) (j x : Nat) (hj : j≤w)
    (jx : j≤x) : departure w h H j x < departure w h H j (x+1) := by
  unfold departure
  by_cases hx : x<w+h
  · have a : min x (w+h)=x := by omega
    have b : min (x+1) (w+h)=x+1 := by omega
    have c : x+1-j=x-j+1 := by omega
    have d := P.monotone (x-j) j (show Cell w h (x-j+1) j from ⟨hj,by omega⟩)
    rw [a,b,c]; omega
  · have a : min x (w+h)=w+h := by omega
    have b : min (x+1) (w+h)=w+h := by omega
    rw [a,b]; omega

private theorem leave_mono {m w h H} (P : PathBounds m w h H) (j : Nat) (hj : j≤w)
    (x y : Nat) (jx : j≤x) (xy : x≤y) : departure w h H j x ≤ departure w h H j y := by
  induction y with
  | zero =>
    have e : x=0 := by omega
    rw [e]
  | succ y ih =>
    by_cases h0 : x=y+1
    · rw [h0]
    · exact le_trans (ih (by omega)) (le_of_lt (leave_strict P j y hj (by omega)))

private theorem leave_bound {m w h H} (P : PathBounds m w h H) (j x : Nat)
    (hj : j≤w) (_jx : j≤x) : x+1 ≤ departure w h H j x := by
  have hc : Cell w h (min x (w+h)-j) j := ⟨hj,by omega⟩
  have := P.aboveStart _ _ hc
  simp only [departure,start] at *
  omega

/-- A complete intrinsic description of the coordinate on a given rank. -/
def Trace (w h : Nat) (H : Grid) (j rank x : Nat) :=
  j ≤ x ∧ (rank:Int) ≤ departure w h H j x ∧ (x=j ∨ departure w h H j (x-1)<rank)

theorem trace_unique {m w h H} (P : PathBounds m w h H) {j rank x y : Nat}
    (hj : j≤w) (X : Trace w h H j rank x) (Y : Trace w h H j rank y) : x=y := by
  have e (a b : Nat) (A : Trace w h H j rank a) (B : Trace w h H j rank b) : a≤b := by
    obtain ⟨ja,ra,pa⟩ := A
    obtain ⟨jb,rb,pb⟩ := B
    by_contra! bad
    have := leave_mono P j hj b (a-1) jb (by omega)
    omega
  exact le_antisymm (e _ _ X Y) (e _ _ Y X)

private theorem exists_trace {m w h H} (P : PathBounds m w h H) (j rank : Nat)
    (hj : j≤w) : ∃ x, Trace w h H j rank x := by
  classical
  let test := fun x : Nat => j≤x ∧ (rank:Int)≤departure w h H j x
  have ex : ∃ x, test x := by
    refine ⟨j+rank,by omega,?_⟩
    have := leave_bound P j (j+rank) hj (by omega)
    omega
  let x := Nat.find ex
  obtain ⟨jx,rx⟩ := Nat.find_spec ex
  refine ⟨x,jx,rx,?_⟩
  by_cases e : x=j
  · exact Or.inl e
  · right
    have hlt : x-1 < x := by omega
    have b := Nat.find_min ex hlt
    dsimp [test] at b
    omega

noncomputable def position {m w h : Nat} {H : Grid} (P : PathBounds m w h H)
    (j : Fin (w+1)) (rank : Nat) : Nat :=
  Classical.choose (exists_trace P j rank (by omega))

theorem position_spec {m w h H} (P : PathBounds m w h H)
    (j : Fin (w+1)) (rank : Nat) : Trace w h H j rank (position P j rank) := by
  classical
  exact Classical.choose_spec (exists_trace P j rank (by omega))

theorem initial {m w h H} (P : PathBounds m w h H) (j : Fin (w+1)) :
    position P j (w+1) = j.val := by
  have hc : Cell w h 0 j.val := ⟨by omega,by omega⟩
  have ab := P.aboveStart 0 j hc
  have hh : min j.val (w+h)-j.val=0 := by omega
  apply trace_unique P (by omega) (position_spec P j (w+1))
  refine ⟨by omega,?_,Or.inl rfl⟩
  simp only [departure,hh,start] at *
  omega

theorem advance {m w h H} (P : PathBounds m w h H) (j : Fin (w+1)) (rank : Nat) :
    position P j (rank+1) =
      if (rank:Int)=departure w h H j (position P j rank)
      then position P j rank+1 else position P j rank := by
  let x := position P j rank
  obtain ⟨jx,rx,px⟩ := position_spec P j rank
  change j.val ≤ x at jx
  change (rank:Int) ≤ departure w h H j.val x at rx
  change x=j.val ∨ departure w h H j.val (x-1)<rank at px
  apply trace_unique P (by omega) (position_spec P j (rank+1))
  change Trace w h H j (rank+1) (if (rank:Int)=departure w h H j x then x+1 else x)
  split
  · have := leave_strict P j x (by omega) jx
    exact ⟨by omega,by omega,Or.inr (by simp; omega)⟩
  · exact ⟨jx,by omega,by omega⟩

/-- On the physical part of the strip, the synchronized position is precisely
the vertex of the original vertical segment on this diagonal. -/
theorem vertex_iff_position {m w h H} (P : PathBounds m w h H) (j : Fin (w+1))
    (rank x : Nat) (startRank : w+1≤rank) (physical : x≤w+h+1) :
    vertex w h H j x ((rank:Int)-x) ↔ position P j rank=x := by
  have equivalence : vertex w h H j x ((rank:Int)-x) ↔ Trace w h H j rank x := by
    unfold Trace vertex
    by_cases before : x < j.val
    · simp [show ¬j.val≤x by omega]
    · have jx : j.val≤x := by omega
      have sj : j.val≤w := by omega
      simp only [sj,jx,physical,true_and]
      by_cases atStart : x=j.val
      · subst x
        have h1 : j.val≠w+h+1 := by omega
        have h2 : min j.val (w+h)=j.val := by omega
        simp [lo,hi,start,departure,h1,h2]
        omega
      · have xp : j.val≤x-1 := by omega
        have m1 : min (x-1) (w+h)=x-1 := by omega
        have m2 : x-1-j.val=x-j.val-1 := by omega
        by_cases atEnd : x=w+h+1
        · have mm : min x (w+h)-j.val=x-j.val-1 := by omega
          simp only [lo,hi,departure,if_pos atEnd,if_neg atStart,mm,m1,m2,atStart,false_or,if_false]
          omega
        · have mm : min x (w+h)=x := by omega
          simp only [lo,hi,departure,if_neg atEnd,if_neg atStart,mm,m1,m2,atStart,false_or,if_false]
          omega
  rw [equivalence]
  exact ⟨fun e => trace_unique P (by omega) (position_spec ..) e,
    fun e => e ▸ position_spec P j rank⟩

private theorem beyond {m w h H} (P : PathBounds m w h H) (j : Fin (w+1))
    (rank x : Nat) (p : position P j rank=x) (e : w+h+1<x) :
    (rank:Int)-x = H j (w+h-j) := by
  have tr := position_spec P j rank
  rw [p] at tr
  obtain ⟨_,a,b⟩ := tr
  have m1 : min x (w+h) = w+h := by omega
  have m2 : min (x-1) (w+h) = w+h := by omega
  simp only [departure,m1,m2] at *
  have hj := j.isLt
  omega

private theorem step_bounds {m w h H} (P : PathBounds m w h H)
    (j : Fin (w+1)) (r : Nat) :
    position P j r ≤ position P j (r+1) ∧ position P j (r+1) ≤ position P j r+1 := by
  rw [advance]; split <;> omega

private theorem distinct_adj {m w h H} (F : Family m w h H) (j : Fin w) (r : Nat)
    (sr : w+1≤r) : position F.1 j.castSucc r ≠ position F.1 j.succ r := by
  intro eq
  let x := position F.1 j.castSucc r
  have p2 : position F.1 j.succ r=x := eq.symm
  by_cases inside : x≤w+h+1
  · exact F.2 j.castSucc j.succ (by simp) x ((r:Int)-x)
      ((vertex_iff_position F.1 _ r x sr inside).mpr rfl)
      ((vertex_iff_position F.1 _ r x sr inside).mpr p2)
  · have e1 := beyond F.1 j.castSucc r x rfl (by omega)
    have e2 := beyond F.1 j.succ r x p2 (by omega)
    have o := endpoint_order F j.val (by omega)
    have ix (a : Nat) (ha : a≤w) : w+h+1-a-1 = w+h-a := by omega
    simp only [endpoint,ix _ (show j.val≤w by omega),ix _ (show j.val+1≤w by omega)] at o
    simp only [Fin.coe_castSucc,Fin.val_succ] at e1 e2
    omega

theorem strict_positions {m w h H} (F : Family m w h H) (d : Nat) :
    StrictMono (fun j => position F.1 j (w+1+d)) := by
  induction d with
  | zero => simpa only [Nat.add_zero,initial] using (Fin.val_strictMono (n:=w+1))
  | succ d ih =>
    apply Fin.strictMono_iff_lt_succ.mpr
    intro j
    have prev := ih (Fin.castSucc_lt_succ j)
    dsimp only at prev
    have p1 := step_bounds F.1 j.castSucc (w+1+d)
    have p2 := step_bounds F.1 j.succ (w+1+d)
    have ne := distinct_adj F j (w+1+d+1) (by omega)
    change position F.1 j.castSucc (w+1+d+1) < position F.1 j.succ (w+1+d+1)
    omega

private theorem vertex_start {m w h H} (P : PathBounds m w h H) {j x : Nat} {y : Int}
    (v : vertex w h H j x y) : (w:Int)+1≤x+y := by
  obtain ⟨jw,jx,xn,low,_⟩ := v
  by_cases e : x=j
  · simp [lo,e,start] at low; omega
  · have hc : Cell w h (x-j-1) j := ⟨jw,by omega⟩
    have bound := P.aboveStart _ _ hc
    simp [lo,e,start] at low bound; omega

/-- The strict-order condition used by the determinant transfer is equivalent
to literal vertex disjointness of the original finite paths. -/
theorem disjoint_iff_layers {m w h H} (P : PathBounds m w h H) :
    Disjoint w h H ↔ ∀ d : Nat, StrictMono (fun j => position P j (w+1+d)) := by
  constructor
  · intro D; exact strict_positions ⟨P,D⟩
  · intro ordered p q pq x y vp vq
    let r := ((x:Int)+y).toNat
    have a := vertex_start P vp
    have hr : (r:Int) = x+y := by unfold r; omega
    have ra : w+1 ≤ r := by omega
    have py : (r:Int)-x=y := by omega
    let jp : Fin (w+1) := ⟨p,by have := vp.1; omega⟩
    let jq : Fin (w+1) := ⟨q,by have := vq.1; omega⟩
    have fromP := (vertex_iff_position P jp r x ra vp.2.2.1).mp (py ▸ vp)
    have fromQ := (vertex_iff_position P jq r x ra vq.2.2.1).mp (py ▸ vq)
    have o := ordered (r-(w+1)) (show jp<jq from pq)
    dsimp only at o
    rw [show w+1+(r-(w+1))=r by omega,fromP,fromQ] at o
    omega

/-- Common terminal rank after enough weight-one east steps for all endpoints. -/
def lastRank (m w h : Nat) := 2*(w+h+1)+m+w

theorem final_position {m w h H} (F : Family m w h H) (j : Fin (w+1)) :
    (position F.1 j (lastRank m w h) : Int) =
      (w+h+1:Nat) + endpoint m w h H j := by
  let N := w+h+1
  let x := ((N:Int)+endpoint m w h H j).toNat
  have ⟨elow,_⟩ := endpoint_range F j.val (by omega)
  have hx : (x:Int) = (N:Int)+endpoint m w h H j := by unfold x; omega
  have nx : N≤x := by omega
  have jx : j.val<x := by unfold N at *; omega
  have ix : w+h+1-j.val-1 = w+h-j.val := by omega
  have m1 : min x (w+h) = w+h := by unfold N at nx; omega
  have m2 : min (x-1) (w+h) = w+h := by unfold N at nx; omega
  have tr : Trace w h H j (lastRank m w h) x := by
    refine ⟨by omega,?_,Or.inr ?_⟩
    all_goals simp only [departure,m1,m2,lastRank,endpoint,ix,N] at *; omega
  have eq := trace_unique F.1 (by omega) (position_spec F.1 j _) tr
  rw [eq]; exact hx

/-- Every actual horizontal edge occupies its departure rank exactly once. -/
theorem rank_of_edge {m w h H} (P : PathBounds m w h H) (j : Fin (w+1)) (i : Nat)
    (hc : Cell w h i j) :
    let r := ((j.val:Int)+i+H j i).toNat
    w+1 ≤ r ∧ r < lastRank m w h ∧ position P j r = j.val+i ∧
      position P j (r+1) = j.val+i+1 := by
  let x := j.val+i
  let r := ((j.val:Int)+i+H j i).toNat
  have pos := P.aboveStart i j hc
  have ceiling := P.ceiling i j hc
  have y : 1≤H j i := by simp [start] at pos; have := j.isLt; omega
  have a : (r:Int) = j.val+i+H j i := by unfold r; omega
  have xlt : x<w+h+1 := by unfold x; unfold Cell at hc; omega
  have jx : j.val≤x := by unfold x; omega
  have e : departure w h H j x = (r:Int) := by
    simp only [departure,show min x (w+h)=x by omega,show x-j.val=i by unfold x; omega]
    unfold x; omega
  have tr : Trace w h H j r x := by
    refine ⟨jx,by omega,?_⟩
    by_cases sx : x=j.val
    · exact Or.inl sx
    · have b := leave_strict P j (x-1) (by omega) (by omega)
      right; rwa [show x-1+1=x by omega,e] at b
  have px := trace_unique P (by omega) (position_spec P j r) tr
  refine ⟨?_,?_,px,?_⟩
  · simp only [start] at pos; omega
  · unfold lastRank; omega
  · change position P j (r+1) = x+1
    rw [advance,px,if_pos e.symm]

end GogMagog.PathLayers
