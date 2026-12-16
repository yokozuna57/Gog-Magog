import GogMagog.MagogPaths
import GogMagog.PhysicalEnumeration

namespace GogMagog.MagogPathCount
open Coordinates Enumeration PhysicalEnumeration MagogPaths

def pathGrid (m w : Nat) (rows : Rows) : Grid :=
  height w (decode .magog m (read rows))

def normalized (m w : Nat) (H : Grid) : Grid :=
  encode .magog m (entry w H)

def code (m w h : Nat) (H : Grid) :=
  (packWall (normalized m w H) w h, packRows (normalized m w H) w h)

/-- Canonical extension of a finite path grid outside the shape. Its extra
entries carry no choices. -/
def canonical (m w h : Nat) (H : Grid) := pathGrid m w (code m w h H).2 = H

def families (m w h s t : Nat) : List Grid :=
  (objects .magog m w h s t).map (fun a => pathGrid m w a.2)

@[simp] theorem normalized_pathGrid (m w : Nat) (rows : Rows) :
    normalized m w (pathGrid m w rows) = read rows := by
  rw [normalized,pathGrid,entry_height,encode_decode]

theorem code_pathGrid {m w h s t} {p : List Nat × Rows}
    (ep : p ∈ objects .magog m w h s t) : code m w h (pathGrid m w p.2) = p := by
  rcases p with ⟨wall,rows⟩
  simpa [code] using pack_read ep

private theorem obj_stats {side : Side} {m w h s t} {p : List Nat × Rows}
    (ep : p ∈ objects side m w h s t) : leftHits p.2=s ∧ hits m p.1=t := by
  rcases p with ⟨wall,rows⟩
  have e := (mem_objects ..).mp ep
  have q := (board_iff ..).mp e.2.2
  exact ⟨by simpa using q.2.1,e.2.1⟩

theorem mem_families (m w h s t : Nat) (H : Grid) :
    H ∈ families m w h s t ↔ Family m w h H ∧ canonical m w h H ∧
      leftHits (code m w h H).2=s ∧ hits m (code m w h H).1=t := by
  constructor
  · intro e
    obtain ⟨p,ep,rfl⟩ := List.mem_map.mp e
    have q := code_pathGrid ep
    exact ⟨family_height (sound_physical ep), by simp [canonical,q], by rw [q]; exact obj_stats ep⟩
  · rintro ⟨F,can,ls,rs⟩
    have B := physical_entry F
    have ep := complete_physical (side:=.magog) B
    change code m w h H ∈ objects .magog m w h (leftHits (code m w h H).2)
      (hits m (code m w h H).1) at ep
    rw [ls,rs] at ep
    exact List.mem_map.mpr ⟨_,ep,can⟩

private theorem nodup_mapOn {α β : Type} (f : α → β) (l : List α)
    (d : l.Nodup) (inv : ∀ x, x ∈ l → ∀ y, y ∈ l → f x=f y → x=y) : (l.map f).Nodup := by
  induction l with
  | nil => simp
  | cons x l ih =>
    simp only [List.nodup_cons] at d
    apply List.nodup_cons.mpr
    constructor
    · intro e
      obtain ⟨y,hy,eq⟩ := List.mem_map.mp e
      have e' := inv x (by simp) y (by simp [hy]) eq.symm
      exact d.1 (e' ▸ hy)
    · exact ih d.2 (fun a ha b hb hab => inv a (by simp [ha]) b (by simp [hb]) hab)

theorem nodup_families (m w h s t : Nat) : (families m w h s t).Nodup := by
  apply nodup_mapOn _ _ (nodup_objects ..)
  intro x hx y hy e
  have hcode := congrArg (code m w h) e
  exact (code_pathGrid hx).symm.trans (hcode.trans (code_pathGrid hy))

theorem count_eq_pathFamilies (m w h s t : Nat) :
    count .magog m w h s t = (families m w h s t).length := by
  rw [count_eq_length,families,List.length_map]

def agree (w h : Nat) (H K : Grid) := ∀ i j, Cell w h i j → H j i=K j i

private theorem pack_congr {m w h H K} (e : agree w h H K) :
    (code m w h H).2 = (code m w h K).2 := by
  change (List.range (w+h+1)).map (fun i => (List.range (min (w+1) (w+h+1-i))).map
    (fun j => (normalized m w H i j).toNat)) = _
  apply List.map_congr_left
  intro i hi
  apply List.map_congr_left
  intro j hj
  simp only [List.mem_range] at hi hj
  have hc : Cell w h i j := ⟨by omega,by omega⟩
  simp [normalized,encode,entry,e _ _ hc]

/-- Every geometric family, whatever values it stores outside the horizontal
edges, has exactly one canonical representative agreeing on all its edges. -/
theorem canonical_representative {m w h H} (F : Family m w h H) :
    ∃ K, Family m w h K ∧ canonical m w h K ∧ agree w h H K ∧
      ∀ J, canonical m w h J → agree w h H J → J=K := by
  let u := normalized m w H
  have B := physical_entry F
  have N : Normal .magog m w h u := normalize .magog B
  have ep := complete_normal N
  let K := pathGrid m w (packRows u w h)
  have A : K ∈ families m w h (leftHits (packRows u w h)) (hits m (packWall u w h)) :=
    List.mem_map.mpr ⟨_,ep,rfl⟩
  have S := (mem_families ..).mp A
  refine ⟨K,S.1,S.2.1,?_,?_⟩
  · intro i j hc
    change _ = (height w (decode .magog m (read (packRows u w h)))) j i
    simp only [height,decode]
    rw [read_pack N hc]
    simp [u,normalized,encode,entry]
    omega
  · intro J C e
    change pathGrid m w (code m w h J).2=J at C
    rw [← C, ← pack_congr (m:=m) e]
    rfl

/-- By the wall-steps theorem, all roof edges lie on path 0 and all floor
edges lie on the final path. -/
def roofContacts (m w h : Nat) (H : Grid) :=
  (List.range (w+h+1)).countP (fun i => decide (H 0 i = (i:Int)+m+w+1))

def floorContacts (w h : Nat) (H : Grid) :=
  (List.range (h+1)).countP (fun i => decide (H w i = 1))

theorem contact_stats {m w h : Nat} {H : Grid} (F : Family m w h H) :
    leftHits (code m w h H).2 = roofContacts m w h H ∧
    hits m (code m w h H).1 = floorContacts w h H := by
  have B := physical_entry F
  change leftHits (packRows (encode .magog m (entry w H)) w h) = _ ∧
    hits m (packWall (encode .magog m (entry w H)) w h) = _
  constructor
  · rw [physical_left (side:=.magog) B]
    apply List.countP_congr
    intro i hi
    simp [leftStat,entry]
    omega
  · rw [physical_right (side:=.magog) B]
    apply List.countP_congr
    intro i hi
    simp [rightStat,entry]

theorem mem_families_iff_contacts (m w h s t : Nat) (H : Grid) :
    H ∈ families m w h s t ↔ Family m w h H ∧ canonical m w h H ∧
      roofContacts m w h H=s ∧ floorContacts w h H=t := by
  rw [mem_families]
  constructor <;> rintro ⟨F,C,L,R⟩
  · exact ⟨F,C,(contact_stats F).1.symm.trans L,(contact_stats F).2.symm.trans R⟩
  · exact ⟨F,C,(contact_stats F).1.trans L,(contact_stats F).2.trans R⟩

end GogMagog.MagogPathCount
