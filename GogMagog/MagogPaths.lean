import GogMagog.Coordinates

/-! The Magog lattice paths including the final horizontal edge. The variable
x is an actual lattice abscissa, not the column index within a path. An entire
vertical segment, including both endpoints, belongs to the vertex set. -/
namespace GogMagog.MagogPaths
open Coordinates

def height (w : Nat) (b : Grid) : Grid := fun j i => b j i + w - j
def entry (w : Nat) (H : Grid) : Grid := fun j i => H j i - w + j

@[simp] theorem entry_height (w : Nat) (b : Grid) : entry w (height w b) = b := by
  funext j i; simp [height,entry]; omega

@[simp] theorem height_entry (w : Nat) (H : Grid) : height w (entry w H) = H := by
  funext j i; simp [height,entry]; omega

def start (w j : Nat) : Int := (w:Int)+1-j

/-- The vertical segment at x runs from the end of the preceding horizontal
edge (the source at x=j) to the start of the next horizontal edge. At x=N
the path terminates immediately after its last horizontal edge. -/
def lo (w : Nat) (H : Grid) (j x : Nat) :=
  if x=j then start w j else H j (x-j-1)

def hi (w h : Nat) (H : Grid) (j x : Nat) :=
  if x=w+h+1 then lo w H j x else H j (x-j)

def vertex (w h : Nat) (H : Grid) (j x : Nat) (y : Int) :=
  j≤w ∧ j≤x ∧ x≤w+h+1 ∧ lo w H j x ≤ y ∧ y ≤ hi w h H j x

structure PathBounds (m w h : Nat) (H : Grid) : Prop where
  aboveStart : ∀ i j, Cell w h i j → start w j ≤ H j i
  monotone : ∀ i j, Cell w h (i+1) j → H j i ≤ H j (i+1)
  ceiling : ∀ i j, Cell w h i j → H j i ≤ (j:Int)+i+m+w+1

def Disjoint (w h : Nat) (H : Grid) := ∀ p q, p<q → ∀ x y,
  vertex w h H p x y → vertex w h H q x y → False

def Family (m w h : Nat) (H : Grid) := PathBounds m w h H ∧ Disjoint w h H

theorem lo_le_hi {m w h H} (P : PathBounds m w h H) (j x : Nat)
    (hj : j≤w) (hstart : j≤x) (hend : x≤w+h+1) : lo w H j x ≤ hi w h H j x := by
  by_cases ex : x=w+h+1
  · simp [hi,ex]
  by_cases sx : x=j
  · subst x
    simpa [lo,hi,ex] using P.aboveStart 0 j ⟨hj,by omega⟩
  · have hc : Cell w h ((x-j-1)+1) j := ⟨hj,by omega⟩
    have mon := P.monotone _ j hc
    have he : x-j-1+1 = x-j := by omega
    simpa [lo,hi,ex,sx,he] using mon

private theorem bound_height {m w h b} (B : PhysicalMagog m w h b) :
    PathBounds m w h (height w b) := by
  constructor
  · intro i j h; have := B.positive i j h; simp [height,start]; omega
  · intro i j h; have := B.row i j h; simp [height]; omega
  · intro i j h; have := magog_upper B i j h; simp [height]; omega

/-- The lower of two consecutive paths finishes each vertical segment strictly
below the beginning of the corresponding segment of the upper path. -/
private theorem ordered_height {m w h b} (B : PhysicalMagog m w h b) (j x : Nat)
    (hj : j+1≤w) (a : j+1≤x) (bnd : x≤w+h+1) :
    hi w h (height w b) (j+1) x < lo w (height w b) j x := by
  by_cases ex : x=w+h+1
  · have d := B.down (x-j-2) j (show Cell w h (x-j-2) (j+1) from ⟨hj,by omega⟩)
    have mon := B.row (x-j-2) j (show Cell w h (x-j-2+1) j from ⟨by omega,by omega⟩)
    have ej : x≠j := by omega
    have ej' : x≠j+1 := by omega
    have h1 : x-(j+1)-1 = x-j-2 := by omega
    have h2 : x-j-2+1 = x-j-1 := by omega
    simp only [hi,if_pos ex,lo,if_neg ej,if_neg ej',height,h1,h2] at *
    omega
  · have d := B.down (x-j-1) j (show Cell w h (x-j-1) (j+1) from ⟨hj,by omega⟩)
    have ej : x≠j := by omega
    have h1 : x-(j+1) = x-j-1 := by omega
    simp [hi,lo,height,ex,ej,h1]
    omega

theorem family_height {m w h b} (B : PhysicalMagog m w h b) :
    Family m w h (height w b) := by
  have P := bound_height B
  refine ⟨P, ?_⟩
  intro p q pq x y vp vq
  obtain ⟨pw,px,xn,_,yp⟩ := vp
  obtain ⟨qw,qx,_,yq,yq'⟩ := vq
  have ranks (j : Nat) (jp : p<j) (jq : j≤q) :
      hi w h (height w b) j x < lo w (height w b) p x := by
    induction j with
    | zero => omega
    | succ j ih =>
      have next := ordered_height B j x (by omega) (by omega) xn
      by_cases ep : j=p
      · simpa [ep] using next
      · have aa := ih (by omega) (by omega)
        have bb := lo_le_hi P j x (by omega) (by omega) xn
        omega
  have := ranks q pq (by omega)
  omega

theorem ordered_from_disjoint {m w h H} (F : Family m w h H) (i j : Nat)
    (hc : Cell w h i (j+1)) : H (j+1) i < H j i := by
  induction i with
  | zero =>
    have hj : j+1≤w := hc.1
    have hcell : Cell w h 0 j := ⟨by omega,by unfold Cell at *; omega⟩
    have above := F.1.aboveStart 0 j hcell
    have lx : lo w H j (j+1) = H j 0 := by simp [lo,show j+1-j-1=0 by omega]
    have uy : hi w h H (j+1) (j+1) = H (j+1) 0 := by
      simp [hi,show j+1≠w+h+1 by unfold Cell at *; omega]
    have nend : j+1≤w+h+1 := by omega
    have own := lo_le_hi F.1 j (j+1) (by omega) (by omega) nend
    apply Classical.byContradiction
    intro bad
    apply F.2 j (j+1) (by omega) (j+1) (H j 0)
    · exact ⟨by omega,by omega,nend,by rw [lx]; omega,by omega⟩
    · refine ⟨hj,by omega,nend,?_,by omega⟩
      simp [lo,start] at above ⊢
      omega
  | succ i ih =>
    have hj := hc.1
    have curr : Cell w h i (j+1) := ⟨hj,by unfold Cell at *; omega⟩
    have prevOrder := ih curr
    have upperMono := F.1.monotone i j (show Cell w h (i+1) j from
      ⟨by omega,by unfold Cell at *; omega⟩)
    let x := j+1+(i+1)
    have a : j+1<x := by simp [x]
    have b : x<w+h+1 := by unfold x; unfold Cell at *; omega
    have ul : lo w H j x = H j (i+1) := by
      simp [lo,show x≠j by omega,show x-j-1=i+1 by unfold x; omega]
    have ll : lo w H (j+1) x = H (j+1) i := by
      simp [lo,show x≠j+1 by omega,show x-(j+1)-1=i by unfold x; omega]
    have lu : hi w h H (j+1) x = H (j+1) (i+1) := by
      simp [hi,show x≠w+h+1 by omega,show x-(j+1)=i+1 by unfold x; omega]
    have own := lo_le_hi F.1 j x (by omega) (by omega) (by omega)
    apply Classical.byContradiction
    intro bad
    exact F.2 j (j+1) (by omega) x (H j (i+1))
      ⟨by omega,by omega,by omega,by omega,by omega⟩
      ⟨hj,by omega,by omega,by omega,by omega⟩

theorem physical_entry {m w h H} (F : Family m w h H) : PhysicalMagog m w h (entry w H) := by
  constructor
  · intro i j hc; have a := F.1.aboveStart i j hc
    simp [entry,start] at *; omega
  · intro i j hc; have a := F.1.monotone i j hc; simp [entry]; omega
  · intro i j hc; have a := ordered_from_disjoint F i j hc; simp [entry]; omega
  · intro i hc; have a := F.1.ceiling i 0 hc; simp [entry] at *; omega

/-- Each horizontal edge at the common diagonal ceiling corresponds to precisely
one top-row maximum. The floor entries are precisely the bottom-row minima. -/
theorem wall_steps {m w h b} (B : PhysicalMagog m w h b) (i j : Nat)
    (hc : Cell w h i j) :
    (height w b j i = (j:Int)+i+m+w+1 ↔ j=0 ∧ b j i=(m:Int)+i+1) ∧
    (height w b j i=1 ↔ j=w ∧ b j i=1) := by
  have b1 := B.positive i j hc
  have b2 := magog_upper B i j hc
  have jbound := hc.1
  simp only [height]
  omega

/-- The endpoint column in the LGV sum, numbered downwards from the largest
possible final height. Here the actual n is w+h+1 and k is w+1. -/
def endpoint (m w h : Nat) (H : Grid) (j : Nat) : Int :=
  (m:Int) + (w+h+1 : Nat) + w - H j ((w+h+1)-j-1)

theorem endpoint_range {m w h H} (F : Family m w h H) (j : Nat) (hj : j≤w) :
    0 ≤ endpoint m w h H j ∧ endpoint m w h H j ≤ (m:Int) + (w+h+1 : Nat) + w-1 := by
  let idx := (w+h+1)-j-1
  have hc : Cell w h idx j := ⟨hj,by unfold idx; omega⟩
  have up := F.1.ceiling idx j hc
  have low := F.1.aboveStart idx j hc
  change _ ≤ (m:Int)+(w+h+1:Nat)+w-H j idx ∧ _ ≤ _
  simp [endpoint,idx,start] at *
  omega

theorem endpoint_order {m w h H} (F : Family m w h H) (j : Nat) (hj : j+1≤w) :
    endpoint m w h H j < endpoint m w h H (j+1) := by
  have B := physical_entry F
  have o := ordered_height B j (w+h+1) hj (by omega) (by omega)
  have ej : w+h+1≠j := by omega
  have en : w+h+1≠j+1 := by omega
  simpa [endpoint, hi, lo, ej, en] using o

end GogMagog.MagogPaths
