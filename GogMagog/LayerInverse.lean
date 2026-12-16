import GogMagog.PathLayers

namespace GogMagog.LayerInverse
open Coordinates MagogPaths PathLayers

/-- x-coordinates of one ordered tuple on successive diagonals, indexed
relative to the common start rank w+1. Outside the finite horizon the
coordinate functions are irrelevant. -/
structure Itinerary (m w h T : Nat) (X : Fin (w+1) → Nat → Nat) : Prop where
  start : ∀ j, X j 0 = j.val
  step : ∀ j d, d<T → X j d ≤ X j (d+1) ∧ X j (d+1) ≤ X j d+1
  finish : ∀ j, w+h+1 ≤ X j T
  eastAfter : ∀ j d, d<T → w+h+1 ≤ X j d → X j (d+1)=X j d+1
  ceiling : ∀ j d, d<T → X j d<w+h+1 → X j (d+1)=X j d+1 →
    ((w+1+d : Nat):Int) - X j d ≤ (X j d:Int)+m+w+1
  ordered : ∀ d, d≤T → StrictMono (fun j => X j d)

private theorem coords {m w h T X} (I : Itinerary m w h T X) (j : Fin (w+1))
    (a b : Nat) (ab : a≤b) (bt : b≤T) :
    X j a ≤ X j b ∧ X j b ≤ X j a+(b-a) := by
  induction b with
  | zero => have e : a=0 := by omega
            rw [e]; simp
  | succ b ih =>
    by_cases e : a=b+1
    · rw [e]; simp
    · have q := ih (by omega) (by omega)
      have st := I.step j b (by omega)
      omega

private theorem exit_exists {m w h T X} (I : Itinerary m w h T X) (j : Fin (w+1))
    (x : Nat) (jx : j.val≤x) (xn : x < w+h+1) :
    ∃ d, d<T ∧ X j d=x ∧ X j (d+1)=x+1 := by
  classical
  let test := fun d => d≤T ∧ x < X j d
  have fin := I.finish j
  have e : ∃ d, test d := ⟨T,le_rfl,by omega⟩
  let t := Nat.find e
  obtain ⟨tt,got⟩ : t≤T ∧ x<X j t := Nat.find_spec e
  have tpos : 0<t := by
    by_contra! z; have eq : t=0 := by omega
    rw [eq,I.start] at got; omega
  have before := Nat.find_min e (show t-1<t by omega)
  dsimp only [test] at before
  have st := I.step j (t-1) (by omega)
  have back : t-1+1=t := by omega
  rw [back] at st
  exact ⟨t-1,by omega,by omega,by rw [back]; omega⟩

theorem exit_unique {m w h T X} (I : Itinerary m w h T X) (j : Fin (w+1))
    {x a b : Nat} (at' : a<T) (bt' : b<T) (a0 : X j a=x)
    (a1 : X j (a+1)=x+1) (b0 : X j b=x) (b1 : X j (b+1)=x+1) : a=b := by
  by_cases a<b
  · have := coords I j (a+1) b (by omega) (by omega); omega
  · by_cases b<a
    · have := coords I j (b+1) a (by omega) (by omega); omega
    · omega

noncomputable def exitTime {m w h T X} (I : Itinerary m w h T X) (j : Fin (w+1))
    (x : Nat) : Nat := if ok : j.val≤x ∧ x<w+h+1
      then Classical.choose (exit_exists I j x ok.1 ok.2) else 0

theorem exit_spec {m w h T X} (I : Itinerary m w h T X) (j : Fin (w+1))
    (x : Nat) (jx : j.val≤x) (xn : x<w+h+1) :
    let d := exitTime I j x
    d<T ∧ X j d=x ∧ X j (d+1)=x+1 := by
  simp only [exitTime,dif_pos (And.intro jx xn)]
  exact Classical.choose_spec (exit_exists I j x jx xn)

noncomputable def recover {m w h T X} (I : Itinerary m w h T X) : Grid := fun j i =>
  if hj : j<w+1 then ((w+1+exitTime I ⟨j,hj⟩ (j+i) : Nat):Int)-(j+i : Nat) else 0

private theorem recovered {m w h T X} (I : Itinerary m w h T X) (j : Fin (w+1)) (i : Nat) :
    recover I j i = ((w+1+exitTime I j (j+i) : Nat):Int)-(j+i : Nat) := by
  simp [recover,j.isLt]

theorem pathBounds {m w h T X} (I : Itinerary m w h T X) : PathBounds m w h (recover I) := by
  constructor
  · intro i j hc
    let f : Fin (w+1) := ⟨j,by have := hc.1; omega⟩
    have e := exit_spec I f (j+i) (by change j≤_; omega) (by unfold Cell at *; omega)
    have c := coords I f 0 (exitTime I f (j+i)) (by omega) (by omega)
    rw [I.start] at c
    change start w j ≤ recover I f i
    rw [recovered]
    change (w:Int)+1-j ≤ ((w+1+exitTime I f (j+i):Nat):Int)-(j+i:Nat)
    change j ≤ X f (exitTime I f (j+i)) ∧ X f (exitTime I f (j+i)) ≤ j+(exitTime I f (j+i)-0) at c
    omega
  · intro i j hc
    let f : Fin (w+1) := ⟨j,by have := hc.1; omega⟩
    have a := exit_spec I f (j+i) (by change j≤_; omega) (by unfold Cell at *; omega)
    have b := exit_spec I f (j+i+1) (by change j≤_; omega) (by unfold Cell at *; omega)
    have less : exitTime I f (j+i)<exitTime I f (j+i+1) := by
      by_cases bad : exitTime I f (j+i+1)≤exitTime I f (j+i)
      · have := coords I f _ _ bad (by omega); omega
      · omega
    change recover I f i ≤ recover I f (i+1)
    rw [recovered,recovered]
    change ((w+1+exitTime I f (j+i) : Nat):Int)-(j+i : Nat) ≤
      ((w+1+exitTime I f (j+(i+1)) : Nat):Int)-(j+(i+1) : Nat)
    rw [← Nat.add_assoc]
    omega
  · intro i j hc
    let f : Fin (w+1) := ⟨j,by have := hc.1; omega⟩
    have xn : j+i<w+h+1 := by unfold Cell at hc; omega
    obtain ⟨et, ex, ex'⟩ := exit_spec I f (j+i) (by change j≤_; omega) xn
    have ceil := I.ceiling f _ et (by omega) (by omega)
    change recover I f i ≤ _
    rw [recovered]
    change ((w+1+exitTime I f (j+i):Nat):Int)-(j+i:Nat) ≤ _
    omega
private theorem depart_recover {m w h T X} (I : Itinerary m w h T X) (j : Fin (w+1))
    (x : Nat) (jx : j.val≤x) (xn : x<w+h+1) :
    departure w h (recover I) j x = (w+1+exitTime I j x:Nat) := by
  rw [departure,show min x (w+h)=x by omega,recovered,
    show j.val+(x-j.val)=x by omega]
  omega

theorem beyond_east {m w h H} (P : PathBounds m w h H) (j : Fin (w+1)) (r : Nat)
    (ex : w+h+1≤position P j r) : position P j (r+1)=position P j r+1 := by
  let x := position P j r
  have nx : w+h+1≤x := ex
  have s := position_spec P j r
  change Trace w h H j r x at s
  obtain ⟨_,a,b⟩ := s
  have xj : x≠j.val := by omega
  have ee : (r:Int)=departure w h H j x := by
    simp only [departure,show min x (w+h)=w+h by omega,
      show min (x-1) (w+h)=w+h by omega] at *
    omega
  rw [advance,if_pos ee]

/-- For every admissible schedule and every diagonal within its horizon, the
geometric family reconstructed from its east-exit times gives the same x. -/
theorem recovered_position {m w h T X} (I : Itinerary m w h T X)
    (j : Fin (w+1)) (d : Nat) (ht : d≤T) :
    position (pathBounds I) j (w+1+d)=X j d := by
  induction d with
  | zero => simp [initial,I.start]
  | succ d ih =>
    have step := I.step j d (by omega)
    have start := coords I j 0 d (by omega) (by omega)
    rw [I.start] at start
    have cur := ih (by omega)
    by_cases inside : X j d<w+h+1
    · have eq := depart_recover I j _ start.1 inside
      have xe := exit_spec I j (X j d) start.1 inside
      change position (pathBounds I) j ((w+1+d)+1) = X j (d+1)
      rw [advance,cur,eq]
      split
      · rename_i yes
        have de : d=exitTime I j (X j d) := by omega
        rw [← de] at xe
        omega
      · rename_i no
        by_cases moved : X j (d+1)=X j d+1
        · have de := exit_unique I j (by omega : d<T) xe.1 rfl moved xe.2.1 xe.2.2
          omega
        · omega
    · have after := I.eastAfter j d (by omega) (by omega)
      exact (beyond_east (pathBounds I) j (w+1+d) (by omega)).trans (by omega)

private theorem all_after {m w h T X} (I : Itinerary m w h T X)
    (j : Fin (w+1)) (e : Nat) :
    position (pathBounds I) j (w+1+T+e)=X j T+e := by
  induction e with
  | zero => simpa using recovered_position I j T le_rfl
  | succ e ih =>
    have nx := I.finish j
    exact (beyond_east (pathBounds I) j (w+1+T+e) (by omega)).trans (by omega)

/-- A strict schedule from the strip determinant reconstructs a vertex-disjoint
family of the original paths. -/
theorem recovered_family {m w h T X} (I : Itinerary m w h T X) :
    Family m w h (recover I) := by
  refine ⟨pathBounds I,(disjoint_iff_layers (pathBounds I)).mpr ?_⟩
  intro d
  by_cases ht : d≤T
  · simpa only [recovered_position I _ d ht] using I.ordered d ht
  · have e : w+1+d=w+1+T+(d-T) := by omega
    rw [e]
    intro i j ij
    simp only [all_after]
    exact Nat.add_lt_add_right (I.ordered T le_rfl ij) _

def horizon (m w h : Nat) := lastRank m w h - (w+1)

noncomputable def schedule {m w h H} (P : PathBounds m w h H) (j : Fin (w+1)) (d : Nat) :=
  position P j (w+1+d)

theorem geometric_itinerary {m w h H} (F : Family m w h H) :
    Itinerary m w h (horizon m w h) (schedule F.1) := by
  constructor
  · intro j; simp [schedule,initial]
  · intro j d _
    simp only [schedule,← Nat.add_assoc,advance F.1 j (w+1+d)]
    split <;> omega
  · intro j
    have e : w+1+horizon m w h = lastRank m w h := by unfold horizon lastRank; omega
    have dest := final_position F j
    have rng := endpoint_range F j.val (by omega)
    simp only [schedule,e]
    omega
  · intro j d _ nx
    exact beyond_east F.1 j (w+1+d) nx
  · intro j d dt inside east
    let x := schedule F.1 j d
    have e := advance F.1 j (w+1+d)
    change position F.1 j ((w+1+d)+1) = x+1 at east
    change _ = (if ((w+1+d:Nat):Int)=departure w h H j x then x+1 else x) at e
    have how : ((w+1+d:Nat):Int)=departure w h H j x := by
      by_cases bad : ((w+1+d:Nat):Int)=departure w h H j x
      · exact bad
      · rw [if_neg bad,east] at e; omega
    have jx : j.val≤x := (position_spec F.1 j _).1
    change x<w+h+1 at inside
    have hc : Cell w h (x-j.val) j.val := ⟨by omega,by omega⟩
    have c := F.1.ceiling _ _ hc
    simp only [departure,show min x (w+h)=x by omega] at how
    change ((w+1+d:Nat):Int)-x ≤ (x:Int)+m+w+1
    omega
  · intro d _; exact strict_positions F d

/-- The reverse construction of coordinates recovers every active horizontal
edge height, not just its endpoint. Together with `recovered_position` this
is the inverse on the two actual finite geometries. -/
theorem edges_roundtrip {m w h H} (F : Family m w h H) (i j : Nat)
    (hc : Cell w h i j) : recover (geometric_itinerary F) j i = H j i := by
  let f : Fin (w+1) := ⟨j,by have := hc.1; omega⟩
  let r := ((j:Int)+i+H j i).toNat
  have e := rank_of_edge F.1 f i hc
  change w+1≤r ∧ r<lastRank m w h ∧ position F.1 f r=j+i ∧
    position F.1 f (r+1)=j+i+1 at e
  let d := r-(w+1)
  have rd : w+1+d = r := by unfold d; omega
  have rd' : w+1+(d+1)=r+1 := by omega
  have I := geometric_itinerary F
  have ex := exit_spec I f (j+i) (by change j≤_; omega) (by unfold Cell at *; omega)
  have t : d<horizon m w h := by unfold horizon; omega
  have a : schedule F.1 f d=j+i := by simpa only [schedule,rd] using e.2.2.1
  have b : schedule F.1 f (d+1)=j+i+1 := by simpa only [schedule,rd'] using e.2.2.2
  have exid := exit_unique I f t ex.1 a b ex.2.1 ex.2.2
  change recover I f i=H j i
  rw [recovered]
  change ((w+1+exitTime I f (j+i):Nat):Int)-(j+i:Nat)=H j i
  rw [← exid,rd]
  have pos := F.1.aboveStart i j hc
  simp only [r,start] at *
  omega

end GogMagog.LayerInverse
