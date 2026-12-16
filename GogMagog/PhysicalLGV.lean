import GogMagog.StripHistories
import GogMagog.MagogPathCount

namespace GogMagog.PhysicalLGV
open Coordinates MagogPaths PathLayers LayerInverse MagogPathCount StripLGV StripHistories
open scoped BigOperators Matrix
variable {R : Type*} [CommRing R]

private theorem same_schedule {m w h H K} (P : PathBounds m w h H)
    (P' : PathBounds m w h K) (e : agree w h H K) (j : Fin (w+1)) (d : Nat) :
    schedule P j d = schedule P' j d := by
  have dep (x : Nat) (jx : j.val≤x) :
      departure w h H j x = departure w h K j x := by
    unfold departure
    have hc : Cell w h (min x (w+h) - j.val) j.val := ⟨by omega,by omega⟩
    rw [e _ _ hc]
  have A := position_spec P j (w+1+d)
  have B := position_spec P' j (w+1+d)
  let x := position P j (w+1+d)
  let y := position P' j (w+1+d)
  change Trace w h H j (w+1+d) x at A
  change Trace w h K j (w+1+d) y at B
  have C : Trace w h K j (w+1+d) x := by
    obtain ⟨jx,ax,px⟩ := A
    refine ⟨jx,(dep _ jx) ▸ ax,?_⟩
    rcases px with eq|below
    · exact Or.inl eq
    · by_cases eq : x=j.val
      · exact Or.inl eq
      · exact Or.inr ((dep _ (by omega : j.val≤x-1)) ▸ below)
  exact trace_unique P' (by omega) C B

structure EndFamily (m w h : Nat) (b : Fin (w+1) → Nat) where
  grid : Grid
  geometric : Family m w h grid
  canon : canonical m w h grid
  ending : ∀ j, schedule geometric.1 j (horizon m w h)=b j

abbrev Legal (m w h : Nat) (b : Fin (w+1)→Nat) :=
  {p : Hist (w+1) (horizon m w h) //
    Itinerary m w h (horizon m w h) (X p) ∧ (fun j => X p j (horizon m w h))=b}

/-- Select the unique representative of each actual geometric family. -/
private noncomputable def canonicalGrid {m w h : Nat} {H : Grid} (F : Family m w h H) :=
  Classical.choose (canonical_representative F)

private theorem cg {m w h : Nat} {H : Grid} (F : Family m w h H) :
    Family m w h (canonicalGrid F) ∧ canonical m w h (canonicalGrid F) ∧
      agree w h H (canonicalGrid F) ∧
      ∀ J, canonical m w h J → agree w h H J → J=canonicalGrid F :=
  Classical.choose_spec (canonical_representative F)

noncomputable def fromLegal {m w h : Nat} {b : Fin (w+1)→Nat} (p : Legal m w h b) :
    EndFamily m w h b := by
  let I := p.2.1
  let F := recovered_family I
  exact ⟨canonicalGrid F,(cg F).1,(cg F).2.1,fun j => by
    have e := same_schedule F.1 (cg F).1.1 (cg F).2.2.1 j (horizon m w h)
    have y := recovered_position I j (horizon m w h) le_rfl
    exact e.symm.trans (y.trans (congrFun p.2.2 j))⟩

noncomputable def toLegal {m w h : Nat} {b : Fin (w+1)→Nat} (F : EndFamily m w h b) :
    Legal m w h b := by
  let I := geometric_itinerary F.geometric
  let Xs := schedule F.geometric.1
  let T := horizon m w h
  let p := write (fun d j => Xs j d) 0 T
  have state (j) (d : Nat) (hd : d≤T) : X p j d=Xs j d := by
    have e := read_write T I.step d hd
    have ini : (fun j => Xs j 0)=Fin.val := funext I.start
    rw [ini] at e
    exact congrFun e j
  refine ⟨p,?_,funext (fun j => (state j T le_rfl).trans (F.ending j))⟩
  constructor
  · intro j; exact (state _ _ (by omega)).trans (I.start j)
  · intro j d hd; rw [state _ _ (by omega),state _ _ (by omega)]; exact I.step _ _ hd
  · intro j; rw [state _ _ (by omega)]; exact I.finish _
  · intro j d hd; rw [state _ _ (by omega),state _ _ (by omega)]; exact I.eastAfter _ _ hd
  · intro j d hd; rw [state _ _ (by omega),state _ _ (by omega)]; exact I.ceiling _ _ hd
  · intro d hd i j ij
    dsimp only
    rw [state _ _ hd,state _ _ hd]
    exact I.ordered _ hd ij

private theorem to_legal_hist {m w h b} (F : EndFamily m w h b) :
    (toLegal F).val = write (fun d j => schedule F.geometric.1 j d) 0 (horizon m w h) := rfl
theorem to_legal_position {m w h b} (F : EndFamily m w h b) (j : Fin (w+1)) (d : Nat)
    (hd : d≤horizon m w h) : X (toLegal F).val j d = schedule F.geometric.1 j d := by
  let I := geometric_itinerary F.geometric
  have e := read_write _ I.step d hd
  have ini : (fun j => schedule F.geometric.1 j 0)=Fin.val := funext I.start
  rw [ini] at e
  exact congrFun e j

private theorem write_congr {k : Nat} (A B : Nat → Fin k → Nat) (t n : Nat)
    (q : ∀ d, d≤n → A (t+d)=B (t+d)) : write A t n=write B t n := by
  induction n generalizing t with
  | zero => rfl
  | succ n ih =>
    have eq0 : A t=B t := by simpa using q 0 (by omega)
    have eq1 := q 1 (by omega)
    change (_,_) = (_,_)
    apply Prod.ext
    · simp [eq0,eq1]
    · apply ih (t+1)
      intro d hd
      simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using q (d+1) (by omega)

private theorem to_from {m w h b} (p : Legal m w h b) : toLegal (fromLegal p)=p := by
  apply Subtype.ext
  rw [to_legal_hist,← write_read Fin.val (horizon m w h) p.val]
  apply write_congr
  intro d hd
  funext j
  simp only [Nat.zero_add]
  let F := recovered_family p.2.1
  have e := same_schedule F.1 (cg F).1.1 (cg F).2.2.1 j d
  exact e.symm.trans (recovered_position p.2.1 j d hd)

private theorem to_injective {m w h b} : Function.Injective (@toLegal m w h b) := by
  intro A B eq
  have state (j) (d : Nat) (hd : d≤horizon m w h) :
      schedule A.geometric.1 j d = schedule B.geometric.1 j d := by
    rw [← to_legal_position A _ _ hd,← to_legal_position B _ _ hd,eq]
  have agreeAB : agree w h A.grid B.grid := by
    intro i j hc
    let I := geometric_itinerary A.geometric
    let J := geometric_itinerary B.geometric
    let f : Fin (w+1) := ⟨j,by have := hc.1; omega⟩
    have jj : f.val≤j+i := by change j≤j+i; omega
    have ix : j+i < w+h+1 := by unfold Cell at hc; omega
    obtain ⟨ta,aa,ab⟩ := exit_spec I f (j+i) jj ix
    obtain ⟨tb,ba,bb⟩ := exit_spec J f (j+i) jj ix
    rw [state f _ (by omega)] at aa ab
    have exits := exit_unique J f ta tb aa ab ba bb
    rw [← edges_roundtrip A.geometric _ _ hc,← edges_roundtrip B.geometric _ _ hc]
    change recover I f i=recover J f i
    simp only [recover, f.isLt,dif_pos,exits]
    change ((w+1+exitTime I f (j+i):Nat):Int)-(j+i:Nat) = ((w+1+exitTime J f (j+i):Nat):Int)-(j+i:Nat)
    rw [exits]
  obtain ⟨K,_,_,_,uniq⟩ := canonical_representative A.geometric
  have g := (uniq _ A.canon (fun _ _ _ => rfl)).trans (uniq _ B.canon agreeAB).symm
  cases A; cases B; congr

noncomputable def equivalence (m w h : Nat) (b : Fin (w+1)→Nat) : Legal m w h b ≃ EndFamily m w h b where
  toFun := fromLegal
  invFun := toLegal
  left_inv := to_from
  right_inv f := to_injective (to_from (toLegal f))

noncomputable instance (m w h : Nat) (b : Fin (w+1) → Nat) : Fintype (EndFamily m w h b) := by
  classical exact Fintype.ofEquiv (Legal m w h b) (equivalence m w h b)

/-- The routed edge weight of an actual geometric family. -/
noncomputable def pathWeight {m w h b} (P Q : R) (F : EndFamily m w h b) :=
  evalHist (stripWeight m (w+1) (w+h+1) P Q) (w+1) Fin.val b (horizon m w h) (toLegal F).val

/-- Fixed-endpoint LGV in the physical strip. The sum ranges over the canonical
geometric families, the very same type of grids that appears in the counting
enumerator; distinct families agree on no full set of physical edges. -/
theorem fixed_endpoint_physical (m w h : Nat) (P Q : R) (b : Fin (w+1)→Nat)
    (ord : StrictMono b) (out : ∀ j, w+h+1≤b j) :
    (Matrix.of (fun (i j : Fin (w+1)) => one (stripWeight m (w+1) (w+h+1) P Q)
        (w+1) (horizon m w h) i.val (b j))).det =
      ∑ F : EndFamily m w h b, pathWeight P Q F := by
  classical
  let W := stripWeight m (w+1) (w+h+1) P Q
  let T := horizon m w h
  let valid (p : Hist (w+1) T) := Itinerary m w h T (X p) ∧ (fun j => X p j T)=b
  let value := evalHist W (w+1) Fin.val b T
  rw [fixed_endpoint_strip _ _ _ _ P Q b ord,many_sum]
  change (∑ p, value p) = _
  have gone : (∑ p : {p // ¬valid p}, value p.val)=0 := by
    apply Finset.sum_eq_zero
    intro p _
    by_contra nz
    exact p.2 (strip_support P Q b out p.val nz)
  calc
    _ = ∑ p : Legal m w h b, value p.val := by
      have e := Fintype.sum_subtype_add_sum_subtype valid value
      rw [gone,add_zero] at e; exact e.symm
    _ = _ := Fintype.sum_equiv (equivalence m w h b) _ _ (fun p => by
      change value p.val = value (toLegal (fromLegal p)).val
      rw [to_from])

end GogMagog.PhysicalLGV
