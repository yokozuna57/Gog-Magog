import GogMagog.PhysicalLGV

namespace GogMagog.PathWeights
open Coordinates MagogPaths PathLayers LayerInverse MagogPathCount StripLGV StripHistories PhysicalLGV
open scoped BigOperators
variable {R : Type*} [CommRing R] {m w h : Nat} {b : Fin (w+1) → Nat}

def mark (P Q : R) (m w : Nat) (x : Nat) (y : Int) :=
  (if y=(x:Int)+m+w+1 then P else 1) * (if y=1 then Q else 1)

noncomputable def stepFactor (F : EndFamily m w h b) (P Q : R) (j : Fin (w+1)) (d : Nat) :=
  let x := schedule F.geometric.1 j d
  let moved := decide (x<schedule F.geometric.1 j (d+1))
  stripWeight m (w+1) (w+h+1) P Q (w+1+d) x moved

theorem product_steps (F : EndFamily m w h b) (P Q : R) :
    pathWeight P Q F = ∏ j, ∏ d : Fin (horizon m w h), stepFactor F P Q j d.val := by
  let p := (toLegal F).val
  have ord := (toLegal F).2.1.ordered
  have last := (toLegal F).2.2
  rw [pathWeight,eval_product _ _ _ _ _ _ last ord, Finset.prod_comm]
  apply Finset.prod_congr rfl
  intro j _
  apply Finset.prod_congr rfl
  intro d _
  rw [move_bit Fin.val _ _ d.val d.isLt]
  change stripWeight m (w+1) (w+h+1) P Q (w+1+d.val) (X p j d.val)
    (decide (X p j d.val < X p j (d.val+1))) = _
  rw [to_legal_position F j d.val (by omega),to_legal_position F j (d.val+1) (by omega)]
  rfl

noncomputable def edgeMoment (F : EndFamily m w h b) (j : Fin (w+1))
    (i : Fin (w+h+1-j.val)) : Fin (horizon m w h) :=
  ⟨(((j.val:Int)+i.val+F.grid j i).toNat)-(w+1),by
    have hc : Cell w h i j:= ⟨by omega,by omega⟩
    have e := rank_of_edge F.geometric.1 j i hc
    unfold horizon; omega⟩

private theorem moment_spec (F : EndFamily m w h b) (j : Fin (w+1))
    (i : Fin (w+h+1-j.val)) :
    let d := (edgeMoment F j i).val
    schedule F.geometric.1 j d=j.val+i.val ∧
    schedule F.geometric.1 j (d+1)=j.val+i.val+1 ∧
    ((w+1+d:Nat):Int)-(j.val+i.val:Nat)=F.grid j i := by
  have hc : Cell w h i j := ⟨by omega,by omega⟩
  have e := rank_of_edge F.geometric.1 j i hc
  let r := ((j.val:Int)+i.val+F.grid j i).toNat
  change w+1≤r ∧ r<lastRank m w h ∧ position F.geometric.1 j r=j.val+i.val ∧
    position F.geometric.1 j (r+1)=j.val+i.val+1 at e
  have pos := F.geometric.1.aboveStart _ _ hc
  simp only [edgeMoment,schedule]
  change position F.geometric.1 j (w+1+(r-(w+1)))=_ ∧
    position F.geometric.1 j (w+1+(r-(w+1)+1))=_ ∧ _=_
  rw [show w+1+(r-(w+1))=r by omega,show w+1+(r-(w+1)+1)=r+1 by omega]
  refine ⟨e.2.2.1,e.2.2.2,?_⟩
  simp only [r,start] at *; omega

private theorem at_edge (F : EndFamily m w h b) (P Q : R) (j : Fin (w+1))
    (i : Fin (w+h+1-j.val)) :
    stepFactor F P Q j (edgeMoment F j i).val=mark P Q m w (j.val+i.val) (F.grid j i) := by
  obtain ⟨x,t,y⟩ := moment_spec F j i
  have hc : Cell w h i j := ⟨by omega,by omega⟩
  have pos := F.geometric.1.aboveStart _ _ hc
  have cap := F.geometric.1.ceiling _ _ hc
  have floor : 1≤F.grid j i := by simp only [start] at pos; omega
  have roof : F.grid j i≤((j.val+i.val:Nat):Int)+m+(w+1:Nat) := by omega
  simp only [stepFactor,x,t,stripWeight,mark,y]
  simp [show ¬w+h+1≤j.val+i.val by omega,show ¬F.grid j i<1 by omega,
    show ¬((j.val+i.val:Nat):Int)+m+(w+1:Nat)<F.grid j i by omega, Nat.cast_add,Nat.cast_one,
    add_assoc]
  rw [if_neg (by omega),if_neg (by omega)]

private theorem outside_edges (F : EndFamily m w h b) (P Q : R) (j : Fin (w+1))
    (d : Fin (horizon m w h)) (notImage : ¬ ∃ i, edgeMoment F j i=d) :
    stepFactor F P Q j d.val=1 := by
  let I := geometric_itinerary F.geometric
  let x := schedule F.geometric.1 j d.val
  let rank := w+1+d.val
  let y : Int := (rank:Int)-x
  have jx : j.val≤x := (position_spec F.geometric.1 j rank).1
  by_cases out : w+h+1≤x
  · have a := I.eastAfter j d.val d.isLt out
    change stripWeight _ _ _ _ _ rank x (decide (x<schedule F.geometric.1 j (d.val+1)))=1
    simp [stripWeight,out,show x<schedule F.geometric.1 j (d.val+1) by omega]
  · have xn : x<w+h+1 := by omega
    let i : Fin (w+h+1-j.val) := ⟨x-j.val,by omega⟩
    have xi : j.val+i.val=x := by dsimp [i]; omega
    have moments := moment_spec F j i
    rw [xi] at moments
    have distinct : (edgeMoment F j i).val≠d.val := by
      intro eq; exact notImage ⟨i,Fin.ext eq⟩
    have notEast : ¬x < schedule F.geometric.1 j (d.val+1) := by
      intro inc
      have step := I.step j d.val d.isLt
      have ne := exit_unique I j (edgeMoment F j i).isLt d.isLt moments.1 moments.2.1
        (rfl : schedule F.geometric.1 j d.val=x) (by omega)
      exact distinct ne
    have vv : vertex w h F.grid j x y :=
      (vertex_iff_position F.geometric.1 j rank x (by unfold rank; omega) (by omega)).mpr rfl
    have hiEdge : y≤F.grid j (x-j.val) := by simpa [hi,show x≠w+h+1 by omega] using vv.2.2.2.2
    have y1 : 1≤y := by
      have a := vv.2.2.2.1
      by_cases ex : x=j.val
      · simp [lo,ex,start] at a; omega
      · have lb := F.geometric.1.aboveStart (x-j.val-1) j
          (show Cell w h (x-j.val-1) j.val from ⟨by omega,by omega⟩)
        simp [lo,ex,start] at lb a; omega
    have yUpper := F.geometric.1.ceiling (x-j.val) j (show Cell w h (x-j.val) j.val from ⟨by omega,by omega⟩)
    have strict : y < (x:Int)+m+(w+1:Nat) := by
      by_contra! high
      have ymax : y=F.grid j i := by dsimp [i]; omega
      have eqR : (rank:Int)=departure w h F.grid j x := by
        simp only [departure,show min x (w+h)=x by omega]
        change (rank:Int)-x=F.grid j (x-j.val) at ymax; omega
      have turn := advance F.geometric.1 j rank
      change position F.geometric.1 j (rank+1)=if ((rank:Int)=departure w h F.grid j x) then x+1 else x at turn
      rw [if_pos eqR] at turn
      exact notEast (show x<position F.geometric.1 j (rank+1) by omega)
    change stripWeight _ _ _ _ _ rank x (decide (x<schedule F.geometric.1 j (d.val+1)))=1
    simp only [stripWeight,if_neg out,show decide (x<schedule F.geometric.1 j (d.val+1))=false by simp [notEast]]
    change (if y<1 ∨ (x:Int)+m+(w+1:Nat)<y then 0 else if y<(x:Int)+m+(w+1:Nat) then 1 else 0)=1
    rw [if_neg (by omega),if_pos strict]

theorem product_edges (F : EndFamily m w h b) (P Q : R) :
    pathWeight P Q F = ∏ j : Fin (w+1), ∏ i : Fin (w+h+1-j.val),
      mark P Q m w (j.val+i.val) (F.grid j i) := by
  classical
  rw [product_steps]
  apply Finset.prod_congr rfl
  intro j _
  let d := edgeMoment F j
  have inj : Function.Injective d := by
    intro i q iq
    have i0 := (moment_spec F j i).1
    have q0 := (moment_spec F j q).1
    change d i=d q at iq
    change schedule F.geometric.1 j (d i).val=_ at i0
    change schedule F.geometric.1 j (d q).val=_ at q0
    rw [iq,q0] at i0
    exact Fin.ext (by omega)
  calc
    _ = ∏ q ∈ Finset.univ.image d, stepFactor F P Q j q.val := by
      symm
      apply Finset.prod_subset (Finset.subset_univ _)
      intro q _ hq
      exact outside_edges F P Q j q (by simpa [d] using hq)
    _ = _ := by
      rw [Finset.prod_image (fun _ _ _ _ eq => inj eq)]
      exact Finset.prod_congr rfl (fun i _ => at_edge F P Q j i)

private theorem marker_count (z : R) (n : Nat) (test : Nat → Bool) :
    (∏ i : Fin n, if test i.val then z else 1) = z ^ (List.range n).countP test := by
  rw [Fin.prod_univ_eq_prod_range (fun i => if test i then z else 1)]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ,ih,List.range_succ,List.countP_append,pow_add]
    cases eq : test n <;> simp [eq]

/-- The LGV edge weight is exactly the monomial in the original two boundary
statistics, including width one where both contacts may occur on one path. -/
theorem monomial (F : EndFamily m w h b) (P Q : R) :
    pathWeight P Q F = P^(roofContacts m w h F.grid) * Q^(floorContacts w h F.grid) := by
  classical
  rw [product_edges]
  let A (j : Fin (w+1)) := ∏ i : Fin (w+h+1-j.val),
    if F.grid j i=((j.val+i.val:Nat):Int)+m+w+1 then P else 1
  let B (j : Fin (w+1)) := ∏ i : Fin (w+h+1-j.val), if F.grid j i=1 then Q else 1
  have sep (j : Fin (w+1)) : (∏ i : Fin (w+h+1-j.val),
      mark P Q m w (j.val+i.val) (F.grid j i)) = A j * B j := by
    exact Finset.prod_mul_distrib
  simp_rw [sep]
  rw [Finset.prod_mul_distrib]
  have zeroA (j : Fin (w+1)) (hj : j≠0) : A j=1 := by
    apply Finset.prod_eq_one
    intro i _
    have hj0 : j.val≠0 := fun e => hj (Fin.ext e)
    have hc : Cell w h i j := ⟨by omega,by omega⟩
    have eq := (wall_steps (physical_entry F.geometric) i j hc).1
    simp only [height_entry] at eq
    have neq : F.grid j i ≠ ((j.val+i.val:Nat):Int)+m+w+1 := by
      intro hit; exact hj0 (eq.mp (by simpa using hit)).1
    exact if_neg neq
  have zeroB (j : Fin (w+1)) (hj : j≠Fin.last w) : B j=1 := by
    apply Finset.prod_eq_one
    intro i _
    have hjw : j.val ≠ w := fun e => hj (Fin.ext e)
    have hc : Cell w h i j := ⟨by omega,by omega⟩
    have eq := (wall_steps (physical_entry F.geometric) i j hc).2
    simp only [height_entry] at eq
    simp [show F.grid j i≠1 from fun hit => hjw (eq.mp hit).1]
  rw [Finset.prod_eq_single (0 : Fin (w+1)) (fun i _ h => zeroA i h) (by simp),
    Finset.prod_eq_single (Fin.last w) (fun i _ h => zeroB i h) (by simp)]
  have hA := marker_count P (w+h+1) (fun i => decide (F.grid 0 i=(i:Int)+m+w+1))
  have hB := marker_count Q (w+h+1-w) (fun i => decide (F.grid w i=1))
  simp only [decide_eq_true_eq] at hA hB
  simpa only [A,B,Fin.val_zero,Fin.val_last,Nat.sub_zero,Nat.zero_add,Nat.cast_ofNat,
    roofContacts,floorContacts,show w+h+1-w=h+1 by omega] using congrArg₂ (· * ·) hA hB

/-- Original double marking on the fixed-endpoint geometric LGV determinant. -/
theorem fixed_endpoint (m w h : Nat) (P Q : R) (b : Fin (w+1)→Nat)
    (ord : StrictMono b) (out : ∀ j, w+h+1≤b j) :
    (Matrix.of (fun (i j : Fin (w+1)) => one (stripWeight m (w+1) (w+h+1) P Q)
        (w+1) (horizon m w h) i.val (b j))).det =
      ∑ F : EndFamily m w h b, P^roofContacts m w h F.grid * Q^floorContacts w h F.grid := by
  rw [fixed_endpoint_physical _ _ _ P Q b ord out]
  exact Finset.sum_congr rfl (fun F _ => monomial F P Q)

end GogMagog.PathWeights
