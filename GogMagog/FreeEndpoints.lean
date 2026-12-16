import GogMagog.PathWeights

/-! The free-endpoint weighted LGV formula for the actual enumerator, for every
shape and all ceiling/floor weights, prior to any constant-term evaluation. -/
namespace GogMagog.FreeEndpoints
open Coordinates MagogPaths PathLayers LayerInverse MagogPathCount StripLGV PhysicalLGV PathWeights
open scoped BigOperators Matrix

abbrev Labels (m w h : Nat) :=
  {d : Fin (w+1) → Fin (m+(w+h+1)+w) // StrictMono d}

def dest {m w h : Nat} (d : Labels m w h) (j : Fin (w+1)) := w+h+1+(d.val j).val

private theorem dest_order {m w h : Nat} (d : Labels m w h) : StrictMono (dest d) := by
  intro i j ij
  exact Nat.add_lt_add_left (d.2 ij) _

private noncomputable def label {m w h H} (F : Family m w h H) : Labels m w h := by
  let d (j : Fin (w+1)) : Fin (m+(w+h+1)+w) :=
    ⟨(endpoint m w h H j.val).toNat,by have := endpoint_range F j.val (by omega); omega⟩
  refine ⟨d,Fin.strictMono_iff_lt_succ.mpr ?_⟩
  intro i
  have eq := endpoint_order F i.val (by omega)
  have ra := endpoint_range F i.val (by omega)
  change (endpoint m w h H i.val).toNat < (endpoint m w h H (i.val+1)).toNat
  omega

private theorem label_valid {m w h H} (F : Family m w h H) (j : Fin (w+1)) :
    schedule F.1 j (horizon m w h)=dest (label F) j := by
  have endp := final_position F j
  have lo := (endpoint_range F j.val (by omega)).1
  change position F.1 j (w+1+horizon m w h) = w+h+1+(endpoint m w h H j.val).toNat
  rw [show w+1+horizon m w h=lastRank m w h by unfold horizon lastRank; omega]
  omega

abbrev Group (m w h : Nat) := Σ d : Labels m w h, EndFamily m w h (dest d)
abbrev Stats (w h : Nat) := Fin (w+h+2) × Fin (h+2)
abbrev WithStats (m w h : Nat) (v : Stats w h) :=
  {H : Grid // H ∈ families m w h v.1.val v.2.val}
abbrev GroupedStats (m w h : Nat) := Σ v : Stats w h, WithStats m w h v

noncomputable instance instWithStats (m w h : Nat) (v : Stats w h) : Fintype (WithStats m w h v) := by
  classical
  exact Fintype.ofFinset (families m w h v.1 v.2).toFinset (fun _ => List.mem_toFinset)

private theorem cardinal (m w h : Nat) (v : Stats w h) :
    Fintype.card (WithStats m w h v) = count .magog m w h v.1 v.2 := by
  classical
  rw [count_eq_pathFamilies]
  let e : WithStats m w h v ≃ {x // x ∈ (families m w h v.1 v.2).toFinset} :=
    ⟨fun x => ⟨x.val,List.mem_toFinset.mpr x.2⟩, fun x => ⟨x.val,List.mem_toFinset.mp x.2⟩,
     fun _ => rfl,fun _ => rfl⟩
  rw [Fintype.card_congr e,Fintype.card_coe]
  exact List.toFinset_card_of_nodup (nodup_families ..)

private noncomputable def group {m w h : Nat} (p : GroupedStats m w h) : Group m w h := by
  let H := p.2.val
  have valid := (mem_families_iff_contacts ..).mp p.2.2
  let F := valid.1
  exact ⟨label F, H, F, valid.2.1, label_valid F⟩

private noncomputable def ungroup {m w h : Nat} (p : Group m w h) : GroupedStats m w h := by
  let H := p.2.grid
  let v : Stats w h := (⟨roofContacts m w h H,by
    have a := @List.countP_le_length Nat (fun i => decide (H 0 i=(i:Int)+m+w+1)) (List.range (w+h+1))
    simpa [roofContacts] using Nat.lt_succ_of_le a⟩,⟨floorContacts w h H,by
    have a := @List.countP_le_length Nat (fun i => decide (H w i=1)) (List.range (h+1))
    simpa [floorContacts] using Nat.lt_succ_of_le a⟩)
  exact ⟨v,H,(mem_families_iff_contacts ..).mpr ⟨p.2.geometric,p.2.canon,rfl,rfl⟩⟩

private theorem stats_ext {m w h} {p q : GroupedStats m w h} (e : p.2.val=q.2.val) : p=q := by
  rcases p with ⟨⟨s,t⟩,⟨X,A⟩⟩
  rcases q with ⟨⟨u,v⟩,⟨Y,B⟩⟩
  change X=Y at e; subst Y
  have left := (mem_families_iff_contacts ..).mp A
  have right := (mem_families_iff_contacts ..).mp B
  have e1 : s=u := Fin.ext (left.2.2.1.symm.trans right.2.2.1)
  have e2 : t=v := Fin.ext (left.2.2.2.symm.trans right.2.2.2)
  subst u; subst v; rfl

private theorem endpoints_ext {m w h} {p q : Group m w h} (e : p.2.grid=q.2.grid) : p=q := by
  rcases p with ⟨d,⟨X,F,C,E⟩⟩
  rcases q with ⟨f,⟨Y,G,D,U⟩⟩
  change X=Y at e; subst Y
  have same : d=f := by
    apply Subtype.ext; funext j; apply Fin.ext
    have z : dest d j=dest f j := (E j).symm.trans (U j)
    unfold dest at z; omega
  subst f; rfl

private noncomputable def regroup (m w h : Nat) : GroupedStats m w h ≃ Group m w h where
  toFun := group
  invFun := ungroup
  left_inv _ := stats_ext rfl
  right_inv _ := endpoints_ext rfl

/-- The marked sum over all physical Magog arrays equals the sum of all ordered
endpoint minors in the strip. Here d is zero-based, exactly the index obtained
by measuring the final height downwards from its ceiling. -/
theorem free_endpoint_determinant {R : Type*} [CommRing R] (m w h : Nat) (P Q : R) :
    (∑ s : Fin (w+h+2), ∑ t : Fin (h+2),
      (count .magog m w h s.val t.val : R) * (P^s.val * Q^t.val)) =
    ∑ d : Labels m w h,
      (Matrix.of (fun (i j : Fin (w+1)) => one (stripWeight m (w+1) (w+h+1) P Q)
        (w+1) (horizon m w h) i.val (dest d j))).det := by
  classical
  let weight (p : GroupedStats m w h) : R := P^p.1.1.val * Q^p.1.2.val
  let geom (p : Group m w h) : R :=
    P^(roofContacts m w h p.2.grid) * Q^(floorContacts w h p.2.grid)
  calc
    _ = ∑ p : GroupedStats m w h, weight p := by
      rw [Fintype.sum_sigma, Fintype.sum_prod_type]
      apply Finset.sum_congr rfl; intro s _
      apply Finset.sum_congr rfl; intro t _
      simp only [weight,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,cardinal]
    _ = ∑ p : Group m w h, geom p := by
      apply Fintype.sum_equiv (regroup m w h)
      intro p
      obtain ⟨_,_,l,r⟩ := (mem_families_iff_contacts ..).mp p.2.2
      change P^p.1.1.val * Q^p.1.2.val = P^(roofContacts m w h p.2.val)*Q^(floorContacts w h p.2.val)
      rw [l,r]
    _ = _ := by
      rw [Fintype.sum_sigma]
      exact Finset.sum_congr rfl (fun d _ => (fixed_endpoint _ _ _ P Q (dest d) (dest_order d)
        (fun j => by unfold dest; omega)).symm)

end GogMagog.FreeEndpoints
