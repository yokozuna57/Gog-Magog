import GogMagog.PhysicalEnumeration
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Data.Finset.Card

/-! Cardinality of the original physical fibres. A value assignment is a
function on the actual shape cells only. The extension witnessing its defining
inequalities and boundary statistics is a proposition, not part of its data. -/
namespace GogMagog.PhysicalCard
open Coordinates Enumeration PhysicalEnumeration

abbrev Shape (w h : Nat) := {c : Nat × Nat // Cell w h c.1 c.2}

def restrict (side : Side) (w h : Nat) (a : Grid) (c : Shape w h) : Int :=
  match side with
  | .gog => a c.val.1 c.val.2
  | .magog => a c.val.2 c.val.1

def Fibre (side : Side) (m w h s t : Nat) :=
  {f : Shape w h → Int // ∃ a : Grid, Physical side m w h a ∧
    leftStat side m w h a = s ∧ rightStat side m w h a = t ∧ restrict side w h a = f}

private abbrev Boards (side : Side) (m w h s t : Nat) :=
  ↥(objects side m w h s t).toFinset

private def stored (side : Side) (m w h : Nat) (a : Grid) :=
  (packWall (encode side m a) w h, packRows (encode side m a) w h)

private theorem same_store {side : Side} {m w h : Nat} {a b : Grid}
    (eq : restrict side w h a = restrict side w h b) :
    stored side m w h a = stored side m w h b := by
  have enc (i j) (hc : Cell w h i j) : encode side m a i j = encode side m b i j := by
    have e := congrFun eq ⟨(i,j),hc⟩
    cases side <;> simp [restrict,encode] at e ⊢ <;> omega
  apply Prod.ext
  · change (List.range (h+1)).map _ = (List.range (h+1)).map _
    apply List.map_congr_left
    intro i hi
    have := List.mem_range.mp hi
    simp [enc i w (by unfold Cell;omega)]
  · change (List.range (w+h+1)).map _ = (List.range (w+h+1)).map _
    apply List.map_congr_left
    intro i hi
    change (List.range (min (w+1) (w+h+1-i))).map _ = (List.range _).map _
    apply List.map_congr_left
    intro j hj
    have := List.mem_range.mp hi
    have := List.mem_range.mp hj
    simp [enc i j (by unfold Cell;omega)]

private def project {side : Side} {m w h s t : Nat} (b : Boards side m w h s t) :
    Fibre side m w h s t :=
  let a := decode side m (read b.val.2)
  let hb : b.val ∈ objects side m w h s t := List.mem_toFinset.mp b.property
  ⟨restrict side w h a, ⟨a,(sound_with_statistics hb).1,(sound_with_statistics hb).2.1,
    (sound_with_statistics hb).2.2,rfl⟩⟩

private theorem project_bijective (side : Side) (m w h s t : Nat) :
    Function.Bijective (@project side m w h s t) := by
  constructor
  · intro b c eq
    apply Subtype.ext
    have packed (x : Boards side m w h s t) :
        stored side m w h (decode side m (read x.val.2)) = x.val := by
      unfold stored
      rw [encode_decode]
      exact pack_read (List.mem_toFinset.mp x.property)
    have e := same_store (m:=m) (congrArg Subtype.val eq)
    exact (packed b).symm.trans (e.trans (packed c))
  · rintro ⟨f,a,valid,hs,ht,rfl⟩
    let u := encode side m a
    have mem : stored side m w h a ∈ objects side m w h s t := by
      rw [←hs,←ht]
      exact complete_with_statistics valid
    refine ⟨⟨_,List.mem_toFinset.mpr mem⟩,Subtype.ext ?_⟩
    funext c
    have eq := read_pack (normalize side valid) c.property
    change restrict side w h (decode side m (read (packRows u w h))) c = restrict side w h a c
    cases side <;> simp [u,restrict,decode,encode] at eq ⊢ <;> omega

/-- The explicit enumeration bijects with the fibre of physical assignments. -/
noncomputable def physicalEquiv (side : Side) (m w h s t : Nat) :
    ↥(objects side m w h s t).toFinset ≃ Fibre side m w h s t :=
  Equiv.ofBijective project (project_bijective side m w h s t)

instance (side : Side) (m w h s t : Nat) : Finite (Fibre side m w h s t) :=
  Finite.of_equiv _ (physicalEquiv side m w h s t)

/-- The computed coefficient counts exactly the actual finite-domain
trapezoids with the original two physical boundary statistics. -/
theorem count_eq_card (side : Side) (m w h s t : Nat) :
    count side m w h s t = Nat.card (Fibre side m w h s t) := by
  rw [←Nat.card_congr (physicalEquiv side m w h s t),Nat.card_eq_fintype_card,
    Fintype.card_coe,List.toFinset_card_of_nodup (nodup_objects ..)]
  exact count_eq_length side m w h s t

end GogMagog.PhysicalCard
