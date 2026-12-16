import GogMagog.GogPhysicalTransfer

/-! Identification of the moving-wall transfer with the *original* Gog
bivariate polynomial, through the cardinalities of physical statistic fibres. -/
namespace GogMagog.GogPhysicalEnumeration
open Finset Coordinates GogPhysicalSplit GogPhysicalTransfer GogHistories GogMarkedRows
noncomputable section
variable {K : Type*} [Field K]

abbrev Start (w : ℕ) (B : ℤ) := {p : Row // Good w B p}
abbrev Whole (w h : ℕ) (B : ℤ) := {A : Coordinates.Grid // Valid w h B A}

private def encodeStart {w : ℕ} {B : ℤ} (p : Start w B) (i : Fin (w+1)) : ↥(Icc (1:ℤ) B) := by
  have inc : StrictMono (fun j : Fin (w+1) => p.val j) :=
    Fin.strictMono_iff_lt_succ.mpr (fun j => p.property.1 j (by omega))
  exact ⟨p.val i,mem_Icc.mpr ⟨p.property.2.1 i i.is_le,(inc.monotone (Fin.le_last i)).trans p.property.2.2.1⟩⟩

instance (w : ℕ) (B : ℤ) : Finite (Start w B) := by
  apply Finite.of_injective (encodeStart (w:=w) (B:=B))
  intro p q h
  apply Subtype.ext;funext j
  by_cases hj : j≤w
  · exact congrArg Subtype.val (congrFun h (⟨j,by omega⟩ : Fin (w+1)))
  · rw [p.property.2.2.2 j (by omega),q.property.2.2.2 j (by omega)]
instance (w : ℕ) (B : ℤ) : Fintype (Start w B) := Fintype.ofFinite _

def byStart (w h : ℕ) (B : ℤ) : Whole w h B ≃ Σ p : Start w B, Board w h B p.val where
  toFun a := ⟨⟨a.val 0,top_good a.property⟩,⟨a.val,a.property,rfl⟩⟩
  invFun a := ⟨a.2.val,a.2.property.1⟩
  left_inv _ := rfl
  right_inv a := by rcases a with ⟨⟨p,g⟩,⟨A,V,h⟩⟩;change A 0=p at h;subst p;rfl

instance (w h : ℕ) (B : ℤ) : Finite (Whole w h B) := Finite.of_equiv _ (byStart w h B).symm
instance (w h : ℕ) (B : ℤ) : Fintype (Whole w h B) := Fintype.ofFinite _

def wall (m w : ℕ) : ℤ := (m:ℤ)+w+1

private def padGrid (w h : ℕ) (a : Coordinates.Grid) (i j : ℕ) : ℤ :=
  if j≤w ∧ i+j<w+h+1 then a i j else 0

private theorem pad_on {w h i j : ℕ} (a : Coordinates.Grid) (c : Cell w h i j) :
    padGrid w h a i j=a i j := if_pos c

private theorem padValid {w h m : ℕ} {a : Coordinates.Grid} (ha : PhysicalGog m w h a) :
    Valid w h (wall m w) (padGrid w h a) := by
  refine ⟨fun i j c => ?_,fun i j c => ?_,fun i j c => ?_,fun i j d c => ?_,fun i c => ?_,fun i j c => if_neg c⟩
  · rw [pad_on a c];exact ha.positive i j c
  · rw [pad_on a c,pad_on a (show Cell w h i j by unfold Cell at *;omega)]
    exact ha.row i j c
  · rw [pad_on a c,pad_on a (show Cell w h i j by unfold Cell at *;omega)]
    exact ha.down i j c
  · rw [pad_on a d,pad_on a c];exact ha.northeast i j d c
  · rw [pad_on a c]
    have hh := ha.right i c;unfold wall;omega

private theorem stats_pad (w h : ℕ) (B : ℤ) (a : Coordinates.Grid) :
    left w h (padGrid w h a)=left w h a ∧ right w h B (padGrid w h a)=right w h B a := by
  constructor <;> apply sum_congr rfl <;> intro j _
  · rw [pad_on a (show Cell w h (j:ℕ) 0 by have := j.isLt;unfold Cell;omega)]
  · rw [pad_on a (show Cell w h (j:ℕ) w by have := j.isLt;unfold Cell;omega)]

private def stat (w h : ℕ) {B : ℤ} (a : Whole w h B) : Fin (h+2) × Fin (w+h+2) :=
  (⟨right w h B a.val,by
      have hh : right w h B a.val≤∑ _ : Fin (h+1),1 := sum_le_sum (fun i hi => by split <;> omega)
      simpa using Nat.lt_succ_of_le hh⟩,
   ⟨left w h a.val,by
      have hh : left w h a.val≤∑ _ : Fin (w+h+1),1 := sum_le_sum (fun i hi => by split <;> omega)
      simpa using Nat.lt_succ_of_le hh⟩)

private def located {w h m : ℕ} (c : Fin (h+2) × Fin (w+h+2))
    (a : {a : Whole w h (wall m w) // stat w h a=c}) : PhysicalCard.Fibre .gog m w h c.2 c.1 := by
  let A := a.val.val
  have s := congrArg (fun d : Fin (h+2) × Fin (w+h+2) => d.2.val) a.property
  have t := congrArg (fun d : Fin (h+2) × Fin (w+h+2) => d.1.val) a.property
  exact ⟨PhysicalCard.restrict .gog w h A,A,((valid_physical m w h A).mp a.val.property).1,
    (physical_left m w h A).trans s,(physical_right m w h A).trans t,rfl⟩

private theorem located_bij {w h m : ℕ} (c : Fin (h+2) × Fin (w+h+2)) :
    Function.Bijective (located (m:=m) c) := by
  constructor
  · intro a b e;apply Subtype.ext;apply Subtype.ext;funext i j
    by_cases hc : Cell w h i j
    · exact congrFun (congrArg Subtype.val e) ⟨(i,j),hc⟩
    · rw [a.val.property.pad i j hc,b.val.property.pad i j hc]
  · rintro ⟨f,A,V,hs,ht,rfl⟩
    let a : Whole w h (wall m w) := ⟨padGrid w h A,padValid V⟩
    have e : stat w h a=c := by
      apply Prod.ext
      · apply Fin.ext
        exact (stats_pad w h (wall m w) A).2.trans ((physical_right m w h A).symm.trans ht)
      · apply Fin.ext
        exact (stats_pad w h (wall m w) A).1.trans ((physical_left m w h A).symm.trans hs)
    refine ⟨⟨a,e⟩,Subtype.ext ?_⟩
    funext s;exact pad_on A s.property

/-- Evaluate the *original* integer Gog polynomial by summing the fixed
initial row, the h genuine weighted transitions, and the terminal completions. -/
theorem polynomial_scan (m w h : ℕ) (P Q : K) :
    MagogFiniteCT.eval P Q (GogMagog.series .gog m w h) =
      ∑ p : Start w (wall m w), initialWeight P Q w (wall m w) p.val *
        scan P Q w h (wall m w) p.val (terminal P w) := by
  classical
  let B := wall m w
  let F := fun (a : Whole w h B) => boardWeight P Q w h B a.val
  have bytop : (∑ a, F a) = ∑ p : Start w B, value P Q w h B p.val := by
    let G := fun (a : Σ p : Start w B, Board w h B p.val) => boardWeight P Q w h B a.2.val
    calc
      _ = ∑ a,G a := Fintype.sum_equiv (byStart w h B) _ _ (fun a => rfl)
      _ = _ := by rw [Fintype.sum_sigma];rfl
  have flip (c : Fin (h+2) × Fin (w+h+2)) :
      (∑ a : {a : Whole w h B // stat w h a=c},F a.val) = (GogMagog.count .gog m w h c.2 c.1:K)*P^(c.2:ℕ)*Q^(c.1:ℕ) := by
    have ent (a : {a : Whole w h B // stat w h a=c}) : F a.val=P^(c.2:ℕ)*Q^(c.1:ℕ) := by
      have s := congrArg (fun d : Fin (h+2) × Fin (w+h+2) => d.2.val) a.property
      have t := congrArg (fun d : Fin (h+2) × Fin (w+h+2) => d.1.val) a.property
      change left w h a.val.val=c.2.val at s
      change right w h B a.val.val=c.1.val at t
      simp [F,boardWeight,s,t]
    simp_rw [ent]
    have card := Nat.card_congr (Equiv.ofBijective _ (located_bij (m:=m) c))
    rw [←PhysicalCard.count_eq_card] at card
    simp [←Nat.card_eq_fintype_card,mul_assoc]
    exact Or.inl (congrArg (fun j : ℕ => (j : K)) card)
  rw [show (∑ p : Start w (wall m w), initialWeight P Q w _ p.val * _) =
      ∑ p : Start w B,value P Q w h B p.val from sum_congr rfl (fun p _ => (physical_history_sum P Q w h B p.val p.property).symm)]
  rw [←bytop,←Fintype.sum_fiberwise (stat w h) F]
  simp_rw [flip]
  rw [Fintype.sum_prod_type,GogMagog.series]
  simp only [MagogFiniteCT.eval,map_sum,Polynomial.coe_eval₂RingHom,Polynomial.eval₂_monomial,
    Polynomial.eval₂_finset_sum,Int.coe_castRingHom,Int.cast_natCast]
  simp_rw [←Fin.sum_univ_eq_sum_range]

end
end GogMagog.GogPhysicalEnumeration
