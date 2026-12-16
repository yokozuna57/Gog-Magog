import GogMagog.ResidueShuffle

/-! Oriented center invariance for all products of disjoint physical Magog
Schur edges and singleton rows in the actual nested rational field.
Paired coordinates may be interleaved arbitrarily. -/
namespace GogMagog.MagogMatchingResidue
open RationalTowerResidue ResidueShuffle MagogCollision ParameterCoefficient
noncomputable section

open private front_map bare_map from GogMagog.MagogRowOrder

private theorem jet_map {K L : Type*} [Field K] [Field L] (φ : K →+* L) (m w h b a : ℕ)
    (i : Fin (w+1)) (x : K) : φ (jet m w h b a i x)=jet m w h b a i (φ x) := by
  unfold jet
  rw [map_div₀,map_mul,map_sub,map_one,←atCoeff_lift φ]
  simp only [map_one,WallMomentExchange.row,map_add,map_mul,front_map,bare_map,MagogPJet.wall,
    map_sub,map_div₀,map_inv₀,TowerReflection.lift_X,TowerReflection.lift_C]

/-- A partition of the spectral coordinates into singleton and pair factors.
A shuffle interleaves its two children in any order that preserves their
internal coordinate orders. A leaf carries the actual physical row indices
and extracted Q and P orders. -/
inductive Matching (m w h : ℕ) : ℕ → Type
  | empty : Matching m w h 0
  | single (i : Fin (w+1)) (b a : ℕ) : Matching m w h 1
  | pair (i j : Fin (w+1)) (b₁ a₁ b₂ a₂ : ℕ) (h₁ : b₁≤h) (h₂ : b₂≤h) : Matching m w h 2
  | join {p q n} (s : Shuffle p q n) (l : Matching m w h p) (r : Matching m w h q) : Matching m w h n

namespace Matching
variable {m w h n : ℕ}

def value {K : Type*} [Field K] : {n : ℕ} → Matching m w h n → (Fin n → K) → K
  | _,.empty,_ => 1
  | _,.single i b a,x => jet m w h b a i (x 0)
  | _,.pair i j b a d c _ _,x => jet m w h b a i (x 0)*((x 1-x 0)/(1-x 0*x 1))*jet m w h d c j (x 1)
  | _,.join s l r,x => l.value (x ∘ s.leftIndex)*r.value (x ∘ s.rightIndex)

theorem map_value {K L : Type*} [Field K] [Field L] (φ : K →+* L) (p : Matching m w h n)
    (x : Fin n → K) : φ (p.value x)=p.value (φ ∘ x) := by
  induction p with
  | empty => exact map_one φ
  | single i b a => exact jet_map _ _ _ _ _ _ _ _
  | pair i j b a d c hb hd => simp only [value,map_mul,map_div₀,map_one,map_sub,jet_map,Function.comp_apply]
  | join s l r hl hr => rw [value,map_mul,hl,hr];rfl

private def bit {K : Type*} [Field K] (b : Bool) : K := if b then -1 else 1
private def center {K : Type*} [Field K] (b : Bool) : K := if b then 1 else 0

set_option linter.unnecessarySimpa false in
/-- Actual ordered residue of a specified physical matching, on all the
original rational variables. Each zero-to-one reflection contributes a
minus sign. The assertion includes arbitrary crossings and nestings. -/
theorem centers {F : Type} [Field F] (p : Matching m w h n) (b : Fin n → Bool) :
    (∏ i, (bit (b i):F))*residueAt F n (fun i => center (b i)) (p.value (variableAt F n)) =
      residueAt F n (fun _ => 0) (p.value (variableAt F n)) := by
  induction p with
  | empty => simp [residueAt,value]
  | single i q a =>
    rw [Fin.prod_univ_one]
    let t:=jet m w h q a i (RatFunc.X : RatFunc F)
    change bit (b 0)*Residue.atPoint (center (b 0)) t=Residue.atPoint 0 t
    have e:=single_row_centers (F:=F) m w h a q i
    cases b 0
    · simp [bit,center]
    · simpa [bit,center] using e.symm
  | pair i j q a d c hq hd =>
    let Y : RatFunc F:=RatFunc.X
    let X : RatFunc (RatFunc F):=RatFunc.X
    let H:=jet m w h d c j Y
    let W:=jet m w h q a i X*schurEdge Y
    have value2 : (Matching.pair i j q a d c hq hd : Matching m w h 2).value (variableAt F 2)=RatFunc.C H*W := by
      change jet m w h q a i X*schurEdge Y*jet m w h d c j (RatFunc.C Y) = _
      rw [←jet_map RatFunc.C];exact mul_comm _ _
    rw [value2,Fin.prod_univ_two]
    have atc (v : F) : Residue.atPoint (RatFunc.C v) (RatFunc.C H*W)=
        Residue.atPoint (RatFunc.C v) W*H :=
      (MagogFloorJet.atCoeff_C_mul (RatFunc.C v) (-1) H W).trans (mul_comm _ _)
    change _*Residue.atPoint (center (b 1)) (Residue.atPoint (RatFunc.C (center (b 0):F)) (RatFunc.C H*W)) =
      Residue.atPoint 0 (Residue.atPoint (RatFunc.C (0:F)) (RatFunc.C H*W))
    rw [atc,atc,map_zero]
    have e:=edge_four_centers (F:=F) m w h a c q d i j hq hd (b 0) (b 1)
    change (if b 0=b 1 then _ else _) = Residue.atPoint 0 (Residue.atPoint 0 W*H) at e
    cases e₀:b 0 <;> cases e₁:b 1 <;> simpa [e₀,e₁,bit,center,H,W,Y,X] using e
  | @join p q n s l r hl hr =>
    have lv : l.value (variableAt F n ∘ s.leftIndex)=s.leftMap F (l.value (variableAt F p)) := by
      rw [map_value];congr 1;funext i;exact (s.left_variable F i).symm
    have rv : r.value (variableAt F n ∘ s.rightIndex)=s.rightMap F (r.value (variableAt F q)) := by
      rw [map_value];congr 1;funext i;exact (s.right_variable F i).symm
    rw [value,lv,rv,s.tensor F,s.tensor F,s.prod_split (fun j => (bit (b j):F))]
    have e:=congrArg₂ (·*·) (hl (b ∘ s.leftIndex)) (hr (b ∘ s.rightIndex))
    simpa only [Function.comp_def,mul_mul_mul_comm] using e

end Matching
end
end GogMagog.MagogMatchingResidue
