import GogMagog.CenterComparison

/-! A local criterion for the outer reflection at arbitrary tower rank.
Only the sum of the residues at t and 1−t needs to be exact in the
coefficient field. Simple poles at either endpoint are included. -/
namespace GogMagog.GogPairedResidues
open Finset RationalTowerResidue RationalPrimitive RationalResidueDerivative
  ExactMovingPole TowerReflection
open private outer_C outer_X from GogMagog.TowerReflection
noncomputable section
variable {K : Type} [Field K] [CharZero K] {n : ℕ}
local notation "F" => Layer.carrier (tower K n)
local notation "L" => RatFunc (Layer.carrier (tower K n))

omit [CharZero K] in
/-- Any exact rational top form on the coefficient field can be divided
by a moving simple pole in one new variable and remains exact. -/
theorem lift_part (t a : F) (ha : Exact (coordinate K n) a) :
    Exact (coordinate K (n+1)) (Residue.part t a 1) := by
  classical
  obtain ⟨u,hu⟩ := ha
  have eq : Residue.part t a 1=∑ i : Fin n,
      RatFunc.C (coordinate K n i (u i))/(RatFunc.X-RatFunc.C t) := by
    simp only [Residue.part,pow_one,←hu,map_sum,div_eq_mul_inv,sum_mul]
  rw [eq]
  apply exact_sum (D:=coordinate K (n+1))
  intro i _
  rw [←RationalTowerResidue.lift_C (coordinate K n i) (u i)]
  apply moving_exact (coordinate K (n+1)) (0 : Fin (n+1)) i.succ RatFunc.X (RatFunc.C t) (RatFunc.C (u i))
  · exact derivation_X
  · exact (derivation F).map_algebraMap t
  · exact (derivation F).map_algebraMap (u i)
  · exact RationalTowerResidue.lift_X _
  · change derivation F (liftDerivation (coordinate K n i) (RatFunc.C t))=0
    rw [RationalTowerResidue.lift_C]
    exact (derivation F).map_algebraMap _
  · have ne : (RatFunc.X:L)-RatFunc.C t≠0 := by
      simpa only [←RatFunc.algebraMap_X,←RatFunc.algebraMap_C,←map_sub] using
        (RatFunc.algebraMap_ne_zero (Polynomial.X_sub_C_ne_zero t))
    exact ne

omit [CharZero K] in
private theorem flip_sum {G : Type*} [AddCommMonoid G] (S : Finset F)
    (stable : ∀ t∈S,1-t∈S) (f : F → G) :
    ∑ t∈S,f t=∑ t∈S,f (1-t) := by
  apply sum_bij' (fun t _ => 1-t) (fun t _ => 1-t) <;> first | exact stable | intros; simp_all

/-- Resolves the high-order parts by rational integration. Only paired
simple residues, in all remaining variables together, need primitives.
There is no infinity-residue hypothesis. -/
theorem outer_defect (S : Finset F) (stable : ∀ t∈S,1-t∈S)
    (W : L) (p : Polynomial F) (ord : F → ℕ)
    (rep : W = algebraMap (Polynomial F) L p / ∏ t∈S,(RatFunc.X-RatFunc.C t)^ord t)
    (pair : ∀ t∈S, Exact (coordinate K n) (Residue.atPoint t W+Residue.atPoint (1-t) W)) :
    let w : (tower K (n+1)).carrier := W
    Exact (coordinate K (n+1)) (w-reflect K (n+1) 0 w) := by
  dsimp only
  classical
  letI : CharZero F := (RingHom.charZero_iff (ground K n).injective).1 inferInstance
  let r := fun t : F => Residue.atPoint t W
  let A := ∑ t∈S,Residue.part t (r t) 1
  let B := strip S W
  have dec : W = B+A := (sub_add_cancel _ _).symm
  obtain ⟨v,hv⟩ := strip_split_primitive (derivation F) derivation_X
    (fun s => (derivation F).map_algebraMap s) S ord p
  rw [←rep] at hv
  have exB : Exact (coordinate K (n+1)) B := by
    rw [show B=coordinate K (n+1) 0 v from hv.symm]
    exact exact_deriv _ _ _
  have refB := exact_reflect _ 0 (reflect K (n+1) 0) (TowerReflection.chain K (n+1) 0) exB
  have reflected (t : F) :
      outer F (Residue.part (1-t) (r (1-t)) 1) = -Residue.part t (r (1-t)) 1 := by
    simp only [Residue.part,pow_one,map_div₀,map_sub,outer_C,outer_X]
    rw [map_one,show (1-(RatFunc.X:L))-(1-RatFunc.C t)=-(RatFunc.X-RatFunc.C t) by ring,div_neg]
  have reflectedA : outer F A = ∑ t∈S,-Residue.part t (r (1-t)) 1 := by
    unfold A
    rw [map_sum,flip_sum S stable (fun t => outer F (Residue.part t (r t) 1))]
    exact sum_congr rfl (fun t _ => reflected t)
  have exA : Exact (coordinate K (n+1)) (A-outer F A) := by
    rw [reflectedA]
    change Exact (coordinate K (n+1)) ((∑ t∈S,Residue.part t (r t) 1)-∑ t∈S,-Residue.part t (r (1-t)) 1)
    rw [←sum_sub_distrib]
    apply exact_sum (D:=coordinate K (n+1))
    intro t ht
    simpa only [Residue.part,map_add,add_div,sub_neg_eq_add] using lift_part t _ (pair t ht)
  have ex := exact_add (exact_sub exB refB) exA
  change Exact (coordinate K (n+1)) (W-outer F W)
  rw [dec,map_add]
  convert ex using 1
  change B+A-(outer F B+outer F A)=B-outer F B+(A-outer F A)
  ring

end
end GogMagog.GogPairedResidues
