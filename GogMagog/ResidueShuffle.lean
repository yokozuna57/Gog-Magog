import GogMagog.MagogEdgeOrbit

/-! Factorization of successive rational residues for arbitrary interleavings
of two disjoint sets of coordinates. Both factors are actual rational-tower
elements. Each interleaving preserves the order within each factor. -/
namespace GogMagog.ResidueShuffle
open RationalTowerResidue ParameterCoefficient
noncomputable section

inductive Shuffle : ℕ → ℕ → ℕ → Type
  | nil : Shuffle 0 0 0
  | left {m n k} : Shuffle m n k → Shuffle (m+1) n (k+1)
  | right {m n k} : Shuffle m n k → Shuffle m (n+1) (k+1)

namespace Shuffle
variable {m n k : ℕ}

def leftIndex : {m n k : ℕ} → Shuffle m n k → Fin m → Fin k
  | _,_,_,.nil => Fin.elim0
  | _,_,_,.left s => Fin.cases 0 (fun j => (s.leftIndex j).succ)
  | _,_,_,.right s => fun j => (s.leftIndex j).succ

def rightIndex : {m n k : ℕ} → Shuffle m n k → Fin n → Fin k
  | _,_,_,.nil => Fin.elim0
  | _,_,_,.left s => fun j => (s.rightIndex j).succ
  | _,_,_,.right s => Fin.cases 0 (fun j => (s.rightIndex j).succ)

variable (F : Type*) [Field F]
def leftMap : {m n k : ℕ} → Shuffle m n k → (tower F m).carrier →+* (tower F k).carrier
  | _,_,_,.nil => RingHom.id F
  | _,_,_,.left s => TowerReflection.lift (leftMap s)
  | _,_,_,.right s => RatFunc.C.comp (leftMap s)

def rightMap : {m n k : ℕ} → Shuffle m n k → (tower F n).carrier →+* (tower F k).carrier
  | _,_,_,.nil => RingHom.id F
  | _,_,_,.left s => RatFunc.C.comp (rightMap s)
  | _,_,_,.right s => TowerReflection.lift (rightMap s)

theorem left_ground (s : Shuffle m n k) (a : F) :
    s.leftMap F (ground F m a) = ground F k a := by
  induction s with
  | nil => rfl
  | left s ih => exact (TowerReflection.lift_C _ _).trans (congrArg RatFunc.C ih)
  | right s ih => exact congrArg RatFunc.C ih

theorem right_ground (s : Shuffle m n k) (a : F) :
    s.rightMap F (ground F n a) = ground F k a := by
  induction s with
  | nil => rfl
  | left s ih => exact congrArg RatFunc.C ih
  | right s ih => exact (TowerReflection.lift_C _ _).trans (congrArg RatFunc.C ih)

theorem left_variable (s : Shuffle m n k) (j : Fin m) :
    s.leftMap F (variableAt F m j) = variableAt F k (s.leftIndex j) := by
  induction s with
  | nil => exact Fin.elim0 j
  | left s ih =>
    refine Fin.cases ?_ (fun i => ?_) j
    · exact TowerReflection.lift_X _
    · exact (TowerReflection.lift_C _ _).trans (congrArg RatFunc.C (ih i))
  | right s ih => exact congrArg RatFunc.C (ih j)

theorem right_variable (s : Shuffle m n k) (j : Fin n) :
    s.rightMap F (variableAt F n j) = variableAt F k (s.rightIndex j) := by
  induction s with
  | nil => exact Fin.elim0 j
  | left s ih => exact congrArg RatFunc.C (ih j)
  | right s ih =>
    refine Fin.cases ?_ (fun i => ?_) j
    · exact TowerReflection.lift_X _
    · exact (TowerReflection.lift_C _ _).trans (congrArg RatFunc.C (ih i))

omit [Field F] in
theorem prod_split {A : Type*} [CommMonoid A] (s : Shuffle m n k) (x : Fin k → A) :
    (∏ i,x i)=(∏ i,x (s.leftIndex i))*(∏ j,x (s.rightIndex j)) := by
  induction s with
  | nil => simp
  | left s ih =>
    rw [Fin.prod_univ_succ x,Fin.prod_univ_succ (fun i => x ((left s).leftIndex i)),ih (fun i => x i.succ)]
    change x 0 * (_*_) = (x 0*_)*_
    rw [mul_assoc]
    rfl
  | right s ih =>
    rw [Fin.prod_univ_succ x,Fin.prod_univ_succ (fun i => x ((right s).rightIndex i)),ih (fun i => x i.succ)]
    change x 0 * (_*_) = _*(x 0*_)
    ac_rfl

private theorem point_lift {A B : Type*} [Field A] [Field B] (h : A →+* B) (a : A) (f : RatFunc A) :
    Residue.atPoint (h a) (TowerReflection.lift h f)=h (Residue.atPoint a f) :=
  atCoeff_lift h a (-1) f

private theorem const_mul {A : Type*} [Field A] (a c : A) (f : RatFunc A) :
    Residue.atPoint a (RatFunc.C c*f)=c*Residue.atPoint a f := MagogFloorJet.atCoeff_C_mul a (-1) c f

/-- Any two factors in disjoint (possibly interleaved) coordinates can be
integrated independently, without moving any pole or changing residue order. -/
theorem tensor (s : Shuffle m n k) (c : Fin k → F) (f : (tower F m).carrier) (g : (tower F n).carrier) :
    residueAt F k c (s.leftMap F f*s.rightMap F g) =
      residueAt F m (c ∘ s.leftIndex) f * residueAt F n (c ∘ s.rightIndex) g := by
  induction s with
  | nil => rfl
  | @left m n k s ih =>
    change residueAt F k (fun j => c j.succ)
      (Residue.atPoint (ground F k (c 0)) (TowerReflection.lift (s.leftMap F) f * RatFunc.C (s.rightMap F g))) = _
    rw [mul_comm _ (RatFunc.C _),const_mul,←s.left_ground F (c 0),point_lift,mul_comm,ih]
    rfl
  | @right m n k s ih =>
    change residueAt F k (fun j => c j.succ)
      (Residue.atPoint (ground F k (c 0)) (RatFunc.C (s.leftMap F f) * TowerReflection.lift (s.rightMap F) g)) = _
    rw [const_mul,←s.right_ground F (c 0),point_lift,ih]
    rfl

end Shuffle
end
end GogMagog.ResidueShuffle
