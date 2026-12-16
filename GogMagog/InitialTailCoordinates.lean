import GogMagog.InitialTail
import GogMagog.GogTransition

/-! Instantiation on every selection of distinct spectral coordinates of
the original marked field. -/
namespace GogMagog.InitialTail
open Finset IOTZProof MagogDeterminant TowerReduction
noncomputable section
variable {k N : ℕ}

private def select (ι : Fin k ↪ Fin N) (i : ℕ) : Marked N :=
  if h : i<k then ConcreteWeight.z N (ι ⟨i,h⟩) else 0

private theorem select_regular (ι : Fin k ↪ Fin N) : OddSpecialization.Regular k (select ι) 0 := by
  have proj (i : ℕ) (hi : i<k) : select ι i=ConcreteWeight.z N (ι ⟨i,hi⟩) := dif_pos hi
  have np (i : ℕ) (hi : i<k) : select ι i=node N (ι ⟨i,hi⟩) :=
    (proj i hi).trans (node_of_lt (ι ⟨i,hi⟩).isLt).symm
  have pair (i : ℕ) (hi : i<k) (j : ℕ) (hj : j<k) (ne : i≠j) :=
    two_nodes (k:=N) (ι ⟨i,hi⟩) (ι ⟨j,hj⟩) (fun e => ne (congrArg Fin.val (ι.injective e)))
  refine ⟨?_,?_,?_,?_,?_,?_,by simp,by simp,by simp⟩
  · intro i hi;rw [np i hi];exact nonzero_node _ (ι ⟨i,hi⟩).isLt
  · intro i hi;rw [np i hi];exact spectral_node_ne_zero _ (ι ⟨i,hi⟩).isLt
  · intro i hi j hj ne;rw [proj i hi,proj j hj];exact (pair i hi j hj ne).1
  · intro i hi j hj ne;rw [proj i hi,proj j hj];exact (pair i hi j hj ne).2.1
  · intro i hi j hj ne;rw [proj i hi,proj j hj];exact (pair i hi j hj ne).2.2.1
  · intro i hi j hj ne;rw [proj i hi,proj j hj];exact (pair i hi j hj ne).2.2.2

/-- Vanishing for any tail of at least two of the independent spectral
variables, including any preceding permutation of those variables. -/
theorem folded_tail_coordinates (ι : Fin k ↪ Fin N) (hk : 2≤k) (q : Marked N) :
    (∑ ε : Projection.Mask k, (∏ i, (sign (ε i):Marked N))*
      tail (fun i => branch (ConcreteWeight.z N (ι i)) (ε i)) q)=0 := by
  letI : CharZero (Marked N) := charZero_of_injective_ringHom
    (((MarkedRegularity.embed N).comp (RationalTowerResidue.ground ℚ N)).injective)
  simpa only [select,dif_pos (Fin.isLt _)] using folded_tail_zero (select_regular ι) hk q

end
end GogMagog.InitialTail
