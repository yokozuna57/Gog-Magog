import GogMagog.GogFrozenPermutation
import GogMagog.GogTargetPermutation

/-! The sole surviving terminal identity in each rank may be tested on
the first frozen half of the Boolean reflection orbit. -/
namespace GogMagog.GogFacePermutation
open GogFold GogFrozenPermutation ConcreteWeight TowerReduction
noncomputable section

theorem terminal_of_first_face (n : ℕ)
    (face : frozenSum (z (n+1)) 0 true=target (n+1)) :
    reflectedSum (z (n+1)) (Q (n+1))=target (n+1) := by
  let k:=n+1
  let x:=z k
  have frozen (i : Fin k) : reflectedSum x (1-x i)⁻¹=frozenSum x i true :=
    frozen_eq x i true (MarkedRegularity.branch_ne_zero _ false) (MarkedRegularity.branch_ne_zero _ true)
  apply terminal_of_faces
  intro j
  let π := Equiv.swap (0:Fin k) j
  let φ := permute π
  have m (i : Fin k) : φ (x i)=x (π i) := permute_z π i
  have h := congrArg φ ((frozen 0).trans face)
  rw [sum_map π φ x m,GogTargetPermutation.target_map (by omega : 0<k) π φ m,map_inv₀,map_sub,map_one,m,
    show π 0=j from Equiv.swap_apply_left ..,frozen] at h
  let c : Marked k := ((Equiv.Perm.sign π:ℤ):Marked k)
  change c*frozenSum x j true = c*target k at h
  have nc : c≠0 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign π) with s|s <;> simp [c,s]
  exact mul_left_cancel₀ nc h

theorem folded_of_first_face (n : ℕ)
    (face : frozenSum (z (n+1)) 0 true=target (n+1)) :
    Projection.alternant (maskAction (n+1)) (ConcreteKernels.kernel .gog (n+1)) =
      Projection.alternant (maskAction (n+1)) (ConcreteKernels.kernel .magog (n+1)) :=
  folded_of_terminal n (terminal_of_first_face n face)

end
end GogMagog.GogFacePermutation
