import GogMagog.FloorBranches

/-! The finite branch-minor identity with arbitrary ceiling and floor weights. -/
namespace GogMagog.StripCoefficients
open Finset MagogWallWalk
open private branches_upper_zero branches_last_tail interior_entry from GogMagog.FloorBranches
noncomputable section

theorem magog_weighted_eq_branch_minors {R : Type*} [CommRing R] (m w h : ℕ)
    (hw : 0<w) (p q : R) :
    (∑ s : Fin (w+h+2), ∑ t : Fin (h+2),
      (GogMagog.count .magog m w h s.val t.val : R) * (p^s.val*q^t.val)) =
      EndpointCollapse.minors (w+1) (m+2*w+h+(h+2))
        (fun i d => branchEntry m w h p q i.val d) := by
  let D := m+2*w+h
  let B := fun (i : Fin (w+1)) (d : ℕ) => branchEntry m w h p q i.val d
  have upper (i : Fin w) (d : ℕ) (hd : D≤d) : B i.castSucc d = 0 :=
    branches_upper_zero m w h p q i.val d i.isLt hd
  have tail (s : ℕ) (_ : s≤h+1) : B (Fin.last w) (D+s) = EndpointCollapse.tailEntry h (h+1) q s :=
    branches_last_tail m w h p q hw s
  change _ = EndpointCollapse.minors (w+1) (D+(h+1+1)) B
  rw [EndpointCollapse.collapse_physical_endpoint h (h+1) q le_rfl B upper tail]
  have phys := magog_count_eq_coefficient_minors m w h hw p q
  change _ = EndpointCollapse.minors (w+1) (m+(w+h+1)+w) (fun i d => entry m w h p q i.val d) at phys
  rw [show m+(w+h+1)+w=D+1 by dsimp [D]; omega] at phys
  rw [phys]
  apply sum_congr rfl
  intro a _
  apply congrArg Matrix.det
  apply Matrix.ext
  intro i j
  let d := (a.val j).val
  have bound : d<D+1 := (a.val j).isLt
  change entry m w h p q i.val d = EndpointCollapse.merged D B (q^(h+1)) i d
  by_cases inner : d<D
  · rw [EndpointCollapse.merged,if_neg (fun e => (Nat.ne_of_lt inner) e.2)]
    exact (interior_entry m w h p q i d inner).symm
  · have edge : d=D := by omega
    rw [edge,EndpointCollapse.merged]
    by_cases bot : i=Fin.last w
    · subst i
      simp [entry,D]
    · have hi : i.val<w := by
        have ne : i.val≠w := fun e => bot (Fin.ext e)
        omega
      rw [if_neg (fun e => bot e.1)]
      rw [show B i D=0 from branches_upper_zero m w h p q i.val D hi le_rfl]
      rw [entry,if_pos hi,kernel_two_branches p _ _ (m+w+h+i.val) _ (by dsimp [D]; omega),
        coeffZ_neg _ _ (by dsimp [D]; omega),coeffZ_neg _ _ (by dsimp [D]; omega),add_zero]

end
end GogMagog.StripCoefficients
