import GogMagog.MagogEdgePolynomial

/-! Reflection of both centers of a genuine two-row Magog Schur edge.
After the first residue at zero, its dependence on the partner is a
polynomial of bounded degree. Every surviving partner monomial satisfies
the two-center balance. -/
namespace GogMagog.MagogCollision
open Polynomial Finset Residue
noncomputable section
variable {F : Type} [Field F]
open private atom atPoint_C_mul from GogMagog.MagogEdgePolynomial
open private one_sub_X from GogMagog.MagogCollisionResidue

private theorem poly_mono (p : F[X]) (T v : ℤ) (gap : T+p.natDegree≤ -2) :
    let y : RatFunc F:= RatFunc.X
    let f := (algebraMap F[X] (RatFunc F) p)*mono T v y
    atPoint 0 f+atPoint 1 f=0 := by
  intro y f
  have ex : f = ∑ d ∈ p.support, RatFunc.C (p.coeff d)*mono (T+d) (v+d) y := by
    dsimp only [f]
    conv_lhs => rw [p.as_sum_support_C_mul_X_pow]
    rw [map_sum,sum_mul]
    apply sum_congr rfl;intro d _
    simp only [map_mul,map_pow,RatFunc.algebraMap_C,RatFunc.algebraMap_X,mono]
    rw [show T+d-(v+d)=T-v by ring,zpow_add₀ (show y≠0 from RatFunc.X_ne_zero),zpow_natCast]
    dsimp only [y];ring
  rw [ex,map_sum,map_sum,←sum_add_distrib]
  apply sum_eq_zero;intro d hd
  rw [atPoint_C_mul,atPoint_C_mul,←mul_add,mono_centers (T+d) (v+d),mul_zero]
  have e:=le_natDegree_of_mem_supp d hd;omega

private theorem mono_outer_centers (T u s : ℤ) (ht : T≤ -2) (hu : T-u ≤ -2) :
    let y:RatFunc F:=RatFunc.X
    let f:=atPoint 0 (mono T u (RatFunc.X : RatFunc (RatFunc F))*schurEdge y)*mono T s y
    atPoint 0 f+atPoint 1 f=0 := by
  intro y f
  obtain ⟨p,d,ep⟩:=edge_residue_polynomial (F:=F) u (T-u)
  change atPoint (0:RatFunc F) (mono T u RatFunc.X*schurEdge y)=_ at ep
  dsimp only [f];rw [ep]
  exact poly_mono p T s (by omega)

/-- With x fixed at zero, the two partner centers give opposite residues
for the full marked Magog rows, throughout the physical order range. -/
theorem edge_outer_change (m w h a₁ a₂ b₁ b₂ : ℕ) (i j : Fin (w+1)) (hb₁ : b₁≤h) :
    let y:RatFunc F:=RatFunc.X
    let f:=atPoint 0 (jet m w h b₁ a₁ i RatFunc.X*schurEdge y)*jet m w h b₂ a₂ j y
    atPoint 0 f= -atPoint 1 f := by
  dsimp only
  apply eq_neg_of_add_eq_zero_left
  have hu:=jet_mem m w h b₁ a₁ i (RatFunc.X : RatFunc (RatFunc F)) RatFunc.X_ne_zero one_sub_X
  have hv:=jet_mem m w h b₂ a₂ j (RatFunc.X : RatFunc F) RatFunc.X_ne_zero one_sub_X
  generalize jet m w h b₁ a₁ i (RatFunc.X : RatFunc (RatFunc F))=p at hu ⊢
  generalize jet m w h b₂ a₂ j (RatFunc.X : RatFunc F)=q at hv ⊢
  induction hu using AddSubgroup.closure_induction with
  | mem x ext =>
    obtain ⟨u,lu,rfl⟩:=ext
    induction hv using AddSubgroup.closure_induction with
    | mem x ext =>
      obtain ⟨s,_,rfl⟩:=ext
      apply mono_outer_centers
      · omega
      · have := i.isLt;omega
    | one => simp
    | mul x y _ _ hx hy => simp only [mul_add,map_add];linear_combination hx+hy
    | inv x _ hx => simp only [mul_neg,map_neg];linear_combination -hx
  | one => simp
  | mul x y _ _ hx hy => simp only [add_mul,map_add];linear_combination hx+hy
  | inv x _ hx => simp only [neg_mul,map_neg];linear_combination -hx

/-- The oriented iterated residue is constant on all four choices of
the two reflection centers. The bits specify the inner and outer centers. -/
theorem edge_four_centers (m w h a₁ a₂ b₁ b₂ : ℕ) (i j : Fin (w+1))
    (hb₁ : b₁≤h) (hb₂ : b₂≤h) (inner outer : Bool) :
    let y:RatFunc F:=RatFunc.X
    let W:=jet m w h b₁ a₁ i RatFunc.X*schurEdge y
    let H:=jet m w h b₂ a₂ j y
    let r:=atPoint (if outer then (1:F) else 0) (atPoint (if inner then 1 else 0) W*H)
    (if inner=outer then r else -r) = atPoint 0 (atPoint 0 W*H) := by
  intro y W H r
  have h₀:=edge_center_change m w h a₁ a₂ b₁ b₂ i j hb₁ hb₂ (0:F)
  have h₁:=edge_center_change m w h a₁ a₂ b₁ b₂ i j hb₁ hb₂ (1:F)
  have k:=edge_outer_change (F:=F) m w h a₁ a₂ b₁ b₂ i j hb₁
  change atPoint 0 (atPoint 0 W*H)= -atPoint 0 (atPoint 1 W*H) at h₀
  change atPoint 1 (atPoint 0 W*H)= -atPoint 1 (atPoint 1 W*H) at h₁
  change atPoint 0 (atPoint 0 W*H)= -atPoint 1 (atPoint 0 W*H) at k
  cases inner <;> cases outer <;> simp only [r,Bool.false_eq_true,Bool.true_eq_false,if_true,if_false,reduceCtorEq]
  · exact k.symm
  · exact h₀.symm
  · rw [k,h₁,neg_neg]

end
end GogMagog.MagogCollision
