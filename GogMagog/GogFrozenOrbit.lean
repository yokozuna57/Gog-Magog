import GogMagog.GogTerminalInterpolation

/-! An all-coordinate reflection supplies the opposite frozen node. Thus
one family of k half-orbit identities, free of P and Q, suffices in rank k. -/
namespace GogMagog.GogFold
open Finset TowerReduction ConcreteWeight ConcreteAlternation MagogDeterminant IOTZProof ConcreteKernels
noncomputable section
open private map_term from GogMagog.GogFoldPolynomial
open private mask_v normalized_fixed from GogMagog.EvenReflection

private def revAll (k : ℕ) := maskAction k (fun _ => true)
private theorem rev_z {k : ℕ} (i : Fin k) : revAll k (z k i)=1-z k i := mask_z _ _
private theorem rev_v {k : ℕ} (i : Fin k) : revAll k (Reflection.v (z k i))=Reflection.v (z k i) :=
  mask_v _ _

private theorem rev_start (k : ℕ) (pos : 0<k) :
    revAll k (initialFactor (z k) 0)=initialFactor (z k) 0 := by
  rcases Nat.even_or_odd k with ⟨r,e⟩|⟨r,e⟩
  · obtain rfl : k=2*r := by omega
    rw [A3_zero_coordinates r (by omega)]
    exact normalized_fixed _ _ _ _ (map_zero _) (mask_node_v _)
  · obtain rfl : k=2*r+1 := by omega
    exact mask_initialFactor_zero_odd r _

private theorem rev_target (k : ℕ) (pos : 0<k) :
    revAll k (target k)=(-1:Marked k)^k*target k := by
  have sd : revAll k (signs k)=(-1:Marked k)^k*signs k := by
    have h (i : Fin k) : 2*(1-z k i)-1= -(2*z k i-1) := by ring
    simp only [signs,map_prod,map_sub,map_mul,map_one,map_ofNat,rev_z,h,prod_neg,card_univ,Fintype.card_fin]
  have vd : revAll k (dV k)=dV k := by
    simp only [dV,delta,Function.comp_apply,map_prod,map_sub,rev_v]
  simp only [target,map_mul,map_neg,map_one,map_pow,vd,rev_start _ pos,sd]
  ring

private def opposite {k : ℕ} : Projection.Mask k ≃ Projection.Mask k where
  toFun e i := !(e i)
  invFun e i := !(e i)
  left_inv e := by funext i;simp
  right_inv e := by funext i;simp

private theorem rev_sum (n : ℕ) (q : Marked (n+1)) :
    revAll (n+1) (reflectedSum (z (n+1)) q) =
      (-1:Marked (n+1))^(n+1)*reflectedSum (z (n+1)) (revAll (n+1) q) := by
  let k:=n+1
  let φ:=revAll k
  have B (e : Projection.Mask k) :
      (fun j => φ (boundaryArm (z k) e j))=boundaryArm (z k) (opposite e) := by
    funext j
    cases hj : e j <;> simp [boundaryArm,opposite,hj,φ,rev_z]
  have A (e : Projection.Mask k) : (∏ i,(sign (opposite e i):Marked k))=
      (-1:Marked k)^k*∏ i,(sign (e i):Marked k) := by
    have eq (i : Fin k) : (sign (opposite e i):Marked k)= -sign (e i) := by
      cases hj : e i <;> simp [sign,opposite,hj]
    simp only [eq,prod_neg,card_univ,Fintype.card_fin]
  have fix (e : Projection.Mask k) (j : Fin k) : φ (sign (e j):Marked k)=sign (e j) := by
    cases e j <;> simp [sign]
  change φ (∑ e : Projection.Mask k, (∏ j,sign (e j))*term (boundaryArm (z k) e) q)=
    (-1:Marked k)^k*∑ e : Projection.Mask k,(∏ j,sign (e j))*term (boundaryArm (z k) e) (φ q)
  rw [map_sum,mul_sum,← opposite.sum_comp]
  apply sum_congr rfl;intro e _
  have twice (e : Projection.Mask k) : opposite (opposite e)=e := opposite.left_inv e
  simp only [map_mul,map_prod,fix,map_term,B,A,map_pow,map_neg,map_one,twice,mul_assoc]
  exact congrArg (fun v : Projection.Mask k => (-1:Marked k)^k*((∏ i,sign (e i))*term (boundaryArm (z k) v) (φ q))) (twice e)

/-- The full (A8) follows from the k positively frozen faces alone. -/
theorem terminal_of_faces (n : ℕ) (faces : ∀ j,frozenSum (z (n+1)) j true=target (n+1)) :
    reflectedSum (z (n+1)) (Q (n+1))=target (n+1) := by
  apply terminal_of_frozen n faces
  let k:=n+1
  have h:= (frozen_eq (z k) 0 true (MarkedRegularity.branch_ne_zero _ false)
    (MarkedRegularity.branch_ne_zero _ true)).trans (faces 0)
  change reflectedSum (z k) (1-z k 0)⁻¹=target k at h
  have e:=congrArg (revAll k) h
  rw [rev_sum,rev_target k (by omega),map_inv₀,map_sub,map_one,rev_z,sub_sub_cancel] at e
  have r := mul_left_cancel₀ (pow_ne_zero k (neg_ne_zero.mpr (one_ne_zero (α:=Marked k)))) e
  exact (frozen_eq (z k) 0 false (MarkedRegularity.branch_ne_zero _ false)
    (MarkedRegularity.branch_ne_zero _ true)).symm.trans r

end
end GogMagog.GogFold
