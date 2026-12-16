import GogMagog.MagogDensityBlocks
import Mathlib.Tactic.FinCases
import GogMagog.FoldComparison
import Mathlib.Data.Fin.VecNotation

/-! Assemble the fixed assignments into one center-change theorem for the
whole, concrete, doubly marked Magog rational density. -/
namespace GogMagog.MagogCollision
open Finset ParameterCoefficient RationalTowerResidue TowerReduction Projection
  MagogDeterminant MagogDensity ConcreteWeight ConcreteKernels CenterComparison
noncomputable section

def orient {k : ℕ} (ε : Mask k) : ℚ := ∏ i, sign (ε i)

private theorem orient_eq {k : ℕ} (ε : Mask k) :
    orient ε=(-1:ℚ)^(univ.filter (fun i => ε i=true)).card := by
  simp only [orient,sign,←prod_filter,prod_const]

private theorem orient_square {k : ℕ} (ε : Mask k) : orient ε*orient ε=1 := by
  rw [orient_eq,←mul_pow];simp

def balanced {k : ℕ} (ε : Mask k) : AddSubgroup (Spectral k) where
  carrier := {f | residueAt ℚ k (center ε) f=orient ε *residueAt ℚ k (fun _ => 0) f}
  zero_mem' := by simp
  add_mem' := by intro x y hx hy;dsimp only [Set.mem_setOf_eq] at *;rw [map_add,map_add,mul_add,hx,hy]
  neg_mem' := by intro x hx;dsimp only [Set.mem_setOf_eq] at *;rw [map_neg,map_neg,mul_neg,hx]

private theorem sign_mem {k : ℕ} (ε : Mask k) (s : ℤˣ) {f : Spectral k} (h : f∈balanced ε) :
    (s:ℤ)*f∈balanced ε := by
  rcases Int.units_eq_one_or s with eq|eq
  · simpa [eq] using h
  · simpa [eq] using (balanced ε).neg_mem h

private theorem undo_sign {k : ℕ} (ε : Mask k) (a b e : ℕ) (W : Marked k) :
    extract k a b ((-1:Marked k)^e*W)∈balanced ε ↔ extract k a b W∈balanced ε := by
  induction e with
  | zero => simp
  | succ e ih =>simpa only [pow_succ,mul_neg_one,neg_mul,map_neg,neg_mem_iff] using ih

theorem center_of_assignments {m w h a b : ℕ} (ε : Mask (w+1))
    (assign : ∀ (d : Fin (w+1) → ℕ) (σ : Equiv.Perm (Fin (w+1))),
      residueAt ℚ (w+1) (center ε) (block m w h b d σ) =
        orient ε*residueAt ℚ (w+1) (fun _ => 0) (block m w h b d σ)) :
    signedCenter (w+1) a b (weight m w h * kernel .magog (w+1)) ε =
      moment (w+1) a b (weight m w h * kernel .magog (w+1)) := by
  let W:=weight m w h * kernel .magog (w+1)
  have raw : extract (w+1) a b (density (z _) (P _) (Q _) (1-(m:ℤ)) h)∈balanced ε := by
    rw [density_blocks]
    apply (balanced ε).sum_mem;intro t _
    apply (balanced ε).sum_mem;intro σ _
    exact sign_mem ε σ.sign (assign _ _)
  rw [magog_density,undo_sign] at raw
  change residueAt ℚ (w+1) (center ε) (extract (w+1) a b W)=orient ε*
      residueAt ℚ (w+1) (fun _ => 0) (extract (w+1) a b W) at raw
  change (-1:ℚ)^_*residueAt ℚ (w+1) (center ε) (extract (w+1) a b W)=_
  rw [←orient_eq ε,raw,←mul_assoc,orient_square,one_mul]
  rfl

end
end GogMagog.MagogCollision
