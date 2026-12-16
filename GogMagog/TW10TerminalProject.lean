import GogMagog.TW10TerminalLeft

/-! Completion of the physical comparison for all natural Taylor orders
from the unmarked one-permutation chamber evaluation. -/
namespace GogMagog.TW10TerminalProject
open Finset TerminalCompletion TW10TerminalLeft GogGeneralTerminalWave GogGeneralTerminalUnmarked
open GogGeneralRepresentation GogMarkedRows GogPhysicalTransfer GogPhysicalSplit ConcreteWeight
open TowerReduction RationalTowerResidue GogMarkedReflection ParameterCoefficient RowBranching
open GogRowTransfer
open private monomial_at_one from GogMagog.PhysicalMoments
open private constant_read from GogMagog.GogGeneralTerminalUnmarked
noncomputable section

private theorem terminal_pow (a b d : ℕ) :
    (show ℚ from extract 0 a b ((P 0)^d)) = if b=0 then (d.choose a:ℚ) else 0 := by
  have e := monomial_at_one (1:RatFunc ℚ) d a
  simp only [map_one,one_mul,mul_one] at e
  change atCoeff (1:ℚ) (b:ℤ) (atCoeff (1:RatFunc ℚ) (a:ℤ) (RatFunc.X^d))=_
  rw [e,show (d.choose a:RatFunc ℚ)=RatFunc.C (d.choose a:ℚ) by simp,constant_read]

theorem terminal_choose (n a b : ℕ) (p : GogMarkedRows.Row) :
    (show ℚ from extract 0 a b (terminal (P 0) n p)) =
      if b=0 then ∑ B : Completion (n+1) p, ((leftOnes B).choose a:ℚ) else 0 := by
  simp only [terminal,map_sum,terminal_pow]
  split <;> simp_all

private theorem single_signed (n a : ℕ) (L : ℤ) (p : GogMarkedRows.Row)
    (σ : Equiv.Perm (Fin (n+1))) (sg : Single n L σ) (g : Good n L p) :
    let k:=n+1
    let y:=point (z k) (actual_regular k) (fun _ => false)
    Andreief.ct ℚ k (extract k a 0 (volume (z k) (Q k)*factor (Q k) L y*
      (((σ.sign:ℤ):Marked k)*RowBranching.scatter k (coords σ y)*row (P k) n p (coords σ y)))) =
    (-1:ℚ)^(n*(n+1)/2) * ∑ B : Completion (n+1) p, ((leftOnes B).choose a:ℚ) := by
  intro k y
  have roof (i : Fin k) : p i ≤ L := by
    have mono : StrictMono (fun j : Fin (n+1) => p j) :=
      Fin.strictMono_iff_lt_succ.mpr (fun j => g.1 j (by omega))
    exact (mono.monotone (Fin.le_last i)).trans g.2.2.1
  have one := single_left L p σ sg g.1 roof (g.2.1 0 (by omega)) a
  have obs := surviving_term n a 0 L p σ
  dsimp only at obs
  let V := volume (z k) (Q k)*factor (Q k) L y
  let D := RowBranching.scatter k (coords σ y)
  let F := row (P k) n p (coords σ y)
  change extract k a 0 (V*D*F) = _ at obs
  simp only [and_true] at obs
  have jc : Andreief.ct ℚ k (extract k a 0 (V*D*F)) =
        (((σ.sign:ℤ):ℚ)*(-1:ℚ)^(n*(n+1)/2))*
        ∑ B : Completion (n+1) p, ((leftOnes B).choose a:ℚ) := by
    rw [obs,apply_ite (Andreief.ct ℚ k),map_zero]
    exact one
  change Andreief.ct ℚ k (extract k a 0 (V*(((σ.sign:ℤ):Marked k)*D*F)))=_
  rcases Int.units_eq_one_or σ.sign with eq|eq
  · simpa only [eq,Units.val_one,Int.cast_one,one_mul,mul_assoc] using jc
  · simp only [eq,Units.val_neg,Units.val_one,Int.cast_neg,Int.cast_one,neg_one_mul,neg_mul,
      mul_neg,map_neg,mul_assoc] at jc ⊢
    simp only [one_mul] at jc ⊢
    exact neg_eq_iff_eq_neg.mpr jc

/-- Equality of both physical unshifted terminal functionals, with all
nonnegative P and Q orders and any permitted integral terminal row. -/
theorem natural (n a b : ℕ) (L : ℤ) (p : GogMarkedRows.Row) (g : Good n L p)
    (single : ∀ σ : Equiv.Perm (Fin (n+1)), Single n L σ) :
    Andreief.ct ℚ (n+1) (extract (n+1) a b (volume (z (n+1)) (Q (n+1)) *
      Phi (P _) (Q _) L (z _) (actual_regular _) p)) =
      residueScale n * (show ℚ from extract 0 a b (terminal (P 0) n p)) := by
  rw [terminal_choose]
  cases b with
  | succ b => rw [right_positive n a (b+1) (by omega),if_neg (by omega),mul_zero]
  | zero =>
    rw [if_pos rfl,only_unreflected n a 0 L p]
    conv_lhs => simp only [weightedAlt,AddMonoidHom.coe_mk,ZeroHom.coe_mk,mul_sum,map_sum]
    have term (σ : Equiv.Perm (Fin (n+1))) := single_signed n a L p σ (single σ) g
    dsimp only at term
    simp only [term,sum_const,card_univ,Fintype.card_perm,Fintype.card_fin,nsmul_eq_mul,residueScale]
    ring

end
end GogMagog.TW10TerminalProject
