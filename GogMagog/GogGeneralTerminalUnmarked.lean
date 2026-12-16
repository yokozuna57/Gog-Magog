import GogMagog.GogGeneralTerminalWave

/-! All right-mark factors cancel on each surviving term of the physical
terminal projector, at every rank. -/
namespace GogMagog.GogGeneralTerminalUnmarked
open Finset GogRowTransfer GogGeneralRepresentation GogGeneralTerminalWave
open GogReflectedRows GogMarkedReflection GogMarkedRows MagogDeterminant
open ConcreteWeight TowerReduction RationalTowerResidue ParameterCoefficient
open private expand_constant from GogMagog.ParameterCoefficient
noncomputable section
variable {F : Type*} [Field F]

private theorem unmarked {k : ℕ} (x : Fin k → F) (q : F) (hq : ∀ i,1-q*x i≠0)
    (σ : Equiv.Perm (Fin k)) (e : Fin k → ℤ) (j : Fin k → ℕ) :
    termAt x q (fun _ => false) σ e j=termAt x 0 (fun _ => false) σ e j := by
  have nz : (∏ i,(1-q*x i))≠0 := prod_ne_zero_iff.mpr fun i _ => hq i
  simp only [termAt,core,branch,zero_mul,sub_zero,mul_one,prod_mul_distrib,div_eq_mul_inv,mul_inv_rev]
  generalize (∏ i,(1-q*x i))=t at nz ⊢
  field_simp only [nz]
  simp only [div_eq_mul_inv, mul_inv_rev, mul_one, one_mul]
  have ht : t⁻¹*t=1 := inv_mul_cancel₀ nz
  conv_rhs =>
    rw [← one_mul (_ * _)]
    enter [1]
    rw [← ht]
  ring

private theorem constant_read (x : F) (b : ℕ) :
    atCoeff (1:F) (b:ℤ) (RatFunc.C x) = if b=0 then x else 0 := by
  change (RationalResidueDerivative.expand (1:F) (RatFunc.C x)).coeff _=_
  rw [expand_constant,HahnSeries.coeff_single]
  simp

/-- Each surviving permutation term is an explicitly unmarked spectral
function, or zero, after the two Taylor extractions. -/
theorem surviving_term (n a b : ℕ) (L : ℤ) (p : GogMarkedRows.Row) (σ : Equiv.Perm (Fin (n+1))) :
    let k:=n+1
    let ε : Projection.Mask k := fun _ => false
    let y:=point (z k) (actual_regular k) ε
    let u:=RowBranching.coords σ y
    extract k a b (volume (z k) (Q k)*factor (Q k) L y*RowBranching.scatter k u*row (P k) n p u)=
      if (p 0=1 ∨ a=0) ∧ b=0 then raw (variableAt ℚ k) 0 L p ε σ a else 0 := by
  intro k ε y u
  let x := fun i : Fin k => (RatFunc.C (variableAt ℚ k i) : RatFunc (Spectral k))
  have hx : regular x := by
    intro i bit
    have h := actual_regular k i bit
    have eq : RatFunc.C (branch (x i) bit)=branch (z k i) bit := by cases bit <;> simp [branch,x,z]
    exact fun ne => h (eq.symm.trans (ne ▸ map_zero RatFunc.C))
  have h := ordered_jet x hx RatFunc.X L p ε σ a
  dsimp only at h
  change atCoeff (1:RatFunc (Spectral k)) (a:ℤ) (volume (z k) (Q k)*factor (Q k) L y*RowBranching.scatter k u*row (P k) n p u) = _ at h
  change atCoeff (1:Spectral k) (b:ℤ) (atCoeff (1:RatFunc (Spectral k)) (a:ℤ) _) = _
  rw [h]
  by_cases left : p 0=1 ∨ a=0
  · rw [if_pos left,raw]
    have reg (i : Fin k) : 1-RatFunc.X*x i≠0 := MarkedRegularity.one_sub_X_mul_C _
    rw [unmarked x RatFunc.X reg σ]
    have eq := term_map (RatFunc.C : Spectral k →+* RatFunc (Spectral k)) (variableAt ℚ k) 0 ε σ
      (fun i => p (σ.symm i)-L-(jetIndex σ a i:ℤ)) (jetIndex σ a)
    simp only [map_zero] at eq
    change RatFunc.C (raw (variableAt ℚ k) 0 L p ε σ a) = termAt x 0 (fun _ => false) σ _ _ at eq
    rw [←eq,constant_read]
    simp only [left,true_and]
  · simp [left]

/-- Every positive Q−1 order of the one-row terminal functional vanishes. -/
theorem right_positive (n a b : ℕ) (hb : 0<b) (L : ℤ) (p : GogMarkedRows.Row) :
    let k:=n+1
    Andreief.ct ℚ k (extract k a b (volume (z k) (Q k) * Phi (P k) (Q k) L (z k) (actual_regular k) p))=0 := by
  intro k
  rw [only_unreflected n a b L p]
  let y:=point (z k) (actual_regular k) (fun _ => false)
  change Andreief.ct ℚ k (extract k a b (volume (z k) (Q k)*factor (Q k) L y*RowBranching.weightedAlt y (row (P k) n p)))=0
  simp only [RowBranching.weightedAlt,AddMonoidHom.coe_mk,ZeroHom.coe_mk,mul_sum,map_sum]
  apply sum_eq_zero;intro σ _
  have h:=surviving_term n a b L p σ
  dsimp only at h
  rw [if_neg (fun e => hb.ne' e.2)] at h
  let V:=volume (z k) (Q k)*factor (Q k) L y
  let d:=RowBranching.scatter k (RowBranching.coords σ y)
  let f:=row (P k) n p (RowBranching.coords σ y)
  change extract k a b (V*d*f)=0 at h
  change Andreief.ct ℚ k (extract k a b (V*(((σ.sign:ℤ):Marked k)*d*f)))=0
  rcases Int.units_eq_one_or σ.sign with hs|hs <;> rw [hs]
  · simpa only [Units.val_one,Int.cast_one,one_mul,mul_assoc,map_zero] using congrArg (Andreief.ct ℚ k) h
  · simp only [Units.val_neg,Units.val_one,Int.cast_neg,Int.cast_one,neg_one_mul,neg_mul,mul_neg,map_neg,neg_eq_zero]
    simpa only [one_mul,mul_assoc,map_zero] using congrArg (Andreief.ct ℚ k) h
end
end GogMagog.GogGeneralTerminalUnmarked
