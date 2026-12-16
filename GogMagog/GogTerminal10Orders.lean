import GogMagog.GogGeneralTerminalUnmarked
import GogMagog.MagogRowOrder

/-! Reduction of the actual terminal projection, with its two integer Laurent
indices, to its unmarked-right nonnegative left coefficients. -/
namespace GogMagog.GogTerminalOrders
open Finset GogGeneralTerminalWave GogGeneralRepresentation GogMarkedReflection
open GogOriginSupport GogReflectedRows GogRowTransfer GogMarkedRows GogPhysicalTransfer
open MagogDeterminant RowBranching GogPathJet TowerReduction ConcreteWeight
open RationalTowerResidue ParameterCoefficient RationalResidueDerivative
open private one_order from GogMagog.GogGeneralTerminalWave
open private expand_Z from GogMagog.MagogRationalRows
open private coeff from GogMagog.GogGeneralRepresentation
open private mask_sign from GogMagog.ConcreteAlternation
open private monomial_at_one from GogMagog.PhysicalMoments
noncomputable section

private theorem as_ct (n : ℕ) (r : RatFunc (Spectral n)) (b : ℤ) :
    atCoeff 1 b r = atCoeff 0 0 (RatFunc.X^(-b)*RatFunc.laurent 1 r) := by
  change (expand 1 r).coeff b = (expand 0 _).coeff 0
  rw [map_mul,map_zpow₀,expand_Z,←RatFunc.single_zpow,LaurentPair.translate]
  simp [expand]

private theorem negative_q {n : ℕ} (ε : Fin n → Bool) (σ : Equiv.Perm (Fin n))
    (e : Fin n → ℤ) (j : Fin n → ℕ) (b : ℤ) (hb : b<0) :
    Andreief.ct ℚ n (atCoeff 1 b (markedTerm ℚ ε σ e j 0))=0 := by
  let x := variableAt ℚ (n+1)
  let y := fun i : Fin n => x i.succ
  let q := x 0+1
  have hq : Germ q (1:ℚ) := by simpa [q,x] using (Germ.coord (K:=ℚ) (0:Fin (n+1))).add (Germ.one (n+1))
  have hy (i : Fin n) : Germ (y i) (0:ℚ) := Germ.coord i.succ
  obtain ⟨f,a,hf,ef⟩ := term_factors y q 1 hq hy ε σ e j
  let d : Fin (n+1) → ℤ := Fin.cons (-b) (powers ε e j)
  have van := constantTerm_zero hf d ⟨0,by simpa [d] using neg_pos.mpr hb⟩
  rw [as_ct n]
  change Andreief.ct ℚ (n+1) (RatFunc.X^(-b)*RatFunc.laurent 1 (markedTerm ℚ ε σ e j 0))=0
  have tr : RatFunc.laurent 1 (markedTerm ℚ ε σ e j 0) = termAt y q ε σ e j := by
    rw [markedTerm,pow_zero,one_mul]
    have eq := term_map (RatFunc.laurent (1:Spectral n)).toRingHom
      (fun i => RatFunc.C (variableAt ℚ n i)) RatFunc.X ε σ e j
    change RatFunc.laurent 1 (termAt _ _ _ _ _ _) = _ at eq
    rw [eq]
    simp only [RatFunc.laurent_C,RatFunc.laurent_X,map_one,AlgHom.toRingHom_eq_coe,
      AlgHom.coe_toRingHom];rfl
  rw [tr,ef]
  convert van using 2
  rw [GogOriginSupport.monomial,Fin.prod_univ_succ]; change x 0^(-b)*((∏ i,y i^powers ε e j i)*f)=(x 0^(-b)*(∏ i,y i^powers ε e j i))*f
  ring

private theorem negative_order (n : ℕ) (a b : ℤ) (neg : a<0 ∨ b<0) (L : ℤ) (p : GogMarkedRows.Row)
    (ε : Projection.Mask (n+1)) (σ : Equiv.Perm (Fin (n+1))) :
    let k:=n+1
    let y:=point (z k) (actual_regular k) ε
    let u:=coords σ y
    Andreief.ct ℚ k (coeff k a b (volume (z k) (Q k)*factor (Q k) L y*scatter k u*row (P k) n p u))=0 := by
  intro k y u
  let x := fun i : Fin k => (RatFunc.C (variableAt ℚ k i) : RatFunc (Spectral k))
  have hx : regular x := by
    intro i bit
    have h := actual_regular k i bit
    have eq : RatFunc.C (branch (x i) bit)=branch (z k i) bit := by cases bit <;> simp [branch,x,z]
    exact fun ne => h (eq.symm.trans (ne ▸ map_zero RatFunc.C))
  change Andreief.ct ℚ k (atCoeff 1 b (atCoeff 1 a _))=0
  by_cases left : a<0
  · have h := one_order x hx RatFunc.X L p ε σ
    dsimp only at h
    change volume (z k) (Q k)*factor (Q k) L y*scatter k u*row (P k) n p u = _ at h
    rw [h,MagogFloorJet.atCoeff_C_mul]
    have reg (r : RatFunc (Spectral k)) : atCoeff 1 a (resolvent r)=0 := by
      change (expand (1:RatFunc (Spectral k)) _).coeff a=0
      rw [resolvent,MagogFloorJet.resolvent_series,PowerSeries.coeff_coe,if_pos left]
    rw [reg,mul_zero,map_zero,map_zero]
  · have be := neg.resolve_left left
    have h := ordered_jet x hx RatFunc.X L p ε σ a.toNat
    dsimp only at h
    change atCoeff (1:RatFunc (Spectral k)) (a.toNat:ℤ) (volume (z k) (Q k)*factor (Q k) L y*scatter k u*row (P k) n p u)=_ at h
    rw [Int.toNat_of_nonneg (le_of_not_gt left)] at h
    rw [h]
    split
    · have van := negative_q ε σ (fun i => p (σ.symm i)-L-(jetIndex σ a.toNat i:ℤ))
        (jetIndex σ a.toNat) b be
      simpa only [markedTerm,pow_zero,one_mul,raw,x] using van
    · simp

/-- The original terminal density, with any orders in Z, has vanishing
spectral constant term if either mark order is negative. -/
theorem physical_negative (n : ℕ) (a b : ℤ) (neg : a<0 ∨ b<0) (L : ℤ) (p : GogMarkedRows.Row) :
    let k:=n+1
    Andreief.ct ℚ k (coeff k a b (volume (z k) (Q k) * Phi (P k) (Q k) L (z k) (actual_regular k) p))=0 := by
  intro k
  simp only [Phi,weightedAlt,AddMonoidHom.coe_mk,ZeroHom.coe_mk,mul_sum,map_sum]
  apply sum_eq_zero;intro ε _
  apply sum_eq_zero;intro σ _
  let y := point (z k) (actual_regular k) ε
  let u := coords σ y
  let V := volume (z k) (Q k)
  let F := factor (Q k) L y
  let D := scatter k u
  let r := row (P k) n p u
  let T := (Andreief.ct ℚ k).comp (coeff k a b)
  change T (V * ((signedMask ε * F) * (((σ.sign:ℤ):Marked k) * D * r)))=0
  have zero := negative_order n a b neg L p ε σ
  change T (V*F*D*r)=0 at zero
  have ms := mask_sign ε (1:Marked k)
  change Projection.signed (Projection.oddMask ε) 1=signedMask ε*1 at ms
  rw [mul_one] at ms
  have ss : signedMask (K:=Marked k) ε=1 ∨ signedMask (K:=Marked k) ε= -1 := by
    rw [←ms];cases Projection.oddMask ε <;> simp [Projection.signed]
  rcases ss with hs|hs <;> rcases Int.units_eq_one_or σ.sign with eq|eq <;>
    rw [hs,eq] <;> simp only [Units.val_neg,Units.val_one,Int.cast_neg,Int.cast_one,neg_one_mul,one_mul,
      neg_mul,mul_neg,neg_neg,map_neg,neg_eq_zero,mul_assoc] at zero ⊢ <;> exact zero

private theorem negative_poly {F : Type*} [Field F] (a : ℤ) (ha : a<0) (d : ℕ) :
    atCoeff (1:F) a (RatFunc.X^d)=0 := by
  have eq : RatFunc.X^d= algebraMap (Polynomial F) (RatFunc F) (Polynomial.X^d) := by simp
  rw [eq]
  change ((RatFunc.laurent 1 (algebraMap _ _ _) : RatFunc F) : LaurentSeries F).coeff a=0
  rw [RatFunc.laurent_algebraMap]
  change (((Polynomial.taylor 1 (Polynomial.X^d) : Polynomial F) : RatFunc F) : LaurentSeries F).coeff a=0
  rw [←RatFunc.coe_coe,PowerSeries.coeff_coe,if_pos ha]

/-- The finite terminal completion polynomial is constant in its right mark;
it has no negative left mark. -/
theorem completion_zero (n : ℕ) (p : GogMarkedRows.Row) (a b : ℤ) (skip : a<0 ∨ b≠0) :
    coeff 0 a b (terminal (P 0) n p)=0 := by
  change atCoeff 1 b (atCoeff 1 a (∑ A : TerminalCompletion.Completion (n+1) p,
    (RatFunc.X:RatFunc (RatFunc ℚ))^TerminalCompletion.leftOnes A))=0
  simp only [map_sum]
  apply sum_eq_zero; intro A _
  by_cases left : a<0
  · rw [negative_poly a left,map_zero]
  · have eq := monomial_at_one (1:RatFunc ℚ) (TerminalCompletion.leftOnes A) a.toNat
    simp only [map_one,one_mul,mul_one,Int.toNat_of_nonneg (le_of_not_gt left)] at eq
    rw [eq, ←show RatFunc.C ((TerminalCompletion.leftOnes A).choose a.toNat:ℚ) =
        ((TerminalCompletion.leftOnes A).choose a.toNat:RatFunc ℚ) by simp,
        WallMomentExchange.coeff_C,if_neg (skip.resolve_left left)]

/-- To prove the actual terminal projection for all signed orders it suffices
to prove precisely its unmarked-right, nonnegative-left coefficients. -/
theorem terminalAt_of_nonnegative (n : ℕ) (L : ℤ) (p : GogMarkedRows.Row)
    (base : ∀ a : ℕ,
      Andreief.ct ℚ (n+2) (extract (n+2) a 0 (volume (z (n+2)) (Q (n+2)) *
        Phi (P _) (Q _) L (z _) (actual_regular _) p)) =
      residueScale (n+1)*(show ℚ from extract 0 a 0 (terminal (P 0) (n+1) p))) :
    TerminalAt n L p := by
  intro a b
  by_cases h : a<0 ∨ b<0
  · rw [physical_negative (n+1) a b h L p,completion_zero _ _ _ _ (h.imp_right ne_of_lt),mul_zero]
  · have ha : 0≤a := by omega
    have hb : 0≤b := by omega
    by_cases be : b=0
    · subst b
      simpa only [extract,coeff,AddMonoidHom.comp_apply,Int.toNat_of_nonneg ha,Nat.cast_zero] using base a.toNat
    · have pos : 0<b.toNat := by omega
      have ez := GogGeneralTerminalUnmarked.right_positive (n+1) a.toNat b.toNat pos L p
      change Andreief.ct ℚ (n+2) (coeff (n+2) (a.toNat:ℤ) (b.toNat:ℤ) _)=0 at ez
      rw [Int.toNat_of_nonneg ha,Int.toNat_of_nonneg hb] at ez
      rw [ez,completion_zero _ _ _ _ (.inr be),mul_zero]

end
end GogMagog.GogTerminalOrders
