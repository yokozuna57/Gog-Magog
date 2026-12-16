import GogMagog.GogInitialAllWidths
import GogMagog.GogPathJet

/-! Expansion of the actual arbitrary-rank terminal wave at the left
mark into the physical permutation and reflection terms of (4). -/
namespace GogMagog.GogGeneralTerminalWave
open Finset GogMarkedRows GogRowTransfer GogGeneralRepresentation GogReflectedRows
open GogPhysicalFirstProjection RowBranching MagogDeterminant ParameterCoefficient
open GogMarkedReflection GogPathJet Reflection
open private pairs from GogMagog.ConcreteKernels
open private pair from GogMagog.GogReflectedRows
open private row_ordered from GogMagog.GogPhysicalFirstRow
open private scatter_point from GogMagog.GogPhysicalFirstProjection
open private scatter_pair from GogMagog.GogCapFold
open private pair_list from GogMagog.GogFrozenPermutation
noncomputable section
variable {F : Type*} [Field F] {k : ℕ}

private theorem vol_map {K : Type*} [Field K] (φ : F →+* K) (x : Fin k → F) (q : F) :
    φ (volume x q)=volume (fun i => φ (x i)) (φ q) := by
  have ho (a b : F) (j : ℕ) : φ (OrbitRows.hom a b j)=OrbitRows.hom (φ a) (φ b) j := by
    induction j with
    | zero => simp [OrbitRows.hom]
    | succ j ih => simp [OrbitRows.hom,ih]
  have det : φ (Matrix.of (fun (i j : Fin k) => OrbitRows.g (x i) j.val)).det =
      (Matrix.of (fun (i j : Fin k) => OrbitRows.g (φ (x i)) j.val)).det := by
    rw [RingHom.map_det];apply congrArg Matrix.det;ext i j
    simp only [RingHom.mapMatrix_apply,Matrix.map_apply,Matrix.of_apply,OrbitRows.g,OrbitRows.pos,
      OrbitRows.neg,ho,map_div₀,map_sub,map_one]
  simp only [volume,det,pairs,Reflection.E,Reflection.D,map_prod,map_div₀,map_mul,map_sub,map_one,map_add]

private def regC (x : Fin k → F) (hx : regular x) : regular (fun i => RatFunc.C (x i)) := by
  intro i b;cases b
  · exact (map_ne_zero RatFunc.C).mpr (hx i false)
  · simpa only [branch,map_sub,map_one] using (map_ne_zero (RatFunc.C : F →+* RatFunc F)).mpr (hx i true)

def jetIndex {n : ℕ} (σ : Equiv.Perm (Fin (n+1))) (a : ℕ) (i : Fin (n+1)) :=
  if i=σ 0 then a else 0

def raw {n : ℕ} (x : Fin (n+1) → F) (q : F) (L : ℤ) (p : GogMarkedRows.Row)
    (ε : Fin (n+1) → Bool) (σ : Equiv.Perm (Fin (n+1))) (a : ℕ) :=
  termAt x q ε σ (fun i => p (σ.symm i)-L-(jetIndex σ a i:ℤ)) (jetIndex σ a)

private def tag (p : GogMarkedRows.Row) (u : F) := if p 0=1 then u⁻¹-1 else 0

private theorem raw_jet {n : ℕ} (x : Fin (n+1) → F) (hx : regular x) (q : F) (L : ℤ)
    (p : GogMarkedRows.Row) (ε : Fin (n+1) → Bool) (σ : Equiv.Perm (Fin (n+1))) (a : ℕ) :
    raw x q L p ε σ 0*(tag p (branch (x (σ 0)) (ε (σ 0))))^a =
      if p 0=1 ∨ a=0 then raw x q L p ε σ a else 0 := by
  by_cases ha : a=0
  · subst a;simp
  by_cases hp : p 0=1
  · rw [if_pos (Or.inl hp),tag,if_pos hp]
    let t := fun i => branch (x i) (ε i)
    let u := t (σ 0)
    change raw x q L p ε σ 0*(u⁻¹-1)^a=_
    have zprod : (u⁻¹-1)^a = ∏ i : Fin (n+1), ((t i)⁻¹-1)^(jetIndex σ a i) := by
      rw [prod_eq_single (σ 0)]
      · simp [u,jetIndex]
      · intro i _ ne;simp [jetIndex,ne]
      · simp
    rw [zprod,raw,raw,termAt,termAt,mul_assoc,←prod_mul_distrib]
    congr 1
    apply prod_congr rfl;intro i _
    simp only [jetIndex,ite_self,Nat.cast_zero,sub_zero,zero_add,pow_one]
    let j := if i=σ 0 then a else 0
    have nn : t i≠0 := hx i _
    have eq : (t i)⁻¹-1=(t i)⁻¹*(1-t i) := by field_simp
    change (t i)^(p (σ.symm i)-L)*(1-t i)*(1-q*t i)*((t i)⁻¹-1)^j =
      (t i)^(p (σ.symm i)-L-(j:ℤ))*(1-t i)^(j+1)*(1-q*t i)
    rw [eq,mul_pow,zpow_sub₀ nn (p (σ.symm i)-L) (j:ℤ),zpow_natCast,div_eq_mul_inv,inv_pow,pow_succ]
    ring
  · simp [tag,hp,ha]

private theorem one_order {n : ℕ} (x : Fin (n+1) → F) (hx : regular x) (q : F) (L : ℤ)
    (p : GogMarkedRows.Row) (ε : Fin (n+1) → Bool) (σ : Equiv.Perm (Fin (n+1))) :
    let z:=fun i => RatFunc.C (x i)
    let y:=point z (regC x hx) ε
    let u:=coords σ y
    volume z (RatFunc.C q)*factor (RatFunc.C q) L y*scatter (n+1) u*row RatFunc.X n p u =
      RatFunc.C (raw x q L p ε σ 0)*resolvent (tag p (branch (x (σ 0)) (ε (σ 0)))) := by
  intro z y u
  let t:=fun i => branch (x i) (ε i)
  have yc (i) : (y i:RatFunc F)=RatFunc.C (t i) := by
    change branch (RatFunc.C (x i)) (ε i)=RatFunc.C (branch (x i) (ε i))
    cases ε i <;> simp [branch]
  have uc (i : Fin (n+1)) : (u i:RatFunc F)=RatFunc.C (t (σ i)) := by
    simpa only [u,coords,dif_pos i.isLt] using yc (σ i)
  have u0 : (u 0:RatFunc F)=RatFunc.C (t (σ 0)) := uc 0
  have us (i : Fin n) : (u (i.val+1):RatFunc F)=RatFunc.C (t (σ i.succ)) := uc i.succ
  have row' : row RatFunc.X n p u = RatFunc.C (∏ i, (t i)^(p (σ.symm i)))*resolvent (tag p (t (σ 0))) := by
    have pr := Equiv.prod_comp σ (fun i => (t i)^(p (σ.symm i)))
    simp only [Equiv.symm_apply_apply] at pr
    rw [←pr,Fin.prod_univ_succ,row_ordered,u0]
    simp only [us,←map_zpow₀,←map_prod]
    by_cases hp : p 0=1
    · rw [if_pos hp,GogPathJet.firstWave _ (hx _ _),tag,if_pos hp]
      simp only [Fin.val_zero,Fin.val_succ,hp,zpow_one,map_mul]
      change RatFunc.C (t (σ 0))*resolvent ((t (σ 0))⁻¹-1)*_ = _
      ring
    · rw [if_neg hp,tag,if_neg hp];simp [resolvent]
  have sc : scatter (n+1) u=RatFunc.C (pair (t ∘ σ) D) := by
    rw [scatter_point,show FH.scatter (n+1) (fun i => (u i:RatFunc F))=_ from scatter_pair _ _]
    simp only [uc,GogFold.pair,pair,Function.comp_apply,D,map_prod,map_add,map_mul,map_sub,map_one]
  have fac : factor (RatFunc.C q) L y=RatFunc.C (pair t E *
      (∏ i,(t i)^(-L)*(1-q*t i))*(∏ i,(1-t i))) := by
    rw [factor,GogWaveFactors.base,tuple,←pair_list]
    simp only [tuple,List.map_ofFn,List.prod_ofFn,Function.comp_apply,GogWaveFactors.single,yc,
      GogFold.pair,pair,E,map_prod,map_mul,map_sub,map_one,map_zpow₀]
  rw [←vol_map RatFunc.C x q,fac,sc,row',←mul_assoc,←map_mul,←map_mul,←map_mul]
  congr 2
  have cm : core x q ε σ=pair (t ∘ σ) D*pair t E*volume x q := by
    dsimp only [core,volume,t,pair,pairs];ring
  simp only [raw,termAt,jetIndex,ite_self,Nat.cast_zero,sub_zero,zero_add,pow_one,cm]
  change volume x q*(pair t E*(∏ i,t i^(-L)*(1-q*t i))*(∏ i,(1-t i)))*pair (t ∘ σ) D*
    (∏ i,t i^(p (σ.symm i)))=(pair (t ∘ σ) D*pair t E*volume x q)*
      ∏ i,t i^(p (σ.symm i)-L)*(1-t i)*(1-q*t i)
  have f (i : Fin (n+1)) : t i^(p (σ.symm i)-L)=t i^(p (σ.symm i))*t i^(-L) := by
    rw [←zpow_add₀ (hx i _)];rfl
  simp only [show (fun i => branch (x i) (ε i))=t from rfl,f,prod_mul_distrib,volume,div_eq_mul_inv]
  ring

/-- Exact P−1 jet of every individual permutation and reflection term of
the actual terminal projector. Exponents are assigned in the correct
permuted order, with the whole left jet carried by the first particle. -/
theorem ordered_jet {n : ℕ} (x : Fin (n+1) → F) (hx : regular x) (q : F) (L : ℤ)
    (p : GogMarkedRows.Row) (ε : Fin (n+1) → Bool) (σ : Equiv.Perm (Fin (n+1))) (a : ℕ) :
    let z:=fun i => RatFunc.C (x i)
    let y:=point z (regC x hx) ε
    let u:=coords σ y
    atCoeff 1 (a:ℤ) (volume z (RatFunc.C q)*factor (RatFunc.C q) L y*scatter (n+1) u*row RatFunc.X n p u) =
      if p 0=1 ∨ a=0 then raw x q L p ε σ a else 0 := by
  intro z y u
  rw [one_order x hx q L p ε σ,MagogFloorJet.atCoeff_C_mul]
  have r := MagogFloorJet.resolvent_coeff (tag p (branch (x (σ 0)) (ε (σ 0)))) a
  change atCoeff (1:F) (a:ℤ) (resolvent (tag p (branch (x (σ 0)) (ε (σ 0)))))=_ at r
  rw [r,raw_jet x hx q L p ε σ a]

open TowerReduction ConcreteWeight RationalTowerResidue
open private mask_sign from GogMagog.ConcreteAlternation

private theorem actual_order_zero (n a b : ℕ) (L : ℤ) (p : GogMarkedRows.Row)
    (ε : Projection.Mask (n+1)) (σ : Equiv.Perm (Fin (n+1))) (he : ∃ i, ε i=true) :
    let k:=n+1
    let y:=point (z k) (actual_regular k) ε
    let u:=coords σ y
    Andreief.ct ℚ k (extract k a b (volume (z k) (Q k)*factor (Q k) L y*scatter k u*row (P k) n p u))=0 := by
  intro k y u
  let x := fun i : Fin k => (RatFunc.C (variableAt ℚ k i) : RatFunc (Spectral k))
  have hx : regular x := by
    intro i bit
    have h := actual_regular k i bit
    have eq : RatFunc.C (branch (x i) bit)=branch (z k i) bit := by cases bit <;> simp [branch,x,z]
    exact fun ne => h (eq.symm.trans (ne ▸ map_zero RatFunc.C))
  have h := ordered_jet x hx RatFunc.X L p ε σ a
  dsimp only at h
  change atCoeff (1:RatFunc (Spectral k)) (a:ℤ) (volume (z k) (Q k)*factor (Q k) L y*scatter k u*row (P k) n p u) = _ at h
  change Andreief.ct ℚ k (atCoeff (1:Spectral k) (b:ℤ) (atCoeff (1:RatFunc (Spectral k)) (a:ℤ) _))=0
  rw [h]
  split
  · have vanish := marked_reflected_zero (K:=ℚ) ε σ (fun i => p (σ.symm i)-L-(jetIndex σ a i:ℤ))
        (jetIndex σ a) 0 b he
    simpa only [markedTerm,pow_zero,one_mul,raw,x] using vanish
  · simp

/-- A nonidentity reflection contributes zero after the two ordered mark
extractions for the actual purpose-built spectral volume and physical wave. -/
theorem reflected_mask_zero (n a b : ℕ) (L : ℤ) (p : GogMarkedRows.Row) (ε : Projection.Mask (n+1))
    (he : ∃ i, ε i=true) :
    let k:=n+1
    let y:=point (z k) (actual_regular k) ε
    Andreief.ct ℚ k (extract k a b (volume (z k) (Q k)*factor (Q k) L y*weightedAlt y (row (P k) n p)))=0 := by
  intro k y
  simp only [weightedAlt,AddMonoidHom.coe_mk,ZeroHom.coe_mk,mul_sum,map_sum]
  apply sum_eq_zero;intro σ _
  have z := actual_order_zero n a b L p ε σ he
  let V:=volume (ConcreteWeight.z k) (Q k)*factor (Q k) L y
  let d:=scatter k (coords σ y)
  let r:=row (P k) n p (coords σ y)
  change Andreief.ct ℚ k (extract k a b (V*(((σ.sign:ℤ):Marked k)*d*r)))=0
  change Andreief.ct ℚ k (extract k a b (V*d*r))=0 at z
  rcases Int.units_eq_one_or σ.sign with hs|hs <;> rw [hs]
  · simpa only [Units.val_one,Int.cast_one,one_mul,mul_assoc] using z
  · simp only [Units.val_neg,Units.val_one,Int.cast_neg,Int.cast_one,neg_one_mul,neg_mul,mul_neg,map_neg]
    simpa only [mul_assoc,one_mul,neg_eq_zero] using z

/-- All nonidentity masks are removed from the actual terminal comparison
in every rank and for both arbitrary Taylor orders. -/
theorem only_unreflected (n a b : ℕ) (L : ℤ) (p : GogMarkedRows.Row) :
    let k:=n+1
    let x:=z k
    let P:=ConcreteWeight.P k
    let Q:=ConcreteWeight.Q k
    let y:=point x (actual_regular k) (fun _ => false)
    Andreief.ct ℚ k (extract k a b (volume x Q*Phi P Q L x (actual_regular k) p)) =
      Andreief.ct ℚ k (extract k a b (volume x Q*factor Q L y*weightedAlt y (row P n p))) := by
  classical
  intro k x P Q y
  simp only [Phi,mul_sum,map_sum]
  rw [sum_eq_single (fun _ : Fin k => false)]
  · simp only [signedMask,sign,Bool.false_eq_true,if_false,prod_const_one,one_mul,mul_assoc]
    rfl
  · intro ε _ ne
    have he : ∃ i,ε i=true := by
      by_contra! h
      apply ne;funext i;cases e : ε i <;> simp_all
    have hs := mask_sign ε (1:Marked k)
    change Projection.signed (Projection.oddMask ε) 1=signedMask ε*1 at hs
    rw [mul_one] at hs
    rw [←hs]
    have g := reflected_mask_zero n a b L p ε he
    dsimp only at g
    cases Projection.oddMask ε
    · simpa only [Projection.signed,if_false,Bool.false_eq_true,one_mul,mul_assoc] using g
    · simp only [Projection.signed,if_true,neg_one_mul,neg_mul,mul_neg,map_neg,neg_eq_zero]
      simpa only [mul_assoc,one_mul] using g
  · simp

end
end GogMagog.GogGeneralTerminalWave
