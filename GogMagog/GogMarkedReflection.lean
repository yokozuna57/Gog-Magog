import GogMagog.GogReflectedRows

/-! Include Q−1 as an outer Laurent coordinate. The Q Taylor coefficient
is taken before all spectral residues, exactly as in the marked moment.
The power Q^t can be the complete right-wall statistic of a physical path. -/
namespace GogMagog.GogMarkedReflection
open Finset GogOriginSupport GogReflectedRows RationalTowerResidue ParameterCoefficient
open MagogDeterminant OrbitRows Reflection
open private pair from GogMagog.GogReflectedRows
open private expand_Z from GogMagog.MagogRationalRows
noncomputable section
variable {K F : Type*} [Field K] [Field F] {n : ℕ}

theorem term_map (φ : K →+* F) (x : Fin n → K) (Q : K) (ε : Fin n → Bool)
    (σ : Equiv.Perm (Fin n)) (e : Fin n → ℤ) (j : Fin n → ℕ) :
    φ (termAt x Q ε σ e j) = termAt (fun i => φ (x i)) (φ Q) ε σ e j := by
  have br (u : K) (b : Bool) : φ (branch u b)=branch (φ u) b := by cases b <;> simp [branch]
  have ho (a b : K) (i : ℕ) : φ (hom a b i)=hom (φ a) (φ b) i := by
    induction i with
    | zero => simp [hom]
    | succ i ih => simp [hom,ih]
  have det : φ (Matrix.of (fun (i j : Fin n) => g (x i) j.val)).det =
      (Matrix.of (fun (i j : Fin n) => g (φ (x i)) j.val)).det := by
    rw [RingHom.map_det];apply congrArg Matrix.det;ext i j
    simp only [RingHom.mapMatrix_apply,Matrix.map_apply,Matrix.of_apply,g,pos,neg,ho,map_div₀,map_sub,map_one]
  simp only [termAt,core,pair,D,E,Function.comp_apply,map_mul,map_sub,map_add,map_prod,
    map_div₀,map_one,map_pow,map_zpow₀,det,br]

theorem coefficient_as_ct (r : RatFunc F) (b : ℕ) :
    atCoeff 1 (b:ℤ) r = atCoeff 0 0
      (RatFunc.X^(-(b:ℤ))*(RatFunc.laurent 1 r)) := by
  change (RationalResidueDerivative.expand 1 r).coeff (b:ℤ) =
    (RationalResidueDerivative.expand 0 _).coeff 0
  rw [map_mul,map_zpow₀,expand_Z,←RatFunc.single_zpow,LaurentPair.translate]
  simp [RationalResidueDerivative.expand]

variable (K) in
def markedTerm (ε : Fin n → Bool) (σ : Equiv.Perm (Fin n)) (e : Fin n → ℤ) (j : Fin n → ℕ)
    (t : ℕ) : RatFunc (tower K n).carrier :=
  RatFunc.X^t*termAt (fun i => RatFunc.C (variableAt K n i)) RatFunc.X ε σ e j

/-- All nonidentity reflection terms vanish after extraction of *any*
coefficient of Q−1 and any initial path weight Q^t. -/
theorem marked_reflected_zero (ε : Fin n → Bool) (σ : Equiv.Perm (Fin n))
    (e : Fin n → ℤ) (j : Fin n → ℕ) (t b : ℕ) (h : ∃ i,ε i=true) :
    Andreief.ct K n (atCoeff 1 (b:ℤ) (markedTerm K ε σ e j t))=0 := by
  let x := variableAt K (n+1)
  let y := fun i : Fin n => x i.succ
  let q := x 0+1
  have hq : Germ q (1:K) := by simpa [q,x] using (Germ.coord (K:=K) (0:Fin (n+1))).add (Germ.one (n+1))
  have hy (i : Fin n) : Germ (y i) (0:K) := Germ.coord i.succ
  obtain ⟨f,a,hf,ef⟩ := term_factors y q 1 hq hy ε σ e j
  let d : Fin (n+1) → ℤ := Fin.cons (-(b:ℤ)) (powers ε e j)
  obtain ⟨i,hi⟩ := h
  have pos : ∃ i,0<d i := ⟨i.succ,by simp [d,powers,hi]⟩
  have vanish := constantTerm_zero ((hq.pow t).mul hf) d pos
  rw [coefficient_as_ct]
  change Andreief.ct K (n+1) (RatFunc.X^(-(b:ℤ))*RatFunc.laurent 1 (markedTerm K ε σ e j t))=0
  have translated : RatFunc.laurent 1 (markedTerm K ε σ e j t) = q^t*termAt y q ε σ e j := by
    rw [markedTerm,map_mul,map_pow]
    have z := term_map (RatFunc.laurent (1:(tower K n).carrier)).toRingHom
      (fun i => RatFunc.C (variableAt K n i)) RatFunc.X ε σ e j
    change RatFunc.laurent 1 (termAt _ _ _ _ _ _) = _ at z
    rw [z]
    simp only [RatFunc.laurent_C,RatFunc.laurent_X,map_one,AlgHom.toRingHom_eq_coe,
      AlgHom.coe_toRingHom];rfl
  rw [translated,ef]
  convert vanish using 2
  rw [monomial,Fin.prod_univ_succ]
  change x 0^(-(b:ℤ))*(q^t*((∏ i,y i^powers ε e j i)*f)) =
    (x 0^(-(b:ℤ))*(∏ i,y i^powers ε e j i))*(q^t*f)
  ring

end
end GogMagog.GogMarkedReflection
