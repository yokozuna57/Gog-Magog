import GogMagog.GogGeneralRepresentation
import GogMagog.GogInitialBoundarySymmetry
import GogMagog.GogFaceStaircase

/-! The same marked finite first-row identity (3) supplies both the actual
R1 initial input and the frozen terminal face. The marking parameters are
held fixed in the reflection sum even when they depend on spectral variables. -/
namespace GogMagog.GogSharedInitial
open Finset ConcreteKernels ConcreteAlternation ConcreteWeight TowerReduction GogRowTransfer
open GogSpectralPropagation GogPhysicalEnumeration GogGeneralRepresentation MagogDeterminant
open IOTZProof Projection
open private mask_sign init_map pf_map edge_map from GogMagog.ConcreteAlternation
open private pairs from GogMagog.ConcreteKernels
open private mask_v normalized_fixed from GogMagog.EvenReflection
noncomputable section

def CappedPfaffian (m n : ℕ) (p q : Marked (n+2)) : Prop :=
  let k:=n+2
  let B:=wall m (n+1)
  initialWave p q n B (z k) (actual_regular k) =
    ∑ ε : Mask k, signedMask ε*initialTerm (fun i => branch (z k i) (ε i)) p q (2-B)

/-- The finite first-row identity on its regular P-locus, with Q allowed
to be any rational function of the coordinates. -/
def MarkedInitial (m n : ℕ) : Prop :=
  ∀ (p q : Marked (n+2)), (∀ i b, 1-p*(branch (z (n+2) i) b) ≠ 0) → CappedPfaffian m n p q

theorem actual (m n : ℕ) (h : MarkedInitial m n) : InitialAt m n := by
  let k:=n+2
  have reg (i : Fin k) (b : Bool) : 1-P k*branch (z k i) b ≠ 0 := by
    cases b
    · exact MarkedRegularity.P_denominator i
    · exact IOTZProof.reflected_P_denominator i
  have finite := h (P k) (Q k) reg
  unfold CappedPfaffian at finite
  unfold InitialAt
  dsimp only at finite ⊢
  rw [finite,alternant]
  apply sum_congr rfl
  intro ε _
  rw [mask_sign]
  congr 1
  simp only [initialTerm,pairs,ConcreteKernels.C,Reflection.E,Reflection.S,map_prod,map_mul,
    pf_map,edge_map,map_zpow₀,map_sub,map_one,map_add,mask_z,mask_Q,mask_P]
  rfl

private theorem mask_zero (k : ℕ) (hk : 0<k) (ε : Mask k) :
    maskAction k ε (initialFactor (z k) 0)=initialFactor (z k) 0 := by
  rcases Nat.even_or_odd k with ⟨r,e⟩|⟨r,e⟩
  · obtain rfl : k=2*r := by omega
    rw [A3_zero_coordinates r (by omega)]
    exact normalized_fixed _ _ _ _ (map_zero _) (mask_node_v _)
  · obtain rfl : k=2*r+1 := by omega
    exact mask_initialFactor_zero_odd r ε

private theorem scaled_arm {F : Type*} [Field F] (n : ℕ) (t q : F) (nt : t≠0) :
    (t*(1-t))^(n+1) * oneBody 1 q (2-((n+1:ℕ)+1:ℤ)) t =
      (t*(1-t)) * ((1-t)^(n+1)*(1-q*t)) := by
  have e : (2-((n+1:ℕ)+1:ℤ))= -(n:ℤ) := by omega
  rw [oneBody,e,zpow_neg,zpow_natCast,mul_pow,one_mul]
  have t1 : t^(n+1)*(t^n)⁻¹=t := by rw [pow_succ',mul_assoc,mul_inv_cancel₀ (pow_ne_zero _ nt),mul_one]
  linear_combination (1-t)^(n+1)*(1-t)*(1-q*t)*t1

/-- The m=0, P=1 first-row identity gives the whole terminal orbit for
every nonzero Q. No interpolation in Q is required for this implication. -/
theorem face (n : ℕ) (q : Marked (n+2)) (hq : q≠0)
    (h : CappedPfaffian 0 n 1 q) :
    GogFold.reflectedSum (z (n+2)) q = GogFold.target (n+2) := by
  apply (GogFaceStaircase.terminal_iff_minimal_extension n q hq).mpr
  let k:=n+2
  let x:=z k
  have wall0 : wall 0 (n+1)=((n+1:ℕ)+1:ℤ) := by simp [wall]
  unfold CappedPfaffian at h
  dsimp only at h
  rw [wall0] at h
  rw [h,altDet_expansion,mul_sum,mul_sum]
  apply sum_congr rfl
  intro ε _
  let t := fun i : Fin k => branch (x i) (ε i)
  let U := ∏ i,(x i*(1-x i))^(n+1)
  let V := ∏ i,Reflection.v (x i)
  let B : ℤ:=((n+1:ℕ)+1:ℤ)
  have inv (i : Fin k) : t i*(1-t i)=x i*(1-x i) := by
    cases b : ε i <;> simp [t,branch,b,mul_comm]
  have nt (i : Fin k) : t i≠0 := actual_regular k i _
  have nb (i : Fin k) : 1-t i≠0 := by
    cases b : ε i
    · exact (show 1-t i=1-x i by simp [t,b,branch]) ▸ actual_regular k i true
    · exact (show 1-t i=x i by simp [t,b,branch]) ▸ actual_regular k i false
  have inj : Function.Injective t := by
    intro i j e;by_contra ne
    apply (two_nodes i j ne).1
    change x i*(1-x i)=x j*(1-x j)
    rw [←inv i,←inv j,e]
  have nd : delta t ≠ 0 := prod_ne_zero_iff.mpr fun i _ => prod_ne_zero_iff.mpr fun j hj =>
    sub_ne_zero.mpr (inj.ne (mem_Ioi.mp hj).ne.symm)
  let φ := maskAction k ε
  have mapped (a : Marked k) : φ (initialFactor x a)=initialFactor t (φ a) := by
    rw [init_map]; simp only [φ,x,mask_z,t]
  have mapV : φ V=V := by simp only [V,φ,x,map_prod,mask_v]
  have vf := congrArg φ (GogInitialBoundarySymmetry.one_mul_volume k (by omega))
  change φ (initialFactor x 1 * V)=φ (initialFactor x 0) at vf
  rw [map_mul,mapV,mapped 1,map_one,mask_zero k (by omega)] at vf
  have A : U * (∏ i, oneBody 1 q (2-B) (t i)) =
      V*(∏ i,(1-t i)^(n+1)*(1-q*t i)) := by
    unfold U V
    simp only [←prod_mul_distrib]
    apply prod_congr rfl;intro i _
    change (x i*(1-x i))^(n+1)*_=(x i*(1-x i))*_
    rw [←inv i]
    exact scaled_arm n (t i) q (nt i)
  change U*(signedMask ε*initialTerm t 1 q (2-B))=initialFactor x 0*
    ((signedMask ε*delta t)*∏ i,(1-t i)^(n+1)*(1-q*t i))
  rw [initialTerm_factor _ _ _ _ nd (by simpa using nb),seed]
  calc
    _ = signedMask ε*delta t*initialFactor t 1*(U*∏ i,oneBody 1 q (2-B) (t i)) := by ring
    _ = _ := by rw [A,←vf];ring

theorem frozen (n : ℕ) (h : MarkedInitial 0 n) :
    GogFold.frozenSum (z (n+2)) 0 true=GogFold.target (n+2) := by
  let x:=z (n+2)
  let q := (1-x 0)⁻¹
  have nq : 1-x 0≠0 := MarkedRegularity.branch_ne_zero _ true
  have reg (i : Fin (n+2)) (b : Bool) : 1-1*branch (x i) b≠0 := by
    cases b
    · simpa [branch] using (actual_regular (n+2) i true)
    · simpa [branch] using (actual_regular (n+2) i false)
  have e := face n q (inv_ne_zero nq) (h 1 q reg)
  exact (GogFold.frozen_eq x 0 true (MarkedRegularity.branch_ne_zero _ false) nq).symm.trans e

end
end GogMagog.GogSharedInitial
