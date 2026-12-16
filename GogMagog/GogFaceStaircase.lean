import GogMagog.GogFrozenPermutation
import GogMagog.GogSpectralPropagation
import GogMagog.TerminalAlternant

/-! The reflected terminal determinant and the minimal physical row at any width. -/
namespace GogMagog.GogFaceStaircase
open Finset RowBranching ConfluentCauchy GogFold OrbitRows
open GogPhysicalEnumeration GogPhysicalTransfer GogPhysicalSplit GogMarkedRows
open GogRowTransfer GogSpectralPropagation MagogDeterminant
open private hom_scale diff_hom from GogMagog.OrbitRows
open private pair_list from GogMagog.GogFrozenPermutation
noncomputable section
variable {K : Type*} [Field K]

private theorem hom_swap (a b : K) (j : ℕ) : hom a b j = hom b a j := by
  by_cases h : a = b
  · simp [h]
  · apply mul_left_cancel₀ (sub_ne_zero.mpr h)
    linear_combination diff_hom a b j + diff_hom b a j

private theorem reflected_entry (n j : ℕ) (hj : j ≤ n) (t : Kˣ) :
    clearEntry n j (1-(t:K)) =
      (t:K)^n * ((-1:K)^j * hom (t:K) (1-(t:K)⁻¹) j) := by
  rw [clearEntry,sub_sub_cancel]
  have a : 1-(t:K) = (-(t:K))*(1-(t:K)⁻¹) := by field_simp;ring
  have b : -(t:K)^2 = (-(t:K))*(t:K) := by ring
  rw [a,b,hom_scale,hom_swap (1-(t:K)⁻¹),neg_eq_neg_one_mul (t:K),mul_pow]
  have e : (t:K)^(n-j)*(t:K)^j=(t:K)^n := by rw [←pow_add,Nat.sub_add_cancel hj]
  linear_combination (-1:K)^j * hom (t:K) (1-(t:K)⁻¹) j * e

/-- Complementing the terminal coordinates turns the cleared determinant into the
unrestricted staircase wave. The only sign is the product of the column signs. -/
theorem determinant_staircase (n : ℕ) (x : Fin (n+1) → Kˣ) :
    (Matrix.of (fun i j : Fin (n+1) => clearEntry n j.val (1-(x i:K)))).det =
      (-1:K)^((n+1).choose 2) * psi x rho := by
  let H : Matrix (Fin (n+1)) (Fin (n+1)) K :=
    Matrix.of fun i j => hom (x i:K) (1-(x i:K)⁻¹) j.val
  let C : Matrix (Fin (n+1)) (Fin (n+1)) K := Matrix.of fun i j => (-1:K)^j.val * H i j
  have M : Matrix.of (fun i j : Fin (n+1) => clearEntry n j.val (1-(x i:K))) =
      Matrix.of (fun i j => (x i:K)^n * C i j) := by
    ext i j
    exact reflected_entry n j.val (Fin.is_le j) (x i)
  have sc : (∏ j : Fin (n+1), (-1:K)^j.val) = (-1:K)^((n+1).choose 2) := by
    rw [prod_pow_eq_pow_sum]
    congr 1
    calc
      _ = ∑ j ∈ range (n+1), j := Fin.sum_univ_eq_sum_range id (n+1)
      _ = _ := by rw [sum_range_id,Nat.choose_two_right]
  rw [M,Matrix.det_mul_column,show C.det=(∏ j : Fin (n+1), (-1:K)^j.val)*H.det from
    Matrix.det_mul_row _ _,sc,staircase_determinant]
  simp only [Nat.add_sub_cancel]
  change _ = _ * (_ * H.det)
  ring

private def stair (w : ℕ) : GogMarkedRows.Row := fun j => if j≤w then (j:ℤ)+1 else 0

def minimal (w : ℕ) : Start w ((w:ℤ)+1) :=
  ⟨stair w, fun j h => by simp [stair,show j≤w by omega,show j+1≤w by omega],
    fun j h => by simp [stair,h], by simp [stair], fun j h => by simp [stair,show ¬j≤w by omega]⟩

private theorem unique_minimal (w : ℕ) (p : Start w ((w:ℤ)+1)) : p = minimal w := by
  apply Subtype.ext
  funext j
  obtain ⟨hstrict,hpos,hcap,hpad⟩ := p.property
  have bounds (a d : ℕ) (h : a+d ≤ w) : p.val a + (d:ℤ) ≤ p.val (a+d) := by
    induction d with
    | zero => simp
    | succ d ih =>
      have lo := ih (by omega)
      have inc := hstrict (a+d) (by omega)
      change p.val a + ((d:ℤ)+1) ≤ p.val (a+d+1)
      omega
  by_cases h : j ≤ w
  · have l := bounds 0 j (by omega)
    have u := bounds j (w-j) (by omega)
    have b := hpos 0 (by omega)
    simp only [Nat.zero_add,Nat.add_sub_of_le h] at l u
    change p.val j = if j≤w then (j:ℤ)+1 else 0
    rw [if_pos h, Nat.cast_sub h] at *
    omega
  · simpa [minimal,stair,h] using hpad j (by omega)

private theorem minimal_mark (q : K) (w : ℕ) :
    initialWeight 1 q w ((w:ℤ)+1) (minimal w).val = q := by
  simp [initialWeight,leftMark,GogMarkedRows.rightMark,minimal,stair]

private theorem minimal_row (w : ℕ) (x : Fin (w+1) → Kˣ) :
    weightedAlt x (row 1 w (minimal w).val) = (∏ i, (x i:K)) * psi x rho := by
  have correction (u : Kˣ) : headCorrection 1 (minimal w).val u = 0 := by
    simp [headCorrection,minimal,stair,GogTransition.firstWave,pow_two]
  simp only [weightedAlt,AddMonoidHom.coe_mk,ZeroHom.coe_mk,psi,mul_sum]
  apply sum_congr rfl
  intro σ _
  let a := coords σ x
  have wt : RowBranching.weight (w+1) (minimal w).val a =
      (∏ i, (x i:K)) * RowBranching.weight (w+1) rho a := by
    rw [RowBranching.weight,RowBranching.weight,monomial,monomial,←Fin.prod_univ_eq_prod_range,←Fin.prod_univ_eq_prod_range,
      ←Equiv.prod_comp σ (fun i => (x i:K)),←prod_mul_distrib]
    apply prod_congr rfl
    intro i _
    simp [minimal,stair,Fin.is_le i,a,coords,rho,zpow_add₀]
    ring
  change _ * ((RowBranching.weight (w+1) _ a) + headCorrection _ _ (a 0) * _) = _
  rw [correction,zero_mul,add_zero,wt]
  ring

/-- Equality before taking the reflection sum. The coordinate denominators of
the physical minimal-row wave are absorbed by the invariant powers of t(1-t). -/
theorem oriented (w : ℕ) (x : Fin (w+1) → Kˣ) (q : K) :
    term (fun i => 1-(x i:K)) q =
      (-1:K)^((w+1).choose 2) *
      (∏ i, ((x i:K)*(1-(x i:K)))^w) *
      factor q ((w:ℤ)+1) x * weightedAlt x (row 1 w (minimal w).val) := by
  have pr : pair (fun i => 1-(x i:K)) Reflection.S =
      GogWaveFactors.pairs Reflection.E (tuple x) := by
    rw [tuple,←pair_list]
    unfold pair
    apply prod_congr rfl
    intro i _
    apply prod_congr rfl
    intro j _
    unfold Reflection.S Reflection.E
    ring
  have bodyFactor (t : Kˣ) :
      ((t:K)*(1-(t:K)))^w *
        (GogWaveFactors.single q ((w:ℤ)+1) (t:K))*(1-(t:K))*(t:K) =
      (1-(t:K))^(w+1)*(1-q*(t:K)) := by
    unfold GogWaveFactors.single
    rw [zpow_neg,show (t:K)^((w:ℤ)+1)=(t:K)^(w+1) from by norm_cast,
      mul_pow,pow_succ,pow_succ]
    field_simp
    ring
  have body := prod_congr (s₁:=univ) (s₂:=univ) rfl (fun i _ => bodyFactor (x i))
  simp only [prod_mul_distrib] at body
  simp only [term,sub_sub_cancel,determinant_staircase,minimal_row,pr,factor,
    GogWaveFactors.base,tuple,List.map_ofFn,List.prod_ofFn,Function.comp_apply,prod_mul_distrib]
  simp only [tuple] at *
  linear_combination -((-1:K)^((w+1).choose 2) * psi x rho *
    GogWaveFactors.pairs Reflection.E (List.ofFn fun i => (x i:K))) * body

private def complement (k : ℕ) : Projection.Mask k ≃ Projection.Mask k where
  toFun ε i := !(ε i)
  invFun ε i := !(ε i)
  left_inv ε := by funext i;simp
  right_inv ε := by funext i;simp

private theorem complement_sign {k : ℕ} (ε : Projection.Mask k) :
    signedMask (K:=K) (complement k ε)=(-1:K)^k * signedMask ε := by
  have each (i : Fin k) : (sign ((complement k ε) i):K) = (-1:K)*sign (ε i) := by
    cases h : ε i <;> simp [complement,h,sign]
  simp only [signedMask,each,prod_mul_distrib,prod_const,card_univ,Fintype.card_fin]

/-- The actual A8 sum at arbitrary spectral parameter is the capped first-row
wave at P=1 and B=k, up to explicit signs and invariant powers. -/
theorem reflected_minimal_wave (n : ℕ) (z : Fin (n+2) → K) (hz : regular z) (q : K) :
    q * reflectedSum z q =
      (-1:K)^(n+2)*(-1:K)^((n+2).choose 2) *
      (∏ i, (z i*(1-z i))^(n+1)) *
      initialWave 1 q n ((n+1:ℕ)+1:ℤ) z hz := by
  classical
  let w := n+1
  let U := ∏ i, (z i*(1-z i))^w
  let c := (-1:K)^((w+1).choose 2)
  let d := (-1:K)^(w+1)
  have finiteWave : initialWave 1 q n ((w:ℤ)+1) z hz =
      q * Phi 1 q ((w:ℤ)+1) z hz (minimal w).val := by
    rw [initialWave,sum_eq_single (minimal w),minimal_mark]
    · intro b _ ne
      exact False.elim (ne (unique_minimal w b))
    · simp
  rw [finiteWave,Phi]
  let F := fun ε : Projection.Mask (w+1) => signedMask (K:=K) ε *
    term (fun i => branch (z i) (ε i)) q
  have reindex : reflectedSum z q = ∑ ε, F (complement (w+1) ε) := by
    rw [(complement (w+1)).sum_comp F]
    apply sum_congr rfl
    intro ε _
    have arm : (fun i => if ε i then 1-z i else z i)=fun i => branch (z i) (ε i) := by
      funext i; cases ε i <;> rfl
    simp only [F,arm,signedMask,sign]
    rfl
  have each (ε : Projection.Mask (w+1)) :
      F (complement (w+1) ε) =
        d*c*U*(signedMask ε * factor q ((w:ℤ)+1) (point z hz ε) *
          weightedAlt (point z hz ε) (row 1 w (minimal w).val)) := by
    let x := point z hz ε
    have arm : (fun i => branch (z i) ((complement (w+1) ε) i)) =
        fun i => 1-(x i:K) := by
      funext i
      cases b : ε i <;> simp [complement,b,x,point,branch]
    have fixed : (∏ i, ((x i:K)*(1-(x i:K)))^w) = U := by
      apply prod_congr rfl
      intro i _
      cases b : ε i <;> simp [x,point,branch,b,mul_comm]
    rw [show F (complement (w+1) ε) = signedMask (complement (w+1) ε)*term (fun i => 1-(x i:K)) q by unfold F;rw [arm],
      oriented w x q,complement_sign,fixed]
    change (d*signedMask ε)*(c*U*factor q ((w:ℤ)+1) x*weightedAlt x (row 1 w (minimal w).val)) =
      d*c*U*(signedMask ε*factor q ((w:ℤ)+1) x*weightedAlt x (row 1 w (minimal w).val))
    ring
  rw [reindex]
  simp_rw [each]
  rw [←mul_sum]
  change q*(d*c*U*_) = d*c*U*(q*_)
  ring

/-- Equivalence with the exact capped-to-Pfaffian identity used in the
manuscript, after the evaluated terminal alternant is restored. -/
theorem terminal_iff_minimal_extension (n : ℕ) (q : TowerReduction.Marked (n+2)) (hq : q≠0) :
    let k := n+2
    let z := ConcreteWeight.z k
    reflectedSum z q = target k ↔
      (∏ i, (z i*(1-z i))^(n+1)) *
        initialWave 1 q n ((n+1:ℕ)+1:ℤ) z (actual_regular k) =
      ConcreteKernels.initialFactor z 0 * ConcreteWeight.altDet z (fun t => (1-t)^(n+1)*(1-q*t)) := by
  intro k z
  let U := ∏ i, (z i*(1-z i))^(n+1)
  let W := initialWave 1 q n ((n+1:ℕ)+1:ℤ) z (actual_regular k)
  let c := (-1:TowerReduction.Marked k)^(k.choose 2)
  let d := (-1:TowerReduction.Marked k)^k
  let f := ConcreteKernels.initialFactor z 0
  have c2 : c*c=1 := by dsimp [c]; rw [←mul_pow]; simp
  have d2 : d*d=1 := by dsimp [d]; rw [←mul_pow]; simp
  have h := reflected_minimal_wave n z (actual_regular k) q
  change q*reflectedSum z q = d*c*U*W at h
  rw [TerminalAlternant.evaluation]
  have negs : (∏ i, (1-2*z i))=d*signs k := by
    have he (i : Fin k) : 1-2*z i=(-1)*(2*z i-1) := by ring
    simp only [he,prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,d,signs,z]
  rw [negs]
  change reflectedSum z q = c*dV k*f*signs k ↔ U*W=f*(q*(d*signs k)*dV k)
  constructor
  · intro e
    rw [e] at h
    linear_combination -(d*c)*h - (d*d*U*W)*c2 - U*W*d2 + (q*dV k*f*signs k*d)*c2
  · intro e
    apply mul_left_cancel₀ hq
    linear_combination h + d*c*e + (c*q*f*dV k*signs k)*d2

end
end GogMagog.GogFaceStaircase
