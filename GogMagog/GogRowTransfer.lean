import GogMagog.GogCappedRows
import GogMagog.GogWaveFactors
import GogMagog.IOTZFinal

/-! The doubly marked right-wall Gog reflection eigenfunction, equations (2)
and its h-fold iterate over actual finite strict interlacing row choices. -/
namespace GogMagog.GogRowTransfer
open Finset RowBranching GogMarkedRows GogWaveFactors TerminalCompletion MagogDeterminant
noncomputable section
variable {K : Type*} [Field K] {k : ℕ}

def signedMask (ε : Fin k → Bool) : K := ∏ i, sign (ε i)
def toggle (ε : Fin k → Bool) (j : Fin k) := Function.update ε j (!ε j)

private theorem toggle_sign (ε : Fin k → Bool) (j : Fin k) :
    signedMask (K:=K) (toggle ε j) = -signedMask ε := by
  have e : (∏ i ∈ univ.erase j, sign (toggle ε j i) : K) = ∏ i ∈ univ.erase j, sign (ε i) := by
    apply prod_congr rfl; intro i hi
    rw [toggle,Function.update_of_ne (mem_erase.mp hi).1]
  unfold signedMask
  rw [←mul_prod_erase univ _ (mem_univ j),←mul_prod_erase univ (fun i => (sign (ε i):K)) (mem_univ j),e]
  simp only [toggle,Function.update_self]
  cases ε j <;> simp [sign]

def regular (z : Fin k → K) := ∀ i b, branch (z i) b≠0

def point (z : Fin k → K) (hz : regular z) (ε : Fin k → Bool) (j : Fin k) : Kˣ :=
  Units.mk0 (branch (z j) (ε j)) (hz j _)

def lambda (z : Fin k → K) : K := ∏ i, (z i*(1-z i))⁻¹

def tuple (x : Fin k → Kˣ) := List.ofFn (fun j => (x j:K))

def factor (Q : K) (B : ℤ) (x : Fin k → Kˣ) : K :=
  base Q B (tuple x) * ∏ i, (1-(x i:K))

/-- The signed reflection and permutation sum Φ at wall B, including both
the first-entry rational wave and all pairwise scattering factors. -/
def Phi (P Q : K) (B : ℤ) {n : ℕ} (z : Fin (n+1) → K) (hz : regular z) (p : Row) : K :=
  ∑ ε : Fin (n+1) → Bool, signedMask ε * factor Q B (point z hz ε) *
    weightedAlt (point z hz ε) (row P n p)

private theorem den_perm (x : Fin k → Kˣ) (σ : Equiv.Perm (Fin k)) :
    den k (coords σ x)=∏ i, (1-(x i:K)) := by
  simp only [den,←Fin.prod_univ_eq_prod_range,coords,Fin.is_lt,dif_pos]
  exact Equiv.prod_comp σ (fun i => 1-(x i:K))

private theorem lam_factor (z : Fin k → K) (hz : regular z) (ε : Fin k → Bool) (B : ℤ) (Q : K) :
    lambda z * factor Q (B-1) (point z hz ε) = base Q B (tuple (point z hz ε)) := by
  let x := point z hz ε
  simp only [lambda,factor,base,tuple,List.map_ofFn,List.prod_ofFn,Function.comp_apply]
  change (∏ i, (z i*(1-z i))⁻¹) * ((pairs Reflection.E (tuple x) * ∏ i, single Q (B-1) (x i:K)) * ∏ i, (1-(x i:K))) = _
  rw [show (∏ i, (z i*(1-z i))⁻¹) * ((pairs Reflection.E (tuple x) * ∏ i, single Q (B-1) (x i:K)) * ∏ i, (1-(x i:K))) =
       pairs Reflection.E (tuple x) * ((∏ i, (z i*(1-z i))⁻¹)*(∏ i,single Q (B-1) (x i:K))*(∏ i, (1-(x i:K)))) by ring]
  simp only [←prod_mul_distrib]
  congr 1
  apply prod_congr rfl; intro i _
  have h : (x i:K)*(1-(x i:K))=z i*(1-z i) := by
    change branch _ _*(1-branch _ _)=_; cases ε i <;> simp [branch,mul_comm]
  have h1 : 1-(x i:K)≠0 := by
    change 1-branch (z i) (ε i)≠0
    cases ε i
    · exact hz i true
    · simpa [branch] using hz i false
  change (z i*(1-z i))⁻¹ * single Q (B-1) (x i) * (1-(x i:K)) = single Q B (x i)
  rw [←h,single,single,show -(B-1) = -B+1 by omega,zpow_add₀ (x i).ne_zero,zpow_one]
  let t := (x i:K)^(-B)
  change ((x i:K)*(1-(x i:K)))⁻¹ * (t*(x i:K)*(1-Q*(x i:K))) * (1-(x i:K)) = _
  rw [show ((x i:K)*(1-(x i:K)))⁻¹ * (t*(x i:K)*(1-Q*(x i:K))) * (1-(x i:K)) =
      (((x i:K)*(1-(x i:K)))⁻¹*((x i:K)*(1-(x i:K))))*(t*(1-Q*(x i:K))) by ring,
    inv_mul_cancel₀ (mul_ne_zero (x i).ne_zero h1),one_mul]

private theorem flip_sum (z : Fin (k+2) → K) (hz : regular z) (P Q : K) (B : ℤ) (p : Row) :
    let t := fun a : Point K => (a (k+1):K)^B*(Q*(1-(a (k+1):K))-1)*den (k+1) a*sumRows P k p a
    (∑ ε : Fin (k+2) → Bool, signedMask ε * base Q B (tuple (point z hz ε)) *
      weightedAlt (point z hz ε) t) = 0 := by
  intro t
  simp only [weightedAlt,AddMonoidHom.coe_mk,ZeroHom.coe_mk,mul_sum]
  rw [sum_comm]
  apply sum_eq_zero; intro σ _
  let j := σ (Fin.last (k+1))
  let term := fun ε : Fin (k+2) → Bool =>
    let a := coords σ (point z hz ε)
    base Q B (tuple (point z hz ε)) * scatter (k+2) a * t a
  have flip (ε : Fin (k+2) → Bool) : term ε=term (toggle ε j) := by
    have same (i : ℕ) (hi : i<k+1) : coords σ (point z hz ε) i = coords σ (point z hz (toggle ε j)) i := by
      have hb : i<k+2 := by omega
      have ne : σ (⟨i,hb⟩ : Fin (k+2))≠j := by
        intro e; have hh := congrArg Fin.val (σ.injective e); change i=k+1 at hh; omega
      simp [coords,hb,point,toggle,Function.update_of_ne ne]
    have last : (coords σ (point z hz (toggle ε j)) (k+1):K)=1-(coords σ (point z hz ε) (k+1):K) := by
      simp only [coords,show k+1<k+2 by omega,dif_pos]
      change (point z hz (toggle ε j) j:K) = 1-(point z hz ε j:K)
      simp only [point,toggle,Function.update_self,Units.val_mk0]
      cases ε j <;> simp [branch]
    have f := error_flip P Q B k p same last
    dsimp only at f
    rw [base_perm _ _ (vars_perm σ _),base_perm _ _ (vars_perm σ _)] at f
    exact f
  have neg (ε : Fin (k+2) → Bool) :
      signedMask (K:=K) (toggle ε j)*term (toggle ε j) = -(signedMask ε*term ε) := by
    rw [toggle_sign,←flip,neg_mul]
  apply sum_ninvolution (fun ε => toggle ε j)
  · intro ε
    change _+_=0
    have e := congrArg (fun v : K => ((↑(Equiv.Perm.sign σ):ℤ):K)*v) (neg ε)
    dsimp only [term] at e
    linear_combination e
  · intro ε _ eq
    have h := congrFun eq j
    simp only [toggle,Function.update_self] at h
    cases e : ε j <;> simp [e] at h
  · simp
  · intro ε; funext i
    by_cases h : i=j
    · subst i; simp [toggle]
    · simp [toggle,Function.update_of_ne h]

private theorem sum_phi (P Q : K) {n : ℕ} (z : Fin (n+2) → K) (hz : regular z) (B : ℤ) (p : Row) :
    (∑ q : NextRow (n+2) (cap (n+2) p B),
      leftMark P q.val * rightMark Q (q.val (n+1)) B * Phi P Q B z hz q.val) =
      ∑ ε : Fin (n+2) → Bool, signedMask ε * base Q B (tuple (point z hz ε)) *
        weightedAlt (point z hz ε) (fun a => den (n+2) a * cappedSum P Q n p B a) := by
  simp only [Phi,weightedAlt,AddMonoidHom.coe_mk,ZeroHom.coe_mk,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl; intro ε _
  rw [sum_comm]
  apply sum_congr rfl; intro σ _
  simp only [cappedSum,mul_sum,den_perm]
  apply sum_congr rfl; intro q _
  unfold factor
  ring

/-- Both boundary statistics and the finite upper cap in the Gog row
eigenrelation (2), over any field on its regular locus. -/
theorem transition (P Q : K) {n : ℕ} (z : Fin (n+2) → K) (hz : regular z)
    (marked : ∀ i b,1-P*(1-branch (z i) b)≠0) (p : Row) (B : ℤ)
    (sp : RowStrict (n+2) p) (hp : 1≤p 0) (hB : p (n+1)<B) :
    (∑ q : NextRow (n+2) (cap (n+2) p B), leftMark P q.val * rightMark Q (q.val (n+1)) B *
      Phi P Q B z hz q.val) = lambda z * Phi P Q (B-1) z hz p := by
  rw [sum_phi]
  have step (ε : Fin (n+2) → Bool) := transfer_before_reflection P Q p B sp hp hB (point z hz ε) (fun i => marked i (ε i))
  simp_rw [step,
    mul_add,sum_add_distrib,flip_sum,add_zero]
  simp only [Phi,mul_sum]
  apply sum_congr rfl; intro ε _
  rw [show lambda z*(signedMask ε*factor Q (B-1) (point z hz ε)*_) =
      signedMask ε*(lambda z*factor Q (B-1) (point z hz ε))*weightedAlt (point z hz ε) (row P (n+1) p) by ring,
    lam_factor]

theorem actual_regular (k : ℕ) : regular (ConcreteWeight.z k) := MarkedRegularity.branch_ne_zero
theorem actual_mark (k : ℕ) : ∀ i b,1-ConcreteWeight.P k*(1-branch (ConcreteWeight.z k i) b)≠0 := by
  intro i b
  cases b
  · exact IOTZProof.reflected_P_denominator i
  · simpa [branch] using MarkedRegularity.P_denominator i

end
end GogMagog.GogRowTransfer
