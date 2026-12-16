import GogMagog.ProjectionRecurrence
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-! Quantitative absolute convergence for the one-alphabet Gog projection. -/
namespace GogMagog.TerminalProjection
open Finset Equiv RowBranching TerminalCompletion
open private top_bounds from GogMagog.TerminalCompletion
noncomputable section

/-- Nonnegative strictly increasing integral rows with canonical zero padding. -/
abbrev Row (n : ℕ) := {p : ℕ → ℤ // RowStrict n p ∧
  (∀ i : ℕ, i < n → 0 ≤ p i) ∧ (∀ i : ℕ, n ≤ i → p i = 0) }

/-- A row with an actual completion beneath it. -/
abbrev Triangle (n : ℕ) := Σ p : Row n, Completion n p.val

instance rowZeroUnique : Unique (Row 0) where
  default := ⟨fun _ => 0,by intro _; omega,by simp,by simp⟩
  uniq p := Subtype.ext (funext (fun j => p.property.2.2 j (by omega)))

instance triangleZeroFinite : Finite (Triangle 0) := inferInstanceAs (Finite (Σ p : Row 0, Completion 0 p.val))

private theorem ascending {n : ℕ} (p : Row n) (i j : ℕ) (le : i≤j) (h : j<n) :
    p.val i≤p.val j := by
  induction j with
  | zero =>
    have e : i=0 := by omega
    subst i; rfl
  | succ j ih =>
    by_cases eq : i=j+1
    · rw [eq]
    · exact (ih (by omega) (by omega)).trans (p.property.1 j h).le

def lastValue {n : ℕ} (p : Row (n+1)) := (p.val n).toNat

private theorem coordBounds {n : ℕ} (p : Row (n+1)) (A : Completion (n+1) p.val) (i j : ℕ) :
    0≤A.val i j ∧ A.val i j ≤ (lastValue p:ℤ) := by
  by_cases h : i+j<n+1
  · have bounds := top_bounds A i j h
    have hn := p.property.2.1 n (by omega)
    simpa only [lastValue,Int.toNat_of_nonneg hn] using
      And.intro ((p.property.2.1 j (by omega)).trans bounds.1)
        (bounds.2.trans (ascending p _ n (by omega) (by omega)))
  · rw [A.property.2.2 i j (by omega)]; simp

private abbrev Box (n L : ℕ) := Fin n → Fin n → Fin (L+1)

private def encodeGrid {n : ℕ} (p : Row (n+1)) (A : Completion (n+1) p.val) :
    Box (n+1) (lastValue p) := fun i j =>
  ⟨(A.val i j).toNat,by have := coordBounds p A i j; omega⟩

private theorem restoreCell {n : ℕ} {p : Row (n+1)} (A : Completion (n+1) p.val)
    (i j : Fin (n+1)) : (((encodeGrid p A i j).val:ℕ):ℤ)=A.val i j :=
  Int.toNat_of_nonneg (coordBounds p A i j).1

private theorem grid_inj {n : ℕ} (p : Row (n+1)) : Function.Injective (encodeGrid p) := by
  intro A B e
  apply Subtype.ext; funext i j
  by_cases h : i+j<n+1
  · let a : Fin (n+1) := ⟨i,by omega⟩
    let b : Fin (n+1) := ⟨j,by omega⟩
    exact (restoreCell A a b).symm.trans <| (congrArg (fun m : Box _ _ => ((m a b).val:ℤ)) e).trans (restoreCell B a b)
  · rw [A.property.2.2 i j (by omega),B.property.2.2 i j (by omega)]

private def encodeAll {n : ℕ} (T : Triangle (n+1)) : Σ L : ℕ, Box (n+1) L :=
  ⟨lastValue T.1,encodeGrid T.1 T.2⟩

private theorem encodeAll_inj {n : ℕ} : Function.Injective (@encodeAll n) := by
  rintro ⟨p,A⟩ ⟨q,B⟩ h
  have eq (i j : Fin (n+1)) : A.val i j=B.val i j := by
    have h' := congrArg (fun y : Σ L, Box (n+1) L => ((y.2 i j).val:ℤ)) h
    exact (restoreCell A i j).symm.trans (h'.trans (restoreCell B i j))
  have pq : p=q := by
    apply Subtype.ext; funext j
    by_cases hj : j<n+1
    · exact (A.property.2.1 j hj).symm.trans ((eq 0 ⟨j,hj⟩).trans (B.property.2.1 j hj))
    · rw [p.property.2.2 j (by omega),q.property.2.2 j (by omega)]
  subst q
  congr 1
  apply grid_inj p
  funext i j; apply Fin.ext; exact congrArg Int.toNat (eq i j)

set_option maxHeartbeats 800000 in
private theorem sum_majorant (n : ℕ) {r : ℝ} (hr : 0<r) (h1 : r<1) :
    Summable (fun T : Triangle (n+1) => r^(lastValue T.1)) := by
  let k := (n+1)*(n+1)
  have hbase := summable_pow_mul_geometric_of_norm_lt_one k (r:=r) (by rwa [Real.norm_eq_abs,abs_of_pos hr])
  have shifted := ((hbase.comp_injective (show Function.Injective Nat.succ from Nat.succ_injective)).mul_right r⁻¹)
  have aux : Summable (fun L : ℕ => ((L+1:ℕ):ℝ)^k * r^L) := by
    convert shifted using 1
    funext L
    simp only [Function.comp_apply,Nat.succ_eq_add_one,Pi.mul_apply,pow_succ]
    field_simp; ring
  have all : Summable (fun s : Σ L : ℕ, Box (n+1) L => r^s.1) := by
    apply (summable_sigma_of_nonneg (fun _ => pow_nonneg hr.le _)).mpr
    refine ⟨fun L => (hasSum_fintype _).summable,?_⟩
    simpa [Box,Nat.card_eq_fintype_card,tsum_fintype,Fintype.card_fun,←pow_mul,k] using aux
  exact all.comp_injective encodeAll_inj

private theorem norm_weight {n : ℕ} (x : Fin (n+1) → ℝˣ) (σ : Perm (Fin (n+1)))
    (p : Row (n+1)) {r : ℝ} (hr : r<1) (hx : ∀ i, |(x i:ℝ)|≤r) :
    ‖weight (n+1) p.val (coords σ x)‖ ≤ r^(lastValue p) := by
  unfold weight monomial
  rw [←Fin.prod_univ_eq_prod_range]
  simp only [coords,Fin.is_lt,dif_pos,Fin.eta,Real.norm_eq_abs,abs_prod]
  have mag (i : Fin (n+1)) : |(x (σ i):ℝ)^p.val i| = |(x (σ i):ℝ)|^(p.val i).toNat := by
    rw [←abs_pow,←zpow_natCast,Int.toNat_of_nonneg (p.property.2.1 i i.isLt)]
  simp_rw [mag]
  rw [Fin.prod_univ_castSucc]
  have bound : (∏ i : Fin n, |(x (σ i.castSucc):ℝ)|^(p.val i.castSucc).toNat)≤1 := by
    apply prod_le_one; · intro i _; positivity
    intro i _; exact pow_le_one₀ (abs_nonneg _) ((hx _).trans hr.le)
  have last := pow_le_pow_left₀ (abs_nonneg _) (hx (σ (Fin.last n))) (lastValue p)
  calc
    _ ≤ 1 * |(x (σ (Fin.last n)):ℝ)|^(lastValue p) :=
      mul_le_mul_of_nonneg_right bound (pow_nonneg (abs_nonneg _) _)
    _ ≤ _ := by simpa using last

/-- Absolute convergence before grouping triangles by their lower row, for
any common spectral radius below 1. No distinctness is needed here. -/
theorem summable_triangles {n : ℕ} (x : Fin n → ℝˣ) {r : ℝ}
    (h0 : 0<r) (h1 : r<1) (hx : ∀ i, |(x i:ℝ)|≤r) :
    Summable (fun T : Triangle n => psi x T.1.val) := by
  cases n with
  | zero => exact (summable_of_finite_support (Set.toFinite _))
  | succ n =>
    unfold psi weightedAlt
    apply summable_sum
    intro σ _
    apply Summable.mul_left
    exact Summable.of_norm_bounded _ (sum_majorant n h0 h1) (fun T => norm_weight x σ T.1 h1 hx)

end
end GogMagog.TerminalProjection
