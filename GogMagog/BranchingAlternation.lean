import GogMagog.BranchingCuts
import Mathlib.GroupTheory.Perm.Fin

/-! Scattering-weighted antisymmetrization over the genuine symmetric group. -/
namespace GogMagog.RowBranching
open Finset Reflection Equiv TerminalCompletion
noncomputable section
variable {K : Type*} [Field K]

private theorem product_pair (g : Kˣ → K) (x : Point K) (i n : ℕ) (h : i+1<n) :
    (∏ j ∈ range n, g (atPair i x j)) = ∏ j ∈ range n, g (x j) := by
  induction i generalizing n x with
  | zero =>
    obtain ⟨m,rfl⟩ : ∃ m, n=m+2 := ⟨n-2,by omega⟩
    rw [prod_range_succ',prod_range_succ',prod_range_succ' (fun j => g (x j)),
      prod_range_succ' (fun j => g (x (j+1)))]
    simp [atPair]; ring
  | succ i ih =>
    obtain ⟨m,rfl⟩ : ∃ m, n=m+1 := ⟨n-1,by omega⟩
    rw [prod_range_succ',prod_range_succ' (fun j => g (x j))]
    change (∏ j ∈ range m, g (shift (atPair (i+1) x) j)) * _ = _
    rw [shift_pair,ih (shift x) m (by omega)]
    simp [shift,atPair]

/-- Ordered product of 1-x_i+x_i*x_j over all i<j. -/
def scatter : (n : ℕ) → Expr K
  | 0 => 1
  | n+1 => fun x => (∏ j ∈ range n, D (x 0 : K) (x (j+1) : K)) * scatter n (shift x)

theorem scatter_pair (x : Point K) (i n : ℕ) (h : i+1<n) :
    scatter n (atPair i x) * D (x i : K) (x (i+1) : K) =
      scatter n x * D (x (i+1) : K) (x i : K) := by
  induction i generalizing n x with
  | zero =>
    obtain ⟨m,rfl⟩ : ∃ m, n=m+2 := ⟨n-2,by omega⟩
    have e : shift (shift (atPair 0 x))=shift (shift x) := by funext j; simp [atPair,shift]
    simp only [scatter,e]
    rw [prod_range_succ' (fun j => D (atPair 0 x 0 : K) (atPair 0 x (j+1) : K)),
      prod_range_succ' (fun j => D (x 0 : K) (x (j+1) : K))]
    simp [shift,atPair]; ring
  | succ i ih =>
    obtain ⟨m,rfl⟩ : ∃ m, n=m+1 := ⟨n-1,by omega⟩
    have eq0 : atPair (i+1) x 0=x 0 := by simp [atPair]
    simp only [scatter,eq0,shift_pair]
    have e := product_pair (fun u => D (x 0:K) (u:K)) (shift x) i m (by omega)
    change (∏ j ∈ range m, D (x 0:K) (↑(shift (atPair (i+1) x) j):K)) * _ * _ = _
    rw [shift_pair,e,mul_assoc,mul_assoc (∏ j ∈ range m, D (x 0:K) (x (j+1):K))]
    exact congrArg (fun v => (∏ j ∈ range m, D (x 0:K) (x (j+1):K)) * v) (ih (shift x) m (by omega))

/-- Evaluate a permuted finite tuple, padded by 1 beyond its last entry. -/
def coords {n : ℕ} (σ : Perm (Fin n)) (x : Fin n → Kˣ) : Point K := fun j =>
  if hj : j<n then x (σ ⟨j,hj⟩) else 1

private theorem coords_pair {n i : ℕ} (h : i+1<n) (σ : Perm (Fin n)) (x : Fin n → Kˣ) :
    coords (σ * swap (⟨i,by omega⟩ : Fin n) ⟨i+1,h⟩) x = atPair i (coords σ x) := by
  funext j
  by_cases h0 : j=i
  · subst j; simp [coords,atPair,h,show i<n by omega]
  by_cases h1 : j=i+1
  · subst j; simp [coords,atPair,h,h0,show i<n by omega]
  by_cases hj : j<n
  · have a : (⟨j,hj⟩ : Fin n) ≠ ⟨i,by omega⟩ := by intro e; exact h0 (congrArg Fin.val e)
    have b : (⟨j,hj⟩ : Fin n) ≠ ⟨i+1,h⟩ := by intro e; exact h1 (congrArg Fin.val e)
    simp [coords,atPair,hj,h0,h1,swap_apply_of_ne_of_ne a b]
  · simp [coords,atPair,hj,h0,h1]

/-- The signed sum of the scattering-weighted evaluations over all n! orders. -/
def weightedAlt {n : ℕ} (x : Fin n → Kˣ) : Expr K →+ K where
  toFun f := ∑ σ : Perm (Fin n), ((↑(Perm.sign σ):ℤ):K) * scatter n (coords σ x) * f (coords σ x)
  map_zero' := by simp
  map_add' f g := by simp [mul_add,sum_add_distrib]

theorem weightedAlt_exchanges {n : ℕ} (x : Fin n → Kˣ) : Exchanges n (weightedAlt x) := by
  intro i hi f hf
  let a : Fin n := ⟨i,by omega⟩
  let b : Fin n := ⟨i+1,hi⟩
  let τ := swap a b
  have hab : a≠b := by intro e; have := congrArg Fin.val e; dsimp [a,b] at this; omega
  have hsign : Perm.sign τ = -1 := Perm.sign_swap hab
  change (∑ σ : Perm (Fin n), ((↑(Perm.sign σ):ℤ):K) * scatter n (coords σ x) *
    (D (coords σ x (i+1):K) (coords σ x i:K) * f (coords σ x))) = 0
  apply sum_ninvolution (fun σ => σ*τ)
  · intro σ
    rw [show coords (σ*τ) x = atPair i (coords σ x) from coords_pair hi σ x,hf,
      Perm.sign_mul,hsign]
    have h0 : atPair i (coords σ x) i=coords σ x (i+1) := by simp [atPair]
    have h1 : atPair i (coords σ x) (i+1)=coords σ x i := by simp [atPair]
    simp only [h0,h1,mul_neg, mul_one,Units.val_neg,Int.cast_neg]
    linear_combination -((↑(Perm.sign σ):ℤ):K)*f (coords σ x)*scatter_pair (coords σ x) i n hi
  · intro σ _ he
    have e := congrArg (fun s : Perm (Fin n) => s a) he
    change σ (swap a b a)=σ a at e
    rw [swap_apply_left] at e
    exact hab (σ.injective e).symm
  · simp
  · intro σ; simp [τ,mul_assoc]

end
end GogMagog.RowBranching
