import GogMagog.GogMarkedRows
import GogMagog.MarkedRegularity
import Mathlib.Data.List.FinRange

/-! Symmetric factors and the sign-reversing right-wall involution for the
Gog row transition. -/
namespace GogMagog.GogWaveFactors
open Finset RowBranching GogMarkedRows Reflection
noncomputable section
variable {K : Type*} [Field K]

def pairs (f : K → K → K) : List K → K
  | [] => 1
  | a::l => (l.map (f a)).prod * pairs f l

private theorem pairs_perm {f : K → K → K} (symm : ∀ a b,f a b=f b a)
    {l t : List K} (p : l.Perm t) : pairs f l=pairs f t := by
  induction p with
  | nil => rfl
  | cons a p ih => rw [pairs,pairs,(p.map (f a)).prod_eq,ih]
  | swap a b l => simp [pairs,symm b a]; ring
  | trans _ _ h j => exact h.trans j

def vars (k : ℕ) (x : Point K) : List K := List.ofFn fun i : Fin k => (x i:K)

theorem vars_succ (k : ℕ) (x : Point K) :
    vars (k+1) x = vars k x ++ [(x k:K)] := by
  rw [vars,List.ofFn_succ',List.concat_eq_append];rfl

theorem vars_cons (k : ℕ) (x : Point K) :
    vars (k+1) x = (x 0:K)::vars k (shift x) := by
  rw [vars,List.ofFn_succ];rfl

private theorem pairs_snoc (f : K → K → K) (l : List K) (a : K) :
    pairs f (l++[a]) = pairs f l * (l.map (fun b => f b a)).prod := by
  induction l with
  | nil => simp [pairs]
  | cons b l ih => simp [pairs,ih];ring

private theorem prod_vars (k : ℕ) (x : Point K) (f : K → K) :
    ((vars k x).map f).prod=∏ j ∈ range k, f (x j) := by
  simp only [vars,List.map_ofFn,List.prod_ofFn,Function.comp_apply,←Fin.prod_univ_eq_prod_range]

theorem scatter_list (k : ℕ) (x : Point K) : scatter k x=pairs D (vars k x) := by
  induction k generalizing x with
  | zero => simp [scatter,pairs,vars]
  | succ k ih => simp only [vars_cons,pairs,scatter,ih,prod_vars];rfl

def single (Q : K) (B : ℤ) (u : K) : K := u^(-B)*(1-Q*u)

def base (Q : K) (B : ℤ) (l : List K) :=
  pairs E l * (l.map (single Q B)).prod

theorem base_perm (Q : K) (B : ℤ) {l t : List K} (h : l.Perm t) :
    base Q B l = base Q B t := by
  rw [base,base,pairs_perm (fun a b => by simp [E,mul_comm a b]) h,(h.map _).prod_eq]

theorem vars_perm {k : ℕ} (σ : Equiv.Perm (Fin k)) (z : Fin k → Kˣ) :
    (vars k (coords σ z)).Perm (List.ofFn fun i => (z i:K)) := by
  simpa [vars,coords,Function.comp_def] using σ.ofFn_comp_perm (fun i => (z i:K))

/-- A coordinate-wise regular rational factor before the reflection sum.
All interactions of the last variable with the prefix are visible here. -/
theorem last_error (Q : K) (B : ℤ) (k : ℕ) (x : Point K) :
    base Q B (vars (k+1) x) * scatter (k+1) x *
      ((x k:K)^B*(Q*(1-(x k:K))-1)) =
    base Q B (vars k x) * scatter k x *
      ((vars k x).map (fun u => D u (x k:K) * E u (x k:K))).prod *
      ((1-Q*(x k:K))*(Q*(1-(x k:K))-1)) := by
  rw [scatter_list,scatter_list,vars_succ,base,base,pairs_snoc,pairs_snoc]
  simp only [List.map_append,List.map_cons,List.map_nil,List.prod_append,List.prod_cons,
    List.prod_nil,mul_one,single]
  rw [List.prod_map_mul]
  rw [zpow_neg]
  have h : ((x k:K)^B)⁻¹ * (x k:K)^B=1 := inv_mul_cancel₀ (zpow_ne_zero _ (x k).ne_zero)
  generalize (x k:K)^B = w at *
  have hw : w≠0 := by intro e; simp [e] at h
  field_simp [hw]
  ring

theorem prefix_congr {k : ℕ} {x y : Point K} (h : ∀ j<k,x j=y j) :
    vars k x=vars k y := by unfold vars; congr 1; funext i; rw [h i i.isLt]

theorem den_congr {k : ℕ} {x y : Point K} (h : ∀ j<k,x j=y j) : den k x=den k y := by
  apply prod_congr rfl; intro j hj; rw [h j (mem_range.mp hj)]

theorem weight_congr {k : ℕ} {x y : Point K} (h : ∀ j<k,x j=y j) (p : ℕ → ℤ) :
    weight k p x=weight k p y := by
  unfold weight monomial
  apply prod_congr rfl; intro j hj; simp only [h j (mem_range.mp hj)]

theorem prefix_rows {k : ℕ} {x y : Point K} (h : ∀ j<k+1,x j=y j) (P : K) (p : Row) :
    sumRows P k p x=sumRows P k p y := by
  apply sum_congr rfl; intro q _
  simp only [row,Pi.add_apply,lead,weight_congr h, h 0 (by omega)]
  have ht : ∀ j<k,shift x j=shift y j := fun j hj => h (j+1) (by omega)
  rw [weight_congr ht]

theorem error_flip (P Q : K) (B : ℤ) (n : ℕ) (p : Row)
    {x y : Point K} (same : ∀ j<n+1,x j=y j) (flip : (y (n+1):K)=1-(x (n+1):K)) :
    let term := fun a : Point K =>
      base Q B (vars (n+2) a) * scatter (n+2) a *
      ((a (n+1):K)^B*(Q*(1-(a (n+1):K))-1)*den (n+1) a*sumRows P n p a)
    term x=term y := by
  dsimp only
  have rearr (a : Point K) :
      base Q B (vars (n+2) a) * scatter (n+2) a *
        ((a (n+1):K)^B*(Q*(1-(a (n+1):K))-1)*den (n+1) a*sumRows P n p a) =
      (base Q B (vars (n+2) a) * scatter (n+2) a *
        ((a (n+1):K)^B*(Q*(1-(a (n+1):K))-1)))*den (n+1) a*sumRows P n p a := by ring
  rw [rearr,rearr,last_error,last_error,den_congr same,prefix_rows same,scatter_list,scatter_list,
    prefix_congr same,flip,sub_sub_cancel]
  simp_rw [GogTransition.pair_right_flip]
  ring

end
end GogMagog.GogWaveFactors
