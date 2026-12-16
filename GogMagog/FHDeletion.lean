import GogMagog.ReflectionAlgebra
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-! The first-coordinate deletion recurrence for the antisymmetrized
unrestricted strict-row geometric sum. -/
namespace GogMagog.FH
open Finset Equiv Reflection
noncomputable section
variable {K : Type*} [Field K] {n : ℕ}

def geom : (n : ℕ) → (Fin n → K) → K
  | 0,_ => 1
  | k+1,x => (∏ j : Fin k, x j.succ)/(1-∏ j,x j)*geom k (fun j => x j.succ)

def scatter : (n : ℕ) → (Fin n → K) → K
  | 0,_ => 1
  | k+1,x => (∏ j : Fin k, D (x 0) (x j.succ))*scatter k (fun j => x j.succ)

def sign (σ : Perm (Fin n)) : K := ((Perm.sign σ:ℤ):K)
def asym (f : (Fin n → K) → K) (x : Fin n → K) : K := ∑ σ : Perm (Fin n), sign σ*f (x ∘ σ)
def U (x : Fin n → K) := asym (fun y => scatter n y*geom n y) x

private theorem sign_mul (σ τ : Perm (Fin n)) : sign (K:=K) (σ*τ)=sign σ*sign τ := by simp [sign]
private theorem sign_sq (σ : Perm (Fin n)) : sign (K:=K) σ * sign σ=1 := by
  rcases Int.units_eq_one_or (Perm.sign σ) with h|h <;> simp [sign,h]

theorem asym_permute (τ : Perm (Fin n)) (f : (Fin n → K) → K) (x : Fin n → K) :
    asym f (x ∘ τ)=sign τ*asym f x := by
  unfold asym
  rw [mul_sum,←Equiv.sum_comp (Equiv.mulLeft τ) (fun σ => sign τ*(sign σ*f (x ∘ σ)))]
  apply sum_congr rfl;intro σ _
  change sign σ*f (fun i => x (τ (σ i)))=sign τ*(sign (τ*σ)*f (fun i => x (τ (σ i))))
  rw [sign_mul,←mul_assoc,←mul_assoc,sign_sq,one_mul]

private def rest (i : Fin (n+1)) (j : Fin n) := Equiv.swap 0 i j.succ
private def signFirst (i : Fin (n+1)) : K := if i=0 then 1 else -1

private theorem sign_lift (i : Fin (n+1)) (τ : Perm (Fin n)) :
    sign (K:=K) (Perm.decomposeFin.symm (i,τ)) = signFirst i*sign τ := by
  by_cases h:i=0 <;> simp [sign,signFirst,Perm.decomposeFin.symm_sign,h]

private def cross (a : K) (z : Fin n → K) := ∏ j, (z j*D a (z j))

private theorem swap_delete (x : Fin (n+1) → K) :
    U x = (∑ i : Fin (n+1), signFirst i*cross (x i) (x ∘ rest i)*U (x ∘ rest i)) /
      (1-∏ j,x j) := by
  unfold U asym
  rw [←Perm.decomposeFin.symm.sum_comp, Fintype.sum_prod_type,div_eq_mul_inv,sum_mul]
  apply sum_congr rfl;intro i _
  rw [mul_sum,sum_mul]
  apply sum_congr rfl;intro σ _
  let π:=Perm.decomposeFin.symm (i,σ)
  have all : (∏ j, x (π j))=∏ j,x j := Equiv.prod_comp π x
  have first : π 0=i := Perm.decomposeFin_symm_apply_zero i σ
  have tail (j : Fin n) : π j.succ=rest i (σ j) := Perm.decomposeFin_symm_apply_succ σ i j
  have xs : (∏ j : Fin n, x (rest i (σ j)))=∏ j : Fin n,x (rest i j) :=
    Equiv.prod_comp σ (fun j => x (rest i j))
  have ds : (∏ j : Fin n, D (x i) (x (rest i (σ j))))=∏ j : Fin n,D (x i) (x (rest i j)) :=
    Equiv.prod_comp σ (fun j => D (x i) (x (rest i j)))
  change sign π*(scatter (n+1) (x ∘ π)*geom (n+1) (x ∘ π))=_
  rw [show sign (K:=K) π=signFirst i*sign σ from sign_lift i σ]
  simp only [scatter,geom,Function.comp_apply,first,all,tail,xs,ds,cross,prod_mul_distrib,Function.comp_def]
  ring

/-- The Fischer–Höngesberg deletion recurrence in increasing residual
label order, including its cofactor sign. Its version with division is
valid even for totalized field division at a pole. -/
theorem deletion (x : Fin (n+1) → K) :
    U x = (∑ i : Fin (n+1), (-1:K)^i.val *
      (∏ j : Fin n, (x (i.succAbove j)*D (x i) (x (i.succAbove j))))*
      U (x ∘ i.succAbove))/(1-∏ j,x j) := by
  rw [swap_delete];congr 1
  apply sum_congr rfl; intro i _
  induction i using Fin.cases with
  | zero =>
    have eq : rest (0:Fin (n+1))=Fin.succ := by funext j;simp [rest]
    simp [eq,signFirst,cross,Fin.succAbove_zero,Function.comp_def]
  | succ i =>
    let τ := i.cycleRange
    have eq : rest i.succ=i.succ.succAbove ∘ τ := by funext j;exact (Fin.succAbove_cycleRange i j).symm
    have h : sign (K:=K) τ=(-1:K)^i.val := by simp [sign,τ,Fin.sign_cycleRange]
    have c (a : K) (y : Fin n → K) : cross a (y ∘ τ)=cross a y :=
      Equiv.prod_comp τ (fun j => y j*D a (y j))
    rw [eq]
    change signFirst i.succ * cross (x i.succ) ((x ∘ i.succ.succAbove) ∘ τ) *
      asym _ ((x ∘ i.succ.succAbove) ∘ τ) = _
    rw [c,asym_permute,h]
    simp only [signFirst,Fin.succ_ne_zero,if_false,Fin.val_succ,pow_succ]
    unfold U cross;simp only [Function.comp_apply];ring

end
end GogMagog.FH
