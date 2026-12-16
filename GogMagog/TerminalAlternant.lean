import GogMagog.ConcreteWeight
import Mathlib.LinearAlgebra.Matrix.Block

/-! The final reflected alternant in the derivation of (A8). -/
namespace GogMagog.TerminalAlternant
open Matrix Finset Polynomial MagogDeterminant ConcreteWeight
noncomputable section
variable {K : Type*} [Field K]

/-- Once the linear reflection factor is removed, the differences are
polynomials in v=t(1-t). Their two characteristic roots sum to one. -/
private def diffPoly (q : K) : ℕ → K[X]
  | 0 => C q
  | 1 => 1
  | n+2 => diffPoly q (n+1) - X * diffPoly q n

private theorem diff_eval (q t : K) (n : ℕ) :
    (1-t)^n*(1-q*t) - t^n*(1-q*(1-t)) =
      (1-2*t)*(diffPoly q n).eval (v t) := by
  induction n using Nat.twoStepInduction with
  | zero => simp [diffPoly]; ring
  | one => simp [diffPoly]; ring
  | more n h₀ h₁ =>
    rw [diffPoly,eval_sub,eval_mul,eval_X,mul_sub (1-2*t),
      show (1-2*t)*(v t*(diffPoly q n).eval (v t)) = v t*((1-2*t)*(diffPoly q n).eval (v t)) by ring,
      ←h₁,←h₀]
    simp only [pow_succ,v]; ring

private theorem diff_degree (q : K) (n : ℕ) : (diffPoly q n).natDegree ≤ n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [diffPoly]
  | one => simp [diffPoly]
  | more n h₀ h₁ =>
    rw [diffPoly]
    refine (natDegree_sub_le _ _).trans (max_le (by omega) ?_)
    refine natDegree_mul_le.trans ?_
    simp only [natDegree_X]; omega

private theorem diff_const (q : K) (n : ℕ) :
    (diffPoly q n).coeff 0 = if n=0 then q else 1 := by
  induction n using Nat.twoStepInduction with
  | zero => simp [diffPoly]
  | one => simp [diffPoly]
  | more n h₀ h₁ =>
    simp [diffPoly,coeff_mul, h₁]

/-- The last alternation needed in (A8), including width one. -/
theorem evaluation (n : ℕ) (z : Fin (n+1) → K) (q : K) :
    altDet z (fun t => (1-t)^n*(1-q*t)) =
      q * (∏ i, (1-2*z i)) * delta (fun i => v (z i)) := by
  let rowP (a : Fin (n+1)) := X^a.val * diffPoly q (n-a.val)
  let A : Matrix (Fin (n+1)) (Fin (n+1)) K := of fun a j => (rowP a).coeff j.val
  let B := (vandermonde (fun i => v (z i))).transpose
  have bound (a : Fin (n+1)) : (rowP a).natDegree < n+1 := by
    have ha := a.isLt
    have h := (natDegree_mul_le (p:= X^a.val) (q:=diffPoly q (n-a.val))).trans <|
      Nat.add_le_add (natDegree_X_pow_le _) (diff_degree _ _)
    change (X^a.val * diffPoly q (n-a.val)).natDegree < n+1
    omega
  have AB (a j) : (A*B) a j = (rowP a).eval (v (z j)) := by
    rw [eval_eq_sum_range' (bound a), ←Fin.sum_univ_eq_sum_range]
    rfl
  have entry (a j : Fin (n+1)) :
      (1-z j)^n*(1-q*z j)*(z j)^a.val -
        (1-(1-z j))^n*(1-q*(1-z j))*(1-z j)^a.val =
          (1-2*z j)*(A*B) a j := by
    have de : n-a.val+a.val=n := Nat.sub_add_cancel (Nat.le_of_lt_succ a.isLt)
    rw [AB]
    simp only [rowP,eval_mul,eval_pow,eval_X,sub_sub_cancel]
    calc
      _ = v (z j)^a.val * ((1-z j)^(n-a.val)*(1-q*z j)-(z j)^(n-a.val)*(1-q*(1-z j))) := by
        rw [show (1-z j)^n = (1-z j)^(n-a.val)*(1-z j)^a.val by rw [←pow_add,de],
            show (z j)^n = (z j)^(n-a.val)*(z j)^a.val by rw [←pow_add,de]]
        simp only [v,mul_pow]; ring
      _ = _ := by rw [diff_eval]; ring
  have triangular : A.BlockTriangular id := by
    intro a j h
    have h' : j.val < a.val := h
    exact (coeff_X_pow_mul' _ _ _).trans (if_neg (Nat.not_le.mpr h'))
  have diag (a : Fin (n+1)) : A a a = if a.val=n then q else 1 := by
    simp only [A,of_apply,rowP,coeff_X_pow_mul',le_refl,if_true,Nat.sub_self,diff_const]
    have : n-a.val=0 ↔ a.val=n := by have := a.isLt; omega
    simp only [this]
  have detA : A.det=q := by
    rw [det_of_upperTriangular triangular,Fin.prod_univ_castSucc]
    simp [diag,Fin.ne_of_lt, Nat.ne_of_lt]
  have main : altDet z (fun t => (1-t)^n*(1-q*t)) =
      (of (fun (a j : Fin (n+1)) => (1-2*z j)*(A*B) a j)).det := by
    apply congrArg det
    ext a j
    exact entry a j
  rw [main,det_mul_row,det_mul,detA]
  simp only [B, det_transpose,det_vandermonde,delta]
  ring

end
end GogMagog.TerminalAlternant
