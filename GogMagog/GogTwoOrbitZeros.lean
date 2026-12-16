import GogMagog.GogInitialTwoRows

/-! The reflected two-column numerator has all three orbit zeros, uniformly
in the two parameters. After clearing the powers of v, its remaining factor
is a polynomial in the two invariant coordinates. -/
namespace GogMagog.GogTwoOrbitZeros
open Polynomial ConcreteWeight
noncomputable section
variable {R K : Type*} [CommRing R] [Field K]

private def powerDiff (R : Type*) [CommRing R] : ℕ → R[X]
  | 0 => 0
  | 1 => 1
  | n+2 => powerDiff R (n+1)-X*powerDiff R n

private theorem powerDiff_eval (x : R) : ∀ n : ℕ,
    (x-(1-x))*(powerDiff R n).eval (x*(1-x))=x^n-(1-x)^n
  | 0 => by simp [powerDiff]
  | 1 => by simp [powerDiff]
  | n+2 => by
    simp only [powerDiff,eval_sub,eval_mul,eval_X]
    have a:=powerDiff_eval x (n+1)
    have b:=powerDiff_eval x n
    simp only [pow_succ] at a ⊢
    linear_combination a-(x*(1-x))*b

private def mon (R : Type*) [CommRing R] : ℕ → ℕ → R[X]
  | 0,j => powerDiff R j
  | m+1,0 => -powerDiff R (m+1)
  | m+1,j+1 => X*mon R m j

private theorem mon_eval (x : R) (m j : ℕ) : (x-(1-x))*(mon R m j).eval (x*(1-x))=
    x^j*(1-x)^m-(1-x)^j*x^m := by
  induction m generalizing j with
  | zero => simpa [mon] using powerDiff_eval x j
  | succ m ih =>
    cases j with
    | zero => simpa [mon,sub_eq_add_neg,add_comm] using congrArg Neg.neg (powerDiff_eval x (m+1))
    | succ j =>
      simp only [mon,eval_mul,eval_X,pow_succ]
      linear_combination x*(1-x)*ih j

/-- The power-cleared, reflected row as a polynomial in v. -/
def row (p q : R) (m j : ℕ) : R[X] :=
  mon R m j-C (p+q)*mon R m (j+1)+C (p*q)*mon R m (j+2)

theorem row_clear (p q x : K) (m j : ℕ) (nz : x≠0) (ne : 1-x≠0) :
    (v x)^m*(oneBody p q (-(m:ℤ)) x*x^j-oneBody p q (-(m:ℤ)) (1-x)*(1-x)^j)=
      (x-(1-x))*(row p q m j).eval (v x) := by
  have xh : (v x)^m*(x^m)⁻¹=(1-x)^m := by simp [v,mul_pow,mul_right_comm _ _ ((x^m)⁻¹),nz]
  have yh : (v x)^m*((1-x)^m)⁻¹=x^m := by rw [v,mul_pow,mul_assoc,mul_inv_cancel₀ (pow_ne_zero _ ne),mul_one]
  have lhs : (v x)^m*(oneBody p q (-(m:ℤ)) x*x^j-oneBody p q (-(m:ℤ)) (1-x)*(1-x)^j)=
      (1-x)^m*(1-p*x)*(1-q*x)*x^j-x^m*(1-p*(1-x))*(1-q*(1-x))*(1-x)^j := by
    simp only [oneBody,zpow_neg,zpow_natCast]
    linear_combination ((1-p*x)*(1-q*x)*x^j)*xh-((1-p*(1-x))*(1-q*(1-x))*(1-x)^j)*yh
  rw [lhs]
  simp only [row,eval_add,eval_sub,eval_mul,eval_C,v]
  have a:=mon_eval x m j
  have b:=mon_eval x m (j+1)
  have c:=mon_eval x m (j+2)
  simp only [pow_succ] at b c
  linear_combination -a+(p+q)*b-(p*q)*c

end
end GogMagog.GogTwoOrbitZeros
