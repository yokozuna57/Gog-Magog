import GogMagog.MagogBinomial
import Mathlib.RingTheory.MvPowerSeries.Substitution
import Mathlib.Algebra.Polynomial.Coeff

/-! The coefficient identity for x=z/(1-z), using genuine substitution of
formal power series. Its only inverse has constant term one. -/
namespace GogMagog.MagogWallWalk
open PowerSeries
noncomputable section
variable {R : Type*} [CommRing R]
local notation "S" => PowerSeries R
local notation "X" => (PowerSeries.X : S)
local notation "G" => geo (1 : R)

/-- Substitution of X/(1-X) for the variable. -/
def fractionalSubst : S →ₐ[R] S :=
  MvPowerSeries.substAlgHom (a := fun _ : Unit => X * G)
    (MvPowerSeries.hasSubst_of_constantCoeff_zero (fun _ => by
      change constantCoeff R (X*G) = 0
      simp))

theorem fractionalSubst_X : fractionalSubst X = X*G :=
  MvPowerSeries.substAlgHom_X _ ()

private theorem coeff_one_add_pow (n k : ℕ) :
    coeff R k ((1+X)^n) = (n.choose k : R) := by
  have h := Polynomial.coeff_one_add_X_pow R n k
  rw [← Polynomial.coeff_coe] at h
  simpa using h

private theorem coeff_constant_parts (r n : ℕ) (c : R) :
    coeff R n (G^(r+1)*C R c) = coeff R n ((1+X)^(r+n)*C R c) := by
  have h := negative_binomial (R:=R) r n
  simpa [coeffZ,coeff_mul_C,coeff_one_add_pow] using congrArg (fun v : R => v*c) h

/-- For all formal series f, [z^n](1-z)^(-r-1) f(z/(1-z))
is [x^n](1+x)^(r+n) f(x). -/
theorem fractional_series_coeff (f : S) (r n : ℕ) :
    coeff R n (G^(r+1) * fractionalSubst f) = coeff R n ((1+X)^(r+n)*f) := by
  let tail (g : S) : S := mk fun i => coeff R (i+1) g
  have expand (g : S) : g=X*tail g + C R (constantCoeff R g) := eq_X_mul_shift_add_const g
  have left (s : ℕ) (g : S) :
      G^(s+1) * fractionalSubst g =
        X*(G^(s+1+1) * fractionalSubst (tail g)) + G^(s+1)*C R (constantCoeff R g) := by
    conv_lhs => rw [expand g, map_add, map_mul, fractionalSubst_X]
    have hc (c : R) : fractionalSubst (C R c) = C R c := fractionalSubst.commutes c
    rw [hc,pow_succ G (s+1)]
    ring
  have right (s : ℕ) (g : S) : (1+X)^s*g =
      X*((1+X)^s*tail g) + (1+X)^s*C R (constantCoeff R g) := by
    conv_lhs => rw [expand g]
    ring
  induction n generalizing f r with
  | zero =>
    rw [left,right (r+0),map_add,map_add]
    simpa [coeff_zero_eq_constantCoeff_apply] using coeff_constant_parts r 0 (constantCoeff R f)
  | succ n ih =>
    rw [left,right (r+(n+1)),map_add,map_add,coeff_succ_X_mul,coeff_succ_X_mul,
      coeff_constant_parts r (n+1),ih (tail f) (r+1),show r+1+n=r+(n+1) by omega]

/-- Two separate coefficient extractions for each unmarked (upper) row:
the ordinary binomial branch and the reflected branch. Signed indices let the
same formula include columns above the row's possible endpoint range. -/
theorem kernel_two_branches (p : R) (L a D d : ℕ) (balance : L+d=a+D) :
    coeffZ (kernel p L d) (a:ℤ) =
      coeffZ (G^(a+1)) ((D:ℤ)-d) +
      coeffZ (G^(D+1)*fractionalSubst (rho p)) ((a:ℤ)-d) := by
  have main : coeffZ ((1+X)^L) (a:ℤ) = coeffZ (G^(a+1)) ((D:ℤ)-d) := by
    by_cases hd : d≤D
    · rw [← Int.natCast_sub hd,negative_binomial,show a+(D-d)=L by omega]
      have bins : L.choose a=L.choose (D-d) := Nat.choose_symm_of_eq_add (by omega)
      simp [coeffZ,coeff_one_add_pow,bins]
    · rw [coeffZ_neg (G^(a+1)) ((D:ℤ)-d) (by omega)]
      simp [coeffZ,coeff_one_add_pow,Nat.choose_eq_zero_of_lt (show L<a by omega)]
  have reflected :
      coeffZ ((1+X)^L*rho p) ((a:ℤ)-d) =
        coeffZ (G^(D+1)*fractionalSubst (rho p)) ((a:ℤ)-d) := by
    by_cases hd : d≤a
    · rw [← Int.natCast_sub hd]
      simp only [coeffZ,Int.natCast_nonneg,if_true,Int.toNat_natCast]
      rw [fractional_series_coeff,show D+(a-d)=L by omega]
    · rw [coeffZ_neg _ _ (by omega),coeffZ_neg _ _ (by omega)]
  rw [kernel,mul_add,mul_one,← mul_assoc,coeffZ_add,coeffZ_mul_X_pow,main,reflected]

end
end GogMagog.MagogWallWalk
