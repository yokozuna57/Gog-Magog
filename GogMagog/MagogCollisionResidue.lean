import GogMagog.MagogCollision

/-! Each reciprocal Schur edge of the parameter-extracted Magog determinant
has a second residue of zero, at every finite center. -/
namespace GogMagog.MagogCollision
open MagogRationalRows ParameterCoefficient
noncomputable section
variable {K : Type*} [Field K]
local notation "Y" => (RatFunc.X : RatFunc K)

private theorem one_sub_X : (1-Y)≠0 := by
  intro hz
  have nz := (IsFractionRing.injective (Polynomial K) (RatFunc K)).ne (Polynomial.X_sub_C_ne_zero (1:K))
  apply nz
  simpa using (show Y-1=0 by linear_combination -hz)

private theorem pure_pow (c : K) (b : ℤ) (hb : b≤ -2) :
    Residue.atPoint c ((1-Y)^b)=0 := by
  classical
  let n:=(-b).toNat
  have ne : n≠1 := by dsimp [n];omega
  have eq : ((1-Y)^b) = Residue.part (1:K) ((-1:K)^n) n := by
    rw [show b= -(n:ℤ) by dsimp [n];omega,zpow_neg,zpow_natCast]
    unfold Residue.part
    rw [show (1-Y)=(-1:RatFunc K)*(Y-RatFunc.C 1) by simp,mul_pow,mul_inv_rev]
    simp only [map_pow,map_neg,map_one,div_eq_mul_inv,←inv_pow,inv_neg,inv_one,mul_comm]
  rw [eq,Residue.residue_part]; simp [ne]

private theorem fixed (c : K) (n : ℕ) (b : ℤ) (deg : b+n≤ -2) :
    Residue.atPoint c ((Y^n)*(1-Y)^b)=0 := by
  induction n generalizing b with
  | zero => simpa using pure_pow c b (by omega)
  | succ n ih =>
    have eq : (Y^(n+1))*(1-Y)^b = Y^n*(1-Y)^b-Y^n*(1-Y)^(b+1) := by
      rw [zpow_add_one₀ one_sub_X b,pow_succ];ring
    rw [eq,map_sub,ih b (by omega),ih (b+1) (by omega),sub_zero]

/-- Uniform two-endpoint cancellation for every pure row term. -/
private theorem closed_monomial (c : K) (T u v : ℤ) (lo : 0≤ -T+v-2) (hi : T-u≤ -2) :
    Residue.atPoint c (((1-Y^2)/Y^2)*mono T u Y⁻¹*mono T v Y)=0 := by
  have yn := RatFunc.X_ne_zero (K:=K)
  have un := one_sub_X (K:=K)
  let L:= -T+v-2
  let B:=(T-u)+(T-v)
  have e : ((1-Y^2)/Y^2)*mono T u Y⁻¹*mono T v Y =
      (-1:RatFunc K)^(T-u) * ((Y^L)*(1-Y)^B - Y^(L+2)*(1-Y)^B) := by
    have invsub : 1-Y⁻¹=(-1:RatFunc K)*(1-Y)*Y⁻¹ := by field_simp
    unfold mono
    rw [invsub]
    simp only [mul_zpow,inv_zpow,←zpow_neg]
    rw [show (1-Y^2)/Y^2=(1-Y^2)*Y^(-2:ℤ) by rw [show (-2:ℤ)= -((2:ℕ):ℤ) by decide,zpow_neg,zpow_natCast,div_eq_mul_inv]]
    have ypow : Y^(-2:ℤ)*Y^(-u)*Y^(-(T-u))*Y^v=Y^L := by
      rw [←zpow_add₀ yn,←zpow_add₀ yn,←zpow_add₀ yn];congr 1; dsimp [L];ring
    have upow : (1-Y)^(T-u)*(1-Y)^(T-v)=(1-Y)^B := (zpow_add₀ un ..).symm
    rw [zpow_add₀ yn L 2]
    calc
      _ = (-1:RatFunc K)^(T-u)*((Y^(-2:ℤ)*Y^(-u)*Y^(-(T-u))*Y^v)*
          ((1-Y)^(T-u)*(1-Y)^(T-v))*(1-Y^2)) := by ring
      _ = _ := by rw [ypow,upow];simp only [zpow_ofNat];ring
  have n : L=L.toNat := (Int.toNat_of_nonneg lo).symm
  have reg (d : ℕ) (hd : d≤2) : Residue.atPoint c (Y^(L+(d:ℤ))*(1-Y)^B)=0 := by
    rw [n,←Nat.cast_add, zpow_natCast]
    apply fixed;dsimp [B,L] at *;omega
  have ec : (-1:RatFunc K)^(T-u)=RatFunc.C ((-1:K)^(T-u)) := by simp
  rw [e,ec]
  change atCoeff c (-1) (RatFunc.C _ * _)=0
  rw [MagogFloorJet.atCoeff_C_mul,map_sub]
  change _ * (Residue.atPoint c _ - Residue.atPoint c _)=0
  have c0:=reg 0 (by decide)
  simp only [Nat.cast_zero,add_zero] at c0
  have c2:=reg 2 (by decide)
  norm_num only [Nat.cast_ofNat] at c2
  rw [c0,c2,sub_zero,mul_zero]

end
end GogMagog.MagogCollision
