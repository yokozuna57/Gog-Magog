import GogMagog.MagogRowOrder
import GogMagog.SimplePole

/-! The reciprocal moving edge of the actual marked Magog rows. Every Taylor
coefficient of one row is a sum of monomials of a fixed total exponent. -/
namespace GogMagog.MagogCollision
open ParameterCoefficient MagogFloorJet MagogPJet WallMomentExchange
noncomputable section
variable {K : Type*} [Field K]

/-- Normalized monomial of total exponent T. -/
def mono (T e : ℤ) (x : K) := x^e*(1-x)^(T-e)
def space (T L : ℤ) (x : K) : AddSubgroup K :=
  AddSubgroup.closure {f | ∃ e : ℤ, L≤e ∧ f=mono T e x}

private theorem basis {T L e : ℤ} (x : K) (h : L≤e) : mono T e x∈space T L x :=
  AddSubgroup.subset_closure ⟨e,h,rfl⟩

/-- The Q-jet on a row, followed by the P-jet, including the individual
1/[x(1-x)] factor multiplying the Schur kernel. -/
def jet (m w h b a : ℕ) (i : Fin (w+1)) (x : K) :=
  atCoeff (1:K) (a:ℤ) (row m w h b i RatFunc.X (RatFunc.C x))/(x*(1-x))

open private front_map bare_map from GogMagog.MagogRowOrder

private theorem collect (x : K) (hx : x≠0) (hy : 1-x≠0)
    (u v : ℤ) (j l : ℕ) :
    (x^u*(1-x)^v)*((x*(1-x)⁻¹)^j*(x*(1-x)⁻¹)^l)/(x*(1-x)) =
      mono (u+v-2) (u+j+l-1) x := by
  rw [←pow_add,mul_pow,div_eq_mul_inv,mul_inv_rev]
  simp only [←zpow_natCast,inv_zpow,←zpow_neg]
  rw [show x⁻¹=x^(-1:ℤ) by simp,show (1-x)⁻¹=(1-x)^(-1:ℤ) by simp]
  unfold mono
  calc
    _ = (x^u*x^((j+l:ℕ):ℤ)*x^(-1:ℤ))*
        ((1-x)^v*(1-x)^(-((j+l:ℕ):ℤ))*(1-x)^(-1:ℤ)) := by ring
    _ = _ := by rw [←zpow_add₀ hx,←zpow_add₀ hx,←zpow_add₀ hy,←zpow_add₀ hy];push_cast;congr 2 <;> ring

theorem jet_mem (m w h b a : ℕ) (i : Fin (w+1)) (x : K) (hx : x≠0) (hy : 1-x≠0) :
    jet m w h b a i x ∈ space (-(m:ℤ)-2*(w+h+1:ℕ)-1)
        (-(m:ℤ)-(w+h+1:ℕ)-i.val-b) x := by
  let A:=w+h-i.val
  let D:=m+w+h+i.val
  let j:=if i.val<w then 0 else b
  let U:=x*(1-x)⁻¹
  let T:ℤ:= -(m:ℤ)-2*(w+h+1:ℕ)-1
  let L:ℤ:= -(m:ℤ)-(w+h+1:ℕ)-i.val-b
  have hj : j≤b := by dsimp [j];split <;> omega
  have hi:=i.isLt
  have eqD : (D:ℤ)+(A:ℤ)=(m:ℤ)+2*(w+h:ℕ) := by dsimp [A,D];omega
  have f : front A D j x/(x*(1-x))=mono T (-(D:ℤ)-j-1) x := by
    unfold front MagogRowComparison.forward mono
    simp only [div_eq_mul_inv,mul_pow,←zpow_natCast, inv_zpow,←zpow_neg,mul_inv_rev,mul_zpow]
    rw [show x⁻¹=x^(-1:ℤ) by simp,show (1-x)⁻¹=(1-x)^(-1:ℤ) by simp]
    calc
      _ = (x^(-(D:ℤ))*x^(-(j:ℤ))*x^(-1:ℤ)) * ((1-x)^(-((A+1:ℕ):ℤ))*(1-x)^(j:ℤ)*(1-x)^(-1:ℤ)) := by ring
      _ = _ := by rw [←zpow_add₀ hx,←zpow_add₀ hx,←zpow_add₀ hy,←zpow_add₀ hy];congr 2; dsimp [T]; omega
  have g (l : ℕ) : bare A (D+1+j) j x*U^l/(x*(1-x)) = mono T (-(A:ℤ)+j+l-1) x := by
    have bare_eq : bare A (D+1+j) j x = (x^(-(A:ℤ))*(1-x)^(-((D+1:ℕ):ℤ)))*U^j := by
      unfold bare U
      have key : (1-x)^(-((D+1:ℕ):ℤ))=((1-x)⁻¹)^(D+1) := by rw [zpow_neg,zpow_natCast,inv_pow]
      rw [key]; simp only [mul_pow,pow_add]; ring
    rw [bare_eq,mul_assoc,collect x hx hy]
    have et : -(A:ℤ) + -((D+1:ℕ):ℤ) -2 = T := by dsimp [T];omega
    rw [et]
  have rowform : row m w h b i RatFunc.X (RatFunc.C x) =
      RatFunc.C (front A D j x) + RatFunc.C (bare A (D+1+j) j x)*wall RatFunc.X (RatFunc.C U) := by
    unfold row; dsimp only [A,D,j,U]
    simp only [front_map,bare_map,map_mul,map_inv₀,map_sub,map_one]
  have fm : front A D j x/(x*(1-x))∈space T L x := by rw [f];apply basis;dsimp [L,D];omega
  have gm (l : ℕ) : bare A (D+1+j) j x*U^l/(x*(1-x))∈space T L x := by
    rw [g];apply basis;dsimp [L,A];omega
  unfold jet
  rw [rowform,map_add,WallMomentExchange.coeff_C,atCoeff_C_mul,wall_coeff]
  cases a with
  | zero =>
    simp only [Nat.cast_zero,if_true,mul_neg,←sub_eq_add_neg,sub_div]
    apply (space T L x).sub_mem fm
    simpa only [pow_one] using gm 1
  | succ a =>
    rw [if_neg (show ((a+1:ℕ):ℤ)≠0 by omega),zero_add,mul_sub,sub_div]
    exact (space T L x).sub_mem (gm a) (gm (a+2))

end
end GogMagog.MagogCollision
