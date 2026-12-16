import GogMagog.FractionalSubstitution
import GogMagog.StripCoefficients
import GogMagog.EndpointCollapse

/-! The finite two-branch endpoint formula for the physical Magog polynomial. -/
namespace GogMagog.MagogWallWalk
open PowerSeries Finset
noncomputable section
variable {R : Type*} [CommRing R]
local notation "S" => PowerSeries R
local notation "X" => (PowerSeries.X : S)

theorem coeff_geo (c : R) (n : ℕ) : coeff R n (geo c) = c^n := by
  have step : geo c = 1 + X*(C R c * geo c) := by
    have e := den_geo c
    unfold den at e
    linear_combination e
  induction n with
  | zero =>
    conv_lhs => rw [step]
    simp
  | succ n ih =>
    conv_lhs => rw [step]
    simp [coeff_succ_X_mul, coeff_C_mul, ih, pow_succ']

theorem coeff_geo_product (f : S) (c : R) (a : ℕ) :
    coeffZ (f*geo c) (a:ℤ) =
      ∑ j ∈ range (a+1), c^j * coeffZ f ((a:ℤ)-j) := by
  simp only [coeffZ, Int.natCast_nonneg, if_true, Int.toNat_natCast]
  rw [mul_comm f,coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => coeff R i (geo c) * coeff R j f)]
  apply sum_congr rfl
  intro j hj
  have h : j≤a := by have := mem_range.mp hj; omega
  rw [coeff_geo, ← Int.natCast_sub h]
  simp

/-- Coefficient of the j-th power of the shifted floor weight, expressed as
the direct and reflected endpoint branches. Integer indices vanish below zero. -/
def floorTerm (p : R) (L a D d j : ℕ) : R :=
  coeffZ (endpointPower (R:=R) a j) ((D:ℤ)+j-d) +
  coeffZ ((1+X)^L*rho p) ((a:ℤ)-d-j)

private theorem plain_binom (L a : ℕ) :
    coeffZ ((1+X)^L) (a:ℤ) = (L.choose a : R) := by
  have h := Polynomial.coeff_one_add_X_pow R L a
  rw [← Polynomial.coeff_coe] at h
  simpa [coeffZ] using h

theorem floorTerm_interior (p : R) (L a D d j : ℕ) (hd : d<D) (bal : L+d=a+D) :
    floorTerm p L a D d j = coeffZ (kernel p L d) ((a:ℤ)-j) := by
  rw [floorTerm,kernel,mul_add,mul_one,←mul_assoc,coeffZ_add,coeffZ_mul_X_pow]
  have reorder : (a:ℤ)-d-j=(a:ℤ)-j-d := by omega
  rw [reorder]
  congr 1
  by_cases hj : j≤a
  · rw [endpointPower,if_pos hj, show a+1-j=(a-j)+1 by omega,
        show (D:ℤ)+j-d=((D+j-d:ℕ):ℤ) by omega,negative_binomial,
        ← Int.natCast_sub hj,plain_binom,show a-j+(D+j-d)=L by omega]
    exact congrArg (fun v : ℕ => (v:R)) (Nat.choose_symm_of_eq_add (show L=(D+j-d)+(a-j) by omega))
  · rw [endpointPower,if_neg hj,positive_binomial_above _ _ (by omega),
      coeffZ_neg _ _ (by omega)]

/-- The finite Taylor expansion of the entire floor-row entry away from
the straight horizontal path. The extra top-degree summand vanishes here. -/
theorem floor_branches (p q : R) (L a D d : ℕ) (hd : d<D) (bal : L+d=a+D) :
    (∑ j ∈ range (a+2), (q-1)^j * floorTerm p L a D d j) =
      coeffZ (kernel p L d * geo (q-1)) (a:ℤ) := by
  simp_rw [floorTerm_interior p L a D d _ hd bal]
  rw [sum_range_succ, coeffZ_neg _ ((a:ℤ)-(a+1:ℕ)) (by omega),
      mul_zero,add_zero,coeff_geo_product]

end
end GogMagog.MagogWallWalk

namespace GogMagog.StripCoefficients
open MagogWallWalk PowerSeries Finset
noncomputable section
variable {R : Type*} [CommRing R]

/-- Both endpoint branches are retained even beyond the physical endpoint
range. The last row is truncated in q-1 at h+1, the degree bound of the
physical enumerator. -/
def branchEntry (m w h : ℕ) (p q : R) (i d : ℕ) : R :=
  let L := m+2*(w+h)-d
  let a := w+h-i
  let D := m+w+h+i
  if i<w then
    coeffZ ((geo (1:R))^(a+1)) ((D:ℤ)-d) +
    coeffZ ((geo (1:R))^(D+1)*fractionalSubst (rho p)) ((a:ℤ)-d)
  else
    ∑ j ∈ range (h+2), (q-1)^j * floorTerm p L h (m+2*w+h) d j

private theorem branches_upper_zero (m w h : ℕ) (p q : R) (i d : ℕ)
    (hi : i<w) (hd : m+2*w+h≤d) : branchEntry m w h p q i d = 0 := by
  rw [branchEntry,if_pos hi,coeffZ_neg _ _ (by omega),coeffZ_neg _ _ (by omega),add_zero]

private theorem branches_last_tail (m w h : ℕ) (p q : R) (hw : 0<w) (s : ℕ) :
    branchEntry m w h p q w (m+2*w+h+s) = EndpointCollapse.tailEntry h (h+1) q s := by
  unfold branchEntry EndpointCollapse.tailEntry
  rw [if_neg (Nat.lt_irrefl _)]
  apply sum_congr rfl
  intro j _
  rw [floorTerm,coeffZ_neg _ ((h:ℤ)-(m+2*w+h+s:ℕ)-j) (by omega),add_zero]
  congr 2
  omega

private theorem interior_entry (m w h : ℕ) (p q : R) (i : Fin (w+1)) (d : ℕ)
    (hd : d<m+2*w+h) : branchEntry m w h p q i.val d = entry m w h p q i.val d := by
  unfold branchEntry entry
  by_cases hi : i.val<w
  · rw [if_pos hi,if_pos hi]
    exact (kernel_two_branches p _ _ _ _ (by have := i.isLt; omega)).symm
  · rw [if_neg hi,if_neg hi,if_neg (Nat.ne_of_lt hd)]
    exact floor_branches p q _ _ _ _ hd (by omega)

end
end GogMagog.StripCoefficients
