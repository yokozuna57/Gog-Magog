import GogMagog.GeneralCollisionNatural
import GogMagog.OrbitInitial

/-! The normalized rank-drop identity (R3) on its generic collision divisor. -/
namespace GogMagog.GeneralCollision
open Finset
open EvenDeterminants (J vand)
noncomputable section
variable {K : Type*} [Field K]

private theorem collision_conic (a b : K) (ha : a≠0) (hb : b≠0)
    (neq : a≠b) (meet : J b=J a) : a^2*b^2-3*a*b+a+b=0 := by
  have h := (div_eq_div_iff (pow_ne_zero 2 hb) (pow_ne_zero 2 ha)).mp meet
  apply (mul_eq_zero.mp (_ : (a-b)*(a^2*b^2-3*a*b+a+b)=0)).resolve_left (sub_ne_zero.mpr neq)
  linear_combination h

/-- The third root is uniquely determined by the first two on the simple locus. -/
theorem J_difference (a b x : K) (ha : a≠0) (hb : b≠0) (hx : x≠0)
    (neq : a≠b) (meet : J b=J a) :
    J x-J a = -((a-x)*(b-x))*(x-(a*b)⁻¹)/x^2 := by
  have conic := collision_conic a b ha hb neq meet
  unfold EvenDeterminants.J
  field_simp [ha,hb,hx]
  linear_combination -a*x^3*(x-a)*conic

def rowWeight (n : ℕ) (p x : K) :=
  x^((n:ℤ)-2) / Reflection.boundary p x

/-- The right hand side of (A3), including the column-order sign and all
one-body weights. Integer powers give the same convention in ranks 0 and 1. -/
def initial (n : ℕ) (p : K) (u : ℕ → K) :=
  (-1:K)^((n/2)*(n/2-1)/2) * (∏ i ∈ range n, rowWeight n p (u i)) *
    H n (p*(p-1)) u / vand n u

private theorem cross_vand (n : ℕ) (u : ℕ → K) :
    vand (n+2) u = (u (n+1)-u n) *
      (∏ i ∈ range n, ((u n-u i)*(u (n+1)-u i))) * vand n u := by
  unfold EvenDeterminants.vand
  rw [EvenDeterminants.pair_succ,EvenDeterminants.pair_succ,prod_range_succ,prod_mul_distrib]
  ring

private theorem joint_weights (n : ℕ) (p a b : K) (u : ℕ → K)
    (ha : a≠0) (hb : b≠0) (neq : a≠b) (meet : J b=J a)
    (nz : ∀ i<n, u i≠0) :
    (∏ i ∈ range n, rowWeight (n+2) p (u i)) * (∏ i ∈ range n, (J (u i)-J a)) =
      (-1:K)^n * (∏ i ∈ range n, ((a-u i)*(b-u i))) *
      (∏ i ∈ range n, rowWeight n p (u i)) * (∏ i ∈ range n, (u i-(a*b)⁻¹)) := by
  have one (i : ℕ) (hi : i ∈ range n) :
      rowWeight (n+2) p (u i) * (J (u i)-J a) =
        (-1:K) * ((a-u i)*(b-u i)) * rowWeight n p (u i) * (u i-(a*b)⁻¹) := by
    have hu := nz i (mem_range.mp hi)
    rw [J_difference a b (u i) ha hb hu neq meet]
    unfold rowWeight
    have ep : ((n+2:ℕ):ℤ)-2 = ((n:ℤ)-2) + 2 := by omega
    rw [ep,zpow_add₀ hu]
    simp only [zpow_ofNat]
    let A := (u i)^((n:ℤ)-2)
    let q := -((a-u i)*(b-u i))*(u i-(a*b)⁻¹)
    change (A*(u i)^2 / _) * (q/(u i)^2) = _
    calc
      _ = (A/Reflection.boundary p (u i))*q*((u i)^2*((u i)^2)⁻¹) := by ring
      _ = _ := by rw [mul_inv_cancel₀ (pow_ne_zero 2 hu)]; dsimp [A,q]; ring
  rw [←prod_mul_distrib, prod_congr rfl one]
  simp only [prod_mul_distrib,prod_const,card_range]

private theorem negative_square (e : ℕ) : ((-1:K)^e)^2=1 := by
  rw [←pow_mul, Nat.mul_comm, pow_mul]
  simp

/-- A3 specialized to the two last colliding rows. All spectators are kept.
The squared equation records precisely the sign convention allowed in (R3). -/
theorem R3_squared (n : ℕ) (p : K) (u : ℕ → K)
    (nz : ∀ i<n+2, u i≠0)
    (ab : u n≠u (n+1)) (meet : J (u (n+1))=J (u n))
    (outside : ∀ i<n, u i≠u n ∧ u i≠u (n+1)) :
    initial (n+2) p u ^ 2 =
      (((u n*u (n+1))^n*(1+p*(p-1)*u n*u (n+1)) /
        (Reflection.boundary p (u n)*Reflection.boundary p (u (n+1)))) *
        initial n p u * (∏ i ∈ range n, (u i-(u n*u (n+1))⁻¹)))^2 := by
  let a := u n
  let b := u (n+1)
  let t := p*(p-1)
  let W := ∏ i ∈ range n, rowWeight (n+2) p (u i)
  let U := ∏ i ∈ range n, rowWeight n p (u i)
  let C := ∏ i ∈ range n, ((a-u i)*(b-u i))
  let D := ∏ i ∈ range n, (J (u i)-J a)
  let T := ∏ i ∈ range n, (u i-(a*b)⁻¹)
  let V := vand n u
  have c0 : C≠0 := prod_ne_zero_iff.mpr (fun i hi =>
    mul_ne_zero (sub_ne_zero.mpr (outside i (mem_range.mp hi)).1.symm)
      (sub_ne_zero.mpr (outside i (mem_range.mp hi)).2.symm))
  have ba : b-a≠0 := sub_ne_zero.mpr ab.symm
  have wt : W*D = (-1:K)^n*C*U*T := joint_weights n p a b u
    (nz n (by omega)) (nz (n+1) (by omega)) ab meet (fun i hi => nz i (by omega))
  have hdet : H (n+2) t u ^ 2 = ((b-a)*(1+t*a*b)*D*H n t u)^2 :=
    H_collision n t u meet
  have vd : vand (n+2) u=(b-a)*C*V := cross_vand n u
  have wh (x : K) : rowWeight (n+2) p x = x^n / Reflection.boundary p x := by
    unfold rowWeight
    rw [show ((n+2:ℕ):ℤ)-2=(n:ℤ) by omega,zpow_natCast]
  have wu : (∏ i ∈ range (n+2), rowWeight (n+2) p (u i)) =
      W * (a^n / Reflection.boundary p a) * (b^n / Reflection.boundary p b) := by
    rw [prod_range_succ,prod_range_succ,wh,wh]
  unfold initial
  rw [vd,wu]
  change ((-1:K)^_ * (W * _ * _) * H (n+2) t u / ((b-a)*C*V))^2 =
    (((a*b)^n*(1+t*a*b)/(Reflection.boundary p a * Reflection.boundary p b)) *
    ((-1:K)^_ * U * H n t u / V) * T)^2
  simp only [div_pow,mul_pow,negative_square,one_mul,hdet]
  have ws := congrArg (fun q : K => q^2) wt
  simp only [mul_pow,negative_square,one_mul] at ws
  simp only [mul_pow] at *
  simp only [div_eq_mul_inv, mul_inv_rev]
  have c2 : C^2 ≠ 0 := pow_ne_zero _ c0
  have ba2 : (b-a)^2 ≠ 0 := pow_ne_zero _ ba
  let Y := (a^n)^2*(b^n)^2*(1+t*a*b)^2*(H n t u)^2 *
    (Reflection.boundary p a ^ 2)⁻¹*(Reflection.boundary p b ^ 2)⁻¹*(V^2)⁻¹
  calc
    _ = (W^2*D^2)*Y*(C^2)⁻¹*((b-a)^2*((b-a)^2)⁻¹) := by dsimp [Y]; ring
    _ = U^2*T^2*Y*(C^2*(C^2)⁻¹) := by rw [ws,mul_inv_cancel₀ ba2]; ring
    _ = _ := by rw [mul_inv_cancel₀ c2]; dsimp [Y]; ring

/-- Formula (R3), up to the column-order sign, on each of the three actual
Möbius collision branches. The equality of J-values is proved internally. -/
theorem R3_on_orbit (n : ℕ) (p : K) (u : ℕ → K) (y x : K)
    (hy : u n = OrbitInitial.v y) (hx : u (n+1) = OrbitInitial.v x)
    (branch : x=1/y ∨ x=1-1/y ∨ x=1/(1-y))
    (nz : ∀ i<n+2, u i≠0) (ab : u n≠u (n+1))
    (outside : ∀ i<n, u i≠u n ∧ u i≠u (n+1)) :
    let rhs := ((u n*u (n+1))^n*(1+p*(p-1)*u n*u (n+1)) /
      (Reflection.boundary p (u n)*Reflection.boundary p (u (n+1)))) *
      initial n p u * (∏ i ∈ range n, (u i-(u n*u (n+1))⁻¹))
    initial (n+2) p u = rhs ∨ initial (n+2) p u = -rhs := by
  have yn := nz n (by omega)
  rw [hy] at yn
  have orbit := OrbitInitial.orbit_J y (left_ne_zero_of_mul yn) (right_ne_zero_of_mul yn)
  apply sq_eq_sq_iff_eq_or_eq_neg.mp
  apply R3_squared n p u nz ab _ outside
  rw [hy,hx]
  rcases branch with h|h|h <;> subst x
  · have e : OrbitInitial.v (1/y)=OrbitInitial.v (OrbitRows.second y) := by
      unfold OrbitInitial.v OrbitRows.second; ring
    rw [e]; exact orbit.1
  · exact orbit.1
  · exact orbit.2

end
end GogMagog.GeneralCollision
