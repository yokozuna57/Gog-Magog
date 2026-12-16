import GogMagog.GeneralCollisionBoundary
import GogMagog.GeneralRegularInitial

/-! The endpoint order of the whole initial factor, for every mark degree. -/
namespace GogMagog.GeneralCollision
open Finset GeneralAlternantFactor Polynomial
noncomputable section
variable {R K : Type*} [CommRing R] [Field K]

def spectatorDen (n : ℕ) (p : R) (u : ℕ → R) :=
  ∏ i ∈ range n, u i^(n+2)*Reflection.boundary p (u i)

def spectatorNum (n : ℕ) (p : R) (u : ℕ → R) :=
  (-1:R)^((n/2)*(n/2-1)/2) * cofactor (fun i : Fin n => u i)
    (fun j => OrbitInitial.clearH n j.val (C (p*(p-1))) (X:R[X]))

/-- A polynomial numerator and a denominator invertible at (η, ε)=(0,0)
for ε^(k−3) F_{P,k} on the endpoint chart; k=n+2. -/
theorem initial_endpoint_squared (n : ℕ) (p e : K) (u : ℕ → K)
    (hy : u n=e*(1-e)) (hx : u (n+1)=-(1-e)/e^2)
    (nz : ∀ i<n+2, u i≠0) (ab : u n≠u (n+1))
    (outside : ∀ i<n, u i≠u n ∧ u i≠u (n+1))
    (vd : EvenDeterminants.vand n u≠0) (hp : 1-p*e≠0)
    (hb : Reflection.boundary p (e*(1-e))≠0) :
    (e^((n:ℤ)-1) * initial (n+2) p u)^2 =
      ((endNum n p e u * spectatorNum n p u) /
       (endDen p e * spectatorDen n p u))^2 := by
  have ne := nz n (by omega)
  rw [hy] at ne
  have he := left_ne_zero_of_mul ne
  have hs := right_ne_zero_of_mul ne
  have hv : OrbitInitial.v (OrbitRows.second e) = -(1-e)/e^2 := by
    unfold OrbitInitial.v OrbitRows.second
    field_simp [he]; ring_nf; simp
  have meet : EvenDeterminants.J (u (n+1))=EvenDeterminants.J (u n) := by
    rw [hx,←hv,hy]
    exact (OrbitInitial.orbit_J e he hs).1
  have h := R3_squared n p u nz ab meet outside
  have loc := end_multiplier n p e u he hs hp hb
  dsimp only at loc
  rw [←hy,←hx] at loc
  let edge := (u n*u (n+1))^n*(1+p*(p-1)*u n*u (n+1)) /
    (Reflection.boundary p (u n)*Reflection.boundary p (u (n+1)))
  let roots := ∏ i ∈ range n, (u i-(u n*u (n+1))⁻¹)
  change initial (n+2) p u ^2 = (edge * initial n p u * roots)^2 at h
  change e^((n:ℤ)-1)*edge*roots=endNum n p e u/endDen p e at loc
  have low := regularInitial_eq n p u (fun i hi => nz i (by omega)) vd
  rw [mul_pow,h,←mul_pow]
  rw [show e^((n:ℤ)-1)*(edge*initial n p u*roots) =
      (e^((n:ℤ)-1)*edge*roots)*initial n p u by ring,loc,low]
  change (_/_ * (spectatorNum n p u/spectatorDen n p u))^2=_
  rw [div_mul_div_comm]

end
end GogMagog.GeneralCollision
