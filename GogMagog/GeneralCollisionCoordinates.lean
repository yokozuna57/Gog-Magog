import GogMagog.GeneralCollisionKernel
import GogMagog.OddMarkedCoordinates

/-! Identification of the rational representative used in (R3) with the
actual marked Pfaffian from (R1), before collision specialization. -/
namespace GogMagog.GeneralCollision
open Finset IOTZProof ConcreteKernels TowerReduction
noncomputable section
variable {K : Type*} [Field K]
open private boundary_ne_zero from GogMagog.EvenReflection

theorem H_even (r : ℕ) (t : K) (u : ℕ → K) : H (2*r) t u = EvenDeterminants.H r t u := by
  unfold H twoBlock EvenDeterminants.H EvenDeterminants.alternant
  rw [show 2*r/2=r by omega]
  rfl

theorem H_odd (r : ℕ) (t : K) (u : ℕ → K) :
    H (2*r+1) t u = OddSpecialization.oddH r t u := by
  unfold H twoBlock OddSpecialization.oddH
  rw [show (2*r+1)/2=r by omega]

private theorem initial_times_boundary (k : ℕ) :
    let p := ConcreteWeight.P k
    let u := fun i => Reflection.v (node k i)
    let B := ∏ i : Fin k, Reflection.boundary p (Reflection.v (ConcreteWeight.z k i))
    initial k p u * B = (-1:Marked k)^((k/2)*(k/2-1)/2) *
      (∏ i ∈ range k, u i)^((k:ℤ)-2) * H k (p*(p-1)) u / EvenDeterminants.vand k u := by
  intro p u B
  have prodB : (∏ i ∈ range k, Reflection.boundary p (u i))=B := by
    rw [←Fin.prod_univ_eq_prod_range]; exact prod_congr rfl (fun i _ => by simp [u,node_of_lt i.isLt,B])
  have hb : B≠0 := prod_ne_zero_iff.mpr (fun i _ => boundary_ne_zero i)
  simp only [initial,rowWeight,prod_div_distrib,prod_zpow,prodB]
  calc
    _ = ((-1:Marked k)^_ * (∏ i ∈ range k,u i)^((k:ℤ)-2) *
      H k (p*(p-1)) u / EvenDeterminants.vand k u)*(B/B) := by ring
    _ = _ := by rw [div_self hb,mul_one]

/-- Equality in the independent-coordinate rational function field. This
identifies the determinant to restrict; termwise substitution into singular
Pfaffian entries would not define a specialization map on that field. -/
theorem initial_coordinates (k : ℕ) (hk : 0<k) :
    initial k (ConcreteWeight.P k) (fun i => Reflection.v (node k i)) =
      initialFactor (ConcreteWeight.z k) (ConcreteWeight.P k) := by
  let B := ∏ i : Fin k, Reflection.boundary (ConcreteWeight.P k) (Reflection.v (ConcreteWeight.z k i))
  have hb : B≠0 := prod_ne_zero_iff.mpr (fun i _ => boundary_ne_zero i)
  apply (mul_left_inj' hb).mp
  change _ = initialNumerator _ _
  rw [initial_times_boundary]
  rcases Nat.even_or_odd k with ⟨r,e⟩|⟨r,e⟩
  · obtain rfl : k=2*r := by omega
    rw [H_even,A3_marked_coordinates r (by omega),show 2*r/2=r by omega]
    rw [show ((2*r:ℕ):ℤ)-2=((2*r-2:ℕ):ℤ) by omega,zpow_natCast]
    ring
  · obtain rfl : k=2*r+1 := by omega
    rw [H_odd,A3_marked_odd_coordinates,show (2*r+1)/2=r by omega]
    let W := ∏ i ∈ range (2*r+1), Reflection.v (node (2*r+1) i)
    have nz : W≠0 := prod_ne_zero_iff.mpr (fun i hi => nonzero_node i (mem_range.mp hi))
    rw [show ((2*r+1:ℕ):ℤ)-2=((2*r:ℕ):ℤ)-1 by omega,
      zpow_sub₀ nz,zpow_natCast,zpow_one]
    ring

end
end GogMagog.GeneralCollision
