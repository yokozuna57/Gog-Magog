import GogMagog.IOTZMarked

/-! Marked determinant and Pfaffian formulas on the independent spectral coordinates. -/
namespace GogMagog.IOTZProof
open Finset Schur EvenDeterminants Reflection TowerReduction ConcreteKernels
noncomputable section
variable {k : ℕ}

/-- The spectral parameter used for interpolation is invertible at every named coordinate. -/
theorem spectral_node_ne_zero (i : ℕ) (hi : i<k) : spectral (node k i) ≠ 0 := by
  letI : CharZero (Marked k) := charZero_of_injective_ringHom
    (((MarkedRegularity.embed k).comp (RationalTowerResidue.ground ℚ k)).injective)
  let j : Fin k := ⟨i,hi⟩
  let z := ConcreteWeight.z k j
  have hv : v z ≠ 0 := by simpa only [node_of_lt hi] using nonzero_node i hi
  have hn : 2*z-1 ≠ 0 := sub_ne_zero.mpr (sub_ne_zero.mp (MarkedRegularity.reflection_denominator j)).symm
  have hc := survives (v (MvPolynomial.X j) + 2 : MultivariateResidue.Poly ℚ k)
    (fun _ => 3) (by norm_num [v,bar])
  have hm : v z+2 ≠ 0 := by simpa only [v,bar,map_add,map_ofNat,map_mul,map_sub,map_one,coord] using hc
  have fac : spectral z * (2*v z) = (2*z-1)*(v z+2) := by
    unfold spectral
    field_simp [hv]
    ring
  rw [node_of_lt hi]
  intro hz
  change spectral z = 0 at hz
  rw [hz,zero_mul] at fac
  exact mul_ne_zero hn hm fac.symm

/-- Regularity of the second marked denominator on every named spectral coordinate. -/
theorem reflected_P_denominator (i : Fin k) :
    1 - ConcreteWeight.P k * (1-ConcreteWeight.z k i) ≠ 0 := by
  simpa only [ConcreteWeight.P,ConcreteWeight.z,map_sub,map_one] using
    MarkedRegularity.one_sub_X_mul_C (1-RatFunc.C (RationalTowerResidue.variableAt ℚ k i))

/-- Formula (A3) with the actual mark P and the independent spectral variables. -/
theorem A3_marked_coordinates (r : ℕ) (hr : 0<r) :
    let k := 2*r
    let y := fun i => v (node k i)
    let p := ConcreteWeight.P k
    initialNumerator (ConcreteWeight.z k) p =
      (-1:Marked k)^(r*(r-1)/2)*(∏ i ∈ range k,y i)^(k-2) /
        vand k y * H r (p*(p-1)) y := by
  dsimp only
  let k := 2*r
  letI : CharZero (Marked k) := charZero_of_injective_ringHom
    (((MarkedRegularity.embed k).comp (RationalTowerResidue.ground ℚ k)).injective)
  have eq (i j : ℕ) (hi : i<k) (hj : j<k) (ij : i≠j) :=
    two_nodes (k:=k) ⟨i,hi⟩ ⟨j,hj⟩ (fun e => ij (congrArg Fin.val e))
  have proj (i : Fin k) : node k i.val = ConcreteWeight.z k i := node_of_lt i.isLt
  have e := A3_marked_even r hr (node k) (ConcreteWeight.P k)
    (fun i hi => nonzero_node i hi) (fun i hi => spectral_node_ne_zero i hi)
    (by intro i hi j hj d; rw [node_of_lt hi,node_of_lt hj]; exact (eq i j hi hj d).1)
    (by intro i hi j hj d; rw [node_of_lt hi,node_of_lt hj]; exact (eq i j hi hj d).2.1)
    (by intro i hi j hj d; rw [node_of_lt hi,node_of_lt hj]; exact (eq i j hi hj d).2.2.1)
    (by intro i; rw [proj]; exact reflected_P_denominator i)
    (by intro i; rw [proj]; exact MarkedRegularity.P_denominator i)
  simpa only [proj] using e

/-- Formula (A6) for every positive even width, with both determinants evaluated
at the named coordinates and the actual boundary mark. -/
theorem A6_marked_coordinates (r : ℕ) (hr : 0<r) :
    let k := 2*r
    let y := fun i => v (node k i)
    let p := ConcreteWeight.P k
    (-1:Marked k)^(k.choose 2)*pairProd k (fun i j => Reflection.V (y i) (y j)) /
        vand k y * recursivePf (fun i j => L (p*(p-1)) (y i) (y j)) r (range k) =
      initialFactor (ConcreteWeight.z k) 0 * initialNumerator (ConcreteWeight.z k) p :=
  A6_coordinates_of_marked_A3 r hr (A3_marked_coordinates r hr)

end
end GogMagog.IOTZProof
