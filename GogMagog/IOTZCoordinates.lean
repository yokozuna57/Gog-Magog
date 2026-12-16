import GogMagog.IOTZUnmarked
import GogMagog.MultivariateResidue

/-! The unmarked determinant formula over the actual multivariate marked field. -/
namespace GogMagog.IOTZProof
open Finset Schur EvenDeterminants Reflection TowerReduction ConcreteKernels
noncomputable section
variable {k : ℕ}

def polyEmbed (k : ℕ) : MultivariateResidue.Poly ℚ k →+* Marked k :=
  (MarkedRegularity.embed k).comp (MultivariateResidue.polyMap ℚ k)

theorem coord (i : Fin k) : polyEmbed k (MvPolynomial.X i) = ConcreteWeight.z k i := by
  simp [polyEmbed,MultivariateResidue.polyMap_X,MarkedRegularity.embed,ConcreteWeight.z]

theorem survives (p : MultivariateResidue.Poly ℚ k) (w : Fin k → ℚ)
    (h : MvPolynomial.eval w p≠0) : polyEmbed k p≠0 := by
  have inj := (MarkedRegularity.embed k).injective.comp (MultivariateResidue.polyMap_injective ℚ k)
  intro e
  have hp : p = 0 := inj (e.trans (map_zero (polyEmbed k)).symm)
  exact h (by rw [hp,map_zero])

/-- Extension by zero outside the matrix indices. -/
def node (k i : ℕ) : Marked k := if h : i<k then ConcreteWeight.z k ⟨i,h⟩ else 0

theorem node_of_lt {i : ℕ} (h : i<k) : node k i = ConcreteWeight.z k ⟨i,h⟩ := dif_pos h

theorem nonzero_node (i : ℕ) (h : i<k) : v (node k i) ≠ 0 := by
  let u : Fin k := ⟨i,h⟩
  rw [node_of_lt h]
  have h0 : ConcreteWeight.z k u≠0 := MarkedRegularity.branch_ne_zero u false
  have h1 : 1-ConcreteWeight.z k u≠0 := MarkedRegularity.branch_ne_zero u true
  exact mul_ne_zero h0 h1

theorem two_nodes (i j : Fin k) (ij : i≠j) :
    let a := ConcreteWeight.z k i
    let b := ConcreteWeight.z k j
    v a ≠ v b ∧ C a b ≠ 0 ∧ J (v a) ≠ J (v b) ∧ Reflection.V (v a) (v b) ≠ 0 := by
  dsimp only
  let w : Fin k → ℚ := Function.update (fun _ => 3) i 2
  have w1 : w i=2 := Function.update_self ..
  have w2 : w j=3 := Function.update_of_ne ij.symm ..
  let a : MultivariateResidue.Poly ℚ k := MvPolynomial.X i
  let b : MultivariateResidue.Poly ℚ k := MvPolynomial.X j
  have fa : polyEmbed k a=ConcreteWeight.z k i := coord i
  have fb : polyEmbed k b=ConcreteWeight.z k j := coord j
  have v₁ (u : MultivariateResidue.Poly ℚ k) : polyEmbed k (v u)=v (polyEmbed k u) := by
    simp [v,bar]
  have cv (p q : MultivariateResidue.Poly ℚ k) :
      polyEmbed k (E p q*S p q)=C (polyEmbed k p) (polyEmbed k q) := by simp [C,E,S]
  have e1 := survives (v a-v b) w (by norm_num [v,bar,a,b,w1,w2])
  have e2 := survives (E a b*S a b) w (by norm_num [E,S,a,b,w1,w2])
  have e3 := survives ((1-v a)^3*(v b)^2-(1-v b)^3*(v a)^2) w (by norm_num [v,bar,a,b,w1,w2])
  have e4 := survives (Reflection.V (v a) (v b)) w (by norm_num [Reflection.V,v,bar,a,b,w1,w2])
  have ha : v (ConcreteWeight.z k i) ≠ 0 := by simpa [node,i.isLt] using nonzero_node i.val i.isLt
  have hb : v (ConcreteWeight.z k j) ≠ 0 := by simpa [node,j.isLt] using nonzero_node j.val j.isLt
  simp only [map_sub,map_pow,map_mul,map_one,v₁,fa,fb] at e1 e3
  rw [cv,fa,fb] at e2
  simp only [Reflection.V,map_add,map_sub,map_mul,map_pow,map_ofNat,v₁,fa,fb] at e4
  refine ⟨sub_ne_zero.mp e1,e2,?_,e4⟩
  intro eq
  exact e3 (sub_eq_zero.mpr ((div_eq_div_iff (pow_ne_zero _ ha) (pow_ne_zero _ hb)).mp eq))

/-- Formula (A3) at P=0 over the named, independent spectral variables:
the positive even width is its only hypothesis. -/
theorem A3_zero_coordinates (r : ℕ) (hr : 0<r) :
    let k := 2*r
    let y := fun i => v (node k i)
    initialFactor (ConcreteWeight.z k) 0 =
      (-1:Marked k)^(r*(r-1)/2)*(∏ i ∈ range k,y i)^(k-2) / vand k y * H r 0 y := by
  dsimp only
  let k := 2*r
  letI : CharZero (Marked k) := charZero_of_injective_ringHom
    (((MarkedRegularity.embed k).comp (RationalTowerResidue.ground ℚ k)).injective)
  have eq (i j : ℕ) (hi : i<k) (hj : j<k) (ij : i≠j) :=
    two_nodes (k:=k) ⟨i,hi⟩ ⟨j,hj⟩ (fun h => ij (congrArg Fin.val h))
  have proj (i : Fin k) : node k i.val = ConcreteWeight.z k i := by simp [node,i.isLt]
  have e := A3_zero r hr (node k) (fun i hi => nonzero_node i hi)
    (by intro i hi j hj d; rw [node_of_lt hi,node_of_lt hj]; exact (eq i j hi hj d).1)
    (by intro i hi j hj d; rw [node_of_lt hi,node_of_lt hj]; exact (eq i j hi hj d).2.1)
    (by intro i hi j hj d; rw [node_of_lt hi,node_of_lt hj]; exact (eq i j hi hj d).2.2.1)
  simpa only [proj] using e
/-- Draft numerator N_P built from the concrete initial Pfaffian. -/
def initialNumerator {K : Type*} [Field K] (z : Fin k → K) (p : K) :=
  initialFactor z p * ∏ i, Reflection.boundary p (v (z i))

/-- The marked (A3) formula alone implies (A6) over the named coordinates.
All denominator, genericity, sign, and unmarked determinant conditions are proved. -/
theorem A6_coordinates_of_marked_A3 (r : ℕ) (hr : 0<r) :
    let k := 2*r
    let z := ConcreteWeight.z k
    let y := fun i => v (node k i)
    let p := ConcreteWeight.P k
    let t := p*(p-1)
    initialNumerator z p =
        (-1:Marked k)^(r*(r-1)/2)*(∏ i ∈ range k,y i)^(k-2) / vand k y * H r t y →
      (-1:Marked k)^(k.choose 2) * pairProd k (fun i j => Reflection.V (y i) (y j)) /
        vand k y * recursivePf (fun i j => L t (y i) (y j)) r (range k) =
        initialFactor z 0 * initialNumerator z p := by
  dsimp only
  intro marked
  let k := 2*r
  letI : CharZero (Marked k) := charZero_of_injective_ringHom
    (((MarkedRegularity.embed k).comp (RationalTowerResidue.ground ℚ k)).injective)
  have eq (i j : ℕ) (hi : i<k) (hj : j<k) (ij : i≠j) :=
    two_nodes (k:=k) ⟨i,hi⟩ ⟨j,hj⟩ (fun h => ij (congrArg Fin.val h))
  have e := A6_even_of_marked_A3 r hr (node k) _ _ (fun i hi => nonzero_node i hi)
    (by intro i hi j hj d; rw [node_of_lt hi,node_of_lt hj]; exact (eq i j hi hj d).1)
    (by intro i hi j hj d; rw [node_of_lt hi,node_of_lt hj]; exact (eq i j hi hj d).2.1)
    (by intro i hi j hj d; rw [node_of_lt hi,node_of_lt hj]; exact (eq i j hi hj d).2.2.1)
    (by intro i hi j hj d; rw [node_of_lt hi,node_of_lt hj]; exact (eq i j hi hj d).2.2.2) marked
  have proj (i : Fin k) : node k i.val = ConcreteWeight.z k i := node_of_lt i.isLt
  simpa only [proj] using e

end
end GogMagog.IOTZProof
