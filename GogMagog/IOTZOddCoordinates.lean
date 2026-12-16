import GogMagog.EvenReflection

/-! Unmarked odd-width determinant and reflection invariance on the
independent spectral coordinates. -/
namespace GogMagog.IOTZProof
open Finset Schur EvenDeterminants Reflection TowerReduction ConcreteKernels
noncomputable section

/-- The unmarked specialization (A3) in every odd width, including width one. -/
theorem A3_zero_odd_coordinates (r : ℕ) :
    let k := 2*r+1
    let y := fun i => v (node k i)
    initialFactor (ConcreteWeight.z k) 0 =
      (-1:Marked k)^(r*(r-1)/2)*(∏ i ∈ range k,y i)^(2*r) /
        ((∏ i ∈ range k,y i)*vand k y) * oddUnmarked r (fun i => y (oddIndex r i)) := by
  dsimp only
  let k := 2*r+1
  letI : CharZero (Marked k) := charZero_of_injective_ringHom
    (((MarkedRegularity.embed k).comp (RationalTowerResidue.ground ℚ k)).injective)
  have eq (i j : ℕ) (hi : i<k) (hj : j<k) (ij : i≠j) :=
    two_nodes (k:=k) ⟨i,hi⟩ ⟨j,hj⟩ (fun e => ij (congrArg Fin.val e))
  have proj (i : Fin k) : node k i.val = ConcreteWeight.z k i := node_of_lt i.isLt
  have e := A3_zero_odd r (node k) (fun i hi => nonzero_node i hi)
    (fun i hi => spectral_node_ne_zero i hi)
    (by intro i hi j hj d; rw [node_of_lt hi,node_of_lt hj]; exact (eq i j hi hj d).1)
    (by intro i hi j hj d; rw [node_of_lt hi,node_of_lt hj]; exact (eq i j hi hj d).2.1)
    (by intro i hi j hj d; rw [node_of_lt hi,node_of_lt hj]; exact (eq i j hi hj d).2.2.1)
  have hf : (fun i : Fin k => node k i.val) = ConcreteWeight.z k := funext proj
  exact (congrArg (fun f : Fin k → Marked k => initialFactor f 0) hf.symm).trans e

private theorem odd_fixed {K : Type*} [Field K] (φ : K →+* K) (r : ℕ)
    (y : OddCol r → K) (hy : ∀ i, φ (y i) = y i) :
    φ (oddUnmarked r y) = oddUnmarked r y := by
  unfold oddUnmarked
  rw [RingHom.map_det]
  apply congrArg Matrix.det
  ext i j
  rcases j with j|j <;>
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply,
      Sum.elim_inl, Sum.elim_inr, J, map_mul, map_div₀, map_pow, map_sub, map_one, hy]

/-- Every coordinate reflection fixes the unmarked initial factor at every odd width. -/
theorem mask_initialFactor_zero_odd (r : ℕ) (ε : Projection.Mask (2*r+1)) :
    let k := 2*r+1
    maskAction k ε (initialFactor (ConcreteWeight.z k) 0) =
      initialFactor (ConcreteWeight.z k) 0 := by
  dsimp only
  let k := 2*r+1
  let y := fun i => v (node k i)
  let φ := maskAction k ε
  have hy : ∀ i, φ (y i) = y i := mask_node_v ε
  have h := odd_fixed φ r (fun i => y (oddIndex r i)) (fun i => hy _)
  rw [A3_zero_odd_coordinates r]
  change φ ((-1:Marked k)^(r*(r-1)/2)*(∏ i ∈ range k,y i)^(2*r) /
    ((∏ i ∈ range k,y i)*vand k y) * oddUnmarked r (fun i => y (oddIndex r i))) = _
  simp only [vand,pairProd,pairsProduct,directed,apply_ite φ,map_mul,map_div₀,map_pow,
    map_prod,map_sub,map_neg,map_one,hy,h]
  rfl

end
end GogMagog.IOTZProof
