import GogMagog.IOTZFinal
import GogMagog.ConcreteAlternation

/-! Independent reflections fix the initial boundary factor in positive even width. -/
namespace GogMagog.IOTZProof
open Finset Schur EvenDeterminants Reflection TowerReduction ConcreteKernels ConcreteAlternation
noncomputable section
variable {k : ℕ}

private theorem mask_v (ε : Projection.Mask k) (j : Fin k) :
    maskAction k ε (v (ConcreteWeight.z k j)) = v (ConcreteWeight.z k j) := by
  rw [show maskAction k ε (v (ConcreteWeight.z k j)) =
        v (maskAction k ε (ConcreteWeight.z k j)) by simp [v,bar],mask_z]
  cases ε j
  · rfl
  · exact v_bar _

theorem mask_node_v (ε : Projection.Mask k) (i : ℕ) :
    maskAction k ε (v (node k i)) = v (node k i) := by
  by_cases hi : i<k
  · rw [node_of_lt hi,mask_v]
  · simp [node,hi,v]

private theorem fixed_H {K : Type*} [Field K] (φ : K →+* K) (r : ℕ) (t : K) (y : ℕ → K)
    (ht : φ t=t) (hy : ∀ i,φ (y i)=y i) : φ (H r t y) = H r t y := by
  unfold H EvenDeterminants.alternant
  rw [RingHom.map_det]
  apply congrArg Matrix.det
  ext i j
  simp only [RingHom.mapMatrix_apply,Matrix.map_apply,apply_ite φ,J,
    map_mul,map_pow,map_div₀,map_one,map_sub,hy,ht]

private theorem normalized_fixed {K : Type*} [Field K] (φ : K →+* K) (r : ℕ) (t : K) (y : ℕ → K)
    (ht : φ t=t) (hy : ∀ i,φ (y i)=y i) :
    let k:=2*r
    let c := (-1:K)^(r*(r-1)/2)*(∏ i ∈ range k,y i)^(k-2)/vand k y*H r t y
    φ c=c := by
  dsimp only
  simp only [vand,pairProd,pairsProduct,directed, apply_ite φ, map_mul,map_prod,map_pow,
    map_neg,map_div₀,map_one,map_sub,hy,fixed_H φ r t y ht hy]

private theorem boundary_ne_zero (j : Fin k) :
    boundary (ConcreteWeight.P k) (v (ConcreteWeight.z k j)) ≠ 0 := by
  rw [Reflection.boundary_factor]
  exact mul_ne_zero (MarkedRegularity.P_denominator j) (reflected_P_denominator j)

/-- The original marked Pfaffian factor is invariant under every combination
of coordinate reflections, at arbitrary positive even width. -/
theorem mask_initialFactor (r : ℕ) (hr : 0<r) (ε : Projection.Mask (2*r)) :
    let k := 2*r
    maskAction k ε (initialFactor (ConcreteWeight.z k) (ConcreteWeight.P k)) =
      initialFactor (ConcreteWeight.z k) (ConcreteWeight.P k) := by
  dsimp only
  let k := 2*r
  let p := ConcreteWeight.P k
  let y := fun i => v (node k i)
  let φ := maskAction k ε
  have hp : φ p=p := mask_P ε
  have hp' : φ (p*(p-1))=p*(p-1) := by rw [map_mul,map_sub,hp,map_one]
  have f := normalized_fixed φ r (p*(p-1)) y hp' (mask_node_v ε)
  have hn := A3_marked_coordinates r hr
  dsimp only at hn f
  have inv := (congrArg φ hn).trans (f.trans hn.symm)
  let B := ∏ j : Fin k, boundary p (v (ConcreteWeight.z k j))
  have hb : φ B=B := by simp only [B,boundary,map_prod,map_add,map_sub,map_one,
    map_mul,map_pow,hp,show ∀ j,φ (v (ConcreteWeight.z k j)) = v (ConcreteWeight.z k j) from mask_v ε]
  have nz : B≠0 := Finset.prod_ne_zero_iff.mpr (fun i _ => boundary_ne_zero i)
  change φ (initialFactor _ p * B) = initialFactor _ p * B at inv
  rw [map_mul,hb] at inv
  exact (mul_left_inj' nz).mp inv

end
end GogMagog.IOTZProof
