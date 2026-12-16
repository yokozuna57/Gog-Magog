import GogMagog.OddMarkedDeterminant

/-! The marked odd identities with all regularity discharged, and the resulting
factorization of the Gog reflection sum across both parities. -/
namespace GogMagog.IOTZProof
open Finset Schur Reflection EvenDeterminants ConcreteKernels TowerReduction ConcreteAlternation
noncomputable section
open private mask_v boundary_ne_zero from GogMagog.EvenReflection

private theorem regular_coordinates (k : ℕ) :
    OddSpecialization.Regular k (node k) (ConcreteWeight.P k) := by
  have h (i j : ℕ) (hi : i<k) (hj : j<k) (ne : i≠j) := two_nodes (k:=k) ⟨i,hi⟩ ⟨j,hj⟩ (fun e => ne (congrArg Fin.val e))
  refine ⟨fun i hi => nonzero_node i hi,fun i hi => spectral_node_ne_zero i hi,?_,?_,?_,?_,?_,?_,?_⟩
  · intro i hi j hj ne; rw [node_of_lt hi,node_of_lt hj]; exact (h i j hi hj ne).1
  · intro i hi j hj ne; rw [node_of_lt hi,node_of_lt hj]; exact (h i j hi hj ne).2.1
  · intro i hi j hj ne; rw [node_of_lt hi,node_of_lt hj]; exact (h i j hi hj ne).2.2.1
  · intro i hi j hj ne; rw [node_of_lt hi,node_of_lt hj]; exact (h i j hi hj ne).2.2.2
  · intro i hi; rw [node_of_lt hi]; exact reflected_P_denominator _
  · intro i hi; rw [node_of_lt hi]; exact MarkedRegularity.P_denominator _
  · simpa only [ConcreteWeight.P,map_one,mul_one] using MarkedRegularity.one_sub_X_mul_C (1:RatFunc (Spectral k))

theorem A3_marked_odd_coordinates (r : ℕ) :
    let k := 2*r+1
    let p := ConcreteWeight.P k
    let y := fun i => v (node k i)
    let W := ∏ i ∈ range k,y i
    initialNumerator (ConcreteWeight.z k) p =
      (-1:Marked k)^(r*(r-1)/2)*W^(2*r)/(W*vand k y)*OddSpecialization.oddH r (p*(p-1)) y := by
  dsimp only
  let k:=2*r+1
  letI : CharZero (Marked k) := charZero_of_injective_ringHom
    (((MarkedRegularity.embed k).comp (RationalTowerResidue.ground ℚ k)).injective)
  have proj (i : Fin k) : node k i.val=ConcreteWeight.z k i := node_of_lt i.isLt
  simpa only [proj] using OddSpecialization.A3_odd (r:=r) (regular_coordinates k)

theorem A6_marked_odd_coordinates (r : ℕ) :
    let k := 2*r+1
    let p := ConcreteWeight.P k
    let y := fun i => v (node k i)
    (-1:Marked k)^(k.choose 2)*pairProd k (fun i j => V (y i) (y j)) / vand k y *
      recursivePf (lastEdge k (fun i j => L (p*(p-1)) (y i) (y j)) (fun _ => 1)) (r+1) (range (k+1)) =
      initialFactor (ConcreteWeight.z k) 0 * initialNumerator (ConcreteWeight.z k) p := by
  dsimp only
  let k:=2*r+1
  letI : CharZero (Marked k) := charZero_of_injective_ringHom
    (((MarkedRegularity.embed k).comp (RationalTowerResidue.ground ℚ k)).injective)
  have proj (i : Fin k) : node k i.val=ConcreteWeight.z k i := node_of_lt i.isLt
  simpa only [proj] using OddSpecialization.A6_odd (r:=r) (regular_coordinates k)

private theorem oddH_fixed {K : Type*} [Field K] (φ : K →+* K) (r : ℕ) (t : K) (y : ℕ → K)
    (ht : φ t=t) (hy : ∀ i,φ (y i)=y i) : φ (OddSpecialization.oddH r t y)=OddSpecialization.oddH r t y := by
  unfold OddSpecialization.oddH
  rw [RingHom.map_det];apply congrArg Matrix.det;ext i j
  simp only [RingHom.mapMatrix_apply,Matrix.map_apply,Matrix.of_apply,apply_ite φ,J,map_one,map_sub,
    map_pow,map_mul,map_div₀,hy,ht]

theorem mask_initialFactor_odd (r : ℕ) (ε : Projection.Mask (2*r+1)) :
    let k:=2*r+1
    maskAction k ε (initialFactor (ConcreteWeight.z k) (ConcreteWeight.P k)) =
      initialFactor (ConcreteWeight.z k) (ConcreteWeight.P k) := by
  intro k
  let p := ConcreteWeight.P k
  let y := fun i => v (node k i)
  let φ := maskAction k ε
  have hp : φ p=p := mask_P ε
  have ht : φ (p*(p-1))=p*(p-1) := by rw [map_mul,map_sub,hp,map_one]
  have hn:=A3_marked_odd_coordinates r
  dsimp only at hn
  have f:=congrArg φ hn
  have hy (i : ℕ) : φ (y i)=y i := mask_node_v ε i
  change φ (initialNumerator _ p) = φ ((-1:Marked k)^(r*(r-1)/2)*(∏ i ∈ range k,y i)^(2*r)/
    ((∏ i ∈ range k,y i)*vand k y)*OddSpecialization.oddH r (p*(p-1)) y) at f
  simp only [map_mul,map_div₀,map_neg,map_one,map_pow,map_prod,vand,pairProd,pairsProduct,directed,
    apply_ite φ,map_sub,hy,oddH_fixed φ r (p*(p-1)) y ht hy] at f
  have inv:=f.trans hn.symm
  let B:=∏ j : Fin k,boundary p (v (ConcreteWeight.z k j))
  have hb : φ B=B := by simp only [B,boundary,map_prod,map_add,map_sub,map_one,
    map_mul,map_pow,hp,show ∀ j,φ (v (ConcreteWeight.z k j))=v (ConcreteWeight.z k j) from mask_v ε]
  have nz : B≠0 := prod_ne_zero_iff.mpr (fun i _ => boundary_ne_zero i)
  change φ (initialFactor _ p * B)=initialFactor _ p * B at inv
  rw [map_mul,hb] at inv
  exact (mul_left_inj' nz).mp inv

/-- Every independent spectral reflection fixes the genuine marked initial
factor, for every positive width. -/
theorem mask_initialFactor_all (k : ℕ) (hk : 0<k) (ε : Projection.Mask k) :
    maskAction k ε (initialFactor (ConcreteWeight.z k) (ConcreteWeight.P k)) =
      initialFactor (ConcreteWeight.z k) (ConcreteWeight.P k) := by
  rcases Nat.even_or_odd k with ⟨r,e⟩|⟨r,e⟩
  · obtain rfl : k=2*r := by omega
    exact mask_initialFactor r (by omega) ε
  · obtain rfl : k=2*r+1 := by omega
    exact mask_initialFactor_odd r ε

theorem folded_gog_all (k : ℕ) (hk : 0<k) :
    Projection.alternant (maskAction k) (kernel .gog k) =
       initialFactor (ConcreteWeight.z k) (ConcreteWeight.P k) *
       Projection.alternant (maskAction k) (gogKernel (ConcreteWeight.z k) (ConcreteWeight.Q k)) := by
  unfold Projection.alternant
  rw [Finset.mul_sum];apply Finset.sum_congr rfl;intro ε _
  change Projection.signed _ (maskAction k ε (initialFactor _ _ * gogKernel _ _))=_
  rw [map_mul,mask_initialFactor_all k hk ε]
  cases Projection.oddMask ε <;> simp [Projection.signed]

end
end GogMagog.IOTZProof
