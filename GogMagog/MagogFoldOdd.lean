import GogMagog.MagogFoldCoordinates
import GogMagog.SchurLastBorder

/-! Reflect the last-bordered Magog kernel directly, keeping the last border fixed. -/
namespace GogMagog.MagogFold
open Finset Reflection SchurReflection MatchingSum IOTZProof EvenDeterminants ConcreteKernels TowerReduction
open private one_vertex two_vertices aug factor both_active sum_single_mask from GogMagog.MagogKernel
noncomputable section

private def weighted {K : Type*} [Field K] (k : ℕ) (p : K) (_i j : ℕ) (a b : K) :=
  if j=k then aug p a else aug p a*aug p b*Schur.kernel a b

private theorem reflected_v {K : Type*} [Field K] (s : Finset ℕ) (z : ℕ → K) (i : ℕ) :
    v (SchurReflection.reflected s z i) = v (z i) := by
  unfold SchurReflection.reflected; split_ifs <;> simp [v_bar]

private theorem scalar_odd (r : ℕ) (s : Finset ℕ) :
    let k := 2*r+1
    let p := ConcreteWeight.P k
    let x := SchurReflection.reflected s (node k)
    scalarInput k p x =
      Schur.recursivePf (fun i j => weighted k p i j (x i) (x j)) (r+1) (range (k+1)) := by
  let k := 2*r+1
  let p := ConcreteWeight.P k
  let x := SchurReflection.reflected s (node k)
  dsimp only
  letI : CharZero (Marked k) := charZero_of_injective_ringHom
    (((MarkedRegularity.embed k).comp (RationalTowerResidue.ground ℚ k)).injective)
  have reg := coordinate_regular (k:=k) s
  have h := SchurLastBorder.kernel_odd r (range k) k x (by simp [k]) (fun i hi => mem_range.mp hi)
    reg.1 (fun i hi => reg.2.1 i (mem_range.mp hi)) (fun i hi => reg.2.2.1 i (mem_range.mp hi))
    (fun i hi j hj => reg.2.2.2 i (mem_range.mp hi) j (mem_range.mp hj))
  let w := fun i => if i=k then 1 else aug p (x i)
  let b := lastEdge k (fun i j => Schur.kernel (x i) (x j)) (fun _ => 1)
  have pull := vertex_factors (r+1) (range (k+1)) (by simp [k];omega) w b
  change scalarInput k p x = Schur.recursivePf (fun i j => weighted k p i j (x i) (x j)) (r+1) (range (k+1))
  have sw (i : ℕ) (hi : i∈range k) : magogWeight p (x i)=w i := by
    dsimp [w]
    rw [if_neg (mem_range.mp hi).ne]
    apply weight_factor
    · rw [reflected_v]; exact (vertex_regular _ hi).1
    · rw [reflected_v]; exact (vertex_regular _ hi).2
  have wp : ∏ i ∈ range (k+1), w i = ∏ i ∈ range k, magogWeight p (x i) := by
    rw [prod_range_succ,show w k=1 from if_pos rfl,mul_one,prod_congr rfl sw]
  rw [←range_succ] at h
  change Schur.recursivePf b (r+1) (range (k+1)) = pairProd k (fun i j => Schur.kernel (x i) (x j)) at h
  rw [scalarInput,←wp,←h,←pull]
  apply Schur.rec_congr; intro i hi j hj ij
  have ii : i≠k := by have := mem_range.mp hj;omega
  by_cases jk : j=k <;> simp [w,b,lastEdge,weighted,ii,jk]

private theorem fold_border {K : Type*} [Field K] (k i : ℕ) (h : i<k) (z : ℕ → K) (p : K) :
    folded (range k) (weighted k p) z i k = factor p (z i) := by
  have eq : range k ∩ {i,k} = {i} := by
    ext j
    simp only [mem_inter,mem_range,mem_insert,mem_singleton]
    constructor
    · rintro ⟨h',he|he⟩;exact he;omega
    · rintro rfl;exact ⟨h,Or.inl rfl⟩
  rw [folded,eq,alternate,sum_single_mask]
  simpa [weighted,SchurReflection.reflected,sub_eq_add_neg] using one_vertex p (z i) 

/-- The Magog half of (A9) in every odd width; its unit border sits last. -/
theorem folded_odd (r : ℕ) :
    let k := 2*r+1
    Projection.alternant (maskAction k) (kernel .magog k) =
      prefactor k * Schur.recursivePf (lastEdge k (edge k) (fun _ => 1)) (r+1) (range (k+1)) := by
  dsimp only
  let k := 2*r+1
  let p := ConcreteWeight.P k
  let z := node k
  let τ := range (k+1)
  let u := fun i => if i=k then 1 else factor p (z i)
  have sz : τ.card=2*(r+1) := by simp [τ,k];omega
  have sub : range k ⊆ τ := range_mono (by omega)
  have h := recursive_reflection (r+1) τ (range k) sz sub (weighted k p) z
  rw [alternant_input]
  have full : alternate (range k) (fun s => scalarInput k p (SchurReflection.reflected s z)) =
      Schur.recursivePf (folded (range k) (weighted k p) z) (r+1) τ := by
    rw [←h]; apply Finset.sum_congr rfl; intro s _
    exact congrArg (_ * ·) (scalar_odd r s)
  refine full.trans ?_
  let b := lastEdge k (edge k) (fun _ => 1)
  have rel (i) (_hi : i∈τ) (j) (hj : j∈τ) (lt : i<j) :
      folded (range k) (weighted k p) z i j = u i*u j*b i j := by
    have jl : j≤k := Nat.lt_succ_iff.mp (mem_range.mp hj)
    have il := lt.trans_le jl
    by_cases js : j=k
    · subst j; rw [fold_border _ _ il]; simp [u,b,lastEdge,il.ne]
    · have lj : j<k := lt_of_le_of_ne jl js
      rw [both_active (range k) i j (mem_range.mpr il) (mem_range.mpr lj) lt.ne]
      have e := two_vertices p (z i) (z j) (pair_regular _ (mem_range.mpr il) _ (mem_range.mpr lj) lt.ne)
      have ee : weighted k p i j = (fun a b => aug p a*aug p b*Schur.kernel a b) := by
        funext a b; simp [weighted,js]
      rw [ee]
      simpa [js,il.ne,u,b,lastEdge,edge,orbitEdge,L,z,p] using e
  rw [Schur.rec_congr _ _ rel,vertex_factors _ _ sz]
  have out : (∏ i ∈ τ, u i) = prefactor k := by
    rw [show τ = range (k+1) from rfl,prod_range_succ,show u k=1 from if_pos rfl,mul_one]
    apply prod_congr rfl; intro i hi
    rw [show u i=factor p (z i) from if_neg (mem_range.mp hi).ne]
    change (2*z i-1) * (1/_) = (2*z i-1)/_
    simp [div_eq_mul_inv,p,z]
  rw [out]

end
end GogMagog.MagogFold
