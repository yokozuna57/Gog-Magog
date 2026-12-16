import GogMagog.IOTZOddCoordinates
import GogMagog.MagogKernel

/-! The physical Magog kernel on each Boolean mask, in the ordered labels of Schur's Pfaffian. -/
namespace GogMagog.MagogFold
open Finset Reflection SchurReflection MatchingSum EvenDeterminants IOTZProof
  ConcreteKernels TowerReduction MagogDeterminant Projection
noncomputable section

/-- Set of natural-number labels reflected by a Boolean mask. -/
def support {k : ℕ} (ε : Mask k) := (univ.filter (fun i : Fin k => ε i = true)).map Fin.valEmbedding

private theorem mem_support {k : ℕ} (ε : Mask k) (i : Fin k) :
    i.val ∈ support ε ↔ ε i = true := by
  simp only [support,mem_map,mem_filter,mem_univ,true_and,Fin.valEmbedding_apply]
  exact ⟨fun ⟨j,h,e⟩ => (Fin.ext e : j=i) ▸ h, fun h => ⟨i,h,rfl⟩⟩

private theorem support_sub {k : ℕ} (ε : Mask k) : support ε ⊆ range k := by
  intro i hi; obtain ⟨j,_,rfl⟩ := mem_map.mp hi; exact mem_range.mpr j.isLt

/-- Reindex independent coordinate reflections by subsets of the ordered label set. -/
def maskEquiv (k : ℕ) : Mask k ≃ ↥((range k).powerset) where
  toFun ε := ⟨support ε, mem_powerset.mpr (support_sub ε)⟩
  invFun s i := decide (i.val ∈ s.val)
  left_inv ε := by funext i; simp [mem_support]
  right_inv s := by
    apply Subtype.ext; ext i
    by_cases hi : i < k
    · change (⟨i,hi⟩ : Fin k).val ∈ support _ ↔ _
      exact (mem_support _ ⟨i,hi⟩).trans (by simp)
    · have hn : i∉s.val := fun h => hi (mem_range.mp (mem_powerset.mp s.property h))
      apply iff_of_false (fun h => hi (mem_range.mp (support_sub _ h))) hn

theorem mask_as_alternate {K : Type*} [Field K] (k : ℕ) (f : Finset ℕ → K) :
    (∑ ε : Mask k, signed (oddMask ε) (f (support ε))) = alternate (range k) f := by
  unfold alternate
  conv_rhs => rw [←Finset.sum_coe_sort]
  rw [←(maskEquiv k).sum_comp]
  apply Finset.sum_congr rfl; intro ε _
  change _ = (-1:K)^(support ε).card * f (support ε)
  simp only [support,card_map,neg_one_pow_eq_ite,oddMask,signed]
  split_ifs <;> simp_all [Nat.not_even_iff_odd, Nat.not_odd_iff_even]
  exact (Nat.not_even_iff_odd.mpr ‹Odd _› ‹Even _›).elim

def scalarInput {K : Type*} [Field K] (k : ℕ) (p : K) (y : ℕ → K) :=
  (∏ i ∈ range k, magogWeight p (y i)) * pairProd k (fun i j => Schur.kernel (y i) (y j))

private theorem input_fin {K : Type*} [Field K] (k : ℕ) (p : K) (y : ℕ → K) :
    scalarInput k p y = MagogDensity.magogKernel (fun i : Fin k => y i) p := by
  simp only [scalarInput,pair_fin,MagogDensity.magogKernel,MagogDensity.pairE,delta,
    ←Fin.prod_univ_eq_prod_range,Schur.kernel,prod_div_distrib,magogWeight,bar,one_div]
  rw [mul_comm]

theorem on_support {k : ℕ} (ε : Mask k) (i : Fin k) :
    SchurReflection.reflected (support ε) (node k) i.val = branch (ConcreteWeight.z k i) (ε i) := by
  cases h : ε i <;> simp [SchurReflection.reflected,mem_support,h,node_of_lt i.isLt,branch,bar]

theorem alternant_input (k : ℕ) :
    Projection.alternant (maskAction k) (kernel .magog k) =
      alternate (range k) (fun s => scalarInput k (ConcreteWeight.P k) (SchurReflection.reflected s (node k))) := by
  rw [←mask_as_alternate]
  apply sum_congr rfl; intro ε _
  rw [ConcreteAlternation.magog_on_mask,input_fin]
  simp only [on_support]

/-- Nondegeneracy for every choice of reflected spectral coordinates. -/
theorem coordinate_regular {k : ℕ} (s : Finset ℕ) :
    let y := SchurReflection.reflected s (node k)
    Set.InjOn y (range k) ∧ (∀ i < k,1-y i≠0) ∧ (∀ i < k,1+y i≠0) ∧
    (∀ i<k,∀ j<k,i≠j → 1-y i*y j≠0) := by
  let y := SchurReflection.reflected s (node k)
  have vv (i : ℕ) (hi : i<k) : v (y i) = v (ConcreteWeight.z k ⟨i,hi⟩) := by
    dsimp [y,SchurReflection.reflected]; split_ifs <;> simp [node_of_lt hi,v_bar]
  have pair (i j : ℕ) (hi : i<k) (hj : j<k) (ij : i≠j) :=
    two_nodes (k:=k) ⟨i,hi⟩ ⟨j,hj⟩ (fun e => ij (congrArg Fin.val e))
  refine ⟨?_,?_,?_,?_⟩
  · intro i hi j hj eq; by_contra d
    exact (pair _ _ (mem_range.mp hi) (mem_range.mp hj) d).1
      ((vv _ (mem_range.mp hi)).symm.trans ((congrArg v eq).trans (vv _ (mem_range.mp hj))))
  · intro i hi
    exact right_ne_zero_of_mul (show v (y i)≠0 by rw [vv i hi,←node_of_lt hi]; exact nonzero_node i hi)
  · intro i hi
    let a : Fin k := ⟨i,hi⟩
    let x : MultivariateResidue.Poly ℚ k := MvPolynomial.X a
    have h1 := survives (1+x) (fun _ => 3) (by norm_num [x])
    have h2 := survives (1+(1-x)) (fun _ => 3) (by norm_num [x])
    rw [SchurReflection.reflected,node_of_lt hi]
    split_ifs
    · simpa [x,bar,coord] using h2
    · simpa [x,coord] using h1
  · intro i hi j hj ij
    have hn : V (v (y i)) (v (y j)) ≠ 0 := by rw [vv i hi,vv j hj];exact (pair _ _ hi hj ij).2.2.2
    rw [←reflected_denominators] at hn
    exact left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hn))

open private boundary_ne_zero from GogMagog.EvenReflection

theorem vertex_regular {k : ℕ} (i : ℕ) (hi : i ∈ range k) :
    v (node k i) ≠ 0 ∧ Reflection.boundary (ConcreteWeight.P k) (v (node k i)) ≠ 0 := by
  exact ⟨nonzero_node i (mem_range.mp hi),by rw [node_of_lt (mem_range.mp hi)]; exact boundary_ne_zero _⟩

theorem pair_regular {k : ℕ} (i : ℕ) (hi : i∈range k) (j : ℕ) (hj : j∈range k) (ij : i≠j) :
    V (v (node k i)) (v (node k j)) ≠ 0 := by
  rw [node_of_lt (mem_range.mp hi),node_of_lt (mem_range.mp hj)]
  exact (two_nodes ⟨i,mem_range.mp hi⟩ ⟨j,mem_range.mp hj⟩ (fun e => ij (congrArg Fin.val e))).2.2.2

def prefactor (k : ℕ) : Marked k := ∏ i ∈ range k, (2*node k i-1) /
    ((v (node k i))^2*Reflection.boundary (ConcreteWeight.P k) (v (node k i)))

def edge (k : ℕ) (i j : ℕ) : Marked k :=
  let p := ConcreteWeight.P k
  L (p*(p-1)) (v (node k i)) (v (node k j))

/-- Magog half of (A9) in the independent spectral coordinates, at every even width. -/
theorem folded_even (r : ℕ) :
    let k := 2*r
    Projection.alternant (maskAction k) (kernel .magog k) =
      prefactor k * Schur.recursivePf (edge k) r (range k) := by
  let k := 2*r
  letI : CharZero (Marked k) := charZero_of_injective_ringHom
    (((MarkedRegularity.embed k).comp (RationalTowerResidue.ground ℚ k)).injective)
  dsimp only
  rw [alternant_input]
  have h := MagogKernel.folded_product r (range k) (range k) (by simp [k]) (Subset.rfl) (node k) (ConcreteWeight.P k)
    (fun _ hi h => (h hi).elim) vertex_regular pair_regular
    (fun s _ => (coordinate_regular (k:=k) s).1)
    (fun s _ i hi => (coordinate_regular (k:=k) s).2.1 i (mem_range.mp hi))
    (fun s _ _ _ i hi _ => (coordinate_regular (k:=k) s).2.2.1 i (mem_range.mp hi))
    (fun s _ i hi j hj => (coordinate_regular (k:=k) s).2.2.2 i (mem_range.mp hi) j (mem_range.mp hj))
  change alternate _ _ = prefactor k * Schur.recursivePf _ r _ at h
  refine h.trans (congrArg (prefactor k * ·) ?_)
  apply Schur.rec_congr; intro i hi j hj _
  simp [MagogKernel.outputEdge,hi,hj,edge,orbitEdge,L,k]

end
end GogMagog.MagogFold
