import GogMagog.GogSpectralEndpointRing
import GogMagog.GogGeneralCenters

/-! A reflection-stable split presentation of the extracted physical rational
function from its endpoint-local one-body numerator. Zero pole orders permit
adding missing reflected partners to the presentation. -/
namespace GogMagog.GogPhysicalPolePresentation
open Finset Polynomial TowerReduction GogGeneralPoleSupport GogTwoMovingPoles
open ConcreteWeight ConcreteKernels
noncomputable section
local instance (n : ℕ) : DecidableEq (Spectral n) := Classical.decEq _

private abbrev Labels (n : ℕ) := Fin 2 ⊕ (Fin n × Fin 3)

private def point (n : ℕ) : Labels n → Spectral n :=
  Sum.elim ![0,1] (fun j =>
    ![root n j.1 .reciprocal,root n j.1 .second,root n j.1 .third] j.2)

/-- The two fixed centers, the three moving points per partner, and their
reflections. This support is independent of height and marking orders. -/
def support (n : ℕ) : Finset (Spectral n) :=
  let t := univ.image (point n)
  t ∪ t.image (fun x => 1-x)

theorem stable (n : ℕ) (t : Spectral n) (ht : t∈support n) : 1-t∈support n := by
  classical
  rcases mem_union.mp ht with h|h
  · exact mem_union_right _ (mem_image_of_mem _ h)
  obtain ⟨x,hx,eq⟩ := mem_image.mp h
  apply mem_union_left
  change 1-x=t at eq
  rw [←eq,sub_sub_cancel]; exact hx

private def orderAt {n : ℕ} (r : ℕ) (t : Spectral n) : ℕ :=
  ∑ i : Labels n with point n i=t, (Sum.elim (fun _ => r) (fun _ => 1) i)

private def lin {F : Type*} [Field F] (t : F) : RatFunc F := RatFunc.X-RatFunc.C t

private theorem grouped (n r : ℕ) :
    (∏ t ∈ support n,(lin t)^orderAt r t) =
      ((RatFunc.X : RatFunc (Spectral n))*(RatFunc.X-1))^r *
        ∏ j : Fin n, lin (root n j .reciprocal)*lin (root n j .second)*lin (root n j .third) := by
  classical
  let w : Labels n → ℕ := Sum.elim (fun _ => r) (fun _ => 1)
  have cover (i : Labels n) (_ : i∈univ) : point n i ∈ support n :=
    mem_union_left _ (mem_image_of_mem _ (mem_univ _))
  have fibers : (∏ t ∈ support n,(lin t)^orderAt r t) =
      (∏ i : Labels n, (lin (point n i))^(w i)) := by
    rw [←prod_fiberwise_of_maps_to cover (fun i => (lin (point n i))^(w i))]
    apply prod_congr rfl;intro t _
    unfold orderAt
    rw [←prod_pow_eq_pow_sum]
    apply prod_congr rfl; intro i hi
    rw [(mem_filter.mp hi).2]
  rw [fibers,Fintype.prod_sum_type,Fintype.prod_prod_type]
  simp only [point,w,Sum.elim_inl,Sum.elim_inr,pow_one]
  rw [Fin.prod_univ_succ,Fin.prod_univ_one]
  simp [lin, Fin.prod_univ_succ, mul_pow,mul_assoc]

/-- Paired local exactness at the support of the physical density. -/
def localCondition (m n h a b : ℕ) : Prop :=
  let W := extract (n+1) a b (weight m n h*kernel .gog (n+1))
  ∀ t ∈ support n, ExactMovingPole.Exact (RationalTowerResidue.coordinate ℚ n)
    (Residue.atPoint t W+Residue.atPoint (1-t) W)

theorem presentation (m n h a b : ℕ)
    (hm : extract (n+1) a b (separated m n h) ∈ GogSpectralEndpointRing.A n) :
    ∃ (p : (Spectral n)[X]) (ord : Spectral n → ℕ),
      extract (n+1) a b (weight m n h*kernel .gog (n+1))=
        algebraMap (Spectral n)[X] (RatFunc (Spectral n)) p /
        ∏ t ∈ support n, ((RatFunc.X : RatFunc (Spectral n))-RatFunc.C t)^ord t := by
  obtain ⟨p,r,eq⟩ := hm
  refine ⟨Polynomial.C (((-1:Spectral n)^r)/(spectator n))*p,orderAt r,?_⟩
  rw [physical_fraction,eq]
  change _ = _/∏ t ∈ support n,(lin t)^orderAt r t
  rw [grouped]
  let x : RatFunc (Spectral n) := RatFunc.X
  let dx := x*(x-1)
  let M := ∏ j : Fin n, lin (root n j .reciprocal)*lin (root n j .second)*lin (root n j .third)
  have edge : algebraMap (Spectral n)[X] (RatFunc (Spectral n))
      (GogSpectralEndpointRing.edge (Spectral n))=(-1)*dx := by
    simp only [GogSpectralEndpointRing.edge,map_mul,map_sub,map_one,RatFunc.algebraMap_X]
    dsimp [dx,x];ring
  have sgn : (((-1:RatFunc (Spectral n))^r)⁻¹)=(-1)^r := by simp [←inv_pow]
  rw [edge,map_mul,RatFunc.algebraMap_C,map_div₀,map_pow,map_neg,map_one,mul_pow]
  change (_ / ((-1)^r*dx^r))/(RatFunc.C (spectator n)*M) =
      (((-1)^r/RatFunc.C (spectator n))*_)/(dx^r*M)
  simp only [div_eq_mul_inv,mul_inv_rev,sgn];ring

theorem paired_of_local (m n h a b : ℕ)
    (hm : extract (n+1) a b (separated m n h) ∈ GogSpectralEndpointRing.A n)
    (hl : localCondition m n h a b) :
    Nonempty (GogGeneralCenters.PairedData (K:=ℚ) n
      (extract (n+1) a b (weight m n h*kernel .gog (n+1)))) := by
  obtain ⟨p,ord,rep⟩ := presentation m n h a b hm
  exact ⟨⟨support n,stable n,p,ord,rep,hl⟩⟩

end
end GogMagog.GogPhysicalPolePresentation
