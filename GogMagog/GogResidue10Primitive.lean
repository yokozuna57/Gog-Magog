import GogMagog.GogResidue10PartnerInfinity

/-! The finite/finite endpoint and exactness in the partner variable.
The only local input is the absence of extra finite partner poles. -/
namespace GogMagog.GogResidue10Primitive
open GogResidue10Endpoint GogResidue10PartnerInfinity GogTwoMovingPoles GogSpectralEndpointRing
  RationalTowerResidue TowerReduction ConcreteWeight GogGeneralPoleSupport
  RationalResidueDerivative Finset
noncomputable section
variable {K : Type} [Field K] [CharZero K]

private theorem primitive {f : RatFunc K} (c : Curve)
    (supp : f∈endpoint K) (far : Residue.atPoint (c.farCenter:K) f=0) (inf : Residue.atInfinity f=0) :
    ∃ u : RatFunc K,derivation K u=f := by
  classical
  let S : Finset K:={0,1}
  obtain ⟨p,r,eq⟩:=supp
  let q := (-1)^r*p
  have form : f=algebraMap (Polynomial K) (RatFunc K) q /
      ∏ t ∈ S, (RatFunc.X-RatFunc.C t)^r := by
    rw [eq]
    simp only [S,prod_insert (show (0:K)∉({1}:Finset K) by simp),prod_singleton,
      q,GogSpectralEndpointRing.edge,map_mul,map_sub,map_one,map_neg,map_pow,map_zero,sub_zero,RatFunc.algebraMap_X]
    rw [show (1:RatFunc K)-RatFunc.X= -(RatFunc.X-1) by ring,neg_eq_neg_one_mul]
    simp only [mul_pow,div_eq_mul_inv,mul_inv_rev,←inv_pow,inv_neg,inv_one];ring
  have balance:=Residue.split_denominator S (fun _=>r) q
  rw [←form] at balance
  simp only [Residue.net,AddMonoidHom.add_apply,AddMonoidHom.finset_sum_apply,
    S,sum_insert (show (0:K)∉({1}:Finset K) by simp),sum_singleton,inf,add_zero] at balance
  have ends : Residue.atPoint (0:K) f=0 ∧ Residue.atPoint (1:K) f=0 := by
    cases c with
    | reciprocal | second =>
      change Residue.atPoint (0:K) f=0 at far
      exact ⟨far,by simpa only [far,zero_add] using balance⟩
    | third =>
      change Residue.atPoint (1:K) f=0 at far
      exact ⟨by simpa only [far,add_zero] using balance,far⟩
  apply RationalPrimitive.split_primitive (derivation K) derivation_X
    (fun k=>(derivation K).map_algebraMap k) S (fun _=>r) q _ form
  intro t ht;rcases mem_insert.mp ht with rfl|h
  · exact ends.1
  · rw [mem_singleton.mp h];exact ends.2

/-- All three branches of the actual two-mark integral admit a rational
primitive in the partner variable once the remaining denominator is known
to be supported at the two endpoints. -/
theorem primitive_of_support (n m h a b : ℕ) (c : Curve) (hb : b≤h)
    (support : Residue.atPoint (root (n+1) 0 c)
      (extract (n+2) a b (weight m (n+1) h * ConcreteKernels.kernel .gog (n+2))) ∈
      endpoint (Spectral n)) :
    ∃ u : RatFunc (Spectral n),derivation (Spectral n) u=Residue.atPoint (root (n+1) 0 c)
      (extract (n+2) a b (weight m (n+1) h * ConcreteKernels.kernel .gog (n+2))) := by
  letI : CharZero (Spectral n) := (RingHom.charZero_iff (ground ℚ n).injective).1 inferInstance
  exact primitive c support (physical_far n m h a b c hb) (physical_infinity n m h a b c hb)

end
end GogMagog.GogResidue10Primitive
