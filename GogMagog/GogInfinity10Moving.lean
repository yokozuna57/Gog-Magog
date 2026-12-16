import GogMagog.GogInfinity10Physical
import GogMagog.TW10Conclusion

/-! Exactness at the fixed pair 0,1 follows from the moving pairs and the
vanishing residue at infinity by the global residue theorem. -/
namespace GogMagog.GogInfinityPhysical
open Finset TowerReduction ConcreteKernels ConcreteWeight RationalTowerResidue
open ExactMovingPole GogPhysicalPolePresentation GogGeneralConclusion
open private point from GogMagog.GogPhysicalPolePresentation
noncomputable section

def movingCondition (m n h a b : ℕ) : Prop :=
  let W := extract (n+1) a b (weight m n h*kernel .gog (n+1))
  ∀ t∈support n, t≠0 → t≠1 → Exact (coordinate ℚ n)
    (Residue.atPoint t W+Residue.atPoint (1-t) W)

/-- Sufficiency of paired exactness at the moving poles alone. This handles
0 and 1 simultaneously, at arbitrary orders of the two marks. -/
theorem local_of_moving (m n h a b : ℕ) (moving : movingCondition m n h a b) :
    localCondition m n h a b := by
  classical
  letI : CharZero (Spectral n) := (RingHom.charZero_iff (ground ℚ n).injective).1 inferInstance
  let W := extract (n+1) a b (weight m n h*kernel .gog (n+1))
  let r := fun t : Spectral n => Residue.atPoint t W
  let S := support n
  let U := (S.erase 0).erase 1
  have zero : (0:Spectral n)∈S := by
    apply mem_union_left
    exact mem_image.mpr ⟨Sum.inl (0:Fin 2),mem_univ _,rfl⟩
  have one : (1:Spectral n)∈S.erase 0 := mem_erase.mpr ⟨one_ne_zero,by
    apply mem_union_left; exact mem_image.mpr ⟨Sum.inl (1:Fin 2),mem_univ _,rfl⟩⟩
  have ud (t : Spectral n) : t∈U ↔ t≠1 ∧ t≠0 ∧ t∈S := by simp only [U,mem_erase]
  have stableU (t : Spectral n) (ht : t∈U) : 1-t∈U := by
    obtain ⟨hn,hz,hs⟩ := (ud t).mp ht
    apply (ud _).mpr
    exact ⟨fun e => hz (by linear_combination -e),sub_ne_zero.mpr hn.symm,stable n t hs⟩
  have E := exact_sum (D:=coordinate ℚ n) U (fun t => r t+r (1-t)) (fun t ht =>
    moving t ((ud _).mp ht).2.2 ((ud _).mp ht).2.1 ((ud _).mp ht).1)
  have swap : ∑ t∈U,r (1-t) = ∑ t∈U,r t := by
    apply sum_bij' (fun t _ => 1-t) (fun t _ => 1-t) <;> first | exact stableU | intros;simp_all
  rw [sum_add_distrib,swap,←two_mul] at E
  obtain ⟨v,hv⟩ := E
  have E' : Exact (coordinate ℚ n) (∑ t∈U,r t) := by
    let half := ground ℚ n (1/2)
    refine ⟨fun i => half*v i,?_⟩
    have half2 : half*2=1 := by
      change ground ℚ n (1/2)*2=1
      rw [←map_ofNat (ground ℚ n) 2,←map_mul,show (1/2:ℚ)*2=1 by norm_num,map_one]
    simp only [Derivation.leibniz,half,coordinate_ground,smul_eq_mul,mul_zero,add_zero,←mul_sum,hv]
    change half*(2*_) = _
    rw [←mul_assoc,half2,one_mul]
  have inf := infinity m n h a b
  obtain ⟨p,ord,rep⟩ := physical_presentation m n h a b
  have g := Residue.split_denominator S ord p
  have net : ∑ t ∈ S,r t=0 := by
    have H : Residue.net S W=0 := by rw [show W=_ from rep];exact g
    simpa only [Residue.net,AddMonoidHom.add_apply,AddMonoidHom.finset_sum_apply,
      show Residue.atInfinity W=0 from inf,add_zero] using H
  rw [←add_sum_erase S r zero,←add_sum_erase (S.erase 0) r one] at net
  have endpoints : Exact (coordinate ℚ n) (r 0+r 1) := by
    have eq : r 0+r 1= -(∑ t ∈ U,r t) := by dsimp [U];linear_combination net
    rw [eq];exact exact_neg E'
  intro t ht;change Exact _ (r t+r (1-t))
  by_cases z : t=0
  · simpa only [z,sub_zero] using endpoints
  by_cases j : t=1
  · simpa only [j,sub_self,add_comm] using endpoints
  exact moving t ht z j

end
end GogMagog.GogInfinityPhysical
