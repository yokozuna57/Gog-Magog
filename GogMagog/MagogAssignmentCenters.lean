import GogMagog.MagogMatchingExpansion
import GogMagog.MagogFoldCoordinates
import GogMagog.CenterComparison

/-! Each fixed summand of the physical Q/P-extracted Magog determinant,
including its complete spectral Vandermonde divided by the pair denominator,
has constant oriented residue on the entire reflection orbit. -/
namespace GogMagog.MagogMatchingResidue
open Finset RationalTowerResidue TowerReduction Schur IOTZProof MagogDeterminant
noncomputable section

open private row even_space from GogMagog.MagogMatchingExpansion
open private bit center from GogMagog.MagogMatchingResidue

private def raw (k : ℕ) (i : ℕ) : Spectral k :=
  if h:i<k then variableAt ℚ k ⟨i,h⟩ else 0

private theorem raw_reg (k : ℕ) :
    Set.InjOn (raw k) (range k) ∧ (∀ i∈range k,1-raw k i≠0) ∧
      (∀ i∈range k,1+raw k i≠0) ∧ (∀ i∈range k,∀ j∈range k,i≠j → 1-raw k i*raw k j≠0) := by
  let φ:=MarkedRegularity.embed k
  have e (i : ℕ) : φ (raw k i)=node k i := by by_cases h:i<k <;> simp [raw,node,h,φ,MarkedRegularity.embed,ConcreteWeight.z]
  have h:=MagogFold.coordinate_regular (k:=k) ∅
  dsimp only at h
  simp [SchurReflection.reflected] at h
  refine ⟨fun i hi j hj eq => h.1 (mem_range.mp hi) (mem_range.mp hj) ((e i).symm.trans ((congrArg φ eq).trans (e j))),?_,?_,?_⟩
  · intro i hi eq;apply h.2.1 i (mem_range.mp hi)
    simpa only [map_sub,map_one,map_zero,e] using congrArg φ eq
  · intro i hi eq;apply h.2.2.1 i (mem_range.mp hi)
    simpa only [map_add,map_one,map_zero,e] using congrArg φ eq
  · intro i hi j hj ne eq;apply h.2.2.2 i (mem_range.mp hi) j (mem_range.mp hj) ne
    simpa only [map_sub,map_one,map_mul,map_zero,e] using congrArg φ eq

private theorem product_space (m w h b : ℕ) (hb : b≤h) (A : ℕ → ℕ) (I : ℕ → Fin (w+1)) :
    let k:=w+1
    let z:=raw k
    (∏ i∈range k,row m h b A I z i)*pairsProduct (range k) (fun i j => kernel (z i) (z j))
      ∈matchingSpace m w h (List.range k) z := by
  intro k z
  letI : CharZero (Spectral k) := charZero_of_injective_ringHom (ground ℚ k).injective
  obtain ⟨inj,h1,hm,hr⟩:=raw_reg k
  rcases Nat.even_or_odd k with ⟨r,e⟩|⟨r,e⟩
  · have sz : (range k).card=2*r := by rw [card_range];omega
    rw [←pf_kernel r (range k) z sz inj h1 (fun _ _ i hi _ => hm i hi) hr]
    exact even_space b hb _ _ _ r _ sz _ List.nodup_range (by ext i;simp)
  · have sz : (range k).card=2*r+1 := by rw [card_range];omega
    have last (i : ℕ) (hi : i∈range k) : i<k := mem_range.mp hi
    rw [←SchurLastBorder.kernel_odd r (range k) k z sz last inj h1 hm hr]
    exact odd_space b hb _ _ _ r _ sz _ List.nodup_range (by ext i;simp) k last

private theorem space_cast {K : Type*} [Field K] (m w h k : ℕ) (l : List ℕ) (hl : l.length=k)
    (z : ℕ → K) (x : Fin k → K) (agree : ∀ i,z (l.get i)=x (Fin.cast hl i)) :
    matchingSpace m w h l z = AddSubgroup.closure {v | ∃ p : Matching m w h k,v=p.value x} := by
  subst k
  have eq : (fun i => z (l.get i))=x := funext agree
  simp only [matchingSpace,eq]

private theorem field_space (m w h b : ℕ) (hb : b≤h) (d : Fin (w+1) → ℕ) (σ : Equiv.Perm (Fin (w+1))) :
    let k:=w+1
    let x:=variableAt ℚ k
    (delta x/MagogDensity.pairE x)*(∏ j,MagogCollision.jet m w h b (d j) (σ j) (x j)) ∈
      AddSubgroup.closure {f | ∃ p : Matching m w h k, f=p.value x} := by
  intro k x
  let A (i : ℕ) := if e:i<k then d ⟨i,e⟩ else 0
  let I (i : ℕ) := if e:i<k then σ ⟨i,e⟩ else 0
  let z:=raw k
  have E:=product_space m w h b hb A I
  dsimp only at E
  change _ ∈ matchingSpace m w h (List.range k) z at E
  have P : pairsProduct (range k) (fun i j => kernel (z i) (z j))=delta x/MagogDensity.pairE x := by
    change EvenDeterminants.pairProd k _=_
    simp only [pair_fin,delta,MagogDensity.pairE,kernel,prod_div_distrib,z,raw,dif_pos (Fin.isLt _),x]
  have J : (∏ i∈range k,row m h b A I z i) = ∏ j,MagogCollision.jet m w h b (d j) (σ j) (x j) := by
    rw [←Fin.prod_univ_eq_prod_range]
    exact prod_congr rfl (fun i _ => by change MagogCollision.jet m w h b (A i) (I i) (z i)=_;simp [A,I,z,raw,i.isLt,x])
  rw [P,J,mul_comm] at E
  rw [space_cast m w h k _ List.length_range z x] at E
  · exact E
  · intro i
    have hi : i.val<k := by simpa using i.isLt
    simp [List.get_eq_getElem,z,raw,hi,x]
    rfl

/-- The fixed assignment of parameter orders and determinant permutation,
in the original order of spectral residues. -/
theorem assignment_centers (m w h b : ℕ) (hb : b≤h) (d : Fin (w+1) → ℕ)
    (σ : Equiv.Perm (Fin (w+1))) (ε : Projection.Mask (w+1)) :
    let k:=w+1
    let x:=variableAt ℚ k
    let f:=(delta x/MagogDensity.pairE x)*(∏ j, MagogCollision.jet m w h b (d j) (σ j) (x j))
    residueAt ℚ k (CenterComparison.center ε) f =
      (∏ i,(MagogDeterminant.sign (ε i):ℚ))*residueAt ℚ k (fun _ => 0) f := by
  intro k x f
  have mem:=field_space m w h b hb d σ
  change f∈AddSubgroup.closure {v | ∃ p : Matching m w h k,v=p.value x} at mem
  generalize f=v at mem ⊢
  induction mem using AddSubgroup.closure_induction with
  | mem v hv =>
    obtain ⟨p,rfl⟩:=hv
    have e:=p.centers (F:=ℚ) ε
    let s:=∏ i,(MagogDeterminant.sign (ε i):ℚ)
    have sq : s*s=1 := by
      dsimp only [s];rw [←prod_mul_distrib];apply prod_eq_one;intro i _;cases ε i <;> simp [sign]
    change s*residueAt ℚ k (CenterComparison.center ε) (p.value x)=_ at e
    change _=s*_
    rw [←e,←mul_assoc,sq,one_mul]
  | one => simp
  | mul v u _ _ a c => simp only [map_add,mul_add,a,c]
  | inv v _ a => simp only [map_neg,mul_neg,a]

end
end GogMagog.MagogMatchingResidue
