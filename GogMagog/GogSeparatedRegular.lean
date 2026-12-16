import GogMagog.GogSpectralEndpointRing
import GogMagog.GogTaylorSubring
import GogMagog.GeneralEndpointPolynomial

/-! After removal of the explicit mixed factors, both Taylor extractions
leave a rational function with only the two fixed endpoint poles. -/
namespace GogMagog.GogSeparatedRegular
open Finset Matrix TowerReduction ConcreteWeight RationalTowerResidue
  GogTaylorSubring GogSpectralEndpointRing GeneralCollision GogGeneralPoleSupport
open private specNum_map from GogMagog.GeneralEndpointPolynomial
open private variable_ne from GogMagog.MarkedRegularity
noncomputable section
variable {F : Type*} [Field F] {k : ℕ}

private theorem zpow_closed (B : Subring F) (t : F) (ht : t∈B) (hi : t⁻¹∈B) (e : ℤ) : t^e∈B := by
  cases e with
  | ofNat r => simpa only [Int.ofNat_eq_coe,zpow_natCast] using B.pow_mem ht r
  | negSucc r => rw [zpow_negSucc,←inv_pow];exact B.pow_mem hi _

private theorem det_closed (B : Subring F) (M : Matrix (Fin k) (Fin k) F) (hm : ∀ i j,M i j∈B) : M.det∈B := by
  let m : Matrix (Fin k) (Fin k) B := fun i j => ⟨M i j,hm i j⟩
  have e : B.subtype m.det=M.det := by rw [RingHom.map_det];rfl
  exact e ▸ m.det.property

private theorem hom_closed (B : Subring F) (s t : F) (hs : s∈B) (ht : t∈B) (j : ℕ) : OrbitRows.hom s t j∈B := by
  induction j with
  | zero => exact B.one_mem
  | succ j ih => exact B.add_mem (B.mul_mem hs ih) (B.pow_mem ht _)

private theorem invprod {ι : Type*} (B : Subring F) (T : Finset ι) (f : ι → F) (h : ∀ i∈T,(f i)⁻¹∈B) :
    (∏i∈T,f i)⁻¹∈B := by
  rw [←prod_inv_distrib];exact B.prod_mem h

private theorem cbar (t : F) : (1-RatFunc.C t:RatFunc F)=RatFunc.C (1-t) := by rw [map_sub,map_one]

private theorem markInv (n : ℕ) (t : Spectral (n+1)) (ht : t∈A n) (hn : 1-t≠0) (hc : (1-t)⁻¹∈A n) :
    let E:=MarkedRegularity.embed (n+1)
    (1-P (n+1)*E t)⁻¹∈reg (reg (A n)) ∧ (1-Q (n+1)*E t)⁻¹∈reg (reg (A n)) := by
  intro E
  constructor
  · apply inv_one_sub_X_C_mem (reg (A n)) (RatFunc.C t) (C_mem _ ht)
    · rw [cbar];exact (_root_.map_ne_zero RatFunc.C).mpr hn
    · rw [cbar,←map_inv₀];exact C_mem _ hc
  · have e : (1-Q (n+1)*E t)⁻¹=RatFunc.C ((1-(RatFunc.X:RatFunc (Spectral (n+1)))*RatFunc.C t)⁻¹) := by
      simp only [map_inv₀,map_sub,map_one,map_mul];rfl
    rw [e]
    exact C_mem _ (inv_one_sub_X_C_mem _ t ht hn hc)

theorem marked (m n h : ℕ) : separated m n h∈reg (reg (A n)) := by
  let k:=n+1
  let B:=reg (reg (A n))
  let u:=variableAt ℚ k
  let x:=z k
  let E:=MarkedRegularity.embed k
  have ep (a : Spectral k) (ha : a∈A n) : E a∈B := C_mem _ (C_mem _ ha)
  have hz (i : Fin k) : x i∈B := ep (u i) (GogSpectralEndpointRing.node n i)
  have hzi (i : Fin k) : (x i)⁻¹∈B := by
    exact (map_inv₀ E (u i)) ▸ ep _ (node_inv n i)
  have hb (i : Fin k) : 1-x i∈B := B.sub_mem B.one_mem (hz i)
  have eb (i : Fin k) : E (1-u i)=1-x i := by rw [map_sub,map_one];rfl
  have hbi (i : Fin k) : (1-x i)⁻¹∈B := by
    rw [←eb i,←map_inv₀];exact ep _ (node_bar_inv n i)
  have hv (i : Fin k) : Reflection.v (x i)∈B := B.mul_mem (hz i) (hb i)
  have hvi (i : Fin k) : (Reflection.v (x i))⁻¹∈B := by
    rw [Reflection.v, _root_.mul_inv_rev];exact B.mul_mem (hbi i) (hzi i)
  have pm : P k∈B := X_mem _
  have qm : Q k∈B := C_mem _ (X_mem _)
  have bounds (i : Fin k) :
      (Reflection.boundary (P k) (Reflection.v (x i)))⁻¹∈B ∧
      (Reflection.boundary (Q k) (Reflection.v (x i)))⁻¹∈B := by
    have a0 : u i≠0 := by simpa [u] using variable_ne i 0
    have a1 : 1-u i≠0 := sub_ne_zero.mpr (by simpa [u] using (variable_ne i 1).symm)
    have a:=markInv n (u i) (GogSpectralEndpointRing.node n i) a1 (node_bar_inv n i)
    have bi:=markInv n (1-u i) ((A n).sub_mem (A n).one_mem (GogSpectralEndpointRing.node n i))
      (by rwa [sub_sub_cancel]) (by rw [sub_sub_cancel];exact node_inv n i)
    change (1-P k*E (u i))⁻¹∈B ∧ (1-Q k*E (u i))⁻¹∈B at a
    change (1-P k*E (1-u i))⁻¹∈B ∧ (1-Q k*E (1-u i))⁻¹∈B at bi
    rw [eb] at bi
    simp only [Reflection.boundary_factor,Reflection.bar,_root_.mul_inv_rev]
    exact ⟨B.mul_mem bi.1 a.1,B.mul_mem bi.2 a.2⟩
  have weight_mem : weight m n h∈B := by
    let e:ℤ := 2-((m+n+1:ℕ):ℤ)
    let g := oneBody (P k) (Q k) e
    have gmem (t : Marked k) (ht : t∈B) (hi : t⁻¹∈B) : g t∈B :=
      B.mul_mem (B.mul_mem (zpow_closed B _ ht hi e) (B.sub_mem B.one_mem (B.mul_mem pm ht)))
        (B.sub_mem B.one_mem (B.mul_mem qm ht))
    have det : altDet x g∈B :=
      det_closed B _ (fun i j => B.sub_mem (B.mul_mem (gmem _ (hz j) (hzi j)) (B.pow_mem (hz j) i.val))
        (B.mul_mem (gmem _ (hb j) (hbi j)) (B.pow_mem (hb j) i.val)))
    change ((∏ j, MagogDeterminant.lambda (x j))^(n+h)*altDet x g/∏j,ConcreteWeight.boundary (Q k) (ConcreteWeight.v (x j)))∈B
    rw [div_eq_mul_inv]
    exact B.mul_mem (B.mul_mem (B.pow_mem (B.prod_mem (fun i _ => hvi i)) _) det)
      (invprod B _ _ (fun i _ => (bounds i).2))
  let U := fun j => Reflection.v (IOTZProof.node k j)
  have uMem (j : ℕ) : U j∈B := by
    by_cases hj : j<k
    · exact (show U j=Reflection.v (x ⟨j,hj⟩) by dsimp only [U]; rw [IOTZProof.node_of_lt hj]) ▸ hv ⟨j,hj⟩
    · simpa [U,IOTZProof.node,hj,Reflection.v] using B.zero_mem
  have initMem : regularInitial k (P k) U∈B := by
    let U' : ℕ → B := fun j => ⟨U j,uMem j⟩
    let p' : B := ⟨P k,pm⟩
    have num : spectatorNum k (P k) U∈B :=
      (specNum_map B.subtype k p' U') ▸ (spectatorNum k p' U').property
    change (spectatorNum k (P k) U / spectatorDen k (P k) U)∈B
    rw [div_eq_mul_inv]
    apply B.mul_mem num
    apply invprod
    intro i hi
    have a:=mem_range.mp hi
    change ((U i)^(k+2)*Reflection.boundary (P k) (U i))⁻¹∈B
    rw [show U i=Reflection.v (x ⟨i,a⟩) by unfold U;rw [IOTZProof.node_of_lt a],_root_.mul_inv_rev,←inv_pow]
    exact B.mul_mem (bounds ⟨i,a⟩).1 (B.pow_mem (hvi ⟨i,a⟩) _)
  have detMem : (Matrix.of fun i j : Fin k => OrbitRows.g (x i) j.val).det∈B := by
    apply det_closed
    intro i j
    change (OrbitRows.hom (x i/(1-x i)) (x i-1) j.val / (1-x i))∈B
    simp only [div_eq_mul_inv]
    exact B.mul_mem (hom_closed B _ _ (B.mul_mem (hz i) (hbi i)) (B.sub_mem (hz i) B.one_mem) _) (hbi i)
  apply B.mul_mem (B.mul_mem (B.mul_mem weight_mem initMem) detMem)
  apply B.prod_mem;intro i _
  exact B.mul_mem (zpow_closed B _ (hv i) (hvi i) ((k:ℤ)-2))
    (B.sub_mem B.one_mem (B.mul_mem qm (hb i)))

/-- After the two actual coefficient operations there exists a polynomial
numerator over the spectator field and a power of X(1−X) as denominator. -/
theorem extracted (m n h a b : ℕ) : extract (n+1) a b (separated m n h)∈A n :=
  coeff_mem (A n) (coeff_mem (reg (A n)) (marked m n h) a) b

end
end GogMagog.GogSeparatedRegular
