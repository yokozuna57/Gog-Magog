import GogMagog.GogTerminalChamber
import GogMagog.GogSeriesRelabel
import GogMagog.GogSpectralSwap

/-! Pairing an arbitrary simultaneous Taylor series with Laurent monomials
in the prescribed iterated field, and applying it to the physical terminal determinant. -/
namespace GogMagog.GogChamberMoment
open Finset MvPowerSeries SpectralSeries TowerLittlewood RationalTowerResidue
open GogOriginSupport GogScatteringSpecialization GogTerminalChamber TerminalProjection
open private factor outer_variable from GogMagog.GogOriginSupport
open private outer_constant from GogMagog.TowerLittlewood
open private den_unit variablesQ embed hom_map from GogMagog.FormalTerminalProjection
open private variable_ne from GogMagog.MarkedRegularity
open private scatter_map denominator_zero from GogMagog.GogScatteringSpecialization
noncomputable section
variable {K : Type*} [Field K]

/-- Every simultaneous Taylor coefficient is the constant term of its Laurent
translate in the tower in the prescribed order. -/
theorem monomial_pairing (n : ℕ) (e : Fin n →₀ ℕ) (f : Series n K) :
    iter K n (ofRational K n (GogOriginSupport.monomial n (fun i => -(e i : ℤ))) *
      ofSeries K n f) = coeff K e f := by
  induction n with
  | zero =>
    have h : e=0 := Subsingleton.elim _ _
    subst e
    simp only [GogOriginSupport.monomial,Fin.prod_univ_zero,map_one,one_mul]
    exact (coeff_zero_eq_constantCoeff_apply f).symm
  | succ n ih =>
    let m := GogOriginSupport.monomial (K:=K) n (fun i => -(e i.succ : ℤ))
    let L := (layer K n).carrier
    let u : PowerSeries L := PowerSeries.map (ofSeries K n) (splitSeries n f)
    rw [factor,map_mul (ofRational K (n+1)),outer_constant,map_zpow₀,outer_variable,←RatFunc.single_zpow]
    change iter K n (((HahnSeries.single 0 (ofRational K n m)*HahnSeries.single (-(e 0 : ℤ)) 1)*
      (u:LaurentSeries L)).coeff 0)=_
    rw [mul_assoc,HahnSeries.coeff_single_zero_mul,LaurentPair.translate,zero_sub,neg_neg,
      LaurentSeries.coeff_coe_powerSeries]
    have h : PowerSeries.coeff L (e 0) u=ofSeries K n (slice f (e 0)) := by
      change PowerSeries.coeff _ _ ((PowerSeries.map (ofSeries K n)) (PowerSeries.mk (slice f)))=_
      rw [PowerSeries.coeff_map,PowerSeries.coeff_mk]
    rw [h]
    calc
      _ = coeff K (join (e 0) (tail e)) f := ih (tail e) (slice f (e 0))
      _ = coeff K e f := by rw [join_tail]

/-- Rational expression det[g]/D on the actual independent nodes. -/
def rationalTerminal (n : ℕ) : TowerReduction.Spectral (n+1) :=
  let z:=variableAt ℚ (n+1)
  (Matrix.of fun i j : Fin (n+1) => OrbitRows.g (z i) j.val).det /
    scatter 1 (n+1) z

private theorem clear_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (i j : ℕ) (x : R) :
    φ (OrbitRows.clearEntry i j x)=OrbitRows.clearEntry i j (φ x) := by
  simp [OrbitRows.clearEntry,hom_map]

private theorem num_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    {n : ℕ} (z : Fin (n+1) → R) :
    φ (detNumer z)=detNumer (φ ∘ z) := by
  unfold detNumer;rw [RingHom.map_det];congr 1
  ext i j;exact clear_map _ _ _ _

private theorem den_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    {n : ℕ} (z : Fin (n+1) → R) : φ (detDen z)=detDen (φ ∘ z) := by
  simp [detDen,Function.comp_def]

theorem normalized_relabel (n : ℕ) (σ : Equiv.Perm (Fin (n+1))) :
    ofSeries ℚ (n+1) (GogSeriesRelabel.rename σ (normalized n)) =
      ofRational ℚ (n+1) (GogSpectralSwap.perm σ (rationalTerminal n)) := by
  let k:=n+1
  let f := (ofSeries ℚ k).comp (GogSeriesRelabel.rename σ)
  let g := (ofRational ℚ k).comp (GogSpectralSwap.perm σ).toRingHom
  let z:=variableAt ℚ k
  let j:=embed n
  have x (i : Fin k) : f (j (MvPolynomial.X i))=g (z i) := by
    rw [show j (MvPolynomial.X i)=(X i : Series k ℚ) from MvPolynomial.coe_X i]
    change ofSeries ℚ k (GogSeriesRelabel.rename σ (X i)) = ofRational ℚ k (GogSpectralSwap.perm σ (z i))
    rw [GogSeriesRelabel.rename_X,GogSpectralSwap.variable_perm,ofSeries_X]
  have natN : f (j (detNumer (variablesQ n))) = g (detNumer z) := by
    rw [num_map j,num_map f,num_map g];congr 1;funext i;exact x i
  have natD : f (j (detDen (variablesQ n))) = g (detDen z) := by
    rw [den_map j,den_map f,den_map g];congr 1;funext i;exact x i
  have natS : f (denominator k (1:ℚ))=g (scatter 1 k z) := by
    simp only [denominator,map_one,scatter_map,Function.comp_def]
    congr 1;funext i;simpa only [show j (MvPolynomial.X i)=(X i : Series k ℚ) from MvPolynomial.coe_X i] using x i
  have inv := congrArg f (MvPowerSeries.invOfUnit_mul (denominator k (1:ℚ)) 1 (denominator_zero _ _))
  rw [map_mul,map_one,natS] at inv
  have hi := eq_inv_of_mul_eq_one_left inv
  have eu := (den_unit n).unit_spec
  have hne : ∀ i : Fin k,1-z i≠0 := by
    intro i
    apply sub_ne_zero.mpr;simpa [z] using (variable_ne i 1).symm
  have dn : detDen z≠0 := prod_ne_zero_iff.mpr (fun i _ => pow_ne_zero _ (hne i))
  change f ((↑(den_unit n).unit⁻¹ * j (detNumer (variablesQ n)))*_) = g (rationalTerminal n)
  rw [map_mul,map_mul,map_units_inv,eu,hi,natN,natD,detNumer_eq z hne,map_mul]
  rw [←mul_assoc,inv_mul_cancel₀ ((_root_.map_ne_zero g).mpr dn),one_mul]
  change _ = g (_ / _)
  rw [map_div₀,div_eq_mul_inv]

/-- CT of the relabelled determinant and a monomial pointing at the same
relabelled chamber. This permits permuting a numerator term without a
change-of-order assertion for general Laurent series. -/
theorem relabeled_chamber {n : ℕ} (inv : Inversion (n+1)) (p : Row (n+1))
    (σ : Equiv.Perm (Fin (n+1))) :
    Andreief.ct ℚ (n+1) (GogOriginSupport.monomial (n+1)
      (fun i => -(GogSeriesRelabel.reindex σ (index p) i : ℤ)) *
        GogSpectralSwap.perm σ (rationalTerminal n)) =
      (Nat.card (TerminalCompletion.Completion (n+1) p.val) : ℚ) := by
  rw [←iter_rational,map_mul,←normalized_relabel,monomial_pairing,
    GogSeriesRelabel.coeff_rename,normalized_chamber inv]

end
end GogMagog.GogChamberMoment
