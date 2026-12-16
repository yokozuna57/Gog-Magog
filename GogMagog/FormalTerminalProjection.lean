import GogMagog.TerminalProjectionJets
import Mathlib.Combinatorics.Nullstellensatz
import Mathlib.RingTheory.MvPowerSeries.Inverse

/-! Coefficientwise terminal Cauchy projection in independent variables.
Spectral restrictions used in the analytic proof disappear by polynomial
identity on finite Cartesian grids. -/
namespace GogMagog.TerminalProjection
open Matrix Finset Equiv RowBranching OrbitRows
open private scattering scattering_map from GogMagog.TerminalProjectionJets
noncomputable section
variable {R S : Type*} [CommRing R] [CommRing S]

/-- Polynomial version of the nonnegative-row spectral numerator. -/
def wavePoly {n : ℕ} (z : Fin n → R) (p : Row n) : R :=
  ∑ σ : Perm (Fin n), ((↑(Perm.sign σ):ℤ):R) * scattering n (z ∘ σ) *
    ∏ i : Fin n, (z (σ i))^(p.val i).toNat

def detNumer {n : ℕ} (z : Fin (n+1) → R) : R :=
  (of (fun (i j : Fin (n+1)) => clearEntry n j.val (z i))).det

def detDen {n : ℕ} (z : Fin (n+1) → R) : R := ∏ i, (1-z i)^(n+1)

def discrepancy {n : ℕ} (z : Fin (n+1) → R) (M : ℕ) : R :=
  detNumer z - detDen z * ∑ T : Below n M, wavePoly z T.val.1

private theorem hom_map (f : R →+* S) (a b : R) (j : ℕ) :
    f (hom a b j)=hom (f a) (f b) j := by
  induction j with
  | zero => simp [hom]
  | succ j ih => simp [hom,ih]

private theorem wave_map (f : R →+* S) {n : ℕ} (z : Fin n → R) (p : Row n) :
    f (wavePoly z p)=wavePoly (fun i => f (z i)) p := by
  simp only [wavePoly,map_sum,map_mul,map_prod,map_pow,map_intCast,scattering_map,Function.comp_def]

private theorem discrepancy_map (f : R →+* S) {n : ℕ} (z : Fin (n+1) → R) (M : ℕ) :
    f (discrepancy z M) = discrepancy (fun i => f (z i)) M := by
  simp only [discrepancy,detDen,detNumer,map_sum,map_mul,map_sub,map_prod,map_pow,map_one,wave_map,RingHom.map_det]
  congr 2
  ext i j
  simp [clearEntry,hom_map]

/-- The determinant represented by the cleared polynomials is the actual
endpoint determinant at every point where the row denominators are defined. -/
theorem detNumer_eq {K : Type*} [Field K] {n : ℕ} (z : Fin (n+1) → K) (hz : ∀ i, 1-z i≠0) :
    detNumer z = detDen z * (of (fun (i j : Fin (n+1)) => g (z i) j.val)).det := by
  unfold detNumer detDen
  simp_rw [clearEntry_eval (Fin.is_le _) _ (hz _)]
  exact Matrix.det_mul_column _ _

private theorem scaled_wave {n : ℕ} (a : Fin n → ℝˣ) (p : Row n) :
    wavePoly (fun i => Polynomial.X*Polynomial.C (a i:ℝ)) p = numeratorRay a p := by
  unfold wavePoly numeratorRay
  apply sum_congr rfl; intro σ _
  have w : RowBranching.weight n p.val (coords σ a) = ∏ i : Fin n, (a (σ i):ℝ) ^ (p.val i).toNat := by
    unfold RowBranching.weight RowBranching.monomial
    rw [←Fin.prod_univ_eq_prod_range]
    apply prod_congr rfl; intro i _
    simp [coords,←zpow_natCast,Int.toNat_of_nonneg (p.property.2.1 i i.isLt)]
  rw [w,Polynomial.C_mul,map_prod]
  simp only [mul_pow,prod_mul_distrib,map_pow,Function.comp_def,rowDegree,prod_pow_eq_pow_sum]
  simp; ring

private theorem scaled_discrepancy {n : ℕ} (a : Fin (n+1) → ℝˣ) (M : ℕ) :
    discrepancy (fun i => Polynomial.X*Polynomial.C (a i:ℝ)) M = cutoffError a M := by
  simp only [discrepancy,cutoffError,scaled_wave,rayDet,rayDen,detNumer,detDen]

def totalExponent {n : ℕ} (m : Fin n →₀ ℕ) := ∑ i, m i

private def slice {K : Type*} [CommRing K] {n : ℕ} (P : MvPolynomial (Fin n) K) (d : ℕ) :=
  ∑ m ∈ P.support with totalExponent m=d, MvPolynomial.monomial m (P.coeff m)

private def ray {K : Type*} [CommRing K] {n : ℕ} (a : Fin n → K) :
    MvPolynomial (Fin n) K →+* Polynomial K :=
  MvPolynomial.eval₂Hom Polynomial.C (fun i => Polynomial.X*Polynomial.C (a i))

private theorem ray_monomial {K : Type*} [CommRing K] {n : ℕ} (a : Fin n → K)
    (m : Fin n →₀ ℕ) (c : K) :
    ray a (MvPolynomial.monomial m c) = Polynomial.C (c * ∏ i, a i ^ m i) * Polynomial.X^(totalExponent m) := by
  simp only [ray,MvPolynomial.eval₂Hom_monomial]
  rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  simp only [mul_pow,prod_mul_distrib,prod_pow_eq_pow_sum,totalExponent,map_mul,map_prod,map_pow]
  ring

private theorem eval_slice {K : Type*} [CommRing K] {n : ℕ} (a : Fin n → K)
    (P : MvPolynomial (Fin n) K) (d : ℕ) :
    MvPolynomial.eval a (slice P d) = (ray a P).coeff d := by
  unfold slice
  conv_rhs => arg 1; arg 2; rw [P.as_sum]
  simp only [map_sum,Polynomial.finset_sum_coeff,ray_monomial,Polynomial.coeff_C_mul,Polynomial.coeff_X_pow,
    MvPolynomial.eval_monomial,Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  rw [sum_filter]
  apply sum_congr rfl; intro m _
  by_cases h : totalExponent m=d
  · simp [h]
  · simp [h,Ne.symm h]

private theorem slice_coeff {K : Type*} [CommRing K] {n : ℕ} (P : MvPolynomial (Fin n) K)
    (m : Fin n →₀ ℕ) : (slice P (totalExponent m)).coeff m = P.coeff m := by
  classical
  simp only [slice,MvPolynomial.coeff_sum,MvPolynomial.coeff_monomial]
  by_cases h : m∈P.support
  · simp [eq_comm, h]
  · have hz : P.coeff m=0 := by simpa using h
    simp [eq_comm,h,hz]

private theorem box_zero {n : ℕ} (P : MvPolynomial (Fin n) ℝ)
    (h : ∀ y : Fin n → ℝ, (∀ i, y i ∈ Set.Ioo (0:ℝ) (1/2)) → MvPolynomial.eval y P=0) :
    P=0 := by
  classical
  have infinite : (Set.Ioo (0:ℝ) (1/2)).Infinite := Set.Ioo_infinite (by norm_num)
  choose s hs card using fun i : Fin n => infinite.exists_subset_card_eq (P.degreeOf i+1)
  exact MvPolynomial.eq_zero_of_eval_zero_at_prod_finset P s (fun i => by rw [card];omega)
    (fun y hy => h y (fun i => hs i (hy i)))

private theorem coeff_real {n : ℕ} (M : ℕ) (e : Fin (n+1) →₀ ℕ) (he : totalExponent e<M) :
    MvPolynomial.coeff e (discrepancy (MvPolynomial.X : Fin (n+1) → MvPolynomial _ ℝ) M)=0 := by
  let P := discrepancy (MvPolynomial.X : Fin (n+1) → MvPolynomial _ ℝ) M
  have H : slice P (totalExponent e)=0 := by
    apply box_zero; intro y hy
    let u (i : Fin (n+1)) : ℝˣ := Units.mk0 (y i) (hy i).1.ne'
    rw [eval_slice]
    have yy : ray y P = cutoffError u M := by
      calc
        _ = discrepancy (fun i => ray y (MvPolynomial.X i)) M := discrepancy_map _ _ _
        _ = discrepancy (fun i => Polynomial.X*Polynomial.C (u i:ℝ)) M := by simp [ray,u]
        _ = _ := scaled_discrepancy u M
    rw [yy]
    apply (Polynomial.X_pow_dvd_iff.mp (cutoff_divisible u (r:=1/2) (by norm_num) (by norm_num) ?_ M)) _ he
    intro i; simpa [u,abs_of_pos (hy i).1] using (hy i).2.le
  change P.coeff e=0
  rw [←slice_coeff P e,H,MvPolynomial.coeff_zero]

/-- Actual multivariate coefficient identity over the rational coefficient
ring. There are no real-domain or generic-position hypotheses. -/
theorem finite_multivariate_coeff {n : ℕ} (M : ℕ) (e : Fin (n+1) →₀ ℕ)
    (he : totalExponent e<M) :
    MvPolynomial.coeff e (detNumer (MvPolynomial.X : Fin (n+1) → MvPolynomial _ ℚ)) =
      MvPolynomial.coeff e (detDen (MvPolynomial.X : Fin (n+1) → MvPolynomial _ ℚ) *
        ∑ T : Below n M, wavePoly MvPolynomial.X T.val.1) := by
  have z := coeff_real M e he
  let φ := MvPolynomial.map (σ:=Fin (n+1)) (Rat.castHom ℝ)
  have E : φ (discrepancy (MvPolynomial.X : Fin (n+1) → MvPolynomial _ ℚ) M) =
      discrepancy (MvPolynomial.X : Fin (n+1) → MvPolynomial _ ℝ) M := by
    rw [discrepancy_map]; simp [φ]
  rw [←E] at z
  simp only [φ,MvPolynomial.coeff_map] at z
  have qz := (map_eq_zero_iff (Rat.castHom ℝ) (Rat.castHom ℝ).injective).mp z
  exact sub_eq_zero.mp (by simpa only [discrepancy,MvPolynomial.coeff_sub] using qz)

private abbrev P (n : ℕ) := MvPolynomial (Fin (n+1)) ℚ
private abbrev PS (n : ℕ) := MvPowerSeries (Fin (n+1)) ℚ
private def embed (n : ℕ) : P n →+* PS n := MvPolynomial.coeToMvPowerSeries.ringHom
private def variablesQ (n : ℕ) : Fin (n+1) → P n := MvPolynomial.X

private theorem den_unit (n : ℕ) : IsUnit (embed n (detDen (variablesQ n))) := by
  rw [MvPowerSeries.isUnit_iff_constantCoeff]
  simp only [detDen,map_prod,map_pow,map_sub,map_one,variablesQ]
  have e (i : Fin (n+1)) : MvPowerSeries.constantCoeff _ ℚ (embed n (MvPolynomial.X i))=0 := by
    change MvPowerSeries.constantCoeff _ ℚ (↑(MvPolynomial.X i : P n) : PS n)=0
    rw [MvPolynomial.coe_X,MvPowerSeries.constantCoeff_X]
  simp [e]

/-- Formal expansion of the endpoint determinant at the simultaneous origin;
its denominator has constant coefficient one. -/
def terminalSeries (n : ℕ) : MvPowerSeries (Fin (n+1)) ℚ :=
  (↑(den_unit n).unit⁻¹ : PS n) * embed n (detNumer (variablesQ n))

/-- Coefficient of the endpoint determinant in independent formal variables.
For total degree d, only top rows whose last entry is at most d are needed. -/
theorem terminal_series_coeff {n : ℕ} (e : Fin (n+1) →₀ ℕ) (M : ℕ) (h : totalExponent e<M) :
    MvPowerSeries.coeff ℚ e (terminalSeries n) =
      ∑ T : Below n M, MvPolynomial.coeff e (wavePoly (MvPolynomial.X : Fin (n+1) → P n) T.val.1) := by
  classical
  let z := variablesQ n
  let Q := ∑ T : Below n M, wavePoly z T.val.1
  let u := (den_unit n).unit
  have hu : (↑u:PS n) = embed n (detDen z) := (den_unit n).unit_spec
  have eq : terminalSeries n - embed n Q = (↑u⁻¹ : PS n) * embed n (discrepancy z M) := by
    change (↑u⁻¹ : PS n)*embed n (detNumer z)-embed n Q = _
    rw [discrepancy,map_sub,map_mul,←hu,mul_sub,←mul_assoc,Units.inv_mul,one_mul]
  have eh : MvPowerSeries.coeff ℚ e ((↑u⁻¹ : PS n) * embed n (discrepancy z M)) = 0 := by
    rw [MvPowerSeries.coeff_mul]; apply sum_eq_zero
    rintro ⟨i,j⟩ hij
    have s := mem_antidiagonal.mp hij
    have le : totalExponent j ≤ totalExponent e := by
      apply sum_le_sum; intro k _
      have sk := congrArg (fun w : Fin (n+1) →₀ ℕ => w k) s
      change i k+j k=e k at sk
      omega
    have hj := finite_multivariate_coeff M j (le.trans_lt h)
    change _ * MvPolynomial.coeff j (discrepancy z M)=0
    rw [discrepancy,MvPolynomial.coeff_sub]
    exact mul_eq_zero_of_right _ (sub_eq_zero.mpr hj)
  rw [←eq,map_sub,sub_eq_zero] at eh
  rw [eh]
  change MvPolynomial.coeff e Q=_
  simp only [Q,MvPolynomial.coeff_sum,z,variablesQ]

end
end GogMagog.TerminalProjection
