import GogMagog.TowerLittlewood
import GogMagog.MagogSpectralCT

/-! Rectangular vanishing in the actual prescribed order of the iterated
Laurent tower. One positive coordinate exponent suffices for any regular
multivariable multiplier, even with poles of arbitrarily high order in the
other coordinate monomials. -/
namespace GogMagog.GogOriginSupport
open Finset RationalTowerResidue SpectralSeries TowerLittlewood MvPowerSeries
open private outer_constant from GogMagog.TowerLittlewood
open private mapSeries single_map expand_variable from GogMagog.ParameterCoefficient
noncomputable section
variable {K : Type*} [Field K]

private theorem outer_variable (n : ℕ) :
    ofRational K (n+1) (RatFunc.X : RatFunc (tower K n).carrier)=HahnSeries.single (1:ℤ) (1:(layer K n).carrier) := by
  change mapSeries _ (RationalResidueDerivative.expand 0 RatFunc.X)=_
  rw [expand_variable]
  simp [single_map]

def monomial (n : ℕ) (s : Fin n → ℤ) := ∏ i, (variableAt K n i)^(s i)

private theorem factor (n : ℕ) (s : Fin (n+1) → ℤ) :
    monomial (K:=K) (n+1) s =
    RatFunc.C (monomial (K:=K) n (s ∘ Fin.succ))*(RatFunc.X : RatFunc (tower K n).carrier)^(s 0) := by
  rw [monomial,Fin.prod_univ_succ,mul_comm]
  simp only [monomial,map_prod,map_zpow₀,Function.comp_apply]
  rfl

/-- The coefficient support is checked in the fixed tower itself. -/
theorem positive (n : ℕ) (s : Fin n → ℤ) (h : ∃ i, 0<s i) (F : MvPowerSeries (Fin n) K) :
    iter K n (ofRational K n (monomial n s)*ofSeries K n F)=0 := by
  induction n with
  | zero => exact (h.choose).elim0
  | succ n ih =>
    let m := monomial (K:=K) n (s ∘ Fin.succ)
    let L := (layer K n).carrier
    let p : PowerSeries L := PowerSeries.map (ofSeries K n) (splitSeries n F)
    rw [factor,map_mul (ofRational K (n+1)),outer_constant,map_zpow₀,outer_variable,←RatFunc.single_zpow]
    change iter K n (((HahnSeries.single 0 (ofRational K n m)*HahnSeries.single (s 0) 1)*(p:LaurentSeries L)).coeff 0)=0
    rw [mul_assoc,HahnSeries.coeff_single_zero_mul,LaurentPair.translate,zero_sub,PowerSeries.coeff_coe]
    by_cases h0 : 0<s 0
    · simp [h0]
    · rw [if_neg (by omega)]
      have tail_pos : ∃ i : Fin n, 0<(s ∘ Fin.succ) i := by
        obtain ⟨j,hj⟩ := h
        induction j using Fin.cases with
        | zero => exact (h0 hj).elim
        | succ i => exact ⟨i,hj⟩
      simpa only [p,PowerSeries.coeff_map,splitSeries,RingHom.coe_mk,MonoidHom.coe_mk,
        OneHom.coe_mk,PowerSeries.coeff_mk,m] using ih (s ∘ Fin.succ) tail_pos (slice F (-s 0).natAbs)

/-- A multivariable Taylor representative, together with its value at the origin. -/
def Germ {n : ℕ} (r : (tower K n).carrier) (a : K) :=
  ∃ f : MvPowerSeries (Fin n) K, ofRational K n r=ofSeries K n f ∧ constantCoeff _ _ f=a

private theorem series_constant (n : ℕ) (c : K) :
    ofSeries K n (MvPowerSeries.C _ _ c) = ofRational K n (ground K n c) := by
  induction n with
  | zero => exact MvPowerSeries.constantCoeff_C _
  | succ n ih =>
    have j : (join 0 0 : Fin (n+1) →₀ ℕ)=0 := by
      ext i;exact Fin.cases (by simp) (fun i => by simp) i
    have eq := split_monomial (n:=n) 0 0 c
    rw [j,MvPowerSeries.monomial_zero_eq_C_apply,MvPowerSeries.monomial_zero_eq_C_apply,
      PowerSeries.monomial_zero_eq_C_apply] at eq
    change HahnSeries.ofPowerSeries ℤ _ (PowerSeries.map (ofSeries K n) (splitSeries n _)) =
      ofRational K (n+1) (RatFunc.C (ground K n c))
    rw [eq,PowerSeries.map_C,HahnSeries.ofPowerSeries_C,outer_constant,ih]
    rfl

theorem Germ.ground (n : ℕ) (c : K) : Germ (RationalTowerResidue.ground K n c) c :=
  ⟨MvPowerSeries.C _ _ c,(series_constant n c).symm,by simp⟩

theorem Germ.zero (n : ℕ) : Germ (n:=n) 0 (0:K) := ⟨0,by simp,by simp⟩
theorem Germ.one (n : ℕ) : Germ (n:=n) 1 (1:K) := ⟨1,by simp,by simp⟩
theorem Germ.coord {n : ℕ} (i : Fin n) : Germ (variableAt K n i) 0 :=
  ⟨MvPowerSeries.X i,(ofSeries_X n i).symm,by simp⟩

theorem Germ.sub {n : ℕ} {r t : (tower K n).carrier} {a b : K} (h : Germ r a) (j : Germ t b) :
    Germ (r-t) (a-b) := by
  rcases h with ⟨f,ef,qf⟩;rcases j with ⟨g,eg,qg⟩
  exact ⟨f-g,by simp [ef,eg],by simp [qf,qg]⟩

theorem Germ.add {n : ℕ} {r t : (tower K n).carrier} {a b : K} (h : Germ r a) (j : Germ t b) :
    Germ (r+t) (a+b) := by
  rcases h with ⟨f,ef,qf⟩;rcases j with ⟨g,eg,qg⟩
  exact ⟨f+g,by simp [ef,eg],by simp [qf,qg]⟩

theorem Germ.mul {n : ℕ} {r t : (tower K n).carrier} {a b : K} (h : Germ r a) (j : Germ t b) :
    Germ (r*t) (a*b) := by
  rcases h with ⟨f,ef,qf⟩;rcases j with ⟨g,eg,qg⟩
  exact ⟨f*g,by simp [ef,eg],by simp [qf,qg]⟩

theorem Germ.inv {n : ℕ} {r : (tower K n).carrier} {a : K} (h : Germ r a) (ha : a≠0) :
    Germ r⁻¹ a⁻¹ := by
  rcases h with ⟨f,ef,qf⟩
  obtain ⟨v,hv⟩ := (MvPowerSeries.isUnit_iff_constantCoeff (φ:=f)).mpr (qf ▸ ha.isUnit)
  refine ⟨↑v⁻¹,?_,?_⟩
  · rw [map_inv₀,ef,←hv,map_units_inv]
  · rw [←qf,←hv,map_units_inv]

theorem Germ.pow {n : ℕ} {r : (tower K n).carrier} {a : K} (h : Germ r a) (k : ℕ) :
    Germ (r^k) (a^k) := by
  rcases h with ⟨f,ef,qf⟩
  exact ⟨f^k,by simp [ef],by simp [qf]⟩

theorem Germ.zpow {n : ℕ} {r : (tower K n).carrier} {a : K} (h : Germ r a) (ha : a≠0) (k : ℤ) :
    Germ (r^k) (a^k) := by
  cases k with
  | ofNat k => simpa using h.pow k
  | negSucc k => simpa [zpow_negSucc] using (h.pow (k+1)).inv (pow_ne_zero _ ha)

theorem constantTerm_zero {n : ℕ} {r : (tower K n).carrier} {a : K}
    (j : Germ r a) (s : Fin n → ℤ) (hs : ∃ i,0<s i) :
    Andreief.ct K n (monomial n s*r)=0 := by
  rcases j with ⟨f,e,_⟩
  rw [←iter_rational,map_mul,e]
  exact positive n s hs f

end
end GogMagog.GogOriginSupport
