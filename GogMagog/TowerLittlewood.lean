import GogMagog.SpectralSeries
import GogMagog.LaurentPair

/-! The constant-term pairing for the *closed rational Littlewood product*
inside the original spectral tower. -/
namespace GogMagog.TowerLittlewood
open Finset SpectralSeries RationalTowerResidue ParameterCoefficient MvPowerSeries
noncomputable section
variable (K : Type*) [Field K]

private def outerCT {F : Type*} [Field F] : LaurentSeries F →+ F where
  toFun f := f.coeff 0
  map_zero' := by simp
  map_add' _ _ := by simp [HahnSeries.coeff_add]

def iter : (n : ℕ) → (layer K n).carrier →+ K
  | 0 => AddMonoidHom.id _
  | n+1 => (iter n).comp outerCT

variable {K}

theorem iter_rational (n : ℕ) (r : (tower K n).carrier) :
    iter K n (ofRational K n r) = Andreief.ct K n r := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih (atCoeff 0 0 r)

open private expand_constant single_map mapSeries from GogMagog.ParameterCoefficient

private theorem outer_constant (n : ℕ) (r : (tower K n).carrier) :
    ofRational K (n+1) (RatFunc.C r) = HahnSeries.single 0 (ofRational K n r) := by
  change mapSeries _ (RationalResidueDerivative.expand 0 (RatFunc.C r)) = _
  rw [expand_constant,single_map]

private theorem outer_moment (n : ℕ) (r : RatFunc K) (d : ℕ) :
    (ofRational K (n+1) (Andreief.embed K (n+1) 0 r)).coeff (-(d:ℤ)) =
      ofRational K n (ground K n (atCoeff 0 0 (r*RatFunc.X^d))) := by
  change ofRational K n (atCoeff 0 (-(d:ℤ)) (TowerReflection.lift (ground K n) r)) = _
  rw [←map_zero (ground K n),atCoeff_lift,LaurentPair.moment]
  rfl

private theorem separate (n : ℕ) (f : Fin (n+1) → RatFunc K) (a : K) :
    ground K (n+1) a * (∏ j, Andreief.embed K (n+1) j (f j)) =
      RatFunc.C (ground K n a*(∏ j, Andreief.embed K n j (f j.succ))) *
        TowerReflection.lift (ground K n) (f 0) := by
  rw [Fin.prod_univ_succ]
  change RatFunc.C (ground K n a) * (TowerReflection.lift (ground K n) (f 0) * (∏ j : Fin n, RatFunc.C (Andreief.embed K n j (f j.succ)))) = _
  rw [map_mul,map_prod]
  ring

/-- A product of rational rows annihilates any ordinary series whose
coefficients vanish on the finite exponent box testing their principal parts. -/
theorem zero_on_box (B n : ℕ) (f : Fin n → RatFunc K)
    (hf : ∀ i d, B≤d → atCoeff 0 0 (f i * RatFunc.X^d)=0)
    (F : MvPowerSeries (Fin n) K)
    (hF : ∀ e : Fin n →₀ ℕ, (∀ i, e i<B) → coeff K e F=0) (a : K) :
    iter K n (ofRational K n (ground K n a * ∏ j, Andreief.embed K n j (f j)) *
      ofSeries K n F) = 0 := by
  induction n generalizing a with
  | zero =>
    have h0 := hF 0 (fun i => Fin.elim0 i)
    change _ * constantCoeff (Fin 0) K F = 0
    rw [←coeff_zero_eq_constantCoeff_apply,h0,mul_zero]
  | succ n ih =>
    let u := ∏ j : Fin n, Andreief.embed K n j (f j.succ)
    let r : LaurentSeries (layer K n).carrier := ofRational K (n+1) (Andreief.embed K (n+1) 0 (f 0))
    let s := PowerSeries.map (ofSeries K n) (splitSeries n F)
    rw [separate n f a,map_mul (ofRational K (n+1)),outer_constant (K:=K) n,mul_assoc]
    change iter K n ((HahnSeries.single 0 (ofRational K n (ground K n a*u)) *
      (r*(s:LaurentSeries (layer K n).carrier))).coeff 0) = 0
    rw [HahnSeries.coeff_single_zero_mul,LaurentPair.finite B r (fun d hd => by
      dsimp [r]; rw [outer_moment,hf 0 d hd,map_zero,map_zero]) s,mul_sum,map_sum]
    apply sum_eq_zero
    intro d hd
    have term := ih (fun j => f j.succ) (fun j => hf j.succ) (slice F d)
      (fun e he => hF (join d e) (fun j => Fin.cases (by simpa using mem_range.mp hd)
        (fun l => by simpa using he l) j)) (a*atCoeff 0 0 (f 0*RatFunc.X^d))
    rw [show r.coeff (-(d:ℤ)) = _ from outer_moment n (f 0) d,
      show PowerSeries.coeff _ d s = ofSeries K n (slice F d) by
        simp [s,PowerSeries.coeff_map,splitSeries]]
    convert term using 2
    simp only [map_mul,u]
    ring

private theorem embed_X (n : ℕ) (j : Fin n) :
    Andreief.embed K n j RatFunc.X = variableAt K n j := by
  induction n with
  | zero => exact Fin.elim0 j
  | succ n ih =>
    refine Fin.cases (TowerReflection.lift_X _) (fun i => ?_) j
    exact congrArg RatFunc.C (ih i)

private theorem map_alt {A B : Type*} [CommRing A] [CommRing B] (φ : A →+* B)
    {n : ℕ} (z : Fin n → A) (N : ℕ) :
    φ (LittlewoodFinite.alt z N) = LittlewoodFinite.alt (φ ∘ z) N := by
  simp [LittlewoodFinite.alt, Matrix.det_apply', map_sum,map_prod,map_mul,map_pow]

private theorem finite_map (n N : ℕ) :
    ofSeries K n (LittlewoodFinite.alt (fun j => (X j : MvPowerSeries (Fin n) K)) N) =
      ofRational K n (Andreief.endpointSum K n N) := by
  rw [LittlewoodFinite.endpointSum_eq,map_alt,map_alt]
  simp [Function.comp_def,ofSeries_X,embed_X]

private theorem det_zero (B n : ℕ) (f : Fin n → RatFunc K)
    (hf : ∀ i d, B≤d → atCoeff 0 0 (f i * RatFunc.X^d)=0)
    (F : MvPowerSeries (Fin n) K)
    (hF : ∀ e : Fin n →₀ ℕ, (∀ i, e i<B) → coeff K e F=0) :
    iter K n (ofRational K n ((Matrix.of (fun i j => Andreief.embed K n j (f i))).det) *
      ofSeries K n F) = 0 := by
  rw [Matrix.det_apply',map_sum (ofRational K n),sum_mul,map_sum]
  apply sum_eq_zero
  intro σ _
  simpa only [map_intCast,Matrix.of_apply] using
    zero_on_box B n (fun j => f (σ j)) (fun j => hf (σ j)) F hF ((Equiv.Perm.sign σ:ℤ):K)

/-- The original rational tower CT cannot distinguish the closed Littlewood
product from a sufficiently large finite endpoint alternant. -/
theorem closed_eq_finite (B n N : ℕ) (f : Fin n → RatFunc K)
    (hf : ∀ i d, B≤d → atCoeff 0 0 (f i * RatFunc.X^d)=0) (hN : n*B<N) :
    Andreief.ct K n ((Matrix.of (fun i j => Andreief.embed K n j (f i))).det *
      LittlewoodFinProduct.product (variableAt K n)) =
    Andreief.ct K n ((Matrix.of (fun i j => Andreief.embed K n j (f i))).det *
      Andreief.endpointSum K n N) := by
  let z := fun j => (X j : MvPowerSeries (Fin n) K)
  have hz (e : Fin n →₀ ℕ) (he : ∀ i, e i<B) :
      coeff K e (LittlewoodSeries.product z - LittlewoodFinite.alt z N)=0 := by
    have bound : Finsupp.degree e ≤ n*B := by
      unfold Finsupp.degree
      apply (sum_le_sum_of_subset (subset_univ _)).trans
      calc
        _ ≤ ∑ _ : Fin n, B := sum_le_sum (fun i _ => (he i).le)
        _ = _ := by simp
    rw [map_sub,LittlewoodSeries.coefficient (K:=K) e N (bound.trans_lt hN),sub_self]
  have eq := det_zero B n f hf _ hz
  rw [map_sub (ofSeries K n),closed,finite_map,←map_sub (ofRational K n),
    ←map_mul (ofRational K n),iter_rational,mul_sub,map_sub] at eq
  exact sub_eq_zero.mp eq

open private edge from GogMagog.LittlewoodFinProduct

/-- The field and formal-series versions use the same closed product. -/
theorem field_product {n : ℕ} (z : Fin n → K) :
    LittlewoodFinProduct.product z = LittlewoodSeries.product z := by
  simp [LittlewoodFinProduct.product,LittlewoodSeries.product,edge,Ring.inverse_eq_inv,div_eq_mul_inv]

end
end GogMagog.TowerLittlewood
