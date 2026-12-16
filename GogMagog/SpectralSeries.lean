import GogMagog.LittlewoodSeries
import GogMagog.MagogFiniteCT

/-! Both the multivariate power-series ring and the iterated rational
spectral field map into the same iterated Laurent field. -/
namespace GogMagog.SpectralSeries
open Finset MvPowerSeries RationalTowerResidue
noncomputable section
variable {K : Type*} [Field K]

/-- Classify a multiexponent by its first exponent and its remaining entries. -/
def join {n : ℕ} (k : ℕ) (a : Fin n →₀ ℕ) : Fin (n+1) →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (Fin.cons k a)

def tail {n : ℕ} (a : Fin (n+1) →₀ ℕ) : Fin n →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun j => a j.succ)

@[simp] theorem join_zero {n : ℕ} (k) (a : Fin n →₀ ℕ) : join k a 0 = k := by simp [join]
@[simp] theorem join_succ {n : ℕ} (k) (a : Fin n →₀ ℕ) (i : Fin n) :
    join k a i.succ = a i := by simp [join]
@[simp] theorem join_tail {n : ℕ} (a : Fin (n+1) →₀ ℕ) : join (a 0) (tail a) = a := by
  ext j
  exact Fin.cases (by simp) (fun i => by simp [tail]) j
@[simp] theorem tail_join {n : ℕ} (k) (a : Fin n →₀ ℕ) : tail (join k a) = a := by ext; simp [tail]

private theorem join_eq {n : ℕ} {k l} {a b : Fin n →₀ ℕ} :
    join k a = join l b ↔ k=l ∧ a=b := by
  constructor
  · intro h; exact ⟨by simpa using congrArg (fun f : Fin (n+1) →₀ ℕ => f 0) h,
      by simpa using congrArg tail h⟩
  · rintro ⟨rfl,rfl⟩;rfl

private theorem join_add {n : ℕ} (k l) (a b : Fin n →₀ ℕ) :
    join k a+join l b = join (k+l) (a+b) := by
  ext j
  exact Fin.cases (by simp) (fun i => by simp) j

def slice {n : ℕ} (p : MvPowerSeries (Fin (n+1)) K) (a : ℕ) : MvPowerSeries (Fin n) K :=
  fun e => coeff K (join a e) p

private theorem split_mul {n : ℕ} (p q : MvPowerSeries (Fin (n+1)) K) (k : ℕ)
    (e : Fin n →₀ ℕ) :
    coeff K (join k e) (p*q) =
      ∑ ab ∈ antidiagonal k, ∑ uv ∈ antidiagonal e,
        coeff K (join ab.1 uv.1) p * coeff K (join ab.2 uv.2) q := by
  classical
  rw [coeff_mul,←sum_product']
  refine sum_bij' (fun ab _ => ((ab.1 0, ab.2 0),(tail ab.1,tail ab.2)))
    (fun t _ => (join t.1.1 t.2.1,join t.1.2 t.2.2)) ?_ ?_ ?_ ?_ ?_
  · intro ab hab
    have eqa := mem_antidiagonal.mp hab
    apply mem_product.mpr
    constructor <;> apply mem_antidiagonal.mpr
    · simpa using congrArg (fun f : Fin (n+1) →₀ ℕ => f 0) eqa
    · ext j
      simpa using congrArg (fun f : Fin (n+1) →₀ ℕ => f j.succ) eqa
  · intro t ht
    obtain ⟨h1,h2⟩ := mem_product.mp ht
    apply mem_antidiagonal.mpr
    rw [join_add,mem_antidiagonal.mp h1,mem_antidiagonal.mp h2]
  · intro ab _;simp
  · intro t _;simp
  · intro ab _;simp

/-- Honest reindexing as a power series in the outer spectral coordinate. -/
def splitSeries (n : ℕ) : MvPowerSeries (Fin (n+1)) K →+* PowerSeries (MvPowerSeries (Fin n) K) where
  toFun p := PowerSeries.mk (slice p)
  map_zero' := by ext k e; exact map_zero (coeff K (join k e))
  map_add' p q := by
    ext k e
    simp only [map_add, PowerSeries.coeff_mk]
    exact map_add (coeff K (join k e)) p q
  map_one' := by
    ext k e
    simp only [PowerSeries.coeff_mk]
    change coeff K (join k e) 1 = _
    have hzero : (0 : Fin (n+1) →₀ ℕ) = join 0 0 := by ext j; exact Fin.cases (by simp) (by simp) j
    by_cases hk : k=0 <;> by_cases he : e=0 <;> simp [MvPowerSeries.coeff_one,PowerSeries.coeff_one,hzero,join_eq,ite_apply,apply_ite,hk,he]
  map_mul' p q := by
    ext k e
    simp only [PowerSeries.coeff_mk,PowerSeries.coeff_mul,map_sum,MvPowerSeries.coeff_mul]
    exact split_mul p q k e

variable (K)

def layer : ℕ → RationalTowerResidue.Layer K
  | 0 => {carrier := K,field := inferInstance}
  | n+1 => {carrier := LaurentSeries (layer n).carrier,field := inferInstance}

open private mapSeries from GogMagog.ParameterCoefficient

/-- Expand a genuine rational tower into the iterated Laurent field. -/
def ofRational : (n : ℕ) → (RationalTowerResidue.tower K n).carrier →+* (layer K n).carrier
  | 0 => RingHom.id _
  | n+1 => (mapSeries (ofRational n)).comp (RationalResidueDerivative.expand 0)

/-- Read a genuine multivariate series in the same iterated Laurent field. -/
def ofSeries : (n : ℕ) → MvPowerSeries (Fin n) K →+* (layer K n).carrier
  | 0 => constantCoeff _ _
  | n+1 => (HahnSeries.ofPowerSeries ℤ _).comp
      ((PowerSeries.map (ofSeries n)).comp (splitSeries n))

variable {K}

theorem split_monomial {n : ℕ} (k : ℕ) (e : Fin n →₀ ℕ) (c : K) :
    splitSeries n (monomial K (join k e) c) = PowerSeries.monomial _ k (monomial K e c) := by
  ext a b
  simp only [splitSeries,RingHom.coe_mk,MonoidHom.coe_mk,OneHom.coe_mk,PowerSeries.coeff_mk]
  change coeff K (join a b) (monomial K (join k e) c) = _
  by_cases ha : a=k <;> by_cases hb : b=e <;>
    simp [PowerSeries.coeff_monomial,coeff_monomial,ha,hb,join_eq,apply_ite]

private theorem split_X0 (n : ℕ) : splitSeries n (X 0 : MvPowerSeries (Fin (n+1)) K) = PowerSeries.X := by
  have h : (Finsupp.single 0 1 : Fin (n+1) →₀ ℕ) = join 1 0 := by
    ext j; exact Fin.cases (by simp) (fun l => by simp [Finsupp.single_apply,Ne.symm (Fin.succ_ne_zero l)]) j
  rw [X_def,h,split_monomial,monomial_zero_one]
  ext k
  simp [PowerSeries.coeff_monomial,PowerSeries.coeff_X]

private theorem split_Xs {n : ℕ} (j : Fin n) :
    splitSeries n (X j.succ : MvPowerSeries (Fin (n+1)) K) = PowerSeries.C _ (X j) := by
  have h : (Finsupp.single j.succ 1 : Fin (n+1) →₀ ℕ) = join 0 (Finsupp.single j 1) := by
    ext i; exact Fin.cases (by simp [Finsupp.single_apply]) (fun l => by simp [Finsupp.single_apply]) i
  rw [X_def,h,split_monomial,←X_def,PowerSeries.monomial_zero_eq_C_apply]

open private expand_variable expand_constant single_map from GogMagog.ParameterCoefficient

theorem ofSeries_X (n : ℕ) (j : Fin n) :
    ofSeries K n (X j) = ofRational K n (variableAt K n j) := by
  induction n with
  | zero => exact Fin.elim0 j
  | succ n ih =>
    refine Fin.cases ?_ (fun l => ?_) j
    · change HahnSeries.ofPowerSeries ℤ _ (PowerSeries.map (ofSeries K n) (splitSeries n (X 0))) =
        mapSeries (ofRational K n) (RationalResidueDerivative.expand 0 RatFunc.X)
      rw [split_X0,PowerSeries.map_X,HahnSeries.ofPowerSeries_X,expand_variable]
      simp [single_map]
    · change HahnSeries.ofPowerSeries ℤ _ (PowerSeries.map (ofSeries K n) (splitSeries n (X l.succ))) =
        mapSeries (ofRational K n) (RationalResidueDerivative.expand 0 (RatFunc.C (variableAt K n l)))
      rw [split_Xs,PowerSeries.map_C,HahnSeries.ofPowerSeries_C,expand_constant,single_map,ih]
      rfl

open private map_product from GogMagog.LittlewoodSeries
open private edge from GogMagog.LittlewoodFinProduct

theorem closed (n : ℕ) :
    ofSeries K n (LittlewoodSeries.product (fun i => (X i : MvPowerSeries (Fin n) K))) =
      ofRational K n (LittlewoodFinProduct.product (variableAt K n)) := by
  let z := fun i => (X i : MvPowerSeries (Fin n) K)
  have h1 (i) : IsUnit (1-z i) := by rw [isUnit_iff_constantCoeff]; simp [z]
  have h2 i j (_ : i≠j) : IsUnit (1-z i*z j) := by rw [isUnit_iff_constantCoeff]; simp [z]
  rw [map_product (ofSeries K n) z h1 h2]
  simp only [LittlewoodFinProduct.product,edge,map_mul,map_prod,map_inv₀,map_sub,map_one,map_div₀,
    apply_ite,Function.comp_apply,z,ofSeries_X]

end
end GogMagog.SpectralSeries
