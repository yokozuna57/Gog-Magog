import GogMagog.GogScatteringSpecialization
import GogMagog.SpectralSeries

/-! Slice the physical scattering quotient in its greatest-labelled variable.
The coefficient ring retains the other variables in their original order. -/
namespace GogMagog.GogLastSeries
open Finset MvPowerSeries GogScatteringSpecialization
open private scatter_map denominator_zero from GogMagog.GogScatteringSpecialization
noncomputable section
variable {R : Type*} [CommRing R]

def snoc {n : ℕ} (e : Fin n →₀ ℕ) (k : ℕ) : Fin (n+1) →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (Fin.snoc e k)

def init {n : ℕ} (e : Fin (n+1) →₀ ℕ) : Fin n →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun j => e j.castSucc)

@[simp] theorem snoc_cast {n : ℕ} (e : Fin n →₀ ℕ) (k : ℕ) (i : Fin n) :
    snoc e k i.castSucc = e i := by simp [snoc]
@[simp] theorem snoc_last {n : ℕ} (e : Fin n →₀ ℕ) (k : ℕ) :
    snoc e k (Fin.last n) = k := by simp [snoc]
@[simp] theorem snoc_init {n : ℕ} (a : Fin (n+1) →₀ ℕ) :
    snoc (init a) (a (Fin.last n))=a := by
  ext i; exact Fin.lastCases (by simp) (fun j => by simp [init]) i
@[simp] theorem init_snoc {n : ℕ} (e : Fin n →₀ ℕ) (k : ℕ) : init (snoc e k)=e := by ext; simp [init]

private theorem snoc_eq {n : ℕ} {a b : Fin n →₀ ℕ} {k l : ℕ} :
    snoc a k=snoc b l ↔ k=l ∧ a=b := by
  constructor
  · intro h;exact ⟨by simpa using congrArg (fun u : Fin (n+1) →₀ ℕ => u (Fin.last n)) h,
      by simpa using congrArg init h⟩
  · rintro ⟨rfl,rfl⟩;rfl

private theorem snoc_add {n : ℕ} (a b : Fin n →₀ ℕ) (k l : ℕ) :
    snoc a k+snoc b l=snoc (a+b) (k+l) := by
  ext i;exact Fin.lastCases (by simp) (fun j => by simp) i

private def slice {n : ℕ} (p : Series (n+1) R) (d : ℕ) : Series n R :=
  fun e => coeff R (snoc e d) p

private theorem coeff_product {n : ℕ} (p q : Series (n+1) R) (k : ℕ) (e : Fin n →₀ ℕ) :
    coeff R (snoc e k) (p*q) =
      ∑ ab ∈ antidiagonal k, ∑ uv ∈ antidiagonal e,
        coeff R (snoc uv.1 ab.1) p * coeff R (snoc uv.2 ab.2) q := by
  classical
  rw [coeff_mul,←sum_product']
  refine sum_bij' (fun ab _ => ((ab.1 (Fin.last n),ab.2 (Fin.last n)),(init ab.1,init ab.2)))
    (fun u _ => (snoc u.2.1 u.1.1,snoc u.2.2 u.1.2)) ?_ ?_ ?_ ?_ ?_
  · intro ab hab
    have h := mem_antidiagonal.mp hab
    apply mem_product.mpr
    constructor <;> apply mem_antidiagonal.mpr
    · simpa using congrArg (fun e : Fin (n+1) →₀ ℕ => e (Fin.last n)) h
    · ext i;simpa using congrArg (fun e : Fin (n+1) →₀ ℕ => e i.castSucc) h
  · intro u hu
    obtain ⟨h1,h2⟩ := mem_product.mp hu
    rw [mem_antidiagonal,snoc_add,mem_antidiagonal.mp h1,mem_antidiagonal.mp h2]
  · intro ab _;simp
  · intro u _;simp
  · intro ab _;simp

def splitLast (n : ℕ) : Series (n+1) R →+* PowerSeries (Series n R) where
  toFun p := PowerSeries.mk (slice p)
  map_zero' := by ext; rfl
  map_add' p q := by ext; rfl
  map_one' := by
    ext k e
    simp only [PowerSeries.coeff_mk]
    change coeff R (snoc e k) 1 = _
    have z : (0 : Fin (n+1) →₀ ℕ)=snoc 0 0 := by
      ext i;exact Fin.lastCases (by simp) (fun j => by simp) i
    by_cases hk : k=0 <;> by_cases he : e=0 <;>
      simp [MvPowerSeries.coeff_one,PowerSeries.coeff_one,z,snoc_eq,ite_apply,apply_ite,hk,he]
  map_mul' p q := by
    ext k e
    simp only [PowerSeries.coeff_mk,PowerSeries.coeff_mul,map_sum,MvPowerSeries.coeff_mul]
    exact coeff_product p q k e

@[simp] theorem coeff_splitLast {n : ℕ} (p : Series (n+1) R) (d : ℕ) (e : Fin n →₀ ℕ) :
    coeff R e (PowerSeries.coeff _ d (splitLast n p))=coeff R (snoc e d) p := by
  change coeff R e (PowerSeries.coeff _ d (PowerSeries.mk (slice p)))=_
  rw [PowerSeries.coeff_mk];rfl

private theorem split_monomial {n : ℕ} (e : Fin n →₀ ℕ) (k : ℕ) (c : R) :
    splitLast n (monomial R (snoc e k) c)=PowerSeries.monomial _ k (monomial R e c) := by
  ext a b
  rw [coeff_splitLast]
  by_cases ha : a=k <;> by_cases hb : b=e <;>
    simp [PowerSeries.coeff_monomial,coeff_monomial,ha,hb,snoc_eq,apply_ite]

theorem split_X_last (n : ℕ) : splitLast n (X (Fin.last n) : Series (n+1) R)=PowerSeries.X := by
  have h : (Finsupp.single (Fin.last n) 1 : Fin (n+1) →₀ ℕ)=snoc 0 1 := by
    ext i;exact Fin.lastCases (by simp) (fun j => by simp [Finsupp.single_apply,Ne.symm (Fin.castSucc_ne_last j)]) i
  rw [X_def,h,split_monomial,monomial_zero_one]
  ext k;simp [PowerSeries.coeff_monomial,PowerSeries.coeff_X]

theorem split_X_cast {n : ℕ} (j : Fin n) :
    splitLast n (X j.castSucc : Series (n+1) R)=PowerSeries.C _ (X j) := by
  have h : (Finsupp.single j.castSucc 1 : Fin (n+1) →₀ ℕ)=snoc (Finsupp.single j 1) 0 := by
    ext i;exact Fin.lastCases (by simp [Finsupp.single_apply]) (fun l => by simp [Finsupp.single_apply]) i
  rw [X_def,h,split_monomial,←X_def,PowerSeries.monomial_zero_eq_C_apply]

theorem split_C (n : ℕ) (c : R) :
    splitLast n (C _ _ c)=PowerSeries.C _ (C _ _ c) := by
  have h : (0 : Fin (n+1) →₀ ℕ)=snoc 0 0 := by
    ext i;exact Fin.lastCases (by simp) (fun j => by simp) i
  change splitLast n (monomial R 0 c)=_
  rw [h,split_monomial,PowerSeries.monomial_zero_eq_C_apply]; rfl

def node (n : ℕ) : Fin (n+1) → PowerSeries (Series n R) :=
  Fin.snoc (fun j => PowerSeries.C _ (X j)) PowerSeries.X

theorem split_X {n : ℕ} (j : Fin (n+1)) : splitLast n (X j : Series (n+1) R)=node n j := by
  refine Fin.lastCases ?_ (fun i => ?_) j
  · simpa [node] using (split_X_last (R:=R) n)
  · simpa [node] using (split_X_cast (R:=R) i)

def splitDen (n : ℕ) (c : R) :=
  scatter (PowerSeries.C _ (C (Fin n) R c)) (n+1) (node n)

theorem split_den (n : ℕ) (c : R) :
    splitLast n (denominator (n+1) c)=splitDen n c := by
  simp [denominator,scatter_map,split_C,splitDen,Function.comp_def,split_X]

end
end GogMagog.GogLastSeries
