import GogMagog.SpectralSeries
import GogMagog.GogScatteringSpecialization

/-! Permutation of simultaneous Taylor coordinates, with its exact effect
on individual coefficients, denominators, and spectral variables. -/
namespace GogMagog.GogSeriesRelabel
open Finset MvPowerSeries GogScatteringSpecialization
noncomputable section
variable {R : Type*} [CommRing R] {n : ℕ}

abbrev reindex (σ : Equiv.Perm (Fin n)) := (Finsupp.domCongr σ : (Fin n →₀ ℕ) ≃+ (Fin n →₀ ℕ))

theorem reindex_at (σ : Equiv.Perm (Fin n)) (e : Fin n →₀ ℕ) (i : Fin n) :
    reindex σ e (σ i)=e i := by
  simp only [reindex,Finsupp.domCongr_apply,Finsupp.equivMapDomain_apply,Equiv.symm_apply_apply]

def rename (σ : Equiv.Perm (Fin n)) : Series n R →+* Series n R where
  toFun f := fun e => coeff R ((reindex σ).symm e) f
  map_zero' := by ext;rfl
  map_add' _ _ := by ext;rfl
  map_one' := by
    ext e; change coeff R ((reindex σ).symm e) 1=coeff R e 1
    simp only [coeff_one,EmbeddingLike.map_eq_zero_iff]
  map_mul' f g := by
    ext e
    change coeff R ((reindex σ).symm e) (f*g) = _
    rw [coeff_mul,coeff_mul]
    refine sum_bij' (fun a _ => (reindex σ a.1,reindex σ a.2))
      (fun b _ => ((reindex σ).symm b.1,(reindex σ).symm b.2)) ?_ ?_ ?_ ?_ ?_
    · intro a h;rw [mem_antidiagonal,←map_add,mem_antidiagonal.mp h,AddEquiv.apply_symm_apply]
    · intro b h;rw [mem_antidiagonal,←map_add,mem_antidiagonal.mp h]
    · intro a _;simp only [AddEquiv.symm_apply_apply,Prod.mk.eta]
    · intro b _;simp only [AddEquiv.apply_symm_apply,Prod.mk.eta]
    · intro a _
      change _=coeff R ((reindex σ).symm (reindex σ a.1)) f * coeff R ((reindex σ).symm (reindex σ a.2)) g
      rw [AddEquiv.symm_apply_apply,AddEquiv.symm_apply_apply]

@[simp] theorem coeff_rename (σ : Equiv.Perm (Fin n)) (e : Fin n →₀ ℕ) (f : Series n R) :
    coeff R (reindex σ e) (rename σ f)=coeff R e f := by
  change coeff R ((reindex σ).symm (reindex σ e)) f=_
  rw [AddEquiv.symm_apply_apply]

theorem rename_X (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    rename σ (X i : Series n R)=X (σ i) := by
  ext e
  obtain ⟨d,rfl⟩ := (reindex σ).surjective e
  rw [coeff_rename,coeff_X,coeff_X]
  have s : reindex σ (Finsupp.single i 1)=Finsupp.single (σ i) 1 :=
    Finsupp.equivMapDomain_single σ i 1
  rw [←s]
  simp only [EquivLike.apply_eq_iff_eq]

end
end GogMagog.GogSeriesRelabel
