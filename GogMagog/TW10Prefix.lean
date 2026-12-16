import GogMagog.TW10Block
import Mathlib.GroupTheory.Perm.Finite

/-! Exact parametrization of the full scattering sum by fixed prefix
cosets. The free suffix has arbitrary size. -/
namespace GogMagog.TW10Block
open Finset Equiv Matrix GogScatteringSpecialization
noncomputable section

def suffixPerm (a : ℕ) {b : ℕ} (τ : Perm (Fin b)) : Perm (Fin (a+b)) :=
  finSumFinEquiv.permCongr ((1 : Perm (Fin a)).sumCongr τ)

@[simp] theorem suffixPerm_left {a b : ℕ} (τ : Perm (Fin b)) (i : Fin a) :
    suffixPerm a τ (i.castAdd b) = i.castAdd b := by
  simp [suffixPerm,Equiv.permCongr_apply]

@[simp] theorem suffixPerm_right {a b : ℕ} (τ : Perm (Fin b)) (i : Fin b) :
    suffixPerm a τ (i.natAdd a) = (τ i).natAdd a := by
  simp [suffixPerm,Equiv.permCongr_apply]

@[simp] theorem suffixPerm_sign {a b : ℕ} (τ : Perm (Fin b)) :
    (suffixPerm a τ).sign = τ.sign := by simp [suffixPerm]

theorem suffixPerm_injective (a b : ℕ) : Function.Injective (@suffixPerm a b) := by
  intro τ τ' h
  apply Equiv.ext; intro i
  have e : _ := congrArg (fun π : Perm (Fin (a+b)) => π (i.natAdd a)) h
  simpa using e

theorem suffixPerm_surj {a b : ℕ} (π : Perm (Fin (a+b)))
    (hπ : ∀ i : Fin a, π (i.castAdd b) = i.castAdd b) :
    ∃ τ, suffixPerm a τ=π := by
  let e : (Fin a ⊕ Fin b) ≃ Fin (a+b) := finSumFinEquiv
  let δ := e.symm.permCongr π
  have left (i : Fin a) : δ (Sum.inl i) = Sum.inl i := by
    simp [δ,e,Equiv.permCongr_apply,hπ]
  have maps : Set.MapsTo δ (Set.range Sum.inl) (Set.range Sum.inl) := by
    rintro _ ⟨i,rfl⟩
    exact ⟨i,(left i).symm⟩
  obtain ⟨⟨ρ,τ⟩,hr⟩ := Perm.mem_sumCongrHom_range_of_perm_mapsTo_inl maps
  change ρ.sumCongr τ = δ at hr
  have hr' : ρ=1 := by
    apply Equiv.ext; intro i
    have eq := left i
    rw [←hr] at eq
    exact Sum.inl.inj eq
  subst ρ
  refine ⟨τ,?_⟩
  change e.permCongr _ = π
  rw [hr]
  exact e.permCongr.apply_symm_apply π

def prefixClass {a b : ℕ} (ρ : Perm (Fin (a+b))) : Finset (Perm (Fin (a+b))) :=
  univ.filter (fun π => ∀ i : Fin a, π (i.castAdd b)=ρ (i.castAdd b))

theorem sum_prefixClass {A : Type*} [AddCommMonoid A] {a b : ℕ}
    (ρ : Perm (Fin (a+b))) (f : Perm (Fin (a+b)) → A) :
    ∑ π ∈ prefixClass (a:=a) (b:=b) ρ,f π =
      ∑ τ : Perm (Fin b), f (ρ * suffixPerm a τ) := by
  symm
  apply sum_bij (fun τ _ => ρ * suffixPerm a τ)
  · intro τ _; simp [prefixClass,Perm.mul_apply]
  · intro τ _ τ' _ h
    exact suffixPerm_injective a b (mul_left_cancel h)
  · intro π hπ
    have ht := (mem_filter.mp hπ).2
    obtain ⟨τ,he⟩ := suffixPerm_surj (ρ.symm*π) (fun i => by simp [Perm.mul_apply,ht i])
    exact ⟨τ,mem_univ _,by rw [he]; ext i; simp [Perm.mul_apply]⟩
  · intro τ _;rfl

variable {R : Type*} [CommRing R]

/-- The prefix block is exactly the corresponding subsum of the original
permutation numerator, with its full permutation signs. -/
theorem prefixClass_numerator {a b : ℕ} (ρ : Perm (Fin (a+b))) (c : R)
    (z : Fin (a+b) → R) (p : Fin (a+b) → ℕ) :
    ∑ π ∈ prefixClass (a:=a) (b:=b) ρ,
      ((↑(Perm.sign π):ℤ):R) * term c (z ∘ π) p =
    ((↑(Perm.sign ρ):ℤ):R) * fixedPrefix c
      (fun i : Fin a => z (ρ (i.castAdd b))) (fun j : Fin b => z (ρ (j.natAdd a)))
      (p ∘ Fin.castAdd b) (p ∘ Fin.natAdd a) := by
  rw [sum_prefixClass,fixedPrefix,mul_sum]
  apply sum_congr rfl;intro τ _
  have coords : z ∘ (ρ * suffixPerm a τ) =
      Fin.append (fun i : Fin a => z (ρ (i.castAdd b))) ((fun j : Fin b => z (ρ (j.natAdd a))) ∘ τ) := by
    funext j
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j <;>
      simp [Function.comp_def,Perm.mul_apply]
  have powers : Fin.append (p ∘ Fin.castAdd b) (p ∘ Fin.natAdd a)=p :=
    Fin.append_castAdd_natAdd
  rw [coords,powers,Perm.sign_mul,suffixPerm_sign,Units.val_mul,Int.cast_mul,mul_assoc]

end
end GogMagog.TW10Block
