import GogMagog.GogLastSeries
import GogMagog.TW10Prefix

/-! Partition of the general time-zero wave by the ordered prefix ending
in the largest particle label. -/
namespace GogMagog.GogTerminalInversion
open Finset Equiv GogScatteringSpecialization GogLastSeries TW10Block
open private denominator_zero from GogMagog.GogScatteringSpecialization
noncomputable section

def invDen (n : ℕ) : Series n ℚ := (denominator n (1:ℚ)).invOfUnit 1

def part {n : ℕ} (p : Fin n → ℕ) (σ : Perm (Fin n)) : Series n ℚ :=
  ((↑(Perm.sign σ):ℤ):Series n ℚ) * term 1 (MvPowerSeries.X ∘ σ) p * invDen n

theorem full {n : ℕ} (p : Fin n → ℕ) :
    wave (1:ℚ) p = ∑ σ, part p σ := by
  simp [wave,numerator,part,term,invDen,sum_mul,Function.comp_def,mul_assoc]

theorem invDen_spec (n : ℕ) :
    scatter 1 n (MvPowerSeries.X : Fin n → Series n ℚ)*invDen n=1 := by
  simpa only [denominator,map_one,invDen] using
    MvPowerSeries.mul_invOfUnit (denominator n (1:ℚ)) 1 (denominator_zero n _)

def throughLast {n : ℕ} (ρ : Perm (Fin (n+1))) :=
  univ.filter fun σ : Perm (Fin (n+1)) => ∀ i, i≤ρ.symm (Fin.last n) → σ i=ρ i

private def key {n : ℕ} (ρ : Perm (Fin (n+1))) (i : Fin (n+1)) : Option (Fin (n+1)) :=
  if i≤ρ.symm (Fin.last n) then some (ρ i) else none

private theorem key_iff {n : ℕ} (σ ρ : Perm (Fin (n+1))) :
    key σ=key ρ ↔ ∀ i, i≤ρ.symm (Fin.last n) → σ i=ρ i := by
  constructor
  · intro h i hi
    have k:=congrFun h i
    simp only [key,if_pos hi] at k
    split at k
    · exact Option.some.inj k
    · cases k
  · intro h
    have atLast:=h (ρ.symm (Fin.last n)) le_rfl
    rw [ρ.apply_symm_apply] at atLast
    have l : σ.symm (Fin.last n)=ρ.symm (Fin.last n) :=
      σ.injective ((σ.apply_symm_apply _).trans atLast.symm)
    funext i
    simp only [key,l]
    split_ifs with le
    · rw [h i le]
    · rfl

/-- If each nonfinal prefix has zero total coefficient, only the permutations
fixing the last position remain. -/
theorem remove_blocks {S : Type*} [AddCommMonoid S] {n : ℕ}
    (f : Perm (Fin (n+1)) → S)
    (h : ∀ ρ : Perm (Fin (n+1)),ρ (Fin.last n)≠Fin.last n →
      ∑ σ ∈ throughLast ρ, f σ=0) :
    (∑ σ, f σ) = ∑ σ ∈ univ.filter (fun π : Perm (Fin (n+1)) => π (Fin.last n)=Fin.last n), f σ := by
  classical
  let unfixed := univ.filter (fun π : Perm (Fin (n+1)) => π (Fin.last n)≠Fin.last n)
  have hz : ∑ σ ∈ unfixed, f σ=0 := by
    rw [←sum_fiberwise_of_maps_to (g:=key) (t:=unfixed.image key) (fun i hi => mem_image_of_mem _ hi) f]
    apply sum_eq_zero;intro t ht
    obtain ⟨ρ,hρ,rfl⟩ := mem_image.mp ht
    have hn := (mem_filter.mp hρ).2
    convert h ρ hn using 2
    ext σ
    simp only [unfixed,throughLast,mem_filter,mem_univ,true_and,key_iff,and_iff_right_iff_imp]
    intro same
    have post := same (ρ.symm (Fin.last n)) le_rfl
    rw [ρ.apply_symm_apply] at post
    intro eq
    have eql : ρ.symm (Fin.last n)=Fin.last n := σ.injective (post.trans eq.symm)
    exact hn ((congrArg ρ eql.symm).trans (ρ.apply_symm_apply _))
  exact (sum_filter_add_sum_filter_not univ (fun π : Perm (Fin (n+1)) => π (Fin.last n)=Fin.last n) f).symm.trans (by rw [hz,add_zero])

/-- A permutation on the spectator coordinates extended by the fixed last label. -/
def extend {n : ℕ} (τ : Perm (Fin n)) : Perm (Fin (n+1)) :=
  finSumFinEquiv.permCongr (τ.sumCongr (1:Perm (Fin 1)))

@[simp] theorem extend_cast {n : ℕ} (τ : Perm (Fin n)) (i : Fin n) :
    extend τ i.castSucc = (τ i).castSucc := by
  change extend τ (i.castAdd 1) = (τ i).castAdd 1
  simp [extend,Equiv.permCongr_apply]

@[simp] theorem extend_last {n : ℕ} (τ : Perm (Fin n)) :
    extend τ (Fin.last n) = Fin.last n := by
  change extend τ (Fin.natAdd n (0:Fin 1)) = Fin.natAdd n (0:Fin 1)
  simp [extend,Equiv.permCongr_apply]

@[simp] theorem extend_sign {n : ℕ} (τ : Perm (Fin n)) : (extend τ).sign=τ.sign := by
  simp [extend]

private theorem extend_surj {n : ℕ} (σ : Perm (Fin (n+1))) (h : σ (Fin.last n)=Fin.last n) :
    ∃ τ : Perm (Fin n), extend τ=σ := by
  let e : (Fin n ⊕ Fin 1) ≃ Fin (n+1) := finSumFinEquiv
  let δ := e.symm.permCongr σ
  have last : δ (Sum.inr 0)=Sum.inr 0 := by
    change e.symm (σ (e (Sum.inr 0)))=Sum.inr 0
    rw [show e (Sum.inr 0)=Fin.last n from rfl,h]
    exact e.symm_apply_apply (Sum.inr 0)
  have maps : Set.MapsTo δ (Set.range Sum.inl) (Set.range Sum.inl) := by
    rintro _ ⟨i,rfl⟩
    cases hval : δ (Sum.inl i) with
    | inl j => exact ⟨j,rfl⟩
    | inr j =>
      have e0 : j=0 := Subsingleton.elim _ _
      rw [e0,←last] at hval
      exact False.elim (Sum.inl_ne_inr (δ.injective hval))
  obtain ⟨⟨τ,τ'⟩,hr⟩ := Perm.mem_sumCongrHom_range_of_perm_mapsTo_inl maps
  change τ.sumCongr τ' = δ at hr
  have eq : τ'=1 := Subsingleton.elim _ _
  subst τ'
  refine ⟨τ,?_⟩
  change e.permCongr _=_
  rw [hr];exact e.permCongr.apply_symm_apply _

theorem sum_fixed_last {S : Type*} [AddCommMonoid S] {n : ℕ} (f : Perm (Fin (n+1)) → S) :
    (∑ σ ∈ univ.filter (fun π : Perm (Fin (n+1)) => π (Fin.last n)=Fin.last n), f σ) =
      ∑ τ : Perm (Fin n), f (extend τ) := by
  symm
  apply sum_bij (fun τ _ => extend τ)
  · simp
  · intro τ _ τ' _ he;apply Equiv.ext;intro i
    exact Fin.castSucc_injective _ (by simpa using congrArg (fun π : Perm (Fin (n+1)) => π i.castSucc) he)
  · intro σ h
    obtain ⟨τ,eq⟩ := extend_surj σ (mem_filter.mp h).2
    exact ⟨τ,mem_univ _,eq⟩
  · simp

end
end GogMagog.GogTerminalInversion
