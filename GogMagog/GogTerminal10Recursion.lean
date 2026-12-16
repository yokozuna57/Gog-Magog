import GogMagog.GogTerminal10Sum
import GogMagog.TW10Normalize

/-! Removing a fixed last particle from the normalized wave. This is an
identity of power series before any probe coefficient is taken. -/
namespace GogMagog.GogTerminalInversion
open Finset Equiv GogScatteringSpecialization GogLastSeries TW10Block
open private scatter_map from GogMagog.GogScatteringSpecialization
noncomputable section

theorem split_invDen (n : ℕ) :
    scatter 1 (n+1) (node n : Fin (n+1) → PowerSeries (Series n ℚ)) *
      splitLast n (invDen (n+1))=1 := by
  have e := congrArg (splitLast n) (invDen_spec (n+1))
  rw [map_mul,map_one] at e
  have E := split_den (R:=ℚ) n 1
  simp only [denominator,splitDen,map_one] at E
  rw [E] at e;exact e

theorem split_fixed {n : ℕ} (p : Fin (n+1) → ℕ) (τ : Perm (Fin n)) :
    splitLast n (part p (extend τ)) =
      PowerSeries.C _ (part (p ∘ Fin.castSucc) τ) *
        (PowerSeries.X : PowerSeries (Series n ℚ))^(p (Fin.last n)) := by
  let S := Series n ℚ
  let C := PowerSeries.C S
  let x := (MvPowerSeries.X : Fin n → S)
  let X := (PowerSeries.X : PowerSeries S)
  let q := p ∘ Fin.castSucc
  let s := p (Fin.last n)
  let K := ∏ j, d (1:PowerSeries S) (C (x j)) X
  let L := C (scatter 1 n x)
  let U := C (invDen n)
  let V := splitLast n (invDen (n+1))
  have LU : L*U=1 := by
    change C (scatter 1 n MvPowerSeries.X)*C (invDen n)=1
    rw [←map_mul,invDen_spec n,map_one]
  have orig := split_invDen n
  change scatter 1 (n+1) (Fin.snoc (C ∘ x) X) * V=1 at orig
  rw [scatter_snoc] at orig
  have m : scatter 1 n (C ∘ x)=L := by simp only [L,scatter_map,map_one]
  rw [m] at orig
  change L*K*V=1 at orig
  have vars : splitLast n ∘ (MvPowerSeries.X ∘ extend τ) =
        Fin.snoc (C ∘ (x ∘ τ)) X := by
    funext i;refine Fin.lastCases ?_ (fun j => ?_) i
    · simp [Function.comp_def,X,extend_last,split_X_last]
    · simp [Function.comp_def,C,x,extend_cast,split_X_cast,S]
  have pq : p=Fin.snoc q s := by
    funext i;refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [q,s]
  have pr : (∏ i, d 1 (C ((x ∘ τ) i)) X)=K :=
    Equiv.prod_comp τ (fun i => d 1 (C (x i)) X)
  simp only [part,map_mul,map_intCast,extend_sign,term_map,map_one]
  rw [vars]
  conv_lhs => arg 1;arg 2;arg 3;rw [pq]
  rw [term_snoc]
  simp only [Function.comp_apply] at pr ⊢
  rw [pr]
  have mapTerm : term 1 (C ∘ (x ∘ τ)) q = C (term 1 (x ∘ τ) q) := by
    rw [term_map,map_one]
  rw [mapTerm]
  change _*(C (term 1 (x ∘ τ) q)*K*X^s)*V = _*(C (term 1 (x ∘ τ) q))*U*X^s
  calc
    _ = ((↑(Perm.sign τ):ℤ):PowerSeries S) * C (term 1 (x ∘ τ) q)*U*X^s*(L*K*V) := by
      calc
        _ = ((↑(Perm.sign τ):ℤ):PowerSeries S) * C (term 1 (x ∘ τ) q)*K*X^s*V*(L*U) := by rw [LU];ring
        _ = _ := by ring
    _ = _ := by rw [orig,mul_one]

theorem fixed_coeff {n : ℕ} (p : Fin (n+1) → ℕ) (e : Fin (n+1) →₀ ℕ) (τ : Perm (Fin n)) :
    MvPowerSeries.coeff ℚ e (part p (extend τ)) =
      if e (Fin.last n)=p (Fin.last n) then
        MvPowerSeries.coeff ℚ (init e) (part (p ∘ Fin.castSucc) τ) else 0 := by
  conv_lhs => rw [←snoc_init e,←coeff_splitLast,split_fixed,PowerSeries.coeff_C_mul_X_pow]
  split_ifs <;> simp_all

/-- General inductive reduction to the (nonempty) blocks which place the
largest spectral label strictly before the last particle. -/
theorem inversion_of_blocks
    (nonfinal : ∀ {n : ℕ} (p : Fin (n+1) → ℕ) (e : Fin (n+1) →₀ ℕ),
      StrictMono p → StrictMono e → ∀ ρ : Perm (Fin (n+1)), ρ (Fin.last n)≠Fin.last n →
        ∑ σ ∈ throughLast ρ, MvPowerSeries.coeff ℚ e (part p σ)=0)
    {n : ℕ} (p : Fin n → ℕ) (e : Fin n →₀ ℕ) (hp : StrictMono p) (he : StrictMono e) :
    MvPowerSeries.coeff ℚ e (wave 1 p) = if (∀ i,e i=p i) then 1 else 0 := by
  induction n with
  | zero =>
    have h : ∀ i : Fin 0,e i=p i := fun i => i.elim0
    have e0 : e=0 := Subsingleton.elim _ _
    rw [if_pos h,e0]
    have eq : wave (1:ℚ) p=1 := by
      simp [full,part,term,scatter,invDen,denominator,
        show ∀ τ : Perm (Fin 0), τ=1 from fun _ => Subsingleton.elim _ _]
    rw [eq];simp
  | succ n ih =>
    rw [full,map_sum,remove_blocks _ (nonfinal p e hp he),sum_fixed_last]
    simp only [fixed_coeff]
    by_cases last : e (Fin.last n)=p (Fin.last n)
    · simp only [last,if_true,←map_sum,←full]
      rw [ih (p ∘ Fin.castSucc) (init e)
        (fun _ _ h => hp (Fin.castSucc_lt_castSucc_iff.mpr h))
        (fun _ _ h => he (Fin.castSucc_lt_castSucc_iff.mpr h))]
      congr 1
      apply propext
      constructor
      · intro h i;exact Fin.lastCases last (fun j => h j) i
      · intro h i;exact h _
    · have bad : ¬ ∀ i,e i=p i := fun h => last (h _)
      simp [last,bad]

end
end GogMagog.GogTerminalInversion
