import GogMagog.TW10Labels
import GogMagog.TW10Normalize
import GogMagog.GogTerminal10Sum
import GogMagog.GogTerminal10BlockZero

/-! The original nonidentity prefix blocks of the normalized Tracy–Widom
wave vanish in the strict chamber. This works at arbitrary rank and at
the desired two-body parameter directly. -/
namespace GogMagog.TW10Eliminate
open Equiv Finset GogTerminalInversion GogScatteringSpecialization
open TW10Block TW10Labels GogTerminalPartial GogLastSeries
open private scatter_map from GogMagog.GogScatteringSpecialization
noncomputable section
variable {a b : ℕ}

private theorem class_eq (ρ : Perm (Fin (total a b))) (hρ : ρ (pivot a b)=Fin.last (old a b)) :
    throughLast ρ=prefixClass (a:=a+1) (b:=b+1) ρ := by
  have hi : ρ.symm (Fin.last (old a b))=pivot a b := by rw [←hρ,ρ.symm_apply_apply]
  ext σ
  simp only [throughLast,prefixClass,mem_filter,mem_univ,true_and,hi]
  change (∀ i : Fin (total a b), i≤ρ.symm (Fin.last (old a b)) → σ i=ρ i) ↔ _
  rw [hi]
  constructor
  · intro h i
    apply h
    change i.val ≤ a;omega
  · intro h i le
    have small : i.val<a+1 := by change i.val≤a at le;omega
    exact h ⟨i.val,small⟩

private theorem split_part {n : ℕ} (p : Fin (n+1) → ℕ) (σ : Perm (Fin (n+1))) :
    splitLast n (part p σ) =
      ((↑(Perm.sign σ):ℤ) : PowerSeries (Series n ℚ)) * term 1 (node n ∘ σ) p *
        splitLast n (invDen (n+1)) := by
  simp only [part,map_mul,map_intCast,term_map,map_one,Function.comp_def,split_X]

private theorem split_inv {n : ℕ} :
    scatter 1 (n+1) (node n : Fin (n+1) → PowerSeries (Series n ℚ)) *
      splitLast n (invDen (n+1)) = 1 := by
  have h := congrArg (splitLast n) (invDen_spec (n+1))
  simpa only [map_mul,scatter_map,map_one,Function.comp_def,split_X] using h

theorem cut_zero (ρ : Perm (Fin (total a b))) (hρ : ρ (pivot a b)=Fin.last (old a b))
    (p : Fin (total a b) → ℕ) (hp : StrictMono p)
    (y : Fin (total a b) →₀ ℕ) (hy : StrictMono y) :
    (∑ σ ∈ throughLast ρ, MvPowerSeries.coeff ℚ y (part p σ)) = 0 := by
  let n := old a b
  let e := dropped ρ hρ
  let ι (i : Fin (b+1)) := e (i.natAdd a)
  let Z : Fin n → Series n ℚ := MvPowerSeries.X
  let u (i : Fin a) := Z (e (i.castAdd (b+1)))
  let v (i : Fin (b+1)) := Z (ι i)
  let s := p (pivot a b)
  let prior (i : Fin a) := p (left i)
  let post (i : Fin (b+1)) := p (right i)
  let W (i : Fin (b+1)) := (1-v i).invOfUnit 1
  have hw (i) : (1-v i)*W i = 1 := by
    apply MvPowerSeries.mul_invOfUnit
    simp [v,Z]
  have he : Fin.append u v = Z ∘ e := by
    funext i;refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp [u,v,ι]
  have coordsA : (fun i : Fin (a+1) => (node n (R:=ℚ)) (ρ (i.castAdd (b+1)))) =
      Fin.snoc (PowerSeries.C _ ∘ u) PowerSeries.X := by
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · change node n (ρ (pivot a b))=_
      rw [hρ];simp [node,n]
    · change node n (ρ (left j))=_
      rw [←dropped_left ρ hρ j]
      simp [node,u,e,Z,n]
  have coordsB : (fun j : Fin (b+1) => (node n (R:=ℚ)) (ρ (j.natAdd (a+1)))) =
      PowerSeries.C _ ∘ v := by
    funext j
    change node n (ρ (right j))=_
    rw [←dropped_right ρ hρ j]
    simp [node,v,ι,e,Z,n]
  have pA : p ∘ Fin.castAdd (b+1) = Fin.snoc prior s := by
    funext i; exact Fin.lastCases (by simp [s,pivot]) (fun j => by simp [prior,left]) i
  have pB : p ∘ Fin.natAdd (a+1)=post := rfl
  have hu : scatter 1 n Z * invDen n = 1 := invDen_spec n
  let V := splitLast n (invDen (n+1))
  have hv : scatter 1 (n+1) (Fin.snoc (PowerSeries.C _ ∘ Z) PowerSeries.X) * V=1 := split_inv
  have norm := normalized_prefix u v Z e he prior post s W hw (invDen n) hu V hv
  let H := term 1 u prior * (∏ i, ∏ j, d 1 (u i) (v j)) * invDen n * alt 1 v post
  have hfloor : (∏ i, (v i)^(s+1)) * (Matrix.vandermonde v).det ∣ H := by
    apply dvd_mul_of_dvd_right
    apply floor_vand
    intro i
    have lt : pivot a b < right i := by change a<a+1+i.val;omega
    exact hp lt
  have bound (i : Fin (b+1)) : init y (ι i)< y (Fin.last n) :=
    hy (Fin.castSucc_lt_last (ι i))
  have vanish := block_zero (1:Series n ℚ) ι s (y (Fin.last n)) (init y) bound W hw H hfloor
  have rewrite_block : splitLast n (∑ σ ∈ throughLast ρ, part p σ) =
      ((↑(Perm.sign ρ):ℤ) : PowerSeries (Series n ℚ)) *
      ((PowerSeries.X : PowerSeries (Series n ℚ))^s *
        (PowerSeries.C _ H * ratio 1 v W)) := by
    rw [map_sum]
    simp_rw [split_part]
    rw [←sum_mul,class_eq ρ hρ]
    have fact := prefixClass_numerator (a:=a+1) (b:=b+1) ρ (1 : PowerSeries (Series n ℚ)) (node n) p
    refine (congrArg (fun f => f*V) fact).trans ?_
    dsimp only
    rw [coordsA,coordsB,pA,pB,mul_assoc]
    dsimp only [V] at norm
    rw [norm]
    simp only [H,map_mul,ratio]
    ring
  rw [←map_sum]
  have target := coeff_splitLast (R:=ℚ) (∑ σ ∈ throughLast ρ,part p σ) (y (Fin.last n)) (init y)
  have t : snoc (n:=n) (init (n:=n) y) (y (Fin.last n))=y := snoc_init (n:=n) y
  rw [t] at target
  refine target.symm.trans ?_
  change MvPowerSeries.coeff ℚ (init y) (PowerSeries.coeff _ (y (Fin.last n)) (splitLast n (∑ σ ∈ throughLast ρ,part p σ)))=0
  rw [rewrite_block]
  rcases Int.units_eq_one_or ρ.sign with eq|eq
  · simpa only [eq,Units.val_one,Int.cast_one,one_mul] using vanish
  · simp only [eq,Units.val_neg,Units.val_one,Int.cast_neg,Int.cast_one,neg_one_mul,
      map_neg,neg_eq_zero]
    exact vanish

/-- Every nonfixed class in the original rank-n time-zero formula contributes
zero to every coefficient of a strictly increasing exponent vector. -/
theorem nonfixed {n : ℕ} (p : Fin (n+1) → ℕ) (hp : StrictMono p)
    (y : Fin (n+1) →₀ ℕ) (hy : StrictMono y) (ρ : Perm (Fin (n+1)))
    (hn : ρ (Fin.last n) ≠ Fin.last n) :
    (∑ σ ∈ throughLast ρ, MvPowerSeries.coeff ℚ y (part p σ)) = 0 := by
  have notlast : ρ.symm (Fin.last n) ≠ Fin.last n := by
    intro h;exact hn ((congrArg ρ h.symm).trans (ρ.apply_symm_apply _))
  obtain ⟨i,hi⟩ : ∃ i : Fin n, i.castSucc=ρ.symm (Fin.last n) := by
    exact ⟨(ρ.symm (Fin.last n)).castPred notlast,by apply Fin.ext;rfl⟩
  have hval := congrArg Fin.val hi
  clear hi
  obtain ⟨a,ha⟩ := i
  obtain ⟨b,rfl⟩ : ∃ b,n=a+1+b := ⟨n-(a+1),by omega⟩
  apply cut_zero (a:=a) (b:=b) ρ _ p hp y hy
  apply ρ.symm.injective
  exact (ρ.symm_apply_apply _).trans (Fin.ext hval)

end
end GogMagog.TW10Eliminate
