import GogMagog.GogGeneralTerminalUnmarked

/-! The left boundary mark as a finite difference of the all-width
unmarked one-row projector. Lowering the first particle keeps the row
strict; a clipping-fibre count evaluates the entire difference tower. -/
namespace GogMagog.TW10TerminalLeft
open Finset TerminalCompletion GogMarkedRows GogGeneralTerminalWave GogReflectedRows
open RationalTowerResidue MagogDeterminant
open private variable_ne from GogMagog.MarkedRegularity
noncomputable section
variable {n : ℕ} {F : Type*} [Field F]

private def rightFactors (x : Fin (n+1) → F) (L : ℤ) (p : Row)
    (σ : Equiv.Perm (Fin (n+1))) :=
  core x 0 (fun _ => false) σ * ∏ j : Fin n,
    let i := (σ 0).succAbove j
    (x i)^(p (σ.symm i)-L)*(1-x i)

private theorem raw_shift (x : Fin (n+1) → F) (L : ℤ) (p : Row)
    (σ : Equiv.Perm (Fin (n+1))) (a d : ℕ) :
    raw x 0 L (shiftTop p d) (fun _ => false) σ a =
      rightFactors x L p σ * (x (σ 0))^(1-(d:ℤ)-L-(a:ℤ))*(1-x (σ 0))^(a+1) := by
  simp only [raw,termAt,branch,zero_mul,sub_zero,mul_one]
  rw [Fin.prod_univ_succAbove _ (σ 0)]
  have ne (j : Fin n) : ((σ.symm ((σ 0).succAbove j)).val)≠0 := by
    intro h; have e : σ.symm ((σ 0).succAbove j)=0 := Fin.ext h
    have f := congrArg σ e
    exact Fin.succAbove_ne (σ 0) j (by simpa only [Equiv.apply_symm_apply] using f)
  simp only [jetIndex,if_pos rfl,Equiv.symm_apply_apply,Fin.val_zero,shiftTop,Fin.succAbove_ne,ite_false,
    Nat.cast_zero,sub_zero,zero_add,pow_one,ne,rightFactors,ite_true]
  ring

private theorem raw_step (x : Fin (n+1) → F) (hx : ∀ i,x i ≠ 0) (L : ℤ) (p : Row)
    (σ : Equiv.Perm (Fin (n+1))) (a d : ℕ) :
    raw x 0 L (shiftTop p d) (fun _ => false) σ (a+1)=
      raw x 0 L (shiftTop p (d+1)) (fun _ => false) σ a -
      raw x 0 L (shiftTop p d) (fun _ => false) σ a := by
  simp only [raw_shift,Nat.cast_add,Nat.cast_one]
  let t := 1-(d:ℤ)-L-(a:ℤ)-1
  have a1 : 1-(d:ℤ)-L-((a:ℤ)+1)=t := by dsimp [t];ring
  have d1 : 1-((d:ℤ)+1)-L-(a:ℤ)=t := by dsimp [t];ring
  have e : 1-(d:ℤ)-L-(a:ℤ)=t+1 := by dsimp [t];ring
  rw [a1,d1,e,zpow_add_one₀ (hx _) t,pow_succ _ (a+1)]
  ring

/-- The unmarked single-permutation evaluation needed by the physical left
boundary. It applies to shifted integral first entries, however negative. -/
def Single (n : ℕ) (L : ℤ) (σ : Equiv.Perm (Fin (n+1))) : Prop :=
  ∀ p : Row, RowStrict (n+1) p → (∀ i : Fin (n+1),p i≤L) →
    Andreief.ct ℚ (n+1) (raw (variableAt ℚ (n+1)) 0 L p (fun _ => false) σ 0) =
      (((σ.sign:ℤ):ℚ)*(-1:ℚ)^(n*(n+1)/2))*(Nat.card (Completion (n+1) p):ℚ)

private theorem mono_fin {p : Row} (hp : RowStrict (n+1) p) :
    StrictMono (fun i : Fin (n+1) => p i) :=
  Fin.strictMono_iff_lt_succ.mpr fun i => hp i (by omega)

private theorem shifted_evaluation (L : ℤ) (p : Row)
    (σ : Equiv.Perm (Fin (n+1))) (single : Single n L σ) (hs : RowStrict (n+1) p)
    (cap : ∀ i : Fin (n+1),p i≤L) (first : p 0=1) (a d : ℕ) :
    Andreief.ct ℚ (n+1) (raw (variableAt ℚ (n+1)) 0 L (shiftTop p d) (fun _ => false) σ a) =
      (((σ.sign:ℤ):ℚ)*(-1:ℚ)^(n*(n+1)/2))*
        ∑ B : Completion (n+1) p, (((d+leftOnes B).choose (a+d)):ℚ) := by
  have tail (j : ℕ) (hj : 0<j) (hjn : j<n+1) : 1<p j := by
    rw [←first]
    exact mono_fin hs (a:=0) (b:=⟨j,hjn⟩) hj
  have grow (d : ℕ) : RowStrict (n+1) (shiftTop p d) := by
    intro j hj
    cases j with
    | zero => have h := hs 0 hj;simp only [shiftTop,if_pos rfl,one_ne_zero,ite_false];omega
    | succ j => simpa [shiftTop] using hs (j+1) hj
  have roof (d : ℕ) (i : Fin (n+1)) : shiftTop p d i ≤ L := by
    by_cases h : i.val=0
    · have := cap 0; simp only [shiftTop,h,if_pos rfl]; change p 0≤L at this;omega
    · simp [shiftTop,h,cap i]
  induction a generalizing d with
  | zero =>
    rw [single _ (grow d) (roof d),completion_count (by omega) first tail d]
    push_cast
    congr 1
    apply sum_congr rfl;intro B _
    rw [leftOnes_eq_radius (by omega) first B,Nat.zero_add,Nat.choose_symm_add]
  | succ a ih =>
    rw [raw_step _ (fun i => by simpa using variable_ne i 0),map_sub,ih (d+1),ih d,←mul_sub,←sum_sub_distrib]
    congr 1
    apply sum_congr rfl;intro B _
    rw [show d+1+leftOnes B=(d+leftOnes B)+1 by omega,
      show a+(d+1)=a+d+1 by omega, Nat.choose_succ_succ',Nat.cast_add]
    rw [show a+1+d=a+d+1 by omega]
    ring

/-- The surviving P-jet of an individual permutation is exactly the
Taylor coefficient of the finite left-mark completion polynomial. -/
theorem single_left (L : ℤ) (p : Row) (σ : Equiv.Perm (Fin (n+1)))
    (single : Single n L σ) (hs : RowStrict (n+1) p) (cap : ∀ i : Fin (n+1),p i≤L)
    (one : 1≤p 0) (a : ℕ) :
    (if p 0=1 ∨ a=0 then
      Andreief.ct ℚ (n+1) (raw (variableAt ℚ (n+1)) 0 L p (fun _ => false) σ a) else 0) =
      (((σ.sign:ℤ):ℚ)*(-1:ℚ)^(n*(n+1)/2))*
        ∑ B : Completion (n+1) p, ((leftOnes B).choose a:ℚ) := by
  by_cases h : p 0=1
  · rw [if_pos (Or.inl h)]
    have base : shiftTop p 0=p := by funext i;by_cases e:i=0 <;> simp [shiftTop,e,h]
    simpa only [base,zero_add,add_zero] using shifted_evaluation L p σ single hs cap h a 0
  · have gt : 1<p 0 := by omega
    simp only [leftOnes_zero_of_one_lt gt,h,false_or]
    cases a with
    | zero => simp [single p hs cap,Nat.card_eq_fintype_card]
    | succ a => simp

end
end GogMagog.TW10TerminalLeft
