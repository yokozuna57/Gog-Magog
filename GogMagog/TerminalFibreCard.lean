import GogMagog.TerminalClipping
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finset.Powerset
import Mathlib.SetTheory.Cardinal.Finite

/-! Cardinality of the terminal clipping fibre. Shifting each free prefix entry
by its position gives an increasing sequence. Its image is an r-element subset
of a (d+r)-element interval. -/
namespace GogMagog.TerminalFibreCard
open GogMagog.TerminalClipping
open Finset
noncomputable section

abbrev StrictSeq (d r : ℕ) := {f : Fin r → Fin (d+r) // StrictMono f}

private theorem prefix_mono {d r : ℕ} (f : PrefixValues r d) : Monotone f.val := by
  apply Fin.monotone_iff_le_succ.mpr
  intro i
  exact f.property.2.2 i.val (by have := i.isLt; omega)

private theorem prefix_lower {d r : ℕ} (f : PrefixValues r d) (i : Fin (r+1)) :
    1-(d:ℤ) ≤ f.val i := by
  have h := prefix_mono f (show (0:Fin (r+1)) ≤ i from Fin.zero_le i)
  rw [show f.val (0:Fin (r+1)) = 1-(d:ℤ) from f.property.1] at h
  exact h

private def shift {d r : ℕ} (f : PrefixValues r d) (i : Fin r) : Fin (d+r) :=
  ⟨(f.val i.succ - (1-(d:ℤ))).toNat + i.val, by
    have h := f.property.2.1 i.succ
    have h' := prefix_lower f i.succ
    have hi := i.isLt
    omega⟩

private theorem shift_mono {d r : ℕ} (f : PrefixValues r d) : StrictMono (shift f) := by
  intro i j hij
  have h := prefix_mono f (show i.succ ≤ j.succ by
    change i.val+1 ≤ j.val+1
    exact Nat.succ_le_succ (le_of_lt hij))
  change (f.val i.succ-(1-(d:ℤ))).toNat+i.val <
    (f.val j.succ-(1-(d:ℤ))).toNat+j.val
  have h' := prefix_lower f i.succ
  have h'' := prefix_lower f j.succ
  change i.val<j.val at hij
  omega

private def gap {d r : ℕ} (f : StrictSeq d r) (i : Fin r) : ℤ :=
  ((f.val i).val:ℤ)-(i.val:ℤ)

private theorem gap_mono {d r : ℕ} (f : StrictSeq d r) : Monotone (gap f) := by
  cases r with
  | zero => intro i; exact Fin.elim0 i
  | succ r =>
    apply Fin.monotone_iff_le_succ.mpr
    intro i
    have h := f.property (show i.castSucc < i.succ by
      change i.val < i.val+1
      omega)
    change (f.val i.castSucc).val < (f.val i.succ).val at h
    change ((f.val i.castSucc).val:ℤ) - (i.val:ℤ) ≤ ((f.val i.succ).val:ℤ) - ((i.val+1:ℕ):ℤ)
    omega

private theorem gap_bounds {d r : ℕ} (f : StrictSeq d r) (i : Fin r) :
    0 ≤ gap f i ∧ gap f i ≤ (d:ℤ) := by
  cases r with
  | zero => exact Fin.elim0 i
  | succ r =>
    have h0 := gap_mono f (show (0:Fin (r+1)) ≤ i from Fin.zero_le i)
    have hl := gap_mono f (show i ≤ Fin.last r from Fin.le_last i)
    have hb := (f.val (Fin.last r)).isLt
    simp only [gap, Fin.val_zero, Fin.val_last, Nat.cast_zero, sub_zero] at h0 hl ⊢
    omega

private def unshift {d r : ℕ} (f : StrictSeq d r) (i : Fin (r+1)) : ℤ :=
  if h : i.val=0 then 1-(d:ℤ)
  else gap f ⟨i.val-1,by have := i.isLt; omega⟩ + 1-(d:ℤ)

private theorem unshift_succ {d r : ℕ} (f : StrictSeq d r) (i : Fin r) :
    unshift f i.succ = gap f i + 1-(d:ℤ) := by
  simp [unshift]

private def unshiftPrefix {d r : ℕ} (f : StrictSeq d r) : PrefixValues r d := by
  refine ⟨unshift f, ?_, ?_, ?_⟩
  · simp [unshift]
  · intro i
    unfold unshift
    split
    · omega
    next h =>
      have b := gap_bounds f ⟨i.val-1,by have := i.isLt; omega⟩
      omega
  · intro i hi
    cases i with
    | zero =>
      have b := (gap_bounds f ⟨0,by omega⟩).1
      change unshift f (0:Fin (r+1)) ≤ unshift f (Fin.succ ⟨0,by omega⟩)
      rw [unshift_succ]
      simp [unshift]
      omega
    | succ j =>
      change unshift f (Fin.succ ⟨j,by omega⟩) ≤
        unshift f (Fin.succ ⟨j+1,by omega⟩)
      rw [unshift_succ,unshift_succ]
      have b := gap_mono f (show (⟨j,by omega⟩:Fin r) ≤ ⟨j+1,by omega⟩ by
        change j ≤ j+1; omega)
      omega

/-- Shift the weakly increasing free prefix to a strictly increasing
r-subset of a (d+r)-element interval, before taking the image. -/
def prefixEquiv (d r : ℕ) : PrefixValues r d ≃ StrictSeq d r where
  toFun f := ⟨shift f,shift_mono f⟩
  invFun := unshiftPrefix
  left_inv f := by
    apply Subtype.ext
    funext i
    change unshift (⟨shift f,shift_mono f⟩ : StrictSeq d r) i = f.val i
    by_cases h : i.val=0
    · have eq : i=(0:Fin (r+1)) := Fin.ext h
      subst i
      simpa [unshift] using f.property.1.symm
    · let j : Fin r := ⟨i.val-1,by have := i.isLt; omega⟩
      have eq : j.succ=i := Fin.ext (by dsimp [j]; omega)
      rw [←eq,unshift_succ]
      have b := prefix_lower f j.succ
      change (((f.val j.succ-(1-(d:ℤ))).toNat+j.val:ℕ):ℤ) - (j.val:ℤ) + 1-(d:ℤ) = f.val j.succ
      omega
  right_inv f := by
    apply Subtype.ext
    funext i
    apply Fin.ext
    change ((unshift f i.succ-(1-(d:ℤ))).toNat+i.val)= (f.val i).val
    rw [unshift_succ]
    have b := (gap_bounds f i).1
    unfold gap at *
    omega

abbrev Subsets (d r : ℕ) := ↥((univ : Finset (Fin (d+r))).powersetCard r)

private def subsetOf {d r : ℕ} (f : StrictSeq d r) : Subsets d r := by
  classical
  refine ⟨univ.image f.val,mem_powersetCard.mpr ⟨subset_univ _,?_⟩⟩
  rw [card_image_of_injective _ f.property.injective]
  simp

private def seqOf {d r : ℕ} (s : Subsets d r) : StrictSeq d r :=
  ⟨s.val.orderEmbOfFin (mem_powersetCard.mp s.property).2,
    (s.val.orderEmbOfFin (mem_powersetCard.mp s.property).2).strictMono⟩

/-- The second map is the image of the order embedding; its inverse is
the sorted enumeration of the subset. -/
def strictEquiv (d r : ℕ) : StrictSeq d r ≃ Subsets d r where
  toFun := subsetOf
  invFun := seqOf
  left_inv f := by
    apply Subtype.ext
    change (seqOf (subsetOf f)).val = f.val
    symm
    exact Finset.orderEmbOfFin_unique (mem_powersetCard.mp (subsetOf f).property).2
      (fun i => mem_image.mpr ⟨i,mem_univ _,rfl⟩) f.property
  right_inv s := by
    classical
    apply Subtype.ext
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      change x ∈ univ.image (seqOf s).val at hx
      obtain ⟨i,_,hi⟩ := mem_image.mp hx
      rw [←hi]
      exact Finset.orderEmbOfFin_mem _ _ _
    · change s.val.card ≤ (subsetOf (seqOf s)).val.card
      rw [(mem_powersetCard.mp s.property).2,(mem_powersetCard.mp (subsetOf (seqOf s)).property).2]

theorem prefix_card (d r : ℕ) : Nat.card (PrefixValues r d) = (d+r).choose r := by
  rw [Nat.card_congr ((prefixEquiv d r).trans (strictEquiv d r)),Nat.card_eq_fintype_card]
  simp [Subsets]

/-- Counts the finite clipping fibre of the interlacing arrays. -/
theorem fibre_card (k r d : ℕ) (hr : r<k) (B : Grid) (hB : Interlaces k B)
    (pos : ∀ i j, i+j<k → 1≤B i j) (hpref : Prefix k r B) :
    Nat.card (Fibre k d B) = (d+r).choose r := by
  rw [Nat.card_congr (fibreEquiv k r d hr B hB pos hpref),prefix_card]

end
end GogMagog.TerminalFibreCard
