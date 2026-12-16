import GogMagog.TW10Prefix

/-! The two lists obtained by deleting the greatest label from its
permuted position exhaust the spectators, in their original variables. -/
namespace GogMagog.TW10Labels
open Equiv
variable {a b : ℕ}
abbrev old (a b : ℕ) := a+1+b
abbrev total (a b : ℕ) := a+1+(b+1)

def pivot (a b : ℕ) : Fin (total a b) := (Fin.last a).castAdd (b+1)
def left (i : Fin a) : Fin (total a b) := i.castSucc.castAdd (b+1)
def right (i : Fin (b+1)) : Fin (total a b) := i.natAdd (a+1)
def skip (a b : ℕ) : Fin (a+(b+1)) → Fin (total a b) := Fin.append left right

theorem left_ne (i : Fin a) : left (b:=b) i≠pivot a b := by
  intro h; have e := congrArg Fin.val h;change i.val=a at e;omega

theorem right_ne (i : Fin (b+1)) : right (a:=a) i≠pivot a b := by
  intro h; have e := congrArg Fin.val h; change a+1+i.val=a at e;omega

theorem skip_ne (i : Fin (a+(b+1))) : skip a b i≠pivot a b := by
  refine Fin.addCases (fun t => ?_) (fun t => ?_) i
  · simpa [skip] using left_ne (b:=b) t
  · simpa [skip] using right_ne (a:=a) t

theorem skip_injective (a b : ℕ) : Function.Injective (skip a b) := by
  intro i
  refine Fin.addCases (fun t => ?_) (fun t => ?_) i <;> intro j <;>
    refine Fin.addCases (fun s => ?_) (fun s => ?_) j <;> intro h <;>
    simp [skip] at h <;> apply Fin.ext <;> have e := congrArg Fin.val h <;>
    dsimp [left,right] at e ⊢ <;> omega

noncomputable def dropped (ρ : Perm (Fin (total a b)))
    (hρ : ρ (pivot a b)=Fin.last (old a b)) : Fin (a+(b+1)) ≃ Fin (old a b) := by
  let d (i : Fin (a+(b+1))) : Fin (old a b) :=
    (ρ (skip a b i)).castPred (fun h => skip_ne i (ρ.injective (h.trans hρ.symm)))
  apply Equiv.ofBijective d
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  constructor
  · intro i j h
    apply skip_injective a b;apply ρ.injective;apply Fin.ext
    exact congrArg (Fin.val : Fin (old a b) → ℕ) h
  · simp only [Fintype.card_fin,old];omega

theorem dropped_spec (ρ : Perm (Fin (total a b))) (hρ : ρ (pivot a b)=Fin.last (old a b))
    (i : Fin (a+(b+1))) :
    (dropped ρ hρ i).castSucc = ρ (skip a b i) := by apply Fin.ext;rfl

theorem dropped_left (ρ : Perm (Fin (total a b))) (hρ : ρ (pivot a b)=Fin.last (old a b))
    (i : Fin a) : (dropped ρ hρ (i.castAdd (b+1))).castSucc=ρ (left i) := by
  simpa [skip] using dropped_spec ρ hρ (i.castAdd (b+1))

theorem dropped_right (ρ : Perm (Fin (total a b))) (hρ : ρ (pivot a b)=Fin.last (old a b))
    (i : Fin (b+1)) : (dropped ρ hρ (i.natAdd a)).castSucc=ρ (right i) := by
  simpa [skip] using dropped_spec ρ hρ (i.natAdd a)

end GogMagog.TW10Labels
