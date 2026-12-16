import GogMagog.GogTerminalChamber

/-! Complement and reverse each row of the genuine completion triangle.
Only the active cells are reflected; zero padding is canonical. -/
namespace GogMagog.GogCompletionMirror
open TerminalCompletion TerminalProjection
noncomputable section

def row (k : ℕ) (L : ℤ) (p : ℕ → ℤ) (j : ℕ) :=
  if j<k then L-p (k-1-j) else 0

def grid (k : ℕ) (L : ℤ) (A : TerminalClipping.Grid) (i j : ℕ) :=
  if i+j<k then L-A i (k-1-i-j) else 0

private theorem reflect_interlaces {k : ℕ} (L : ℤ) {A : TerminalClipping.Grid} (h : TerminalClipping.Interlaces k A) :
    TerminalClipping.Interlaces k (grid k L A) := by
  refine ⟨?_,?_,?_⟩ <;> intro i j hj
  · simp only [grid,if_pos (show i+j<k by omega),if_pos (show i+(j+1)<k by omega)]
    have z := h.1 i (k-1-i-(j+1)) (by omega)
    rw [show k-1-i-(j+1)+1=k-1-i-j by omega] at z
    omega
  · simp only [grid,if_pos (show i+j<k by omega),if_pos (show i+1+j<k by omega)]
    have z := h.2.2 i (k-1-(i+1)-j) (by omega)
    rw [show k-1-(i+1)-j+1=k-1-i-j by omega] at z
    omega
  · simp only [grid,if_pos (show i+(j+1)<k by omega),if_pos (show i+1+j<k by omega)]
    have z := h.2.1 i (k-1-(i+1)-j) (by omega)
    rw [show k-1-(i+1)-j=k-1-i-(j+1) by omega] at z ⊢
    omega

private theorem twice {k : ℕ} (L : ℤ) (A : TerminalClipping.Grid) (h : ∀ (i j : ℕ), k ≤ i+j → A i j=0) :
    grid k L (grid k L A)=A := by
  funext i j
  by_cases hi : i+j<k
  · simp [grid,hi,show i+(k-1-i-j)<k by omega,show k-1-i-(k-1-i-j)=j by omega]
  · simp [grid,hi,h i j (by omega)]

private def transform {k : ℕ} (L : ℤ) {p q : ℕ → ℤ}
    (top : ∀ j,j<k → q j=L-p (k-1-j)) (A : Completion k p) : Completion k q :=
  ⟨grid k L A.val,reflect_interlaces L A.property.1,by
     intro j hj
     simp [grid,hj,top j hj,A.property.2.1 _ (show k-1-j<k by omega)],
   by intro i j h;simp [grid,not_lt.mpr h]⟩

def mirror (k : ℕ) (L : ℤ) (p : ℕ → ℤ) : Completion k p ≃ Completion k (row k L p) where
  toFun := transform L (fun j hj => if_pos hj)
  invFun := transform L (fun j hj => by simp [row,show k-1-j<k by omega,show k-1-(k-1-j)=j by omega])
  left_inv A := Subtype.ext (twice L _ A.property.2.2)
  right_inv A := Subtype.ext (twice L _ A.property.2.2)

def probe {k : ℕ} (L : ℤ) (p : ℕ → ℤ) (hs : RowStrict k p) (hl : ∀ j,j<k → p j≤L) : Row k :=
  ⟨row k L p,by
     intro j hj
     simp only [row,if_pos (show j<k by omega),if_pos hj]
     have h := hs (k-1-(j+1)) (by omega)
     rw [show k-1-(j+1)+1=k-1-j by omega] at h
     omega,
   by intro j hj;simp [row,hj,hl _ (show k-1-j<k by omega)],
   by intro j hj;simp [row,not_lt.mpr hj]⟩

theorem read_probe {k : ℕ} (L : ℤ) (p : ℕ → ℤ) (hs : RowStrict k p) (hl : ∀ j,j<k → p j≤L)
    (i : Fin k) : (GogTerminalChamber.index (probe L p hs hl) i : ℤ) = L-p (Fin.rev i) := by
  have h := hl (Fin.rev i).val (Fin.rev i).isLt
  change (((if i.val<k then L-p (k-1-i.val) else 0).toNat):ℤ)=_
  have he : k-1-i.val=(Fin.rev i).val := by rw [Fin.val_rev];omega
  rw [if_pos i.isLt,he,Int.toNat_of_nonneg (by omega)]

end
end GogMagog.GogCompletionMirror
