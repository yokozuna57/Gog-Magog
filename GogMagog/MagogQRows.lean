import GogMagog.MagogSpectralCT
import GogMagog.MarkedAndreief

/-! The Q Taylor coefficient in the only floor-marked row. -/
namespace GogMagog.MagogQRows
open Matrix Finset MagogRowComparison MagogFloorJet ParameterCoefficient RationalTowerResidue
open private embed_X from GogMagog.TowerLittlewood
noncomputable section
variable {F : Type*} [Field F]

def row (m w h b : ℕ) (i : Fin (w+1)) (p x : F) : F :=
  let a := w+h-i.val
  let D := m+w+h+i.val
  let j := if i.val<w then 0 else b
  forward x a D * ((1-x)/x)^j + backward p x a D * (x/(1-x))^j

theorem map_row {L : Type*} [Field L] (φ : F →+* L) (m w h b : ℕ) (i : Fin (w+1)) (p x : F) :
    φ (row m w h b i p x) = row m w h b i (φ p) (φ x) := by
  by_cases hi : i.val<w <;> simp [row,forward,backward,rho,map_zpow₀,map_inv₀,map_div₀,hi]

/-- Extract any additive Laurent coefficient from a determinant with all
other rows constant in that Laurent variable. -/
theorem extract_last {w : ℕ} (M : Matrix (Fin (w+1)) (Fin (w+1)) F)
    (f : Fin (w+1) → RatFunc F) (c : F) (b : ℤ) :
    atCoeff c b (((M.map RatFunc.C).updateRow (Fin.last w) f).det) =
      (M.updateRow (Fin.last w) (fun j => atCoeff c b (f j))).det := by
  rw [Matrix.det_succ_row _ (Fin.last w),Matrix.det_succ_row _ (Fin.last w),map_sum]
  apply sum_congr rfl
  intro j _
  simp only [Matrix.updateRow_apply,if_true,Matrix.submatrix_updateRow_succAbove]
  let U := M.submatrix (Fin.last w).succAbove j.succAbove
  have ed : ((M.map RatFunc.C).submatrix (Fin.last w).succAbove j.succAbove).det =
      RatFunc.C U.det := (RingHom.map_det RatFunc.C U).symm
  rw [ed]
  let α := (-1:F)^((Fin.last w).val+j.val)*U.det
  have h : ((-1:RatFunc F)^((Fin.last w).val+j.val))*f j*RatFunc.C U.det =
      RatFunc.C α * f j := by simp [α];ring
  rw [h,atCoeff_C_mul]
  dsimp [α,U];ring

theorem marked (m w h b : ℕ) (hb : b<h+2) (x : Fin (w+1) → F) (p : F) :
    let trunc := fun r : F => ∑ l ∈ range (h+2), ((RatFunc.X-1)*RatFunc.C r)^l
    atCoeff (1:F) (b:ℤ) (markedMatrix m w h x p trunc).det =
      (Matrix.of (fun i j => row m w h b i p (x j))).det := by
  intro tr
  let M := Matrix.of (fun i j : Fin (w+1) => row m w h b i p (x j))
  let v := (markedMatrix m w h x p tr) (Fin.last w)
  have eq : markedMatrix m w h x p tr = (M.map RatFunc.C).updateRow (Fin.last w) v := by
    ext i j
    by_cases hi : i=Fin.last w
    · subst i; simp [v,Matrix.updateRow_apply]
    · have hs : i.val<w := by have ne : i.val≠w := fun e => hi (Fin.ext e); omega
      simp [Matrix.updateRow_apply,hi,M,row,markedMatrix,hs]
  rw [eq,extract_last]
  change (M.updateRow (Fin.last w) _).det = M.det
  apply congrArg Matrix.det
  ext i j
  by_cases hi : i=Fin.last w
  swap
  · simp [Matrix.updateRow_apply, hi]
  subst i
  simp only [Matrix.updateRow_self]
  change atCoeff (1:F) (b:ℤ) (markedMatrix m w h x p tr (Fin.last w) j) = _
  simp only [M,v,markedMatrix,row,Matrix.of_apply,Fin.val_last,lt_self_iff_false,if_false,
    map_add,atCoeff_C_mul]
  rw [trunc_coeff _ _ _ hb,trunc_coeff _ _ _ hb]

theorem rowMoment (m w h a b : ℕ) (hb : b<h+2) :
    MagogSpectralCT.rowMoment m w h a b =
    atCoeff (1:TowerReduction.Spectral (w+1)) (a:ℤ)
      ((Matrix.of (fun i j : Fin (w+1) => TowerReflection.lift (Andreief.embed ℚ (w+1) j)
        (row m w h b i RatFunc.X (RatFunc.C (RatFunc.X:RatFunc ℚ))))).det) := by
  dsimp only [MagogSpectralCT.rowMoment]
  rw [marked m w h b hb (fun j => RatFunc.C (variableAt ℚ (w+1) j)) RatFunc.X]
  apply congrArg (atCoeff _ _)
  apply congrArg Matrix.det
  ext i j
  simp [map_row,TowerReflection.lift_C,TowerReflection.lift_X,embed_X]

end
end GogMagog.MagogQRows
