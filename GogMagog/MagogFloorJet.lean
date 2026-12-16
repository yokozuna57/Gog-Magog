import GogMagog.MagogRowComparison

/-! At Q=1 every coefficient of the floor resolvent is a power of its
spectral ratio. Cofactor expansion transfers the finite jet to determinants. -/
namespace GogMagog.MagogFloorJet
open ParameterCoefficient RationalResidueDerivative MagogRowComparison MagogWallWalk
noncomputable section
variable {F : Type*} [Field F]

private theorem exp_C (a c : F) : expand a (RatFunc.C c) = HahnSeries.single 0 c := by
  change ((RatFunc.laurent a (RatFunc.C c) : RatFunc F) : LaurentSeries F) = _
  rw [RatFunc.laurent_C, RatFunc.coe_C, HahnSeries.C_apply]

private theorem exp_shift (a : F) :
    expand a (RatFunc.X-RatFunc.C a) = ((PowerSeries.X : PowerSeries F) : LaurentSeries F) := by
  change ((RatFunc.laurent a (RatFunc.X-RatFunc.C a) : RatFunc F) : LaurentSeries F) = _
  rw [map_sub,RatFunc.laurent_X,RatFunc.laurent_C,add_sub_cancel_right,RatFunc.coe_X,PowerSeries.coe_X]

theorem atCoeff_C_mul (a : F) (j : ℤ) (c : F) (f : RatFunc F) :
    atCoeff a j (RatFunc.C c * f) = c*atCoeff a j f := by
  change (expand a (RatFunc.C c*f)).coeff j = _
  rw [map_mul,exp_C,HahnSeries.coeff_single_zero_mul]
  rfl

theorem resolvent_series (r : F) :
    expand (1:F) ((1-(RatFunc.X-1)*RatFunc.C r)⁻¹) =
      ((geo r : PowerSeries F) : LaurentSeries F) := by
  have expden : expand (1:F) (1-(RatFunc.X-1)*RatFunc.C r) =
      ((den r : PowerSeries F) : LaurentSeries F) := by
    have shift := exp_shift (1:F)
    rw [map_one] at shift
    rw [map_sub,map_one,map_mul,shift,exp_C]
    simp [den,PowerSeries.coe_sub,PowerSeries.coe_mul,PowerSeries.coe_one,
      PowerSeries.coe_C,HahnSeries.C_apply,mul_comm]
  rw [map_inv₀,expden]
  have inv : (((den r : PowerSeries F) : LaurentSeries F))⁻¹ = (geo r : PowerSeries F) := by
    symm
    apply eq_inv_of_mul_eq_one_left
    rw [← PowerSeries.coe_mul,mul_comm,den_geo,PowerSeries.coe_one]
  exact inv

theorem resolvent_coeff (r : F) (j : ℕ) :
    atCoeff (1:F) (j:ℤ) ((1-(RatFunc.X-1)*RatFunc.C r)⁻¹) = r^j := by
  change (expand (1:F) (_⁻¹)).coeff (j:ℤ) = _
  rw [resolvent_series,LaurentSeries.coeff_coe_powerSeries,coeff_geo]

theorem trunc_coeff (r : F) (j L : ℕ) (hj : j<L) :
    atCoeff (1:F) (j:ℤ)
      (∑ n ∈ Finset.range L, ((RatFunc.X-1)*RatFunc.C r)^n) = r^j := by
  rw [map_sum]
  have term (n : ℕ) : atCoeff (1:F) (j:ℤ) (((RatFunc.X-1)*RatFunc.C r)^n) =
      if n=j then r^n else 0 := by
    have e : (((RatFunc.X:RatFunc F)-1)*RatFunc.C r)^n =
        algebraMap (Polynomial F) (RatFunc F) (((Polynomial.X-1)*Polynomial.C r)^n) := by
      simp only [map_pow,map_mul,map_sub,RatFunc.algebraMap_X,map_one,RatFunc.algebraMap_C]
    rw [e,PhysicalMoments.atCoeff_polynomial]
    simp only [Polynomial.taylor_apply, Polynomial.pow_comp, Polynomial.mul_comp,
      Polynomial.sub_comp, Polynomial.X_comp, Polynomial.one_comp, Polynomial.C_comp,
      map_one, add_sub_cancel_right, mul_pow, ← map_pow, Polynomial.coeff_mul_C,
      Polynomial.coeff_X_pow]
    split <;> simp_all [eq_comm]
  simp_rw [term]
  simp [hj]

/-- A weighted sum of the two genuine floor branches has the same Q-jet
as its finite polynomial through every degree j<L. -/
theorem two_branch_coeff (A B s t : F) (j L : ℕ) (hj : j<L) :
    let full := fun r : F => ((1-(RatFunc.X-1)*RatFunc.C r) : RatFunc F)⁻¹
    let trunc := fun r : F => ∑ n ∈ Finset.range L, ((RatFunc.X-1)*RatFunc.C r)^n
    atCoeff 1 (j:ℤ) (RatFunc.C A * full s + RatFunc.C B * full t) =
      atCoeff 1 (j:ℤ) (RatFunc.C A * trunc s + RatFunc.C B * trunc t) := by
  dsimp only
  simp only [map_add,atCoeff_C_mul,resolvent_coeff,trunc_coeff _ _ _ hj]

theorem det_row_coeff {w : ℕ} (M : Matrix (Fin (w+1)) (Fin (w+1)) F)
    (i : Fin (w+1)) (s t : Fin (w+1) → RatFunc F) (a : F) (b : ℤ)
    (e : ∀ j, atCoeff a b (s j) = atCoeff a b (t j)) :
    atCoeff a b (((M.map RatFunc.C).updateRow i s).det) =
      atCoeff a b (((M.map RatFunc.C).updateRow i t).det) := by
  rw [Matrix.det_succ_row _ i, Matrix.det_succ_row _ i, map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro j _
  simp only [Matrix.updateRow_apply, if_true, Matrix.submatrix_updateRow_succAbove]
  let U := M.submatrix i.succAbove j.succAbove
  have ed : ((M.map RatFunc.C).submatrix i.succAbove j.succAbove).det =
      RatFunc.C U.det := (RingHom.map_det RatFunc.C U).symm
  rw [ed]
  let c := (-1:F)^(i.val+j.val)*U.det
  have regroup (f : RatFunc F) : (-1:RatFunc F)^(i.val+j.val)*f*RatFunc.C U.det =
      RatFunc.C c*f := by simp [c];ring
  rw [regroup,regroup,atCoeff_C_mul,atCoeff_C_mul,e]

/-- The row determinant obtained using the given pair of floor factors
in the last row, with independent spectral variables in the coefficient field. -/
def markedMatrix (m w h : ℕ) (x : Fin (w+1) → F) (p : F)
    (floor : F → RatFunc F) : Matrix (Fin (w+1)) (Fin (w+1)) (RatFunc F) :=
  Matrix.of (fun i j =>
    let a := w+h-i.val
    let D := m+w+h+i.val
    RatFunc.C (forward (x j) a D)*(if i.val<w then 1 else floor ((1-x j)/x j)) +
    RatFunc.C (backward p (x j) a D)*(if i.val<w then 1 else floor (x j/(1-x j))))

/-- For the determinant of the actual two branches, replacing both resolvents
by their h+2-term Taylor sums preserves every coefficient through h+1. -/
theorem marked_det_jet (m w h : ℕ) (x : Fin (w+1) → F) (p : F) (b : ℕ) (hb : b<h+2) :
    let full := fun r : F => ((1-(RatFunc.X-1)*RatFunc.C r) : RatFunc F)⁻¹
    let trunc := fun r : F => ∑ n ∈ Finset.range (h+2), ((RatFunc.X-1)*RatFunc.C r)^n
    atCoeff 1 (b:ℤ) (markedMatrix m w h x p full).det =
      atCoeff 1 (b:ℤ) (markedMatrix m w h x p trunc).det := by
  let full := fun r : F => ((1-(RatFunc.X-1)*RatFunc.C r) : RatFunc F)⁻¹
  let trunc := fun r : F => ∑ n ∈ Finset.range (h+2), ((RatFunc.X-1)*RatFunc.C r)^n
  let M : Matrix (Fin (w+1)) (Fin (w+1)) F := Matrix.of (fun i j =>
    forward (x j) (w+h-i.val) (m+w+h+i.val) + backward p (x j) (w+h-i.val) (m+w+h+i.val))
  let row (floor : F → RatFunc F) := (markedMatrix m w h x p floor) (Fin.last w)
  have update (floor) : markedMatrix m w h x p floor =
      (M.map RatFunc.C).updateRow (Fin.last w) (row floor) := by
    ext i j
    by_cases hi : i=Fin.last w
    · subst i; simp [row,Matrix.updateRow_apply]
    · have small : i.val<w := by
        have ne : i.val≠w := fun e => hi (Fin.ext e)
        omega
      simp [markedMatrix,M,Matrix.updateRow_apply,hi,small]
  change atCoeff 1 (b:ℤ) (markedMatrix m w h x p full).det =
    atCoeff 1 (b:ℤ) (markedMatrix m w h x p trunc).det
  rw [update full,update trunc]
  apply det_row_coeff
  intro j
  simp only [row,markedMatrix,Matrix.of_apply,Fin.val_last,lt_self_iff_false,if_false]
  exact two_branch_coeff _ _ _ _ _ _ hb

/-- The complete scaled determinant (M), with Q as the Laurent expansion
variable, has exactly the same Taylor coefficients through degree h+1
as the finite branch determinant. -/
theorem rational_det_jet (m w h : ℕ) (x : Fin (w+1) → F) (p : F) (b : ℕ)
    (hb : b<h+2) (hz : ∀ j, x j≠0) (hu : ∀ j, 1-x j≠0)
    (hr : ∀ j, 1-2*x j≠0) (hp : ∀ j, 1-p*x j≠0) :
    let X := fun j => RatFunc.C (x j)
    let C := (RatFunc.C : F →+* RatFunc F)
    let trunc := fun r : F => ∑ n ∈ Finset.range (h+2), ((RatFunc.X-1)*C r)^n
    atCoeff 1 (b:ℤ) ((∏ j, MagogDeterminant.lambda (X j)^h / MagogDeterminant.amp (C p) (X j)) *
      (MagogDeterminant.magogMatrix X (C p) RatFunc.X (1-(m:ℤ))).det) =
      atCoeff 1 (b:ℤ) (markedMatrix m w h x p trunc).det := by
  let C := (RatFunc.C : F →+* RatFunc F)
  let X := fun j => C (x j)
  let full := fun r : F => ((1-(RatFunc.X-1)*C r) : RatFunc F)⁻¹
  let trunc := fun r : F => ∑ n ∈ Finset.range (h+2), ((RatFunc.X-1)*C r)^n
  let M := MagogDeterminant.magogMatrix X (C p) RatFunc.X (1-(m:ℤ))
  let s := fun j => MagogDeterminant.lambda (X j)^h / MagogDeterminant.amp (C p) (X j)
  have mat : Matrix.of (fun (i j : Fin (w+1)) => s j*M i j) = markedMatrix m w h x p full := by
    ext i j
    have nz {d : F} (hd : d≠0) : C d≠0 := (map_ne_zero C).mpr hd
    have hu' : 1-X j ≠0 := by simpa only [map_sub,map_one] using nz (hu j)
    have hr' : 1-2*X j ≠0 := by simpa only [map_sub,map_one,map_mul,map_ofNat] using nz (hr j)
    have hp' : 1-C p*X j ≠0 := by simpa only [map_sub,map_one,map_mul] using nz (hp j)
    have e := scaled_entry m w h X (C p) RatFunc.X i j (nz (hz j)) hu' hr' hp'
    simp only [Matrix.of_apply, markedMatrix]
    calc
      _ = MagogDeterminant.lambda (X j)^h*M i j / MagogDeterminant.amp (C p) (X j) := by
        unfold s
        ring
      _ = _ := by
        rw [show MagogDeterminant.lambda (X j)^h*M i j / MagogDeterminant.amp (C p) (X j) =
           _ from e]
        simp only [forward,backward,MagogRowComparison.rho,full,C,X,floorFactor,sub_sub_cancel,one_div,
          map_add,map_sub,map_one,map_mul,map_inv₀,map_zpow₀,map_pow,map_div₀]
  change atCoeff 1 (b:ℤ) ((∏ j, s j)*M.det) = atCoeff 1 (b:ℤ) (markedMatrix m w h x p trunc).det
  rw [← Matrix.det_mul_row, mat]
  exact marked_det_jet m w h x p b hb

end
end GogMagog.MagogFloorJet
