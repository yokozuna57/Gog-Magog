import GogMagog.MagogHighFloor

/-! The untruncated rational Magog density in every nonnegative Taylor
degree of the ceiling and floor marks. -/
namespace GogMagog.MagogAllOrders
open Finset Matrix RationalTowerResidue ParameterCoefficient MagogFloorJet
  MagogDeterminant MagogDensity MagogRowComparison MagogQRows MagogExtraction
  ConcreteWeight TowerReduction ConcreteKernels MarkedOrder MagogSpectralCT
open private density_scale spectral_map from GogMagog.MagogExtraction
open private embed_X from GogMagog.TowerLittlewood
noncomputable section
variable {F : Type*} [Field F]

private theorem full_floor (m w h b : ℕ) (x : Fin (w+1) → F) (p : F) :
    let trunc := fun r : F => (1-(RatFunc.X-1)*RatFunc.C r)⁻¹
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
      simp [Matrix.updateRow_apply,hi,M,MagogQRows.row,markedMatrix,hs]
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
  simp only [M,v,markedMatrix,MagogQRows.row,Matrix.of_apply,Fin.val_last,lt_self_iff_false,if_false,
    map_add,atCoeff_C_mul]
  rw [resolvent_coeff,resolvent_coeff]

private theorem scalar_row_det (m w h : ℕ) (x : Fin (w+1) → F) (p : F) (b : ℕ)
    (hz : ∀ j, x j≠0) (hu : ∀ j, 1-x j≠0)
    (hr : ∀ j, 1-2*x j≠0) (hp : ∀ j, 1-p*x j≠0) :
    let X := fun j => RatFunc.C (x j)
    let C := (RatFunc.C : F →+* RatFunc F)
    atCoeff 1 (b:ℤ) ((∏ j, MagogDeterminant.lambda (X j)^h / MagogDeterminant.amp (C p) (X j)) *
      (MagogDeterminant.magogMatrix X (C p) RatFunc.X (1-(m:ℤ))).det) =
      (Matrix.of (fun i j => row m w h b i p (x j))).det := by
  let C := (RatFunc.C : F →+* RatFunc F)
  let X := fun j => C (x j)
  let full := fun r : F => ((1-(RatFunc.X-1)*C r) : RatFunc F)⁻¹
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
  change atCoeff 1 (b:ℤ) ((∏ j, s j)*M.det) = _
  rw [← Matrix.det_mul_row, mat]
  exact full_floor m w h b x p

private theorem raw_extract (m w h a b : ℕ) :
    extract (w+1) a b (density (ConcreteWeight.z (w+1)) (ConcreteWeight.P _)
      (ConcreteWeight.Q _) (1-(m:ℤ)) h) =
      atCoeff (1:Spectral (w+1)) (a:ℤ) (spectralFactor (fun j => RatFunc.C (variableAt ℚ (w+1) j)) *
        (Matrix.of (fun i j : Fin (w+1) => row m w h b i RatFunc.X
          (RatFunc.C (variableAt ℚ (w+1) j)))).det) := by
  let k := w+1
  let t := RationalTowerResidue.variableAt ℚ k
  let x := fun j => RatFunc.C (t j)
  let Z := fun j => RatFunc.C (x j)
  let p := (RatFunc.X : RatFunc (Spectral k))
  let P := (RatFunc.C p : Marked k)
  let Q := (RatFunc.X : Marked k)
  have exchange := density_exchange t (1-(m:ℤ)) h (a:ℤ) (b:ℤ)
  simp only [outer,inner,TowerReflection.lift_X] at exchange
  change coeff (a:ℤ) (b:ℤ) (density Z Q P (1-(m:ℤ)) h) = _
  change coeff (a:ℤ) (b:ℤ) (density Z Q P (1-(m:ℤ)) h) =
    coeff (b:ℤ) (a:ℤ) (density Z P Q (1-(m:ℤ)) h) at exchange
  rw [exchange]
  change atCoeff (1:Spectral k) (a:ℤ) (atCoeff (1:RatFunc (Spectral k)) (b:ℤ)
    (density Z P Q (1-(m:ℤ)) h)) = _
  apply congrArg (atCoeff (1:Spectral k) (a:ℤ))
  rw [density_scale, show spectralFactor Z = RatFunc.C (spectralFactor x) from (spectral_map RatFunc.C x).symm, atCoeff_C_mul]
  congr 1
  apply scalar_row_det
  · intro j h0
    have z0 : Z j≠0 := MarkedRegularity.branch_ne_zero j false
    exact z0 (by simp [Z,h0])
  · intro j h1
    have z1 : 1-Z j≠0 := MarkedRegularity.branch_ne_zero j true
    exact z1 (by simpa only [map_sub,map_one,map_zero] using congrArg RatFunc.C h1)
  · intro j h2
    exact MarkedRegularity.reflection_denominator j
      (by simpa only [map_sub,map_one,map_zero,map_mul,map_ofNat] using congrArg RatFunc.C h2)
  · intro j
    exact MarkedRegularity.one_sub_X_mul_C (t j)
/-- No cutoff in b is used in this spectral jet. -/
def jet (m w h a b : ℕ) : Spectral (w+1) :=
  atCoeff 1 (a:ℤ) ((Matrix.of (fun i j : Fin (w+1) => TowerReflection.lift
    (Andreief.embed ℚ (w+1) j) (MagogQRows.row m w h b i RatFunc.X
      (RatFunc.C (RatFunc.X:RatFunc ℚ))))).det)

private theorem untruncated (m w h a b : ℕ) :
    moment (w+1) a b (density (z (w+1)) (P _) (Q _) (1-(m:ℤ)) h) =
    Andreief.ct ℚ (w+1) (LittlewoodSeries.product (variableAt ℚ (w+1)) * jet m w h a b) := by
  let t := variableAt ℚ (w+1)
  have mapFactor : spectralFactor (fun j => RatFunc.C (t j)) = RatFunc.C (spectralFactor t) :=
    (spectral_map RatFunc.C t).symm
  simp only [moment,AddMonoidHom.comp_apply]
  rw [raw_extract]
  dsimp only [t] at mapFactor
  rw [mapFactor,atCoeff_C_mul,spectral_product,mul_assoc,residue_eq_ct]
  apply congrArg (Andreief.ct _ _)
  apply congrArg (fun y => LittlewoodSeries.product (variableAt ℚ (w+1)) * y)
  unfold jet
  apply congrArg (atCoeff _ _)
  apply congrArg Matrix.det
  ext i j
  simp [MagogQRows.map_row,TowerReflection.lift_X,TowerReflection.lift_C,embed_X]

open private same_row from GogMagog.MagogPhysicalRepresentation

/-- The residue of the full resolvent vanishes in each floor degree above
the physical degree bound, even though its rational rows extend indefinitely. -/
theorem high_vanish (m w h a b : ℕ) (hb : h+1<b) :
    moment (w+1) a b (density (z (w+1)) (P _) (Q _) (1-(m:ℤ)) h) = 0 := by
  let B := m+2*w+h+(b+1)
  let r := fun i : Fin (w+1) => MagogQRows.row m w h b i
    (RatFunc.X:RatFunc (RatFunc ℚ)) (RatFunc.C RatFunc.X)
  let s := MagogQCount.one m w h b (RatFunc.X:RatFunc ℚ)
  have hr (i) : MarkedAndreief.regular 1 (r i) := by
    intro l hl; dsimp only [r]; rw [same_row]
    exact WallMomentExchange.row_regular m w h b i l hl
  have hs (i d) : MarkedAndreief.regular 1 (s i d) := by
    intro l hl; dsimp only [s,MagogQCount.one]; rw [same_row]
    exact WallMomentExchange.row_moment_regular m w h b d i l hl
  have hrow (i j d) (_ : j≤a) : atCoeff 1 (j:ℤ) (s i d) =
      atCoeff 0 0 (atCoeff 1 (j:ℤ) (r i)*RatFunc.X^d) := by
    dsimp only [r,s,MagogQCount.one]; simp only [same_row]
    exact WallMomentExchange.row_exchange m w h b d i (j:ℤ)
  rw [untruncated,jet,MarkedAndreief.exchange B (w+1) a r s hr hs
    (fun i d hd => MagogHighFloor.zero_column m w h b d RatFunc.X hb i hd) hrow]
  rw [show EndpointCollapse.minors (w+1) B s=0 from MagogHighFloor.minors_zero m w h b RatFunc.X hb,
    mul_zero,map_zero]

open private taylor_mono from GogMagog.PhysicalMoments

private theorem physical_high (m w h a b : ℕ) (hw : 0<w) (hb : h+1<b) :
    PhysicalMoments.finiteMoment m w h a b=0 := by
  rw [PhysicalMoments.finiteMoment,PhysicalMoments.extract_finiteMagog _ _ _ _ _ hw,markedCoeff]
  have hz : ((Polynomial.taylor (1:Polynomial ℤ) (GogMagog.series .magog m w h)).coeff b)=0 := by
    unfold GogMagog.series
    rw [map_sum,Polynomial.finset_sum_coeff]
    apply sum_eq_zero
    intro t ht
    rw [taylor_mono,Nat.choose_eq_zero_of_lt (by have := mem_range.mp ht;omega),Nat.cast_zero,zero_mul]
  simp [hz]

/-- The untruncated, two-mark rational Magog residue formula in every Taylor
bidegree. It includes all the zero coefficients above the physical Q degree. -/
theorem magog (m w h a b : ℕ) (hw : 0<w) :
    moment (w+1) a b (density (z (w+1)) (P _) (Q _) (1-(m:ℤ)) h) =
      ((w+1).factorial:ℚ)*PhysicalMoments.finiteMoment m w h a b := by
  by_cases hb : b<h+2
  · rw [MagogSpectralCT.density_moment m w h a b hb]
    exact MagogPhysicalRepresentation.closed_full m w h a b hw hb
  · rw [high_vanish m w h a b (by omega),physical_high m w h a b hw (by omega),mul_zero]

end
end GogMagog.MagogAllOrders
