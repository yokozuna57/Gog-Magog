import GogMagog.TowerReflection

/-! Laurent coefficient extraction is natural in the coefficient field.
It therefore commutes with spectral reflections that fix the expansion
center of a separate parameter. -/
namespace GogMagog.ParameterCoefficient
noncomputable section
open RationalResidueDerivative
variable {F G : Type*} [Field F] [Field G]

/-- Extract the coefficient of (X-a)^j from the Laurent expansion of f. -/
def atCoeff (a : F) (j : ℤ) : RatFunc F →+ F where
  toFun f := (expand a f).coeff j
  map_zero' := by simp
  map_add' f g := by simp [HahnSeries.coeff_add]

private def mapSeries (h : F →+* G) : LaurentSeries F →+* LaurentSeries G where
  toFun x := x.map h
  map_zero' := HahnSeries.map_zero h.toZeroHom
  map_one' := HahnSeries.map_one h.toMonoidWithZeroHom
  map_add' _ _ := HahnSeries.map_add h.toAddMonoidHom
  map_mul' _ _ := HahnSeries.map_mul h.toNonUnitalRingHom

private theorem single_map (h : F →+* G) (i : ℤ) (c : F) :
    mapSeries h (HahnSeries.single i c) = HahnSeries.single i (h c) :=
  HahnSeries.map_single h.toZeroHom

private theorem expand_constant (a c : F) :
    expand a (RatFunc.C c) = HahnSeries.single 0 c := by
  change ((RatFunc.laurent a (RatFunc.C c) : RatFunc F) : LaurentSeries F) = _
  rw [RatFunc.laurent_C,RatFunc.coe_C,HahnSeries.C_apply]

private theorem expand_variable (a : F) :
    expand a RatFunc.X = HahnSeries.single 1 1 + HahnSeries.single 0 a := by
  change ((RatFunc.laurent a RatFunc.X : RatFunc F) : LaurentSeries F) = _
  rw [RatFunc.laurent_X,RatFunc.coe_add,RatFunc.coe_X,RatFunc.coe_C,HahnSeries.C_apply]

/-- Expanding after extension of the coefficient field equals applying that
field map coefficientwise to the original Laurent series. -/
theorem expand_lift (h : F →+* G) (a : F) (f : RatFunc F) :
    expand (h a) (TowerReflection.lift h f) = mapSeries h (expand a f) := by
  have hc (c : F) : expand (h a) (TowerReflection.lift h (RatFunc.C c)) =
      mapSeries h (expand a (RatFunc.C c)) := by
    rw [TowerReflection.lift_C,expand_constant,expand_constant,single_map]
  have hx : expand (h a) (TowerReflection.lift h RatFunc.X) =
      mapSeries h (expand a RatFunc.X) := by
    rw [TowerReflection.lift_X,expand_variable,expand_variable,map_add,single_map,single_map,map_one h]
  have poly (p : Polynomial F) :
      expand (h a) (TowerReflection.lift h (algebraMap _ _ p)) =
        mapSeries h (expand a (algebraMap _ _ p)) := by
    induction p using Polynomial.induction_on with
    | C c => exact hc c
    | add p q hp hq => simp only [map_add,hp,hq]
    | monomial n c _ =>
      simp only [map_mul,map_pow,RatFunc.algebraMap_C,RatFunc.algebraMap_X,hc,hx]
  induction f using RatFunc.induction_on with
  | f p q _ => simp only [map_div₀,poly]

/-- Naturality of the j-th coefficient at a finite center for every
integer j, including all coefficients of the principal part. -/
theorem atCoeff_lift (h : F →+* G) (a : F) (j : ℤ) (f : RatFunc F) :
    atCoeff (h a) j (TowerReflection.lift h f) = h (atCoeff a j f) :=
  congrArg (fun s : LaurentSeries G => s.coeff j) (expand_lift h a f)

end
end GogMagog.ParameterCoefficient
