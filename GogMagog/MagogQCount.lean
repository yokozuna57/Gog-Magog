import GogMagog.MagogQRows

/-! Q extraction commutes with the finite physical minor sum: all rows
above the floor are independent of Q. -/
namespace GogMagog.MagogQCount
open Finset Matrix MagogQRows MagogFloorJet ParameterCoefficient MagogRowComparison
noncomputable section
variable {F : Type*} [Field F]

def one (m w h b : ℕ) (p : F) (i : Fin (w+1)) (d : ℕ) :=
  atCoeff 0 0 (row m w h b i (RatFunc.C p) RatFunc.X * RatFunc.X^d)

private theorem one_map {L : Type*} [Field L] (φ : F →+* L) (m w h b : ℕ)
    (p : F) (i : Fin (w+1)) (d : ℕ) :
    φ (one m w h b p i d) = one m w h b (φ p) i d := by
  unfold one
  rw [←atCoeff_lift]
  simp only [map_zero,map_mul,map_pow,map_row,TowerReflection.lift_C,TowerReflection.lift_X]

private theorem recombine (m w h b : ℕ) (p q : F) (i : Fin (w+1)) :
    MagogRationalRows.row m w h p q i.val =
      if i.val<w then row m w h b i (RatFunc.C p) RatFunc.X
      else ∑ l ∈ range (h+2), RatFunc.C ((q-1)^l)*row m w h l i (RatFunc.C p) RatFunc.X := by
  rw [finite_row]
  by_cases hi : i.val<w
  · simp [MagogQRows.row,hi]
  · simp only [hi,if_false,MagogQRows.row,floorTrunc,sub_sub_cancel,Finset.mul_sum,
      ←sum_add_distrib,map_pow,map_sub,map_one]
    apply sum_congr rfl
    intro l _
    rw [mul_pow,mul_pow]
    ring

def full (m w h : ℕ) (p : F) (i : Fin (w+1)) (d : ℕ) : RatFunc F :=
  atCoeff 0 0 (MagogRationalRows.row m w h (RatFunc.C p) RatFunc.X i.val * RatFunc.X^d)

private theorem full_expansion (m w h b : ℕ) (p : F) (i : Fin (w+1)) (d : ℕ) :
    full m w h p i d = if i.val<w then RatFunc.C (one m w h b p i d)
      else ∑ l ∈ range (h+2), RatFunc.C (one m w h l p i d) * (RatFunc.X-1)^l := by
  unfold full
  rw [recombine m w h b]
  by_cases hi : i.val<w
  · simp only [hi,if_true,one_map]; rfl
  · simp only [hi,if_false,Finset.sum_mul,map_sum,one_map]
    apply sum_congr rfl
    intro l _
    rw [mul_assoc,atCoeff_C_mul,mul_comm]
    rfl

private theorem coeff_expansion (L b : ℕ) (hb : b<L) (c : ℕ → F) :
    atCoeff (1:F) (b:ℤ) (∑ l ∈ range L, RatFunc.C (c l)*(RatFunc.X-1)^l) = c b := by
  rw [map_sum]
  have term (l : ℕ) : atCoeff (1:F) (b:ℤ) (RatFunc.C (c l)*(RatFunc.X-1)^l) =
      if l=b then c l else 0 := by
    rw [atCoeff_C_mul]
    have e : (((RatFunc.X:RatFunc F)-1)^l) =
        algebraMap (Polynomial F) (RatFunc F) ((Polynomial.X-1)^l) := by
      rw [map_pow,map_sub,RatFunc.algebraMap_X,map_one]
    rw [e,PhysicalMoments.atCoeff_polynomial]
    simp [Polynomial.taylor_apply,Polynomial.pow_comp,Polynomial.sub_comp,
      Polynomial.X_comp,Polynomial.one_comp,Polynomial.coeff_X_pow,eq_comm]
  simp_rw [term]
  simp [hb]

theorem tail (m w h b : ℕ) (hb : b<h+2) (p : F) (i : Fin (w+1)) (d : ℕ)
    (hd : m+2*w+h+(h+2) ≤ d) : one m w h b p i d=0 := by
  have z : full m w h p i d = 0 := by
    rw [full,MagogRationalRows.row_moment]
    exact MagogFiniteCT.zero_column m w h _ _ i d hd
  rw [full_expansion m w h b] at z
  by_cases hi : i.val<w
  · rw [if_pos hi] at z
    exact (RatFunc.C : F →+* RatFunc F).injective (z.trans (map_zero _).symm)
  · rw [if_neg hi] at z
    simpa only [coeff_expansion _ _ hb,map_zero] using congrArg (atCoeff (1:F) (b:ℤ)) z

private theorem full_minor (m w h b : ℕ) (hb : b<h+2) (p : F) (e : Fin (w+1) → ℕ) :
    atCoeff (1:F) (b:ℤ) (Matrix.of (fun i j => full m w h p i (e j))).det =
      (Matrix.of (fun i j => one m w h b p i (e j))).det := by
  let M := Matrix.of (fun i j => one m w h b p i (e j))
  let v := fun j => full m w h p (Fin.last w) (e j)
  have hM : (Matrix.of (fun i j => full m w h p i (e j))) =
      (M.map RatFunc.C).updateRow (Fin.last w) v := by
    ext i j
    by_cases hi : i=Fin.last w
    · subst i; simp [v]
    · have hs : i.val<w := by have ne : i.val≠w := fun h => hi (Fin.ext h);omega
      simp [full_expansion m w h b,Matrix.updateRow_apply,hi,hs,M]
  rw [hM,extract_last]
  apply congrArg Matrix.det
  ext i j
  by_cases hi : i=Fin.last w
  · subst i; simp [v,M,full_expansion m w h b,coeff_expansion _ _ hb]
  · simp [Matrix.updateRow_apply,hi,M]

/-- The coefficient in Q−1, with P retained as an arbitrary scalar, of the
physical generating polynomial is the finite minor sum of the b-th floor rows. -/
theorem eval_Q [CharZero F] (m w h b : ℕ) (hw : 0<w) (hb : b<h+2) (p : F) :
    atCoeff (1:F) (b:ℤ) (MagogFiniteCT.eval (RatFunc.C p) RatFunc.X (GogMagog.series .magog m w h)) =
      EndpointCollapse.minors (w+1) (m+2*w+h+(h+2)) (one m w h b p) := by
  letI : CharZero (RatFunc F) := (RingHom.charZero_iff (RatFunc.C : F →+* RatFunc F).injective).1 inferInstance
  have e := MagogFiniteCT.series m w h hw (RatFunc.C p) (RatFunc.X:RatFunc F)
  rw [MagogFiniteCT.integrand,Andreief.ct_endpointSum] at e
  have nz : ((w+1).factorial : RatFunc F)≠0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have eq := mul_left_cancel₀ nz e
  rw [←eq,EndpointCollapse.minors,map_sum,EndpointCollapse.minors]
  apply sum_congr rfl
  intro v _
  exact full_minor m w h b hb p (fun i => (v.val i).val)

end
end GogMagog.MagogQCount
