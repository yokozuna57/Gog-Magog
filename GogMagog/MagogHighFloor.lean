import GogMagog.MagogPhysicalRepresentation

/-! In unphysical floor degrees b>h+1 the individual endpoint columns
need not vanish, but their combined minor sum does. -/
namespace GogMagog.MagogHighFloor
open MagogWallWalk MagogRationalRows MagogRowComparison MagogQRows MagogQCount Finset
open private recombine from GogMagog.MagogQCount
open private branches_upper_zero from GogMagog.FloorBranches
open private endpoint_factor reflected_factor from GogMagog.MagogRowComparison
open private endpoint rep_endpoint rep_reflected from GogMagog.MagogRationalRows
noncomputable section
variable {K : Type*} [Field K]

private theorem upper (m w h b : ℕ) (i : Fin (w+1)) (d : ℕ) (hi : i.val<w)
    (p : K) (hd : m+2*w+h≤d) : MagogQCount.one m w h b p i d=0 := by
  have e := recombine m w h b p (0:K) i
  rw [if_pos hi] at e
  rw [one,←e,row_moment]
  exact branches_upper_zero m w h p 0 i.val d hi hd

/-- Only the forward branch survives in these degrees. Its exponent is
positive, so it is an ordinary binomial polynomial. -/
theorem last (m w h b d : ℕ) (p : K) (hb : h+1<b) :
    MagogQCount.one m w h b p (Fin.last w) d =
      coeffZ (endpointPower (R:=K) h b) (((m+2*w+h:ℕ):ℤ)+b-d) := by
  let x := (RatFunc.X : RatFunc K)
  have hx : x≠0 := RatFunc.X_ne_zero
  have hu : 1-x≠0 := by
    have hh : (1-Polynomial.X : Polynomial K) ≠ 0 := by
      intro e; have eq := congrArg (Polynomial.eval 0) e; simp at eq
    simpa only [map_sub,map_one,RatFunc.algebraMap_X] using RatFunc.algebraMap_ne_zero hh
  let D := m+2*w+h
  have ep := endpoint_factor x h D b hx hu
  have ref := reflected_factor (RatFunc.C p) x h D b hx
  have rh : MagogRationalRows.reflected p = MagogRowComparison.rho (RatFunc.C p) x := by
    simp only [MagogRationalRows.reflected, MagogRowComparison.rho,map_sub,map_one,div_eq_mul_inv]; rfl
  rw [←rh] at ref
  change x^(-((D:ℤ)+b))*endpoint h b = _ at ep
  change x^(-((h:ℤ)-b))*(G^(D+b+1)*MagogRationalRows.reflected p) = _ at ref
  unfold one MagogQRows.row
  simp only [Fin.val_last,lt_self_iff_false,if_false,show w+h-w=h by omega,
    show m+w+h+w=D by dsimp [D];omega]
  rw [←ep,←ref,add_mul,map_add,
    moment_shift _ _ (rep_endpoint _ _) _ _,
    moment_shift _ _ ((rep_G.pow _).mul (rep_reflected p)) _ _,
    coeffZ_neg _ ((h:ℤ)-b-d) (by omega),add_zero]

theorem zero_column (m w h b d : ℕ) (p : K) (hb : h+1<b) (i : Fin (w+1))
    (hd : m+2*w+h+(b+1)≤d) : MagogQCount.one m w h b p i d=0 := by
  by_cases hi : i.val<w
  · exact upper m w h b i d hi p (by omega)
  · have hi' : i=Fin.last w := Fin.ext (by change i.val=w;omega)
    rw [hi',last m w h b d p hb,coeffZ_neg _ _ (by omega)]

/-- The contributions from high end labels cancel as the alternating
binomial tail, in every field. -/
theorem minors_zero (m w h b : ℕ) (p : K) (hb : h+1<b) :
    EndpointCollapse.minors (w+1) (m+2*w+h+(b+1)) (MagogQCount.one m w h b p) = 0 := by
  let D := m+2*w+h
  let A := MagogQCount.one m w h b p
  have up (i : Fin w) (d : ℕ) (hd : D≤d) : A i.castSucc d=0 :=
    upper m w h b i.castSucc d i.isLt p hd
  have edge (s : ℕ) (hs : s≤b) : A (Fin.last w) (D+s) =
      coeffZ (endpointPower (R:=K) h b) ((b-s:ℕ):ℤ) := by
    rw [show A (Fin.last w) (D+s)=_ from last m w h b (D+s) p hb]
    congr 1
    dsimp [D];omega
  change EndpointCollapse.minors (w+1) (D+(b+1)) A=0
  rw [EndpointCollapse.collapse_binomial h b A up edge,Nat.choose_eq_zero_of_lt hb,Nat.cast_zero]
  unfold EndpointCollapse.minors
  apply sum_eq_zero
  intro v _
  apply Matrix.det_eq_zero_of_row_eq_zero (Fin.last w)
  intro j
  have bd := (v.val j).isLt
  let d := (v.val j).val
  change EndpointCollapse.merged D A 0 (Fin.last w) d = 0
  by_cases eq : d=D
  · simp [EndpointCollapse.merged,eq]
  · simp only [EndpointCollapse.merged,eq,and_false,if_false]
    rw [show A (Fin.last w) d=_ from last m w h b d p hb,endpointPower,if_neg (by omega : ¬ b≤h)]
    apply positive_binomial_above
    dsimp [d,D] at *
    omega

end
end GogMagog.MagogHighFloor
