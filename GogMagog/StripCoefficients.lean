import GogMagog.MagogWallWalk
import GogMagog.PolynomialStatement

/-! The single-path entries of the physical Magog LGV matrix. -/
namespace GogMagog.StripCoefficients
open MagogWallWalk StripLGV
variable {R : Type*} [CommRing R]

/-- Split a half-line walk according to its first step. -/
theorem walk_first (p : R) (H L d : ℕ) :
    walk p H (L+1) d =
      (if H=0 then 0 else walk p (H-1) L d) +
      (if H=0 then p else 1) * walk p (H+1) L d := by
  induction L generalizing d with
  | zero =>
    cases d with
    | zero =>
      simp only [walk]
      split_ifs <;> first | contradiction | omega | ring
    | succ d =>
      simp only [walk]
      split_ifs <;> first | contradiction | omega | ring
  | succ L ih =>
    cases d with
    | zero =>
      rw [walk, ih 1]
      by_cases h : H=0 <;> simp [h,walk]
      ring
    | succ d =>
      rw [walk, ih (d+2), ih d]
      by_cases h : H=0 <;> simp [h,walk] <;> ring

theorem walk_below (p : R) (H L d : ℕ) (low : L+d<H) :
    walk p H L d = 0 := by
  induction L generalizing d with
  | zero => simp [walk,show d≠H by omega]
  | succ L ih =>
    cases d with
    | zero => rw [walk,ih 1 (by omega),mul_zero]
    | succ d => rw [walk,ih (d+2) (by omega),ih d (by omega),add_zero]

private theorem one_step (W : EdgeWeight R) (t l x b : ℕ) :
    one W t (l+1) x b =
      W t x false * one W (t+1) l x b +
      W t x true * one W (t+1) l (x+1) b := by
  simp [one,Fintype.sum_bool,add_comm]

private theorem beyond (W : EdgeWeight R) (t l x b : ℕ) (far : x+l<b) :
    one W t l x b = 0 := by
  induction l generalizing t x with
  | zero => simp [one,show x≠b by omega]
  | succ l ih =>
    rw [one_step,ih (t+1) x (by omega),ih (t+1) (x+1) (by omega)]
    simp

private theorem forced (m k N : ℕ) (p q : R) (t l x b : ℕ) (past : N≤x) :
    one (stripWeight m k N p q) t l x b = if x+l=b then 1 else 0 := by
  induction l generalizing t x with
  | zero => simp [one]
  | succ l ih =>
    rw [one_step,ih (t+1) (x+1) (by omega)]
    simp [stripWeight,past,show x+1+l=x+(l+1) by omega]

private theorem north_weight (m k n t x H : ℕ) (p q : R)
    (inStrip : x≤n) (floorBound : x+1≤t) (height : H+t=2*x+m+k) :
    stripWeight m k (n+1) p q t x false = if H=0 then 0 else 1 := by
  simp only [stripWeight,show ¬ n+1≤x by omega,if_false,Bool.false_eq_true]
  split_ifs <;> first | rfl | omega

private theorem east_weight (m k n t x H : ℕ) (p q : R)
    (inStrip : x≤n) (floorBound : x+1≤t) (height : H+t=2*x+m+k) :
    stripWeight m k (n+1) p q t x true =
      (if H=0 then p else 1) * (if t=x+1 then q else 1) := by
  simp only [stripWeight,show ¬ n+1≤x by omega,if_false,if_true]
  split_ifs <;> first | rfl | omega

/-- Above the floor, the physical one-path sum (including the last east edge
and its forced continuation) is the wall walk. Here the last physical edge
departs from column n and e is the length of the forced continuation. -/
theorem upper_walk (m k n : ℕ) (p q : R) (L t x H d e : ℕ)
    (inside : x≤n) (above : x+2≤t) (height : H+t=2*x+m+k)
    (finish : d+t+L=2*n+m+k) :
    one (stripWeight m k (n+1) p q) t (L+1+e) x (n+1+e) = walk p H L d := by
  induction L generalizing t x H with
  | zero =>
    rw [show 0+1+e=e+1 by omega,one_step,
        beyond _ _ e x _ (by omega),mul_zero,zero_add,
        east_weight m k n t x H p q inside (by omega) height,
        if_neg (show t≠x+1 by omega),mul_one]
    by_cases last : x=n
    · subst x
      rw [forced _ _ _ _ _ _ _ _ _ le_rfl,if_pos rfl,mul_one,walk,
        if_pos (show d=H by omega)]
      rw [show d=H by omega]
    · rw [beyond _ _ _ _ _ (by omega),mul_zero,walk,if_neg (show d≠H by omega)]
  | succ L ih =>
    rw [show L+1+1+e=(L+1+e)+1 by omega,one_step,
        east_weight m k n t x H p q inside (by omega) height,
        if_neg (show t≠x+1 by omega),mul_one,
        north_weight m k n t x H p q inside (by omega) height,walk_first]
    have east :
        one (stripWeight m k (n+1) p q) (t+1) (L+1+e) (x+1) (n+1+e) =
          walk p (H+1) L d := by
      by_cases last : x=n
      · subst x
        rw [forced _ _ _ _ _ _ _ _ _ le_rfl,if_neg (by omega),walk_below _ _ _ _ (by omega)]
      · exact ih (t+1) (x+1) (H+1) (by omega) (by omega) (by omega) (by omega)
    rw [east]
    by_cases hz : H=0
    · simp [hz]
    · simp only [if_neg hz,one_mul,ih (t+1) x (H-1) inside (by omega) (by omega) (by omega)]

private theorem floor_below (p q : R) (L H d : ℕ) (low : L+d<H+1) :
    floorPrefix p q L H d = 0 := by
  induction L generalizing H with
  | zero => rfl
  | succ L ih =>
    rw [floorPrefix,walk_below _ _ _ _ (by omega),ih (H+1) (by omega)]
    simp

/-- Starting on the floor, when the endpoint forces a north step, the initial
run is precisely the run marked by q in the floor-prefix recurrence. -/
theorem lower_walk (m k n : ℕ) (p q : R) (L t x H d e : ℕ)
    (inside : x≤n) (floorStart : t=x+1) (positive : 0<H)
    (height : H+t=2*x+m+k) (finish : d+t+L=2*n+m+k) (hasNorth : n-x<L) :
    one (stripWeight m k (n+1) p q) t (L+1+e) x (n+1+e) =
      floorPrefix p q L (H-1) d := by
  induction L generalizing t x H with
  | zero => omega
  | succ L ih =>
    rw [show L+1+1+e=(L+1+e)+1 by omega,one_step,
        east_weight m k n t x H p q inside (by omega) height,
        if_neg (show H≠0 by omega),if_pos floorStart,one_mul,
        north_weight m k n t x H p q inside (by omega) height,
        if_neg (show H≠0 by omega),one_mul,
        upper_walk m k n p q L (t+1) x (H-1) d e inside
          (by omega) (by omega) (by omega),
        floorPrefix,show H-1+1=H by omega]
    by_cases last : x=n
    · subst x
      rw [forced _ _ _ _ _ _ _ _ _ le_rfl,if_neg (by omega),floor_below _ _ _ _ _ (by omega)]
    · rw [ih (t+1) (x+1) (H+1) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega),Nat.add_sub_cancel]

/-- At the extreme floor endpoint every physical edge is east. The last
physical horizontal edge also receives the floor weight. -/
theorem floor_horizontal (m k : ℕ) (p q : R) (a x H e : ℕ)
    (positive : 0<H) (height : H+(x+1)=2*x+m+k) :
    one (stripWeight m k (x+a+1) p q) (x+1) (a+1+e) x (x+a+1+e) = q^(a+1) := by
  induction a generalizing x H with
  | zero =>
    simp only [Nat.add_zero]
    rw [show 0+1+e=e+1 by omega,one_step,beyond _ _ _ _ _ (by omega),
        east_weight m k x (x+1) x H p q le_rfl le_rfl height,
        if_neg (show H≠0 by omega),if_pos rfl,forced _ _ _ _ _ _ _ _ _ le_rfl,if_pos rfl]
    simp
  | succ a ih =>
    rw [show a+1+1+e=(a+1+e)+1 by omega,one_step,beyond _ _ _ _ _ (by omega),
        east_weight m k (x+(a+1)) (x+1) x H p q (by omega) le_rfl height,
        if_neg (show H≠0 by omega),if_pos rfl,show x+(a+1)=(x+1)+a by omega,
        ih (x+1) (H+1) (by omega) (by omega)]
    simp [pow_succ,mul_comm]

/-- Coefficient formula for every physical column, including the extreme
endpoint of the floor row. The start x-coordinate i is zero-based. -/
noncomputable def entry (m w h : ℕ) (p q : R) (i d : ℕ) : R :=
  let L := m+2*(w+h)-d
  if i<w then coeffZ (kernel p L d) ((w+h-i : ℕ) : ℤ)
  else if d=m+2*w+h then q^(h+1)
  else coeffZ (kernel p L d * geo (q-1)) (h:ℤ)

/-- Bridge from the actual single-path enumerator to formal series,
with arbitrary ceiling and floor weights. -/
theorem physical_entry (m w h : ℕ) (p q : R) (hw : 0<w) (i : Fin (w+1)) (d : ℕ)
    (hd : d≤m+2*w+h) :
    one (stripWeight m (w+1) (w+h+1) p q) (w+1) (LayerInverse.horizon m w h)
      i.val (w+h+1+d) = entry m w h p q i.val d := by
  let L := m+2*(w+h)-d
  have span : LayerInverse.horizon m w h = L+1+d := by
    unfold LayerInverse.horizon PathLayers.lastRank L
    omega
  have finish : d+(w+1)+L=2*(w+h)+m+(w+1) := by dsimp [L]; omega
  have height : (m+2*i.val)+(w+1)=2*i.val+m+(w+1) := by omega
  rw [span]
  unfold entry
  change _ = if i.val<w then coeffZ (kernel p L d) _ else
    if d=m+2*w+h then q^(h+1) else coeffZ (kernel p L d * geo (q-1)) _
  by_cases upper : i.val<w
  · rw [if_pos upper,upper_walk m (w+1) (w+h) p q L (w+1) i.val (m+2*i.val) d d
      (by omega) (by omega) height finish]
    apply walk_closed
    omega
  · have bot : i.val=w := by omega
    rw [if_neg upper,bot]
    by_cases edge : d=m+2*w+h
    · rw [if_pos edge, show L=h by omega]
      exact floor_horizontal m (w+1) p q h w (m+2*w) d (by omega) (by omega)
    · rw [if_neg edge,lower_walk m (w+1) (w+h) p q L (w+1) w (m+2*w) d d
        (by omega) rfl (by omega) (by omega) finish (by omega)]
      apply floorPrefix_closed <;> omega

/-- The two-statistic count of physical Magog trapezoids as a finite sum of
minors whose entries are explicit univariate power-series coefficients. -/
theorem magog_count_eq_coefficient_minors (m w h : ℕ) (hw : 0<w) (p q : R) :
    (∑ s : Fin (w+h+2), ∑ t : Fin (h+2),
      (GogMagog.count .magog m w h s.val t.val : R) * (p^s.val*q^t.val)) =
    ∑ a : FreeEndpoints.Labels m w h,
      (Matrix.of (fun i j : Fin (w+1) => entry m w h p q i.val (a.val j).val)).det := by
  rw [FreeEndpoints.free_endpoint_determinant]
  apply Finset.sum_congr rfl
  intro a _
  congr 1
  ext i j
  exact physical_entry m w h p q hw i _ (by have := (a.val j).isLt; omega)

end GogMagog.StripCoefficients
