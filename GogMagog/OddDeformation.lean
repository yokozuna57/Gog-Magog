import GogMagog.OddMarkedLift

/-! Deform a last physical vertex to 1 in a formal parameter. All
nondegeneracy conditions of the even formulas hold before taking its limit. -/
namespace GogMagog.OddSpecialization
open Finset Schur IOTZProof Reflection EvenDeterminants ConcreteKernels
noncomputable section
variable {K : Type*} [Field K] [CharZero K]

instance laurentCharZero : CharZero (LaurentSeries K) :=
  charZero_of_injective_ringHom (scalar (K:=K)).injective

structure Regular (n : ℕ) (z : ℕ → K) (p : K) : Prop where
  nz : ∀ i<n, v (z i)≠0
  xz : ∀ i<n, spectral (z i)≠0
  dv : ∀ i<n, ∀ j<n, i≠j → v (z i)≠v (z j)
  cr : ∀ i<n, ∀ j<n, i≠j → ConcreteKernels.C (z i) (z j)≠0
  dj : ∀ i<n, ∀ j<n, i≠j → J (v (z i))≠J (v (z j))
  vr : ∀ i<n, ∀ j<n, i≠j → V (v (z i)) (v (z j))≠0
  hm : ∀ i<n, 1-p*(1-z i)≠0
  hp : ∀ i<n, 1-p*z i≠0
  p1 : 1-p≠0

def extra : LaurentSeries K := 1+embed (PowerSeries.X : PowerSeries K)

omit [CharZero K] in
theorem extra_spec : Specializes (extra : LaurentSeries K) 1 := by
  simpa [extra] using (Specializes.one (K:=K)).add
    (show Specializes (embed (PowerSeries.X : PowerSeries K)) (0:K) from ⟨_,rfl,PowerSeries.constantCoeff_X⟩)

omit [CharZero K] in
private theorem extra_v_nonzero : v (extra : LaurentSeries K) ≠ 0 := by
  refine mul_ne_zero (extra_spec.nonzero one_ne_zero) ?_
  change 1-(1+embed (PowerSeries.X : PowerSeries K)) ≠ 0
  rw [sub_add_cancel_left,neg_ne_zero]
  exact (IsFractionRing.injective (PowerSeries K) (LaurentSeries K)).ne (PowerSeries.X_ne_zero (R:=K)) |>.trans_eq (map_zero embed)

private theorem extra_spectral_nonzero : spectral (extra : LaurentSeries K) ≠ 0 := by
  let x := (extra : LaurentSeries K)
  have v0 : Specializes (v x) (0:K) := by simpa [v,bar] using (extra_spec (K:=K)).v
  have s1 : 2*x-1≠0 := ((Specializes.nat 2 |>.mul (extra_spec (K:=K))).sub Specializes.one).nonzero (by norm_num)
  have s2 : v x + 2≠0 := (v0.add (Specializes.nat 2)).nonzero (by norm_num)
  have eq : spectral x * (2*v x) = (2*x-1)*(v x+2) := by unfold spectral; field_simp [extra_v_nonzero (K:=K),show v x≠0 from extra_v_nonzero];ring
  intro h; change spectral x=0 at h; rw [h,zero_mul] at eq; exact mul_ne_zero s1 s2 eq.symm

def deform (n : ℕ) (z : ℕ → K) (i : ℕ) : LaurentSeries K := if i=n then extra else scalar (z i)
def limit (n : ℕ) (z : ℕ → K) (i : ℕ) : K := if i=n then 1 else z i

omit [CharZero K] in
theorem deform_spec (n : ℕ) (z : ℕ → K) (i : ℕ) : Specializes (deform n z i) (limit n z i) := by
  unfold deform limit
  split_ifs; exact extra_spec; exact Specializes.scalar _

private theorem append_pairs {n : ℕ} (P : ℕ → ℕ → Prop)
    (old : ∀ i<n, ∀ j<n, i≠j → P i j) (right : ∀ i<n, P i n)
    (left : ∀ i<n, P n i) : ∀ i<n+1, ∀ j<n+1, i≠j → P i j := by
  intro i hi j hj ne
  by_cases ei : i=n
  · subst i; exact left j (by omega)
  by_cases ej : j=n
  · subst j; exact right i (by omega)
  exact old i (by omega) j (by omega) ne

abbrev Csymm (a b : K) : ConcreteKernels.C a b=ConcreteKernels.C b a := by unfold ConcreteKernels.C E S;ring

omit [CharZero K] in
theorem limit_regular {n : ℕ} {z : ℕ → K} {p : K} (R : Regular n z p) :
    let x:=limit n z
    (∀ i<n+1, ∀ j<n+1, i≠j → x i≠x j) ∧
    (∀ i<n+1, ∀ j<n+1, i≠j → ConcreteKernels.C (x i) (x j)≠0) ∧
    (∀ i<n+1, 1-p*(1-x i)≠0) ∧ (∀ i<n+1, 1-p*x i≠0) ∧
    (∀ i<n+1, ∀ j<n+1, i≠j → v (x i)≠v (x j)) ∧
    (∀ i<n+1, ∀ j<n+1, i≠j → V (v (x i)) (v (x j))≠0) := by
  intro x
  have xi (i : ℕ) (h : i<n) : x i=z i := if_neg h.ne
  have xl : x n=1 := if_pos rfl
  have x1 (i : ℕ) (h : i<n) : x i≠1 := by intro e; exact R.nz i h (by rw [←xi i h,e];simp [v,bar])
  have C1 (i : ℕ) (h : i<n) : ConcreteKernels.C (x i) (x n)≠0 := by rw [xl];simpa [ConcreteKernels.C,E,S] using sub_ne_zero.mpr (x1 i h).symm
  have vz (i : ℕ) (h : i<n) : v (x i)≠0 := xi i h ▸ R.nz i h
  have last : v (x n)=0 := by simp [xl,v,bar]
  refine ⟨append_pairs _ (fun i hi j hj ne => ?_) (fun i h => xl ▸ x1 i h) (fun i h => xl ▸ (x1 i h).symm),
    append_pairs _ (fun i hi j hj ne => ?_) C1 (fun i h => (Csymm (x n) (x i)).symm ▸ C1 i h),
    ?_,?_,append_pairs _ (fun i hi j hj ne => ?_) (fun i h => last ▸ vz i h) (fun i h => last ▸ (vz i h).symm),
    append_pairs _ (fun i hi j hj ne => ?_) (fun i h => ?_) (fun i h => ?_)⟩
  · rw [xi _ hi,xi _ hj]; exact fun e => R.dv i hi j hj ne (congrArg v e)
  · rw [xi _ hi,xi _ hj]; exact R.cr i hi j hj ne
  · intro i h; by_cases e : i=n
    · subst i; simp [xl]
    · rw [xi _ (by omega)]; exact R.hm _ (by omega)
  · intro i h; by_cases e : i=n
    · subst i; simpa [xl] using R.p1
    · rw [xi _ (by omega)]; exact R.hp _ (by omega)
  · rw [xi _ hi,xi _ hj]; exact R.dv i hi j hj ne
  · rw [xi _ hi,xi _ hj]; exact R.vr i hi j hj ne
  · simpa [last,V] using vz i h
  · simpa [last,V] using vz i h

theorem deform_regular {n : ℕ} {z : ℕ → K} {p : K} (R : Regular n z p) :
    Regular (n+1) (deform n z) (scalar p) := by
  let x:=deform n z
  let u:=limit n z
  have old (i : ℕ) (hi : i<n) : x i=scalar (z i) := if_neg hi.ne
  have last : x n=extra := if_pos rfl
  have sp (i : ℕ) : Specializes (x i) (u i) := deform_spec n z i
  have qs := Specializes.scalar p
  obtain ⟨_,cs,hm,hp,ds,vs⟩ := limit_regular R
  have mv (c : K) : v (scalar c)=scalar (v c) := by simp [v,bar]
  have mj (c : K) : J (scalar c)=scalar (J c) := by simp [J]
  have mx (c : K) : spectral (scalar c)=scalar (spectral c) := by simp only [spectral,map_add,map_sub,map_div₀,map_ofNat,map_one,map_mul,mv]
  have nz (i : ℕ) (hi : i<n+1) : v (x i)≠0 := by
    by_cases e : i=n
    · subst i; rw [last];exact extra_v_nonzero
    · rw [old _ (by omega),mv,map_ne_zero]; exact R.nz _ (by omega)
  have diff (i : ℕ) (hi : i<n) : J (v (x i))≠J (v (x n)) := by
    intro eq
    have hv := nz n (by omega)
    have h := (eq_div_iff (pow_ne_zero 2 hv)).mp eq
    have sv : Specializes (v (x n)) (0:K) := by simpa [last,v,bar,limit,u] using (sp n).v
    have reg : Specializes (J (v (x i))) (J (v (u i))) :=
      ((Specializes.one.sub (sp i).v).pow 3).div ((sp i).v.pow 2) (by simp [u,limit,hi.ne,R.nz i hi])
    have neq := (reg.mul (sv.pow 2)).unique (h.symm ▸ ((Specializes.one.sub sv).pow 3))
    norm_num at neq
  refine ⟨nz,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro i hi; by_cases e : i=n
    · subst i; change spectral (x n)≠0; rw [last];exact extra_spectral_nonzero
    · change spectral (x i)≠0; rw [old _ (by omega),mx,map_ne_zero]; exact R.xz _ (by omega)
  · intro i hi j hj ne; exact sub_ne_zero.mp (((sp i).v.sub (sp j).v).nonzero (sub_ne_zero.mpr (ds i hi j hj ne)))
  · intro i hi j hj ne; exact ((sp i).C (sp j)).nonzero (cs i hi j hj ne)
  · apply append_pairs (fun i j => J (v (x i))≠J (v (x j))) _ diff (fun i hi => (diff i hi).symm); intro i hi j hj ne
    change J (v (x i)) ≠ J (v (x j))
    rw [old i hi,old j hj,mv,mv,mj,mj]; exact scalar.injective.ne (R.dj i hi j hj ne)
  · intro i hi j hj ne; exact ((sp i).v.V (sp j).v).nonzero (vs i hi j hj ne)
  · intro i hi; exact (Specializes.one.sub (qs.mul (Specializes.one.sub (sp i)))).nonzero (hm i hi)
  · intro i hi; exact (Specializes.one.sub (qs.mul (sp i))).nonzero (hp i hi)
  · exact (Specializes.one.sub qs).nonzero R.p1

end
end GogMagog.OddSpecialization
