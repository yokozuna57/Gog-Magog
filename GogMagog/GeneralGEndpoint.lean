import GogMagog.OrbitRows

/-! The endpoint determinant with x=1/(1−y), where two rows diverge
before the common power is cancelled. -/
namespace GogMagog.GeneralGEndpoint
open Matrix Polynomial OrbitRows
noncomputable section
variable {K : Type*} [Field K] {k : ℕ}

private def rowA {R : Type*} [CommRing R] (k d : ℕ) (e : R) :=
  (-1:R)^d*(1-e)^(k-d)-(1-e)^k*(-e)^d
private def rowB {R : Type*} [CommRing R] (k d : ℕ) (e : R) :=
  e^(k-d)*(1-e)^d-e^k*(-e)^d
private def cyc {R : Type*} [CommRing R] (e : R) := 1-e+e^2

/-- The polynomial numerator after one scaled row addition. The spectator
rows are unchanged, and both row positions can be chosen arbitrarily. -/
def numerator (a b : Fin k) (z : Fin k → K) : K[X] :=
  (of fun i j : Fin k => if i=a then rowA k (j.val+1) X else
    if i=b then rowB k (j.val+1) X else C (g (z i) j.val)).det

private theorem cancelPow (s : K) (hs : s≠0) (k d : ℕ) (h : d≤k) (q : K) :
    s^k*(q/s)^d=s^(k-d)*q^d := by
  rw [div_pow,show s^k=s^(k-d)*s^d by rw [←pow_add]; congr 1; omega]
  field_simp; ring

theorem determinant_chart (a b : Fin k) (ab : a≠b) (z : Fin k → K) (e : K)
    (he : e≠0) (hs : 1-e≠0) (hx : z a=1/e) (hy : z b=1-e) :
    (1-e)^k * (cyc e)^2 * e^(k-2) * (of fun i j : Fin k => g (z i) j.val).det =
      (numerator a b z).eval e := by
  let x := z a
  let y := z b
  let s := 1-e
  let A : Matrix (Fin k) (Fin k) K := of fun i j => g (z i) j.val
  have hk : 2≤k := by
    by_contra! h
    have av:=a.isLt; have bv:=b.isLt
    exact ab (Fin.ext (by omega))
  have hx1 : 1-x≠0 := by
    rw [show x=1/e from hx]
    intro h
    apply hs
    have h' : 1=1/e := sub_eq_zero.mp h
    have h'' := (eq_div_iff he).mp h'
    apply sub_eq_zero.mpr
    simpa only [one_mul] using h''.symm
  have hy1 : 1-y=e := by rw [show y=1-e from hy]; ring
  have posx : pos x=(-1:K)/s := by
    apply (div_eq_div_iff hx1 hs).mpr
    dsimp [x,s]; rw [hx]; field_simp [he]
  have negy : OrbitRows.neg y= -e := by dsimp [y,OrbitRows.neg]; rw [hy]; ring
  have posy : pos y=s/e := by rw [pos,hy1,show y=s from hy]
  have cross : OrbitRows.neg x=pos y := by rw [posy]; dsimp [OrbitRows.neg,x,s]; rw [hx]; field_simp [he]
  have wy : weight y=cyc e := by dsimp [weight,cyc,y]; rw [hy]; ring
  have wx : weight x=cyc e/e^2 := by dsimp [weight,cyc,x]; rw [hx]; field_simp [he]; ring
  let A₁ := A.updateRow a (s^k • ((weight x) • A a + (weight y) • A b))
  let A₂ := A₁.updateRow b ((e^k * weight y) • A₁ b)
  have head (j : Fin k) : A₁ a j = rowA k (j.val+1) e := by
    have xg := weighted_g x hx1 j.val
    have yg := weighted_g y (hy1 ▸ he) j.val
    simp only [A₁,updateRow_self,Pi.smul_apply,Pi.add_apply,smul_eq_mul]
    change s^k*(weight x*g x _ + weight y*g y _)=_
    rw [xg,yg,cross,sub_add_sub_cancel,posx,negy, mul_sub,cancelPow s hs _ _ j.isLt]
    unfold rowA; dsimp only [s]; ac_rfl
  have second (j : Fin k) : A₂ b j = rowB k (j.val+1) e := by
    simp only [A₂,updateRow_self,Pi.smul_apply,smul_eq_mul,A₁,updateRow_ne ab.symm]
    change e^k*weight y*g y _=_
    rw [mul_assoc,weighted_g y (hy1 ▸ he),posy,negy,mul_sub,cancelPow e he _ _ j.isLt]
    rfl
  have poly : (evalRingHom e).mapMatrix (of (fun i j : Fin k =>
      if i=a then rowA k (j.val+1) X else if i=b then rowB k (j.val+1) X else C (g (z i) j.val))) = A₂ := by
    ext i j
    by_cases ha : i=a
    · subst i; simp [A₂,updateRow_ne ab,head,rowA,ab]
    by_cases hb : i=b
    · subst i; simp [ha,second,rowB]
    · simp [A₂,A₁,A,ha,hb]
  have det1 : A₁.det=s^k*(weight x)*A.det := by
    simp only [A₁, det_updateRow_smul,det_updateRow_add,updateRow_eq_self,det_updateRow_eq_zero (M:=A) ab.symm]
    ring
  have fact : e^k = e^(k-2)*e^2 := by rw [←pow_add]; congr 1; omega
  change _ = (evalRingHom e) _
  rw [numerator,RingHom.map_det,poly]
  simp only [A₂,det_updateRow_smul,updateRow_eq_self,det1,wx,wy,fact]
  change _ * A.det = _
  dsimp only [s]; field_simp [he]; ring

end
end GogMagog.GeneralGEndpoint
