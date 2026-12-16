import GogMagog.GeneralGEndpoint

/-! The two remaining endpoint charts for the actual terminal determinant. -/
namespace GogMagog.GeneralGEndpoint
open Matrix OrbitRows Polynomial
open private cyc cancelPow from GogMagog.GeneralGEndpoint
noncomputable section
variable {K : Type*} [Field K] {k : ℕ}

private def big {R : Type*} [CommRing R] (alt : Bool) (e : R) (k d : ℕ) :=
  let s := 1-e
  if alt then s^k*(e^k*(-s)^d-e^(k-d)*(-1)^d) else
    e^k*((-1)^d*s^(k-d))-s^k*e^(k-d)*s^d

private def little {R : Type*} [CommRing R] (e : R) (k d : ℕ) :=
  (1-e)^(k-d)*e^d - (1-e)^k*(e-1)^d

def leftNumerator (alt : Bool) (a b : Fin k) (z : Fin k → K) : K[X] :=
  (of fun i j : Fin k => if i=a then big alt X k (j.val+1) else
    if i=b then little X k (j.val+1) else C (g (z i) j.val)).det

theorem left_chart (alt : Bool) (a b : Fin k) (ab : a≠b) (z : Fin k → K) (e : K)
    (he : e≠0) (hs : 1-e≠0) (hx : z a=if alt then 1-1/e else 1/e) (hy : z b=e) :
    (1-e)^(2*k) * (cyc e)^2 * e^(k-2) * (of fun i j : Fin k => g (z i) j.val).det =
      (leftNumerator alt a b z).eval e := by
  let s := 1-e
  let x := z a
  let A : Matrix (Fin k) (Fin k) K := of fun i j => g (z i) j.val
  have hk : 2≤k := by
    by_contra! h
    have av:=a.isLt; have bv:=b.isLt
    exact ab (Fin.ext (by omega))
  have hx1 : 1-x≠0 := by
    cases alt
    · change 1-z a≠0; simp only [hx, Bool.false_eq_true,if_false]
      intro h; apply hs; apply sub_eq_zero.mpr
      simpa using ((eq_div_iff he).mp (sub_eq_zero.mp h)).symm
    · dsimp [x]; simp [hx,he]
  have wx : weight x=cyc e/e^2 := by
    cases alt <;> simp only [weight,x,hx,cyc,Bool.false_eq_true,if_false,if_true] <;> field_simp [he] <;> ring
  let U := e^k*s^k*weight x
  let V := s^k*weight e
  have xb (j : Fin k) : U*g x j.val = big alt e k (j.val+1) := by
    rw [show U*g x j.val=e^k*s^k*(weight x*g x j.val) by dsimp [U]; ring,weighted_g x hx1]
    cases alt
    · have h : x=1/e := hx
      have xp : pos x=(-1:K)/s := by apply (div_eq_div_iff hx1 hs).mpr; rw [h]; field_simp [he]
      have xn : OrbitRows.neg x=s/e := by unfold OrbitRows.neg; rw [h]; dsimp [s]; field_simp
      rw [xp,xn,mul_sub]
      rw [show e^k*s^k*((-1:K)/s)^(j.val+1) = e^k*(s^k*((-1:K)/s)^(j.val+1)) by ring,
        cancelPow s hs k _ j.isLt]
      rw [show e^k*s^k*(s/e)^(j.val+1) = s^k*(e^k*(s/e)^(j.val+1)) by ring,cancelPow e he k _ j.isLt]
      simp only [big,Bool.false_eq_true,if_false]; dsimp [s]; ring
    · have h : x=1-1/e := hx
      have xp : pos x= -s := by
        unfold pos; rw [h]; simp only [sub_sub_cancel]; dsimp [s]; field_simp [he]
      have xn : OrbitRows.neg x=(-1:K)/e := by unfold OrbitRows.neg; rw [h]; ring
      rw [xp,xn,mul_sub, show e^k*s^k*((-1:K)/e)^(j.val+1) =
        s^k*(e^k*((-1:K)/e)^(j.val+1)) by ring,cancelPow e he k _ j.isLt]
      simp only [big,if_true]; dsimp [s]; ring
  have yb (j : Fin k) : V*g e j.val=little e k (j.val+1) := by
    dsimp only [V]; rw [mul_assoc,weighted_g e hs,mul_sub]
    change s^k*(e/s)^_ - _=_
    rw [cancelPow s hs k _ j.isLt];rfl
  let T := A.updateRow a (U • A a)
  let S := T.updateRow b (V • T b)
  have mat : (evalRingHom e).mapMatrix (of (fun i j : Fin k =>
      if i=a then big alt X k (j.val+1) else if i=b then little X k (j.val+1)
      else C (g (z i) j.val))) = S := by
    ext i j
    by_cases h : i=a
    · subst i
      simp only [RingHom.mapMatrix_apply,Matrix.map_apply,of_apply,if_pos rfl,S,T,
        updateRow_ne ab,updateRow_self,Pi.smul_apply,smul_eq_mul,A]
      change _ = U*g x j.val
      rw [xb]; cases alt <;> simp [big]
    by_cases h' : i=b
    · subst i; simp [S,T,ab.symm,A,hy,yb,little]
    · simp [S,T,h,h',A]
  change _=(evalRingHom e) _
  rw [leftNumerator,RingHom.map_det,mat]
  simp only [S,T,det_updateRow_smul,updateRow_eq_self,U,V,wx]
  have wy : weight e=cyc e := by unfold weight cyc;ring
  have fact : e^k=e^(k-2)*e^2 := by rw [←pow_add];congr 1;omega
  rw [wy,fact,show 2*k=k+k by omega,pow_add]
  dsimp only [s,A]; field_simp [he]; ring

end
end GogMagog.GeneralGEndpoint
