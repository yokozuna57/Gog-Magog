import GogMagog.MagogFloorJet

/-! Exchange of the two parameter Laurent extractions on finite sums of
products f(P) g(Q), over an arbitrary spectral coefficient field. -/
namespace GogMagog.MarkedOrder
open ParameterCoefficient
noncomputable section
variable {F : Type*} [Field F]
abbrev Two (F : Type*) [Field F] := RatFunc (RatFunc F)
def outer : RatFunc F →+* Two F := TowerReflection.lift RatFunc.C
def inner : RatFunc F →+* Two F := RatFunc.C

def coeff (a b : ℤ) : Two F →+ F := (atCoeff (1:F) b).comp (atCoeff (1:RatFunc F) a)

theorem coeff_product (a b : ℤ) (f g : RatFunc F) :
    coeff a b (outer f * inner g) = atCoeff (1:F) a f * atCoeff (1:F) b g := by
  change atCoeff (1:F) b (atCoeff (1:RatFunc F) a (outer f*RatFunc.C g)) = _
  have e := atCoeff_lift (RatFunc.C : F →+* RatFunc F) 1 a f
  rw [map_one] at e
  rw [mul_comm,MagogFloorJet.atCoeff_C_mul,show atCoeff (1:RatFunc F) a (outer f) = _ from e,
    mul_comm,MagogFloorJet.atCoeff_C_mul]

/-- Both nestings are evaluated from the same finite sum of separated terms. -/
inductive Separated : Two F → Two F → Prop
  | zero : Separated 0 0
  | add {x y u v : Two F} : Separated x y → Separated u v → Separated (x+u) (y+v)
  | product (f g : RatFunc F) : Separated (outer f*inner g) (outer g*inner f)

namespace Separated

theorem mul_term {x y : Two F} (h : Separated x y) (f g : RatFunc F) :
    Separated (x*(outer f*inner g)) (y*(outer g*inner f)) := by
  induction h with
  | zero => simpa using (Separated.zero (F:=F))
  | add _ _ ih1 ih2 => simpa only [add_mul] using ih1.add ih2
  | product u v =>
    convert Separated.product (u*f) (v*g) using 1 <;> simp only [map_mul] <;> ring

theorem mul {x y u v : Two F} (h : Separated x y) (k : Separated u v) :
    Separated (x*u) (y*v) := by
  induction k with
  | zero => simpa using (Separated.zero (F:=F))
  | add _ _ ih1 ih2 => simpa only [mul_add] using ih1.add ih2
  | product f g => exact h.mul_term f g

theorem pure_left (f : RatFunc F) : Separated (outer f) (inner f) := by
  simpa using Separated.product f 1

theorem pure_right (g : RatFunc F) : Separated (inner g) (outer g) := by
  simpa using Separated.product 1 g

theorem const (r : F) : Separated (RatFunc.C (RatFunc.C r)) (RatFunc.C (RatFunc.C r)) := by
  simpa only [outer,inner,TowerReflection.lift_C] using pure_left (RatFunc.C r)

theorem exchange {x y : Two F} (h : Separated x y) (a b : ℤ) : coeff a b x = coeff b a y := by
  induction h with
  | zero => simp
  | add _ _ h1 h2 => simp only [map_add,h1,h2]
  | product => rw [coeff_product,coeff_product,mul_comm]
end Separated

theorem determinant {n : ℕ} (A B : Matrix (Fin n) (Fin n) (Two F))
    (h : ∀ i j, Separated (A i j) (B i j)) : Separated A.det B.det := by
  have prod {ι : Type} [DecidableEq ι] (s : Finset ι) (f g : ι → Two F)
      (hs : ∀ j∈s, Separated (f j) (g j)) : Separated (∏ j∈s, f j) (∏ j∈s, g j) := by
    induction s using Finset.induction_on with
    | empty => simpa using Separated.const (1:F)
    | insert j t hj ih =>
      rw [Finset.prod_insert hj,Finset.prod_insert hj]
      exact (hs j (by simp)).mul (ih (fun a ha => hs a (by simp [ha])))
  have sum {ι : Type} [DecidableEq ι] (s : Finset ι) (f g : ι → Two F)
      (hs : ∀ j∈s, Separated (f j) (g j)) : Separated (∑ j∈s, f j) (∑ j∈s, g j) := by
    induction s using Finset.induction_on with
    | empty => simpa using (Separated.zero (F:=F))
    | insert j t hj ih =>
      rw [Finset.sum_insert hj,Finset.sum_insert hj]
      exact (hs j (by simp)).add (ih (fun a ha => hs a (by simp [ha])))
  rw [Matrix.det_apply,Matrix.det_apply]
  apply sum Finset.univ
  intro σ _
  let c : ℤ := Equiv.Perm.sign σ
  have e : Separated (c:Two F) (c:Two F) := by simpa only [map_intCast] using Separated.const (c:F)
  simpa only [Units.smul_def, zsmul_eq_mul] using
    e.mul (prod Finset.univ (fun i => A (σ i) i) (fun i => B (σ i) i) (fun i _ => h _ _))

open MagogDeterminant MagogDensity
def base (F : Type*) [Field F] : F →+* Two F := RatFunc.C.comp RatFunc.C

private theorem matrix_sep {w : ℕ} (x : Fin (w+1) → F) (d : ℤ) (i j : Fin (w+1)) :
    let z := fun j => base F (x j)
    let P := outer (RatFunc.X : RatFunc F)
    let Q := inner (RatFunc.X : RatFunc F)
    Separated (magogMatrix z P Q d i j) (magogMatrix z Q P d i j) := by
  let t := fun b => branch (x j) b
  let u (b : Bool) := RatFunc.C (lambda (x j)^(w+1-i.val)*(t b)^(d-2*(i.val:ℤ))) *
    amp RatFunc.X (RatFunc.C (t b))
  let v (b : Bool) := if i.val<w then (1:RatFunc F) else
    RatFunc.C (t b)/(1-RatFunc.X+RatFunc.X*RatFunc.C (t b))
  have e := (Separated.product (u true) (v true)).add (Separated.product (u false) (v false))
  by_cases hi : i.val<w <;> convert e using 1 <;>
    simp only [magogMatrix,Matrix.of_apply,Fintype.sum_bool,u,v,t,amp,lambda,branch,
      outer,inner,base,RingHom.comp_apply,map_sub,map_mul,map_pow,map_zpow₀,map_div₀,
      map_inv₀,map_add,map_one,map_ofNat,TowerReflection.lift_C,TowerReflection.lift_X,
      hi,if_true,if_false,mul_one,one_mul]
  all_goals ac_rfl

private def scale {k : ℕ} {K : Type*} [Field K] (x : Fin k → K) (p : K) (h : ℕ) :=
  (∏ j, lambda (x j))^h * (delta x / pairE x) * ∏ j, (x j * amp p (x j) * (1-x j))⁻¹

private theorem scale_map {k : ℕ} {L : Type*} [Field L] (u : F →+* L)
    (x : Fin k → F) (p : F) (h : ℕ) :
    u (scale x p h) = scale (fun j => u (x j)) (u p) h := by
  simp only [scale,lambda,amp,delta,pairE,map_sub,map_one,map_mul,map_pow,map_ofNat,
    map_div₀,map_inv₀,map_prod]

theorem density_exchange {w : ℕ} (x : Fin (w+1) → F) (d : ℤ) (h : ℕ) (a b : ℤ) :
    let z := fun j => base F (x j)
    let P := outer (RatFunc.X : RatFunc F)
    let Q := inner (RatFunc.X : RatFunc F)
    coeff a b (density z P Q d h) = coeff b a (density z Q P d h) := by
  intro z P Q
  have sc := Separated.pure_left (scale (fun j => RatFunc.C (x j)) RatFunc.X h)
  rw [scale_map,scale_map] at sc
  have t : Separated (scale z P h) (scale z Q h) := by
    simpa only [outer,inner,TowerReflection.lift_C,base,RingHom.comp_apply] using sc
  have D := determinant (magogMatrix z P Q d) (magogMatrix z Q P d) (matrix_sep x d)
  have e := (t.mul D).exchange a b
  convert e using 2 <;> unfold density scale <;> ring

end
end GogMagog.MarkedOrder
