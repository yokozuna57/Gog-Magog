import GogMagog.TowerReduction
import GogMagog.MagogDeterminant

/-! The common reflection-odd weight and the reflected Magog determinant. -/
namespace GogMagog.ConcreteWeight
open MagogDeterminant TowerReduction RationalTowerResidue
noncomputable section
variable {K : Type*} [Field K] {k : ℕ}

/-- The two choices in each spectral column occur with opposite signs. -/
def altDet (z : Fin k → K) (g : K → K) : K :=
  (Matrix.of (fun (a j : Fin k) =>
    g (z j)*(z j)^a.val - g (1-z j)*(1-z j)^a.val)).det

theorem altDet_expansion (z : Fin k → K) (g : K → K) :
    altDet z g = ∑ f : Fin k → Bool,
      let t := fun j => branch (z j) (f j)
      (∏ j, (sign (f j) : K)) * delta t * ∏ j, g (t j) := by
  let v := fun (j : Fin k) (b : Bool) (a : Fin k) =>
    ((sign b : K) * g (branch (z j) b)) * (branch (z j) b)^a.val
  have cols : altDet z g = (Matrix.of (fun i j => ∑ b, v j b i)).det := by
    apply congrArg Matrix.det
    ext a j
    simp [v, Fintype.sum_bool, branch, sign, sub_eq_add_neg, add_comm]
  rw [cols, det_column_branches]
  apply Finset.sum_congr rfl
  intro f _
  let t := fun j => branch (z j) (f j)
  change (Matrix.of (fun a j => (sign (f j) * g (t j)) * (Matrix.vandermonde t).transpose a j)).det
    = (∏ j, (sign (f j) : K)) * delta t * ∏ j, g (t j)
  rw [Matrix.det_mul_row, Matrix.det_transpose, Matrix.det_vandermonde, Finset.prod_mul_distrib]
  unfold delta
  ring

def flip (i : Fin k) (z : Fin k → K) (j : Fin k) := if i=j then 1-z j else z j

theorem altDet_flip (i : Fin k) (z : Fin k → K) (g : K → K) :
    altDet (flip i z) g = - altDet z g := by
  let s := fun j : Fin k => if i=j then (-1:K) else 1
  let M : Matrix (Fin k) (Fin k) K := Matrix.of (fun a j =>
    g (z j)*(z j)^a.val - g (1-z j)*(1-z j)^a.val)
  have e : altDet (flip i z) g = (Matrix.of (fun a j => s j * M a j)).det := by
    apply congrArg Matrix.det
    ext a j
    by_cases h : i=j
    · simp [M, flip, s, h, sub_sub_cancel, neg_sub]
    · simp [M, flip, s, h]
  rw [e, Matrix.det_mul_row]
  simp [s, M, altDet]

def v (t : K) := t*(1-t)
def boundary (Q v : K) := 1-Q+Q^2*v
def oneBody (P Q : K) (e : ℤ) (t : K) := t^e*(1-P*t)*(1-Q*t)

def common (z : Fin k → K) (P Q : K) (e : ℤ) (s : ℕ) : K :=
  (∏ j, lambda (z j))^s * altDet z (oneBody P Q e) / ∏ j, boundary Q (v (z j))

theorem v_flip (z : Fin k → K) (i j : Fin k) : v (flip i z j) = v (z j) := by
  by_cases h : i=j <;> simp [flip, v, h, mul_comm]

theorem common_flip (z : Fin k → K) (P Q : K) (e : ℤ) (s : ℕ) (i : Fin k) :
    common (flip i z) P Q e s = -common z P Q e s := by
  have hl (j) : lambda (flip i z j) = lambda (z j) := congrArg Inv.inv (v_flip z i j)
  simp only [common, altDet_flip, hl, v_flip, mul_neg, neg_div]

theorem common_map {L : Type*} [Field L] (u : K →+* L) (z : Fin k → K)
    (P Q : K) (e : ℤ) (s : ℕ) :
    u (common z P Q e s) = common (fun j => u (z j)) (u P) (u Q) e s := by
  simp only [common, lambda, altDet, oneBody, boundary, v, map_div₀, map_mul,
    map_prod, map_pow, map_inv₀, map_sub, map_one, map_add, map_zpow₀, RingHom.map_det]
  congr 2
  apply congrArg Matrix.det
  ext a j
  change u (_ - _) = _
  simp only [map_sub, map_one, map_pow, map_mul, map_zpow₀]
  rfl

def z (k : ℕ) (j : Fin k) : Marked k := RatFunc.C (RatFunc.C (variableAt ℚ k j))
def P (k : ℕ) : Marked k := RatFunc.X
def Q (k : ℕ) : Marked k := RatFunc.C RatFunc.X

theorem reflect_z (i j : Fin k) : generator k i (z k j) = flip i (z k) j := by
  simp only [generator, z, TowerReflection.lift_C, TowerReflection.reflect_variable, flip]
  split <;> simp_all

theorem reflect_P (i : Fin k) : generator k i (P k) = P k := TowerReflection.lift_X _
theorem reflect_Q (i : Fin k) : generator k i (Q k) = Q k := by
  simp only [generator, Q, TowerReflection.lift_C, TowerReflection.lift_X]

/-- In the trapezoid parameters, k=w+1, ℓ=m+k, n=k+h. -/
def weight (m w h : ℕ) : Marked (w+1) :=
  common (z (w+1)) (P _) (Q _) (2-((m+w+1:ℕ):ℤ)) (w+h)

theorem reflect_weight (m w h : ℕ) (i : Fin (w+1)) :
    generator (w+1) i (weight m w h) = -weight m w h := by
  simp only [weight, common_map, reflect_z, reflect_P, reflect_Q, common_flip]

end
end GogMagog.ConcreteWeight
