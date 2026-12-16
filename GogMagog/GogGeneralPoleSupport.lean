import GogMagog.GeneralRegularInitial
import GogMagog.GogTwoMovingPoles
import GogMagog.MagogFloorJet

/-! All mixed linear factors of the original marked Gog expression, pulled
outside both marking coefficients. The Pfaffian occurring in the remaining
numerator is replaced by its polynomial cofactor and one-variable factors. -/
namespace GogMagog.GogGeneralPoleSupport
open Finset ConcreteWeight ConcreteKernels TowerReduction RationalTowerResidue
  GogTwoMovingPoles GeneralCollision
open private variable_ne from GogMagog.MarkedRegularity
open private pairs from GogMagog.ConcreteKernels
noncomputable section
variable {F : Type*} [Field F]

def cross (a b : F) := Reflection.E a b*Reflection.D a b*Reflection.D b a

private theorem cross_map {L : Type*} [Field L] (φ : F →+* L) (a b : F) :
    φ (cross a b)=cross (φ a) (φ b) := by
  simp [cross,Reflection.E,Reflection.D]

private theorem cross_linear (y : F) (hy : y≠0) (h1 : 1-y≠0) :
    let x := (RatFunc.X : RatFunc F)
    let B (c : Curve) := x-RatFunc.C (c.point y)
    cross x (RatFunc.C y)=RatFunc.C ((-y)*(y-1)*y)*B .reciprocal*B .second*B .third := by
  intro x B
  have cy : RatFunc.C (K:=F) y ≠0 := (_root_.map_ne_zero _).mpr hy
  have co : 1-RatFunc.C y ≠ (0:RatFunc F) := by
    simpa only [map_sub,map_one] using (_root_.map_ne_zero (RatFunc.C : F →+* RatFunc F)).mpr h1
  simp only [cross,Reflection.E,Reflection.D,B,Curve.point,map_mul,map_neg,map_sub,map_one,map_inv₀]
  field_simp [cy,co];ring

/-- The scalar consisting of pairs of spectator variables and the
leading coefficients of all pairs containing the outer variable. -/
def spectator (n : ℕ) : Spectral n :=
  let y:=variableAt ℚ n
  GogFold.pair y cross * ∏ j,(-y j)*(y j-1)*y j

def root (n : ℕ) (j : Fin n) (c : Curve) : Spectral n := c.point (variableAt ℚ n j)

def mixedDen (n : ℕ) : Spectral (n+1) :=
  let f : RatFunc (Spectral n) := RatFunc.C (spectator n) * ∏ j : Fin n,
    (RatFunc.X-RatFunc.C (root n j .reciprocal)) *
    (RatFunc.X-RatFunc.C (root n j .second)) *
    (RatFunc.X-RatFunc.C (root n j .third))
  f

private theorem original_den (n : ℕ) :
    GogFold.pair (variableAt ℚ (n+1)) cross=mixedDen n := by
  let y:=variableAt ℚ n
  let x:=variableAt ℚ (n+1)
  have split : GogFold.pair x cross=(∏ j : Fin n,cross (RatFunc.X : RatFunc (Spectral n)) (RatFunc.C (y j))) *
      RatFunc.C (GogFold.pair y cross) := by
    simp only [GogFold.pair,Fin.prod_univ_succ (f:=fun i => ∏ j∈Ioi i,cross (x i) (x j)),
      Fin.prod_Ioi_zero,Fin.prod_Ioi_succ,map_prod,cross_map,Function.comp_apply]
    rfl
  rw [show GogFold.pair (variableAt ℚ (n+1)) cross=_ from split]
  have l (j : Fin n) := cross_linear (y j)
    (by simpa [y] using variable_ne j 0)
    (sub_ne_zero.mpr (by simpa [y] using (variable_ne j 1).symm))
  simp only [l,mixedDen,root,spectator,map_mul,map_prod,prod_mul_distrib]
  ring

/-- This expression has one-variable denominators in the explicit initial
cofactor, the common alternant weight, and the terminal row functions. -/
def separated (m n h : ℕ) : Marked (n+1) :=
  let k:=n+1
  let x:=z k
  weight m n h*regularInitial k (P k) (fun j => Reflection.v (IOTZProof.node k j)) *
    (Matrix.of fun i j : Fin k => OrbitRows.g (x i) j.val).det *
    ∏ i,ConcreteWeight.v (x i)^((k:ℤ)-2)*(1-Q k*(1-x i))

/-- The exact quotient for all widths and all Taylor orders. No commutation
of two spectral residues or change of their order is involved. -/
theorem physical_fraction (m n h a b : ℕ) :
    extract (n+1) a b (weight m n h*kernel .gog (n+1)) =
      extract (n+1) a b (separated m n h) / mixedDen n := by
  let e:=MarkedRegularity.embed (n+1)
  have den : GogFold.pair (z (n+1)) cross=e (mixedDen n) := by
    rw [←original_den]
    simp only [GogFold.pair,map_prod,cross_map]
    rfl
  have raw : weight m n h*kernel .gog (n+1)=(e (mixedDen n))⁻¹*separated m n h := by
    unfold separated kernel
    rw [physical_regularInitial (n+1) (by omega)]
    unfold gogKernel
    rw [show pairs (z (n+1)) (fun a b => Reflection.E a b*Reflection.D a b*Reflection.D b a)=_ from den]
    ring
  rw [raw]
  change ParameterCoefficient.atCoeff 1 (b:ℤ)
    (ParameterCoefficient.atCoeff 1 (a:ℤ) ((RatFunc.C (RatFunc.C (mixedDen n)))⁻¹*separated m n h))=_
  rw [←map_inv₀,←map_inv₀,MagogFloorJet.atCoeff_C_mul,MagogFloorJet.atCoeff_C_mul]
  change (mixedDen n)⁻¹*extract (n+1) a b (separated m n h)=_
  ring

end
end GogMagog.GogGeneralPoleSupport
