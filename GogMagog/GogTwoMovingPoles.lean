import GogMagog.GogTwoOrbitZeros
import GogMagog.SimplePole

/-! The three simple moving residues of the width-two Gog scattering kernel,
after including the orbit zeros of its reflected determinant. -/
namespace GogMagog.GogTwoMovingPoles
open Reflection Polynomial
noncomputable section
variable {K : Type*} [Field K] {R : Type*} [CommRing R]

inductive Curve | reciprocal | second | third

def Curve.point (c : Curve) (y : K) := match c with
  | .reciprocal => y⁻¹ | .second => 1-y⁻¹ | .third => (1-y)⁻¹

private def slope (c : Curve) (y : R) := match c with
  | .reciprocal => -y | .second => y | .third => y-1

private def remaining (c : Curve) (x y : R) := match c with
  | .reciprocal => D x y*D y x
  | .second => E x y*D x y
  | .third => E x y*D y x

private def mixed (x y : R) := E x y*D x y*D y x

private theorem linear_factor (c : Curve) (x y : K) (hy : y≠0) (h1 : 1-y≠0) :
    mixed x y=(x-c.point y)*slope c y*remaining c x y := by
  cases c <;> unfold mixed Curve.point slope remaining E D <;> field_simp [hy,h1] <;> ring

end
end GogMagog.GogTwoMovingPoles
