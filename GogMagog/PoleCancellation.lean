import GogMagog.ReflectionAlgebra

/-! These identities remove the exceptional finite
poles of the two-body residue without any limiting argument. `self` is
1/(1-xy)D(x,y)^(-1)D(y,x)^(-1) with its vanishing factor removed and
replaced by the derivative of that factor in x. -/
namespace GogMagog.PoleCancellation
open GogMagog.Reflection
variable {K : Type*} [Field K]

def t1 (y : K) := 1/y
def t2 (y : K) := 1-1/y
def t3 (y : K) := 1/(1-y)
def special (y : K) := y^2-y+1

def pairZero (x y : K) := (1-2*x)*(1-2*y)*(v y-v x)

def self1 (y : K) := -1/((2*y-1)*(2-y))
def self2 (y : K) := 1/((2-y)*special y)
def self3 (y : K) := -(1-y)/((1-2*y)*special y)

/-- Two-body residues, valid away from the collisions; as rational
functions they determine the residue everywhere. -/
theorem residue1 (y : K) (hy : y≠0) :
    (-y)*D (t1 y) y*D y (t1 y) = -(2*y-1)*(2-y) := by
  unfold D t1
  field_simp [hy]
  ring

theorem residue2 (y : K) (hy : y≠0) :
    y*E (t2 y) y*D (t2 y) y = (2-y)*special y := by
  unfold D E t2 special
  field_simp [hy]
  ring

theorem residue3 (y : K) (hy : 1-y≠0) :
    (1-y)*((y-1)*E (t3 y) y*D y (t3 y)) = -(1-2*y)*special y := by
  unfold D E t3 special
  field_simp [hy]
  ring

/-- Once the alternating factor from Z has been multiplied in, all
apparent finite poles at 1/2, 2 and the primitive sixth roots disappear. -/
theorem fixed_cancel1 (y : K) (hy : y≠0) (h2 : 2*y-1≠0) (h3 : 2-y≠0) :
    pairZero (t1 y) y*self1 y = (y-1)*(y+1)*special y/y^3 := by
  unfold pairZero t1 self1 special v bar
  field_simp [hy,h2,h3]
  ring

theorem fixed_cancel2 (y : K) (hy : y≠0) (h2 : 2-y≠0) (h3 : special y≠0) :
    pairZero (t2 y) y*self2 y = (y-1)*(y+1)*(2*y-1)/y^3 := by
  unfold pairZero t2 self2 special v bar at *
  field_simp [hy,h2,h3]
  ring

theorem fixed_cancel3 (y : K) (hy : 1-y≠0) (h2 : 1-2*y≠0) (h3 : special y≠0) :
    pairZero (t3 y) y*self3 y = -y*(y-2)*(y+1)/(1-y)^2 := by
  unfold pairZero t3 self3 special v bar at *
  field_simp [hy,h2,h3]
  ring

end GogMagog.PoleCancellation
