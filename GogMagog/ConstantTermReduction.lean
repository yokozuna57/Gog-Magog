import GogMagog.Statement
import GogMagog.ReflectionProjection

/-! The common normalization of the ordered spectral residues. -/
namespace GogMagog
open Projection

/-- In (R1), the unnormalized residue is (−1)^{k choose 2} k! times the count. -/
def residueScale (w : Nat) : ℚ := (-1 : ℚ)^(w*(w+1)/2) * (w+1).factorial

end GogMagog
