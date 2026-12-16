import GogMagog.FHDeletion
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import GogMagog.EndpointCollapse
import GogMagog.GogTransition

/-! The cutoff of unrestricted strict rows in the first-row reflection argument.
Each stratum, including its infinite suffix, is evaluated in the convergence
chamber. The prefix is allowed to be empty. -/
namespace GogMagog.GogFaceWallTail
open Finset FH EndpointCollapse
noncomputable section

variable {K : Type*} [NormedField K] [CompleteSpace K] {m b B : ℕ}

section SingleTail
variable {F : Type*} [Field F]

/-- The wall-weighted endpoint minus the unrestricted geometric suffix of
length one, after the precise one-variable wave factor has been restored. -/
private theorem one_tail (B : ℕ) (q t : F) (ht : t≠0) (hb : 1-t≠0) :
    (t^B)⁻¹*(1-q*t)*(1-t)*(q*t^B-t^B/(1-t)) =
      -(1-q*t)*(1-q*(1-t)) := by
  field_simp [hb,pow_ne_zero B ht]
  ring

/-- The one-entry tail error vanishes in the reflection difference, including
all scattering interactions with an arbitrary fixed prefix. -/
theorem one_tail_cancellation {r : ℕ} (x : Fin r → F) (B : ℕ)
    (q t : F) (ht : t≠0) (hb : 1-t≠0) :
    let f := fun u => (∏ i, (Reflection.D (x i) u * Reflection.E (x i) u)) *
      ((u^B)⁻¹*(1-q*u)*(1-u)*(q*u^B-u^B/(1-u)))
    f t - f (1-t)=0 := by
  dsimp only
  rw [one_tail B q t ht hb,one_tail B q (1-t) hb (by simpa)]
  simp_rw [GogTransition.pair_right_flip]
  rw [sub_sub_cancel]
  ring
end SingleTail

end
end GogMagog.GogFaceWallTail
