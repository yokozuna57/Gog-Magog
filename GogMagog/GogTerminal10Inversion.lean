import GogMagog.GogTerminal10Recursion
import GogMagog.TW10Eliminate

/-! The complete time-zero coefficient inversion for strict rows in all
ranks, including arbitrary integral rows under any common translation. -/
namespace GogMagog.GogTerminalInversion
open GogScatteringSpecialization
noncomputable section

/-- Equation (4) at the required scattering parameter, in the simultaneous
Taylor expansion of the entire quotient. -/
theorem initial {n : ℕ} (p : Fin n → ℕ) (e : Fin n →₀ ℕ) (hp : StrictMono p) (he : StrictMono e) :
    MvPowerSeries.coeff ℚ e (wave 1 p) = if (∀ i,e i=p i) then 1 else 0 :=
  inversion_of_blocks (fun p e hp he => TW10Eliminate.nonfixed p hp e he) p e hp he

end
end GogMagog.GogTerminalInversion
