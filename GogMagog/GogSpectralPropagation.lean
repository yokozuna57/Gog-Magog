import GogMagog.GogPhysicalEnumeration

/-! The finite initial wave and its propagation in a spectral field over an
independent boundary field. A linear terminal functional is tested only on
physical terminal rows. All moving-wall propagation is proved here. -/
namespace GogMagog.GogSpectralPropagation
open Finset GogMarkedRows GogRowTransfer GogPhysicalTransfer GogPhysicalSplit
open GogPhysicalEnumeration GogHistories TerminalCompletion RowBranching
noncomputable section
variable {F K : Type*} [Field F] [Field K]

/-- Finite first-row sum A_B of the manuscript, with both endpoint marks. -/
def initialWave (P Q : K) (n : ℕ) (B : ℤ) (z : Fin (n+2) → K) (hz : GogRowTransfer.regular z) : K :=
  ∑ p : Start (n+1) B,initialWeight P Q (n+1) B p.val * Phi P Q B z hz p.val

theorem initial_propagates (P Q : K) (n h : ℕ) (B : ℤ) (z : Fin (n+2) → K)
    (hz : GogRowTransfer.regular z) (mark : ∀ i b,1-P*(1-MagogDeterminant.branch (z i) b)≠0) :
    lambda z^h * initialWave P Q n B z hz =
    ∑ p : Start (n+1) B, initialWeight P Q (n+1) B p.val *
      scan P Q (n+1) h B p.val (Phi P Q (B+h) z hz) := by
  rw [initialWave,mul_sum]
  apply sum_congr rfl
  intro p _
  rw [scan_wave P Q n h z hz mark B p.val p.property.1 (p.property.2.1 0 (by omega)) p.property.2.2.1]
  ring

/-- Independent rational variables require no side conditions. -/
theorem actual_propagation (n h : ℕ) (B : ℤ) :
    let k := n+2
    let z := ConcreteWeight.z k
    let P := ConcreteWeight.P k
    let Q := ConcreteWeight.Q k
    lambda z^h * initialWave P Q n B z (actual_regular k) =
      ∑ p : Start (n+1) B, initialWeight P Q (n+1) B p.val *
        scan P Q (n+1) h B p.val (Phi P Q (B+h) z (actual_regular k)) :=
  initial_propagates _ _ _ _ _ _ (actual_regular _) (actual_mark _)

variable [Algebra F K]

end
end GogMagog.GogSpectralPropagation
