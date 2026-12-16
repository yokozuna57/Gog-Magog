import GogMagog.TW10TerminalProject
import GogMagog.GogPhysicalSingle
import GogMagog.GogTerminal10Inversion
import GogMagog.GogTerminal10Orders
import GogMagog.GogGeneralConclusion

/-! Terminal projection and the physical Gog residue formula at general width. -/
namespace GogMagog.TW10Conclusion
open GogGeneralRepresentation GogPhysicalSplit GogPhysicalEnumeration
open TowerReduction ConcreteWeight ConcreteKernels GogPhysicalPolePresentation
noncomputable section

theorem inversion (k : ℕ) : GogTerminalChamber.Inversion k := by
  intro p y hp hy
  simpa only [funext_iff] using GogTerminalInversion.initial p y hp hy

/-- The last-row projector, including arbitrary signed Taylor orders, the
physical lower mark and every wall L. -/
theorem terminal (n : ℕ) (L : ℤ) (p : GogMarkedRows.Row) (hp : Good (n+1) L p) :
    TerminalAt n L p := by
  apply GogTerminalOrders.terminalAt_of_nonnegative
  intro a
  apply TW10TerminalProject.natural (n+1) a 0 L p hp
  intro σ q hs bound
  exact GogPhysicalSingle.unmarked (inversion _) L q hs (fun j h => bound ⟨j,h⟩) σ

/-- The original unaveraged Gog moment: genuine finite counts of physical
trapezoids, all widths, wall parameters, heights and mark orders. -/
theorem gog_R1 (m n h a b : ℕ) :
    moment (n+2) a b (weight m (n+1) h*kernel .gog (n+2)) =
      residueScale (n+1)*(markedCoeff .gog m (n+1) h a b : ℚ) :=
  r1_of_initial_terminal m n h a b (GogInitialAllWidths.initial m n)
    (fun p hp => terminal n _ p hp)

end
end GogMagog.TW10Conclusion
