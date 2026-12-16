import GogMagog.GogSeparatedRegular
import GogMagog.GogPhysicalPolePresentation
import GogMagog.GogInitialAllWidths

/-! A split denominator for the twice-extracted physical Gog density. -/
namespace GogMagog.GogGeneralConclusion
open GogPhysicalPolePresentation ConcreteWeight ConcreteKernels TowerReduction
open GogGeneralRepresentation GogPhysicalEnumeration GogPhysicalSplit
noncomputable section

/-- Complete pole presentation, including a reflection-stable, explicit
support, of the physical kernel in its outer variable for every mark order. -/
theorem physical_presentation (m n h a b : ℕ) :
    ∃ (p : Polynomial (Spectral n)) (ord : Spectral n → ℕ),
      extract (n+1) a b (weight m n h*kernel .gog (n+1))=
        algebraMap (Polynomial (Spectral n)) (RatFunc (Spectral n)) p /
        ∏ t ∈ support n, ((RatFunc.X : RatFunc (Spectral n))-RatFunc.C t)^ord t :=
  presentation m n h a b (GogSeparatedRegular.extracted m n h a b)

end
end GogMagog.GogGeneralConclusion
