import GogMagog.GogInfinity10Pairs
import GogMagog.TW10InfinityNodes

/-! General, unconditional physical infinity estimate at an individual
spectral coordinate, with both marking jets in their original order. -/
namespace GogMagog.GogInfinityPhysical
open GogInfinityChart GogInfinityDegree TowerReduction ConcreteWeight
noncomputable section

theorem inputs (n : ℕ) : Inputs (T n) (points n)
    (1+coord (Spectral n) 0) (1+coord (Spectral n) 1) := by
  have H := GogInfinityPairs.pairs n (T_ne n) (units_point n) (units_bar n)
  exact ⟨T_ne n,T_germ n,units_point n,units_bar n,(mark_lead n 0).lower,
    (mark_lead n 1).lower,units_mark_point n 0,units_mark_bar n 0,units_mark_point n 1,
    units_mark_bar n 1,fun i j ne => (H i j ne).1,fun i j ne => (H i j ne).2.1,
    fun i j ne => (H i j ne).2.2.1,fun i j ne => (H i j ne).2.2.2⟩

/-- In the variables (P−1,Q−1,t=1/x), the full physical integrand has a
power series multiple of t^(m+n+2h+2), without any bound on the two mark orders. -/
theorem joint (m n h : ℕ) :
    Bound (T n) (-(m:ℤ)-n-2*h-2)
      (chart n (weight m n h*ConcreteKernels.kernel .gog (n+1))) := by
  rw [GogInfinityChart.density]
  exact GogInfinityDegree.density (inputs n) m h

theorem infinity (m n h a b : ℕ) :
    Residue.atInfinity (extract (n+1) a b (weight m n h*ConcreteKernels.kernel .gog (n+1)))=0 := by
  obtain ⟨r,hr⟩ := joint m n h
  apply atInfinity_of_germ n a b _ ((m:ℤ)+n+2*h+2) (by omega) r
  change GogOriginSupport.Germ ((T n)^(-((m:ℤ)+n+2*h+2))*_) _
  simpa only [show -((m:ℤ)+n+2*h+2)= -(m:ℤ)-n-2*h-2 by ring] using hr

end
end GogMagog.GogInfinityPhysical
