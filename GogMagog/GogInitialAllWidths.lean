import GogMagog.GogPhysicalFirstProjection
import GogMagog.GogCapFold
import GogMagog.FHMarkedUnrestricted

/-! The finite marked first-row Pfaffian identity (3) at every rank,
with the moving upper wall and both endpoint marks. -/
namespace GogMagog.GogInitialAllWidths
open Finset FHPhysicalCoordinates GogCapFold GogCapDecomposition FHMarkedUnrestricted
open ConcreteKernels ConcreteWeight GogSharedInitial GogGeneralRepresentation TowerReduction GogPhysicalEnumeration
open GogRowTransfer GogSpectralPropagation
noncomputable section

private theorem project_add {k N : ℕ} (ι : Fin k ↪ Fin N) (f g : (Fin k → Marked N) → Marked N) :
    project ι (fun u => f u+g u)=project ι f+project ι g := by
  simp only [project,FH.asym,mul_add,sum_add_distrib]

/-- The bounded, fully marked first-row sum evaluates to the original
explicitly reflected Pfaffian. Both marking values can be arbitrary
rational functions of the actual independent spectral coordinates. -/
theorem capped (m n : ℕ) (p q : Marked (n+2)) : CappedPfaffian m n p q := by
  let k:=n+2
  let B:=m+n
  let ι : Fin k ↪ Fin k := Function.Embedding.refl _
  let free := fun y : Fin k → Marked k => measure q B y*cap (padded y) (n+1) B q
  let pin := fun y : Fin k → Marked k =>
    measure q B y * (firstWeight p (y 0)*cap (padded (fun j : Fin (n+1) => y j.succ)) n B q)
  let unboundedFree := fun y : Fin k → Marked k => measure q B y*FH.geom k y
  let unboundedPin := fun y : Fin k → Marked k =>
    measure q B y * (firstWeight p (y 0)*FH.geom (n+1) (fun j => y j.succ))
  have fc : project ι free=project ι unboundedFree := switch ι q B
  have pc : project ι pin=project ι unboundedPin := switch_head n ι (firstWeight p) q B
  have unify (y : Fin k → Marked k) : GogPhysicalFirstProjection.terms n B p q y = free y+pin y := by
    change measure q B y*(_+_)=measure q B y*_+measure q B y*_
    rw [mul_add]
    rfl
  have inf (y : Fin k → Marked k) :
      unboundedFree y+unboundedPin y=(∏ i,y i^(-(B:ℤ)))*GogFaceWallFold.tailFactor q y*sectors p y := by
    simp only [unboundedFree,unboundedPin,GogCapFold.measure,sectors,zpow_neg,zpow_natCast,prod_inv_distrib]
    ring
  have Bwall : wall m (n+1)=((B+2:ℕ):ℤ) := by dsimp [wall,B];push_cast;ring
  have exponent : (2-((B+2:ℕ):ℤ))= -(B:ℤ) := by push_cast;ring
  unfold CappedPfaffian
  dsimp only
  rw [Bwall,exponent,GogPhysicalFirstProjection.folded]
  calc
    _ = project ι (fun y => free y+pin y) := by simp only [←unify];rfl
    _ = project ι (fun y => unboundedFree y+unboundedPin y) := by rw [project_add,project_add,fc,pc]
    _ = _ := by
      unfold project
      apply sum_congr rfl;intro ε _
      change signedMask ε*FH.asym (fun y => unboundedFree y+unboundedPin y) (arm ι ε)=
        signedMask ε*initialTerm (arm ι ε) p q (-(B:ℤ))
      rw [physical_inside]
      simp only [inf]
      rfl

/-- Literal rank-uniform form of the manuscript's equation (3), at the
independent marks in the concrete field used for R1. -/
theorem initial (m n : ℕ) : InitialAt m n := GogSharedInitial.actual m n (fun p q _ => capped m n p q)

/-- The previously independent all-rank frozen terminal comparison (A8). -/
theorem frozen (n : ℕ) : GogFold.frozenSum (z (n+2)) 0 true=GogFold.target (n+2) :=
  GogSharedInitial.frozen n (fun p q _ => capped 0 n p q)

end
end GogMagog.GogInitialAllWidths
