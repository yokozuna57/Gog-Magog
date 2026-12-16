import GogMagog.FHMarkedInitial
import GogMagog.GogFaceWallFold

/-! Antisymmetrization of the two unrestricted first-row sectors, including
the pinned first entry and its exact packing into the marked Pfaffian. -/
namespace GogMagog.FHMarkedUnrestricted
open Finset Equiv FH Reflection
open private rest signFirst sign_lift from GogMagog.FHDeletion
noncomputable section
variable {K : Type*} [Field K] {n : ℕ}

/-- Split an arbitrary antisymmetrization by its first label, preserving the
increasing order on the remaining labels. -/
theorem by_head (y : Fin (n+1) → K) (f : K → (Fin n → K) → K) :
    asym (fun z => f (z 0) (fun j => z j.succ)) y =
      ∑ i : Fin (n+1),(-1:K)^i.val*asym (f (y i)) (y ∘ i.succAbove) := by
  have raw : asym (fun z => f (z 0) (fun j => z j.succ)) y =
      ∑ i : Fin (n+1), signFirst i*asym (f (y i)) (y ∘ rest i) := by
    unfold asym
    rw [←Perm.decomposeFin.symm.sum_comp,Fintype.sum_prod_type]
    apply sum_congr rfl;intro i _
    rw [mul_sum]
    apply sum_congr rfl;intro σ _
    let π:=Perm.decomposeFin.symm (i,σ)
    have first : π 0=i := Perm.decomposeFin_symm_apply_zero i σ
    have tail (j : Fin n) : π j.succ=rest i (σ j) := Perm.decomposeFin_symm_apply_succ σ i j
    change sign π*f (y (π 0)) (fun j => y (π j.succ))=_
    simp only [show sign (K:=K) π=_ from sign_lift i σ,first,tail,Function.comp_def,mul_assoc]
  rw [raw]
  apply sum_congr rfl;intro i _
  induction i using Fin.cases with
  | zero =>
    have eq : rest (0:Fin (n+1))=Fin.succ := by funext j;simp [rest]
    simp [eq,signFirst,Fin.succAbove_zero,Function.comp_def]
  | succ i =>
    let τ := i.cycleRange
    have eq : rest i.succ=i.succ.succAbove ∘ τ := by funext j;exact (Fin.succAbove_cycleRange i j).symm
    have s : sign (K:=K) τ=(-1:K)^i.val := by simp [sign,τ,Fin.sign_cycleRange]
    rw [eq,show y ∘ i.succ.succAbove ∘ τ=(y ∘ i.succ.succAbove) ∘ τ from rfl,asym_permute,s]
    simp [signFirst,pow_succ,mul_assoc,mul_left_comm]

/-- The weight due to the actual left mark when the first vertex is fixed. -/
def firstWeight (p z : K) := p/(1-p*(1-z))

def sectors (p : K) (z : Fin (n+1) → K) :=
  scatter (n+1) z*(geom (n+1) z+firstWeight p (z 0)*geom n (fun j => z j.succ))

theorem combine (y : Fin (n+1) → K) (p : K) :
    asym (sectors p) y =
      U y+∑ i : Fin (n+1),(-1:K)^i.val*FHMarkedInitial.singletonWeight y p i*U (y ∘ i.succAbove) := by
  let pin (a : K) (b : Fin n → K) := firstWeight p a*(∏ j,D a (b j))*(scatter n b*geom n b)
  have split : asym (sectors p) y=U y+asym (fun z => pin (z 0) (fun j => z j.succ)) y := by
    unfold asym U sectors
    simp only [asym,←sum_add_distrib]
    apply sum_congr rfl;intro σ _
    dsimp only [pin,scatter]
    ring
  rw [split,by_head]
  congr 1
  apply sum_congr rfl;intro i _
  let z := y ∘ i.succAbove
  have co : asym (pin (y i)) z=FHMarkedInitial.singletonWeight y p i*U z := by
    unfold asym U
    simp only [asym,mul_sum]
    apply sum_congr rfl;intro σ _
    have w : (∏ j,D (y i) ((z ∘ σ) j))=∏ j,D (y i) (z j) := Equiv.prod_comp σ (fun j => D (y i) (z j))
    dsimp only [pin]; rw [w]
    unfold firstWeight FHMarkedInitial.singletonWeight
    dsimp only [z,Function.comp_apply]
    ring
  rw [show (y ∘ i.succAbove)=z from rfl,co]
  ring

def pref (y : Fin (n+1) → K) (q : K) (e : ℤ) :=
  (∏ i, y i^e*(1-q*y i)*(1-y i))*GogFold.pair y E

theorem unrestricted_asym (y : Fin (n+1) → K) (p q : K) (e : ℤ) :
    FHMarkedInitial.unrestricted y p q e=pref y q e*asym (sectors p) y := by
  rw [combine];rfl

theorem physical {N n : ℕ} (ι : Fin (n+1) ↪ Fin N) (ε : Projection.Mask (n+1))
    (p q : TowerReduction.Marked N) (e : ℤ) :
    let y:=FHPhysicalCoordinates.arm ι ε
    GogGeneralRepresentation.initialTerm y p q e=pref y q e*asym (sectors p) y := by
  dsimp only
  rw [FHMarkedInitial.physical,unrestricted_asym]

open private pair_list from GogMagog.GogFrozenPermutation
open private pairs_perm from GogMagog.GogWaveFactors

private theorem pref_perm (y : Fin (n+1) → K) (q : K) (e : ℤ) (π : Perm (Fin (n+1))) :
    pref (y ∘ π) q e=pref y q e := by
  unfold pref
  have prodEq := Equiv.prod_comp π (fun i => y i^e*(1-q*y i)*(1-y i))
  rw [show (∏ i,(y ∘ π) i^e*(1-q*(y ∘ π) i)*(1-(y ∘ π) i))=_ from prodEq,pair_list,pair_list]
  congr 1
  exact pairs_perm (fun a b => by unfold E; ring) (π.ofFn_comp_perm y)

/-- The complete physical prefactor is inside the permutation sum, in the
same form as the finite wall decomposition. -/
theorem physical_inside {N n : ℕ} (ι : Fin (n+1) ↪ Fin N) (ε : Projection.Mask (n+1))
    (p q : TowerReduction.Marked N) (e : ℤ) :
    let y:=FHPhysicalCoordinates.arm ι ε
    GogGeneralRepresentation.initialTerm y p q e =
      asym (fun z => (∏ i,z i^e)*GogFaceWallFold.tailFactor q z*sectors p z) y := by
  dsimp only
  rw [physical]
  unfold asym
  rw [mul_sum]
  apply sum_congr rfl;intro σ _
  rw [←pref_perm (FHPhysicalCoordinates.arm ι ε) q e σ]
  simp only [pref,GogFaceWallFold.tailFactor,prod_mul_distrib]
  ring

end
end GogMagog.FHMarkedUnrestricted
