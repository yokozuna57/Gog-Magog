import GogMagog.FHGeneralIdentity
import GogMagog.InitialTailCoordinates
import GogMagog.GogFaceStaircase

/-! Specialization of the all-rank unrestricted strict-row sum to every
selected and independently reflected physical spectral tuple. -/
namespace GogMagog.FHPhysicalCoordinates
open Finset FH Reflection MagogDeterminant TowerReduction ConcreteKernels IOTZProof
noncomputable section
variable {k N : ℕ}

def arm (ι : Fin k ↪ Fin N) (ε : Projection.Mask k) (i : Fin k) :=
  branch (ConcreteWeight.z N (ι i)) (ε i)
def pad (ι : Fin k ↪ Fin N) (ε : Projection.Mask k) (i : ℕ) :=
  if h : i<k then arm ι ε ⟨i,h⟩ else 0

private theorem invariant (ι : Fin k ↪ Fin N) (ε : Projection.Mask k) (i : Fin k) :
    v (arm ι ε i)=v (ConcreteWeight.z N (ι i)) := by
  cases b : ε i
  · simp [arm,b,branch]
  · exact (show v (arm ι ε i)=v (1-ConcreteWeight.z N (ι i)) by rw [arm,b];rfl).trans (v_bar _)

theorem arm_injective (ι : Fin k ↪ Fin N) (ε : Projection.Mask k) : Function.Injective (arm ι ε) := by
  intro i j h
  by_contra ne
  have hv := (two_nodes (ι i) (ι j) (fun eq => ne (ι.injective eq))).1
  exact hv ((invariant ι ε i).symm.trans ((congrArg v h).trans (invariant ι ε j)))

theorem arm_one_sub_ne (ι : Fin k ↪ Fin N) (ε : Projection.Mask k) (i : Fin k) :
    1-arm ι ε i≠0 := by
  cases b : ε i
  · exact (show 1-arm ι ε i=1-ConcreteWeight.z N (ι i) by simp [arm,b,branch]) ▸
      MarkedRegularity.branch_ne_zero (ι i) true
  · simpa [arm,b,branch] using MarkedRegularity.branch_ne_zero (ι i) false

private theorem arm_ne (ι : Fin k ↪ Fin N) (ε : Projection.Mask k) (i : Fin k) :
    arm ι ε i≠0 := MarkedRegularity.branch_ne_zero _ _

private theorem reflection_ne (ι : Fin k ↪ Fin N) (ε : Projection.Mask k) (i : Fin k) :
    1-2*arm ι ε i≠0 := by
  have h:=MarkedRegularity.reflection_denominator (ι i)
  cases b : ε i
  · simpa [arm,b,branch] using h
  · rw [arm,b];change 1-2*(1-ConcreteWeight.z N (ι i))≠0
    intro eq;apply h;linear_combination -eq

private theorem pairs_ne (ι : Fin k ↪ Fin N) (ε : Projection.Mask k) {i j : Fin k} (ne : i≠j) :
    S (arm ι ε i) (arm ι ε j)≠0 ∧ E (arm ι ε i) (arm ι ε j)≠0 := by
  have h := (two_nodes (ι i) (ι j) (fun e => ne (ι.injective e))).2.2.2
  rw [←invariant ι ε i,←invariant ι ε j,←reflected_denominators] at h
  have c := left_ne_zero_of_mul (left_ne_zero_of_mul h)
  exact ⟨right_ne_zero_of_mul c,left_ne_zero_of_mul c⟩

/-- A simultaneous evaluation at 1/2 proves all nonempty subset products are
different from 1, even after arbitrary spectral reflections. -/
theorem subset_product (ι : Fin k ↪ Fin N) (ε : Projection.Mask k) (s : Finset ℕ)
    (hs : s⊆range k) (hn : s.Nonempty) : 1-∏ i∈s,pad ι ε i≠0 := by
  let Y (i : ℕ) : MultivariateResidue.Poly ℚ N :=
    if h : i<k then (if ε ⟨i,h⟩ then 1-MvPolynomial.X (ι ⟨i,h⟩) else MvPolynomial.X (ι ⟨i,h⟩)) else 0
  let atHalf := MvPolynomial.eval (fun _ : Fin N => (1/2:ℚ))
  have half (i : ℕ) (hi : i∈s) : atHalf (Y i)=1/2 := by
    have h := mem_range.mp (hs hi)
    cases b : ε ⟨i,h⟩ <;> norm_num [Y,h,b,atHalf]
  have ev : atHalf (1-∏ i∈s,Y i)≠0 := by
    rw [map_sub,map_one,map_prod,prod_congr rfl half,prod_const]
    apply sub_ne_zero.mpr
    exact (pow_lt_one₀ (by norm_num : (0:ℚ)≤1/2) (by norm_num) hn.card_pos.ne').ne'
  have surv:=survives (1-∏ i∈s,Y i) (fun _ => (1/2:ℚ)) ev
  have lift (i : ℕ) (hi : i∈s) : polyEmbed N (Y i)=pad ι ε i := by
    have h:=mem_range.mp (hs hi)
    cases b : ε ⟨i,h⟩ <;> simp [Y,pad,arm,h,b,branch,coord]
  simpa only [map_sub,map_one,map_prod,prod_congr rfl lift] using surv

/-- Apply a rational identity with the spectral genericity hypotheses of the
deletion induction to any selection of the actual reflected coordinates. -/
theorem specialize (ι : Fin k ↪ Fin N) (ε : Projection.Mask k) (P : (Fin k → Marked N) → Prop)
    (all : ∀ x : ℕ → Marked N, Set.InjOn x (range k) →
        (∀ i∈range k,x i≠0) → (∀ i∈range k,1-x i≠0) → (∀ i∈range k,1-2*x i≠0) →
        (∀ i∈range k,∀ j∈range k,i≠j → S (x i) (x j)≠0) →
        (∀ i∈range k,∀ j∈range k,i≠j → E (x i) (x j)≠0) →
        (∀ t⊆range k,t.Nonempty → 1-∏ i∈t,x i≠0) → P (fun i : Fin k => x i)) :
    P (arm ι ε) := by
  let x:=pad ι ε
  have atI (i : ℕ) (hi : i∈range k) : x i = arm ι ε ⟨i,mem_range.mp hi⟩ := dif_pos _
  have inj : Set.InjOn x (range k) := by
    intro i hi j hj eq
    rw [atI i hi,atI j hj] at eq
    exact congrArg Fin.val (arm_injective ι ε eq)
  have pv (i : ℕ) (hi : i∈range k) (j : ℕ) (hj : j∈range k) (ne : i≠j) :
      S (x i) (x j)≠0 ∧ E (x i) (x j)≠0 := by
    rw [atI i hi,atI j hj]
    apply pairs_ne
    exact fun eq => ne (congrArg Fin.val eq)
  have eq := all x inj
    (fun i hi => (atI i hi) ▸ arm_ne ι ε _)
    (fun i hi => (atI i hi) ▸ arm_one_sub_ne ι ε _)
    (fun i hi => (atI i hi) ▸ reflection_ne ι ε _)
    (fun i hi j hj ne => (pv i hi j hj ne).1) (fun i hi j hj ne => (pv i hi j hj ne).2)
    (subset_product ι ε)
  simpa only [x,pad,dif_pos (Fin.isLt _),Fin.eta] using eq

/-- Fischer–Höngesberg at every physically selected reflected tuple, with all
generic-denominator hypotheses proved in the marked rational field. -/
theorem general_at (ι : Fin k ↪ Fin N) (ε : Projection.Mask k) :
    U (arm ι ε)=pfSide (arm ι ε) := by
  letI : CharZero (Marked N) := charZero_of_injective_ringHom
    (((MarkedRegularity.embed N).comp (RationalTowerResidue.ground ℚ N)).injective)
  exact specialize ι ε (fun y => U y=pfSide y) (FHGeneralIdentity.general k)

/-- The suffix wave, including the actual scattering-weighted strict-row sum U,
the one-variable denominators after the cutoff shift, and the wall mark. -/
def unrestrictedTail {F : Type*} [Field F] (y : Fin k → F) (q : F) :=
  (∏ j, (1-q*y j)) * (∏ j, (1-y j)) * GogFold.pair y E * U y

/-- The cross terms of the physical row wave between a fixed prefix and the
free suffix. Each pair is independently invariant under reflection of y_j. -/
def cross {F : Type*} [Field F] {m : ℕ} (u : Fin m → F) (y : Fin k → F) :=
  ∏ j, ∏ i, (D (u i) (y j)*E (u i) (y j))

private theorem raw_pf {F : Type*} [Field F] (y : Fin k → F) (q : F)
    (unit : ∀ i, 1-y i≠0) (closed : U y=pfSide y) :
    unrestrictedTail y q = InitialTail.tail y q := by
  rw [unrestrictedTail,closed,pfSide,InitialTail.tail]
  have nz : (∏ i, (1-y i))≠0 := prod_ne_zero_iff.mpr (fun i _ => unit i)
  have factors : (∏ i, ∏ j∈Ioi i, ConcreteKernels.C (y i) (y j)) =
      GogFold.pair y E*GogFold.pair y S := by simp [GogFold.pair,ConcreteKernels.C,prod_mul_distrib]
  rw [factors]
  field_simp [nz]
  ring

/-- Every actual unrestricted wall sector with at least two tail coordinates
vanishes under reflection, with its full prefix cross factors in place. -/
theorem full_tail_sum {m : ℕ} (u : Fin m → Marked N) (ι : Fin k ↪ Fin N) (hk : 2≤k) (q : Marked N)
    :
    (∑ ε : Projection.Mask k, (∏ j, (MagogDeterminant.sign (ε j):Marked N)) *
      (cross u (arm ι ε)*unrestrictedTail (arm ι ε) q)) = 0 := by
  have fixed (ε : Projection.Mask k) : cross u (arm ι ε) =
      cross u (fun j => ConcreteWeight.z N (ι j)) := by
    unfold cross
    apply prod_congr rfl
    intro j _
    apply prod_congr rfl
    intro i _
    cases b : ε j <;> simp only [arm,b,branch]
    exact GogTransition.pair_right_flip _ _
  simp_rw [fun ε => raw_pf (arm ι ε) q (arm_one_sub_ne ι ε) (general_at ι ε),fixed]
  simp_rw [mul_left_comm (∏ _, _),←mul_sum]
  have z := InitialTail.folded_tail_coordinates ι hk q
  change (∑ ε : Projection.Mask k, (∏ j, (MagogDeterminant.sign (ε j):Marked N)) *
    InitialTail.tail (arm ι ε) q)=0 at z
  rw [z,mul_zero]

open private select_regular select from GogMagog.InitialTailCoordinates
open private tail_factor from GogMagog.InitialTail

end
end GogMagog.FHPhysicalCoordinates
