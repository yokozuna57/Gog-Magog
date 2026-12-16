import GogMagog.GogPhysicalFirstRow

/-! Before any use of the upper-cap extension or FH, rewrite the whole
physical initial wave in the same ordered normalization as those identities. -/
namespace GogMagog.GogPhysicalFirstProjection
open Finset GogPhysicalEnumeration GogPhysicalTransfer GogMarkedRows GogSpectralPropagation
open GogPhysicalFirstRow GogRowTransfer RowBranching GogFaceWallFold GogPhysicalSplit
open private pair_list from GogMagog.GogFrozenPermutation
noncomputable section
variable {K : Type*} [Field K]

def pad {k : ℕ} (x : Fin k → K) (j : ℕ) := if h : j<k then x ⟨j,h⟩ else 0
def measure {k : ℕ} (q : K) (B : ℕ) (y : Fin k → K) :=
  (∏ i, (y i)^B)⁻¹ * tailFactor q y * FH.scatter k y

private theorem cap_congr (w B : ℕ) (q : K) (x y : ℕ → K) (h : ∀ i<w+1,x i=y i) :
    GogCapDecomposition.cap x w B q = GogCapDecomposition.cap y w B q := by
  unfold GogCapDecomposition.cap
  apply sum_congr rfl;intro p _;congr 1
  apply prod_congr rfl;intro i _;rw [h _ i.isLt]

private theorem scatter_point (k : ℕ) (u : Point K) : scatter k u=FH.scatter k (fun i => (u i:K)) := by
  induction k generalizing u with
  | zero => rfl
  | succ k ih =>
    simp only [scatter,FH.scatter,ih,←Fin.prod_univ_eq_prod_range]
    rfl

private theorem fac_perm {k : ℕ} (q : K) (B : ℤ) (x : Fin k → Kˣ) (σ : Equiv.Perm (Fin k)) :
    factor q B (x ∘ σ)=factor q B x := by
  unfold factor
  have pe : (tuple (x∘σ)).Perm (tuple x) := σ.ofFn_comp_perm (fun i => (x i:K))
  rw [GogWaveFactors.base_perm q B pe]
  congr 1
  exact Equiv.prod_comp σ (fun i => 1-(x i:K))

private theorem scaled_factor {k : ℕ} (q : K) (B : ℕ) (x : Fin k → Kˣ) :
    factor q (B+2:ℕ) x * (∏ i,(x i:K)^2) =
      (∏ i,(x i:K)^B)⁻¹ * tailFactor q (fun i => (x i:K)) := by
  have one (i : Fin k) :
      GogWaveFactors.single q ((B+2:ℕ):ℤ) (x i)*(x i:K)^2 = ((x i:K)^B)⁻¹*(1-q*(x i:K)) := by
    rw [GogWaveFactors.single,zpow_neg,zpow_natCast,pow_add,mul_inv_rev]
    have h := inv_mul_cancel₀ (pow_ne_zero 2 (x i).ne_zero)
    linear_combination ((x i:K)^B)⁻¹*(1-q*(x i:K))*h
  have all := prod_congr (s₁:=univ) (s₂:=univ) rfl (fun i _ => one i)
  simp only [prod_mul_distrib,prod_inv_distrib] at all
  simp only [factor,GogWaveFactors.base,tuple,List.map_ofFn,List.prod_ofFn,Function.comp_apply,
    tailFactor,pair_list]
  linear_combination (GogWaveFactors.pairs Reflection.E (List.ofFn (fun i => (x i:K))) *
    ∏ i,(1-(x i:K)))*all

def terms (n B : ℕ) (p q : K) (y : Fin (n+2) → K) :=
  measure q B y * (GogCapDecomposition.cap (pad y) (n+1) B q +
      p/(1-p*(1-y 0))*GogCapDecomposition.cap (pad (fun i : Fin (n+1) => y i.succ)) n B q)

private theorem per_order (n B : ℕ) (p q : K) (x : Fin (n+2) → Kˣ) (σ : Equiv.Perm (Fin (n+2))) :
    let u:=coords σ x
    let y:=fun i => (x (σ i):K)
    factor q (B+2:ℕ) x * scatter (n+2) u *
      (∑ s : Start (n+1) (B+2:ℕ), initialWeight p q (n+1) (B+2:ℕ) s.val * row p (n+1) s.val u) =
      terms n B p q y := by
  intro u y
  have coord (i : Fin (n+2)) : (u i:K)=y i := by simp [u,y,coords]
  have sq : squares (fun i => (u i:K)) (n+2)=∏ i,y i^2 := by simp only [squares,coord]
  have c1 := cap_congr (n+1) B q (fun i => (u i:K)) (pad y) (fun i hi => by simp [u,y,pad,coords,hi])
  have c2 := cap_congr n B q (fun i => (u (i+1):K)) (pad (fun j : Fin (n+1) => y j.succ))
    (fun i hi => by simp [u,y,pad,coords,hi,show i+1<n+2 by omega])
  have f := scaled_factor q B (x ∘ σ)
  change factor q (B+2:ℕ) (x∘σ)*(∏ i,y i^2) = (∏ i,y i^B)⁻¹*tailFactor q y at f
  rw [fac_perm] at f
  have sc : scatter (n+2) u=FH.scatter (n+2) y := by rw [scatter_point];simp only [coord]
  rw [physical_caps,sc,sq,c1,c2]
  have head := coord (0:Fin (n+2))
  change (u 0:K)=y 0 at head
  rw [head,terms,measure]
  linear_combination (FH.scatter (n+2) y *
    (GogCapDecomposition.cap (pad y) (n+1) B q +
      p/(1-p*(1-y 0))*GogCapDecomposition.cap (pad (fun j : Fin (n+1) => y j.succ)) n B q))*f

private theorem single_mask (n B : ℕ) (p q : K) (x : Fin (n+2) → Kˣ) :
    (∑ s : Start (n+1) (B+2:ℕ),initialWeight p q (n+1) (B+2:ℕ) s.val *
      (factor q (B+2:ℕ) x * weightedAlt x (row p (n+1) s.val))) =
    FH.asym (terms n B p q) (fun i => (x i:K)) := by
  simp only [weightedAlt,AddMonoidHom.coe_mk,ZeroHom.coe_mk,mul_sum]
  rw [sum_comm,FH.asym]
  apply sum_congr rfl
  intro σ _
  change _=FH.sign σ*terms n B p q (fun i => (x (σ i):K))
  rw [←per_order n B p q x σ]
  simp only [FH.sign,mul_sum]
  apply sum_congr rfl; intro s _
  ring

/-- The physical first row with both marks in every width. This identity is
unconditional for regular spectral coordinates and every wall B+2. -/
theorem folded (n B : ℕ) (p q : K) (x : Fin (n+2) → K) (hx : regular x) :
    initialWave p q n (B+2:ℕ) x hx =
      ∑ ε : Projection.Mask (n+2),signedMask ε * FH.asym (terms n B p q)
        (fun i => MagogDeterminant.branch (x i) (ε i)) := by
  unfold initialWave Phi
  simp only [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl;intro ε _
  change _=signedMask ε*FH.asym (terms n B p q) (fun i => (point x hx ε i:K))
  rw [←single_mask n B p q (point x hx ε),mul_sum]
  apply sum_congr rfl;intro s _
  ring

end
end GogMagog.GogPhysicalFirstProjection
