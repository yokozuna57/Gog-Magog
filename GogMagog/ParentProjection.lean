import GogMagog.ConfluentCauchy

/-! Finite cutoff for reverse interlacing. The only dependence of the
boundary correction on the cutoff is a single power at the last coordinate. -/
namespace GogMagog.RowBranching
open Finset Equiv Reflection TerminalCompletion
open private upper_one upper_two shift_twice push_exchanges from GogMagog.BranchingCuts
open private normalized_alt from GogMagog.BranchingSpecialization
noncomputable section
variable {K : Type*} [Field K]

/-- The first two entries may coincide, while the rest of the boundary is
strict. This includes a zero appended on the left of a nonnegative row. -/
def WeakFirst (n : ℕ) (p : ℕ → ℤ) : Prop :=
  ∀ j, j+1<n → (if j=0 then p j≤p (j+1) else p j<p (j+1))

theorem weakFirst_cuts {n : ℕ} (p : ℕ → ℤ) (sp : WeakFirst (n+1) p)
    (A : Expr K →+ K) (ex : Exchanges n A) :
    A (normalize n p)=A (cuts n p) := by
  cases n with
  | zero => have e : normalize 0 p=(cuts 0 p : Expr K) := by funext x; simp [normalize,cuts,total_zero]
            rw [e]
  | succ n =>
    have sp' : RowStrict (n+1) (shift p) := fun j hj => by
      simpa only [shift, Nat.add_eq_zero_iff,one_ne_zero,and_false,if_false] using sp (j+1) (by omega)
    have h0 : p 0≤p 1 := by simpa using sp 0 (by omega)
    have lo := (normalize_cuts n (shift p) sp' (push (low p) A) (push_exchanges _ ex)).1
    have up := (normalize_cuts n (shift p) sp' (push (high p) A) (push_exchanges _ ex)).2
    have hu : A (upperPart (n+1) p) = A (upperWord (n+1) p) := by
      cases n with
      | zero => rw [upper_one p h0]
      | succ n =>
        have symm : A (collision n p)=0 := by
          apply ex 0 (by omega)
          intro x
          rw [shift_twice]; simp [atPair,mul_comm]
        rw [upper_two n p h0 (sp' 0 (by omega)),map_add,symm,add_zero]
        exact up
    have de : normalize (n+1) p = lead (low p) (normalize n (shift p)) + (upperPart (n+1) p : Expr K) := by
      rw [upperPart,add_sub_cancel]
    rw [de,cuts,map_add,map_add,hu]
    exact congrArg (fun v => v+A (upperWord (n+1) p)) lo

def cap (n : ℕ) (p : ℕ → ℤ) (M : ℤ) (j : ℕ) := if j=n then M else p j

private theorem cap_shift (n : ℕ) (p : ℕ → ℤ) (M : ℤ) :
    shift (cap (n+1) p M) = cap n (shift p) M := by funext j; simp [shift,cap]

private def upperCoeff : ℕ → (ℕ → ℤ) → Expr K
  | 0,_ => -1
  | n+1,p => lead (high p) (upperCoeff n (shift p))

/-- The signed sum of the cutoff-dependent words, after factoring out their
common last-coordinate power. Its formula is independent of the cutoff. -/
def endpointError : ℕ → (ℕ → ℤ) → Expr K
  | 0,_ => -1
  | n+1,p => lead (low p) (endpointError n (shift p)) + upperCoeff (n+1) p

private theorem cap_words (n : ℕ) (p : ℕ → ℤ) (M : ℤ) (x : Point K) :
    cuts (n+1) (cap (n+1) p M) x =
      weight (n+1) p x + (x n:K)^(M+1)*endpointError n p x ∧
    upperWord (n+1) (cap (n+1) p M) x = (x n:K)^(M+1)*upperCoeff n p x := by
  induction n generalizing p x with
  | zero =>
    simp [cuts,upperWord,endpointError,upperCoeff,lead,low,high,cap,weight,monomial]
  | succ n ih =>
    have I := ih (shift p) (shift x)
    have l : low (cap (n+2) p M) (x 0)=low p (x 0) := by simp [low,cap]
    have u : high (cap (n+2) p M) (x 0)=high p (x 0) := by simp [high,cap]
    have W : weight (n+2) p x = low p (x 0)*weight (n+1) (shift p) (shift x) :=
      monomial_cons _ _ _
    let P := cap (n+2) p M
    change low P (x 0) * cuts (n+1) (shift P) (shift x) +
      high P (x 0) * upperWord (n+1) (shift P) (shift x) =
      weight (n+2) p x + (x (n+1):K)^(M+1) *
        (low p (x 0) * endpointError n (shift p) (shift x) +
         high p (x 0) * upperCoeff n (shift p) (shift x)) ∧
      high P (x 0) * upperWord (n+1) (shift P) (shift x) =
        (x (n+1):K)^(M+1) * (high p (x 0)*upperCoeff n (shift p) (shift x))
    dsimp only [P]
    rw [cap_shift,l,u,W,I.1,I.2]
    constructor <;> dsimp only [shift] <;> ring

/-- Exact all-rank finite parent projection. For a boundary (0,q,M), its
interlacing children are precisely the nonnegative parents of q with final
entry at most M. After normalization the sole cutoff dependence is a linear
combination of powers x_i^(M+1) with explicitly cutoff-independent factors. -/
theorem finite_parent_projection {n : ℕ} (x : Fin (n+1) → Kˣ) (p : ℕ → ℤ) (M : ℤ)
    (sp : WeakFirst (n+2) (cap (n+1) p M)) :
    (∏ i : Fin (n+1), (1-(x i:K))) * ∑ q : NextRow (n+1) (cap (n+1) p M), psi x q.val =
      psi x p + ∑ σ : Perm (Fin (n+1)), ((↑(Perm.sign σ):ℤ):K) *
        scatter (n+1) (coords σ x) * endpointError n p (coords σ x) *
        (x (σ (Fin.last n)):K)^(M+1) := by
  rw [←normalized_alt,weakFirst_cuts _ sp _ (weightedAlt_exchanges x)]
  simp only [psi,weightedAlt,AddMonoidHom.coe_mk,ZeroHom.coe_mk,←sum_add_distrib]
  apply sum_congr rfl; intro σ _
  rw [(cap_words n p M (coords σ x)).1]
  have e : coords σ x n = x (σ (Fin.last n)) := by simp [coords,Fin.last]
  rw [e]; ring

private theorem cap_weak {n : ℕ} {p : ℕ → ℤ} (sp : WeakFirst (n+1) p) {M : ℤ} (hm : p n<M) :
    WeakFirst (n+2) (cap (n+1) p M) := by
  intro i hi
  by_cases e : i=n
  · subst i
    by_cases h : n=0
    · subst n; simpa [cap] using hm.le
    · simp [cap,h,hm]
  · have h := sp i (by omega)
    simpa [cap,show i≠n+1 by omega,e] using h

open Filter Topology

/-- Sending the finite upper cap to infinity is justified separately at each
fixed lower row. A power of each spectral coordinate must tend to zero. -/
theorem parent_projection_limit [TopologicalSpace K] [IsTopologicalDivisionRing K]
    {n : ℕ} (x : Fin (n+1) → Kˣ) (p : ℕ → ℤ) (sp : WeakFirst (n+1) p)
    (hx : ∀ i, Tendsto (fun M : ℕ => (x i:K)^M) atTop (𝓝 0)) :
    Tendsto (fun M : ℕ => (∏ i : Fin (n+1), (1-(x i:K))) *
      ∑ q : NextRow (n+1) (cap (n+1) p (M:ℤ)), psi x q.val) atTop (𝓝 (psi x p)) := by
  let c (σ : Perm (Fin (n+1))) := ((↑(Perm.sign σ):ℤ):K) *
    scatter (n+1) (coords σ x) * endpointError n p (coords σ x)
  have eq : (fun M : ℕ => (∏ i : Fin (n+1), (1-(x i:K))) *
      ∑ q : NextRow (n+1) (cap (n+1) p (M:ℤ)), psi x q.val) =ᶠ[atTop]
    (fun M => psi x p + ∑ σ : Perm (Fin (n+1)), c σ * (x (σ (Fin.last n)):K)^(M+1)) := by
    filter_upwards [eventually_ge_atTop ((p n).toNat+1)] with M hM
    simpa only [c,Int.natCast_add,Int.natCast_one,←zpow_natCast] using
      finite_parent_projection x p (M:ℤ) (cap_weak sp (by omega))
  apply Tendsto.congr' eq.symm
  have h (σ : Perm (Fin (n+1))) : Tendsto (fun M : ℕ => c σ*(x (σ (Fin.last n)):K)^(M+1))
      atTop (𝓝 0) := by
    simpa only [pow_succ,mul_zero,zero_mul] using
      ((hx (σ (Fin.last n))).mul_const (x (σ (Fin.last n)):K)).const_mul (c σ)
  simpa using (tendsto_const_nhds (x:=psi x p)).add
    (tendsto_finset_sum univ (fun σ _ => h σ))

end
end GogMagog.RowBranching
