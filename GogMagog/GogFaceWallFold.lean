import GogMagog.FHPhysicalCoordinates
import GogMagog.GogFaceWallTail

/-! Full permutation and reflection sums of the strata removed from the finite
upper cutoff. No choice of coset representatives is required. -/
namespace GogMagog.GogFaceWallFold
open Finset Equiv FH Reflection FHPhysicalCoordinates TowerReduction MagogDeterminant
open private pair_list from GogMagog.GogFrozenPermutation
open private pairs_perm from GogMagog.GogWaveFactors
noncomputable section
variable {K : Type*} [Field K] {m b N : ℕ}

def pre (x : Fin (m+b) → K) : Fin m → K := fun i => x (Fin.castAdd b i)
def suf (x : Fin (m+b) → K) : Fin b → K := fun j => x (Fin.natAdd m j)

private def liftPerm (m : ℕ) (τ : Perm (Fin b)) : Perm (Fin (m+b)) :=
  finSumFinEquiv.permCongr (Perm.sumCongr (1:Perm (Fin m)) τ)

private theorem lift_left (τ : Perm (Fin b)) (i : Fin m) :
    liftPerm m τ (Fin.castAdd b i)=Fin.castAdd b i := by
  change finSumFinEquiv (Perm.sumCongr (1:Perm (Fin m)) τ (finSumFinEquiv.symm _))=_
  rw [show finSumFinEquiv.symm (Fin.castAdd b i)=Sum.inl i by
    exact finSumFinEquiv.symm_apply_apply (.inl i)]
  rfl

private theorem lift_right (τ : Perm (Fin b)) (j : Fin b) :
    liftPerm m τ (Fin.natAdd m j)=Fin.natAdd m (τ j) := by
  change finSumFinEquiv (Perm.sumCongr (1:Perm (Fin m)) τ (finSumFinEquiv.symm _))=_
  rw [show finSumFinEquiv.symm (Fin.natAdd m j)=Sum.inr j by
    exact finSumFinEquiv.symm_apply_apply (.inr j)]
  rfl

private theorem lift_sign (τ : Perm (Fin b)) : FH.sign (K:=K) (liftPerm m τ)=FH.sign τ := by
  simp [FH.sign,liftPerm,Perm.sign_sumCongr,Perm.sign_permCongr]

/-- Averaging over permutations of a suffix replaces its unsymmetrized function
by its own alternant inside the full alternant, with the exact factorial. -/
theorem suffix_asym (m b : ℕ) (x : Fin (m+b) → K) (G : (Fin m → K) → (Fin b → K) → K)
    (sym : ∀ u y (τ : Perm (Fin b)),G u (y ∘ τ)=G u y) (F : (Fin b → K) → K) :
    (b.factorial:K)*FH.asym (fun y => G (pre y) (suf y)*F (suf y)) x =
    FH.asym (fun y => G (pre y) (suf y)*FH.asym F (suf y)) x := by
  let A := fun σ : Perm (Fin (m+b)) => FH.sign (K:=K) σ *
    (G (pre (x ∘ σ)) (suf (x ∘ σ)) * F (suf (x ∘ σ)))
  have one (σ : Perm (Fin (m+b))) (τ : Perm (Fin b)) :
      A (σ*liftPerm m τ) = FH.sign σ*(G (pre (x ∘ σ)) (suf (x ∘ σ))*
        (FH.sign τ * F (suf (x ∘ σ) ∘ τ))) := by
    have l : pre (x ∘ (σ*liftPerm m τ))=pre (x ∘ σ) := by
      funext i;simp [pre,Perm.mul_apply,lift_left]
    have r : suf (x ∘ (σ*liftPerm m τ))=suf (x ∘ σ) ∘ τ := by
      funext j;simp [suf,Perm.mul_apply,lift_right]
    rw [show A (σ*liftPerm m τ) = (FH.sign σ * FH.sign (liftPerm m τ)) *
      (G (pre (x ∘ (σ*liftPerm m τ))) (suf (x ∘ (σ*liftPerm m τ))) * F (suf (x ∘ (σ*liftPerm m τ)))) by
      simp [A,FH.sign],lift_sign,l,r,sym]
    ring
  have same (τ : Perm (Fin b)) : ∑ σ, A (σ*liftPerm m τ)=∑ σ,A σ :=
    Equiv.sum_comp (Equiv.mulRight (liftPerm m τ)) A
  calc
    _ = ∑ _τ : Perm (Fin b), ∑ σ, A σ := by
      simp only [sum_const,card_univ,Fintype.card_perm,Fintype.card_fin,nsmul_eq_mul]
      rfl
    _ = ∑ τ : Perm (Fin b), ∑ σ, A (σ*liftPerm m τ) := by simp_rw [same]
    _ = ∑ σ, ∑ τ, A (σ*liftPerm m τ) := sum_comm
    _ = _ := by simp only [FH.asym,mul_sum,one]

/-- The symmetric physical factors that multiply one unbounded suffix. -/
def tailFactor (q : K) (y : Fin b → K) :=
  (∏ j, (1-q*y j))*(∏ j, (1-y j))*GogFold.pair y E

private theorem factors_perm (u : Fin m → K) (y : Fin b → K) (q : K) (τ : Perm (Fin b)) :
    cross u (y ∘ τ)*tailFactor q (y ∘ τ)=cross u y*tailFactor q y := by
  have h : GogFold.pair (y ∘ τ) E=GogFold.pair y E := by
    rw [pair_list,pair_list]
    exact pairs_perm (fun a b => by simp [E,mul_comm a b]) (τ.ofFn_comp_perm y)
  simp only [cross,tailFactor,Function.comp_apply,h]
  rw [Equiv.prod_comp τ (fun j => ∏ i, (D (u i) (y j)*E (u i) (y j))),
    Equiv.prod_comp τ (fun j => 1-q*y j),Equiv.prod_comp τ (fun j => 1-y j)]

private def masks (m b : ℕ) (σ : Perm (Fin (m+b))) :
    (Projection.Mask m × Projection.Mask b) ≃ Projection.Mask (m+b) where
  toFun p := Fin.append p.1 p.2 ∘ σ.symm
  invFun ε := (fun i => ε (σ (Fin.castAdd b i)),fun j => ε (σ (Fin.natAdd m j)))
  left_inv p := by ext i <;> simp
  right_inv ε := by
    funext l
    obtain ⟨i,rfl⟩:=σ.surjective l
    simp only [Function.comp_apply,Equiv.symm_apply_apply]
    refine Fin.addCases (fun a => ?_) (fun a => ?_) i <;> simp

private theorem split_sign (σ : Perm (Fin (m+b))) (p : Projection.Mask m × Projection.Mask b) :
    GogRowTransfer.signedMask (K:=K) (masks m b σ p) =
      GogRowTransfer.signedMask p.1 * GogRowTransfer.signedMask p.2 := by
  rw [GogRowTransfer.signedMask,show (∏ i : Fin (m+b), (MagogDeterminant.sign (masks m b σ p i):K)) =
      ∏ j : Fin (m+b), (MagogDeterminant.sign (Fin.append p.1 p.2 j):K) from
      Equiv.prod_comp σ.symm (fun j => (MagogDeterminant.sign (Fin.append p.1 p.2 j):K)),Fin.prod_univ_add]
  simp only [Fin.append_left,Fin.append_right,GogRowTransfer.signedMask]

private def tailIdx (ι : Fin (m+b) ↪ Fin N) (σ : Perm (Fin (m+b))) : Fin b ↪ Fin N :=
  (Fin.natAddEmb m).trans (σ.toEmbedding.trans ι)
private def preIdx (ι : Fin (m+b) ↪ Fin N) (σ : Perm (Fin (m+b))) : Fin m ↪ Fin N :=
  (Fin.castAddEmb b).trans (σ.toEmbedding.trans ι)

private theorem split_pre (ι : Fin (m+b) ↪ Fin N) (σ : Perm (Fin (m+b))) (p : Projection.Mask m × Projection.Mask b) :
    pre (arm ι (masks m b σ p) ∘ σ) = arm (preIdx ι σ) p.1 := by
  funext i
  simp [pre,arm,masks,preIdx]
private theorem split_suf (ι : Fin (m+b) ↪ Fin N) (σ : Perm (Fin (m+b))) (p : Projection.Mask m × Projection.Mask b) :
    suf (arm ι (masks m b σ p) ∘ σ) = arm (tailIdx ι σ) p.2 := by
  funext i
  simp [suf,arm,masks,tailIdx]

/-- A cutoff stratum of length at least two vanishes inside the original
full permutation and reflection sums, with any fixed-prefix weight. -/
theorem full_long_tail (ι : Fin (m+b) ↪ Fin N) (G : (Fin m → Marked N) → Marked N)
    (q : Marked N) (hb : 2≤b) :
    (∑ ε : Projection.Mask (m+b), GogRowTransfer.signedMask ε *
      FH.asym (fun y => G (pre y) * (cross (pre y) (suf y)*tailFactor q (suf y)) *
        (scatter b (suf y)*geom b (suf y))) (arm ι ε)) = 0 := by
  letI : CharZero (Marked N) := charZero_of_injective_ringHom
    (((MarkedRegularity.embed N).comp (RationalTowerResidue.ground ℚ N)).injective)
  let H := fun (u : Fin m → Marked N) (y : Fin b → Marked N) => G u*(cross u y*tailFactor q y)
  have avg (ε : Projection.Mask (m+b)) := suffix_asym m b (arm ι ε) H (fun u y τ => by
    dsimp [H];rw [factors_perm]) (fun y => scatter b y*geom b y)
  apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr b.factorial_ne_zero : (b.factorial:Marked N)≠0)
  rw [mul_zero,mul_sum]
  change (∑ ε, (b.factorial:Marked N)*(GogRowTransfer.signedMask ε*FH.asym _ (arm ι ε)))=0
  have replace (ε : Projection.Mask (m+b)) :
      (b.factorial:Marked N)*FH.asym (fun y => G (pre y)*(cross (pre y) (suf y)*tailFactor q (suf y))*
        (scatter b (suf y)*geom b (suf y))) (arm ι ε) =
        FH.asym (fun y => H (pre y) (suf y)*U (suf y)) (arm ι ε) := avg ε
  simp_rw [mul_left_comm (b.factorial:Marked N),replace]
  simp only [FH.asym,mul_sum]
  rw [sum_comm]
  apply sum_eq_zero
  intro σ _
  rw [←(masks m b σ).sum_comp,Fintype.sum_prod_type]
  apply sum_eq_zero
  intro α _
  simp_rw [split_sign,split_pre,split_suf]
  let u := arm (preIdx ι σ) α
  let e := tailIdx ι σ
  have tail := full_tail_sum u e hb q
  change (∑ ε, GogRowTransfer.signedMask ε*(cross u (arm e ε)*unrestrictedTail (arm e ε) q))=0 at tail
  calc
    _ = (GogRowTransfer.signedMask α*FH.sign σ*G u) *
      (∑ ε, GogRowTransfer.signedMask ε*(cross u (arm e ε)*unrestrictedTail (arm e ε) q)) := by
      rw [mul_sum]
      apply sum_congr rfl;intro ε _
      change (GogRowTransfer.signedMask α*GogRowTransfer.signedMask ε) *
        (FH.sign σ*(H u (arm e ε) * U (arm e ε))) = _
      unfold H unrestrictedTail tailFactor
      ring
    _ = 0 := by rw [tail,mul_zero]

/-- The actual weighted finite endpoint minus the unrestricted geometric
tail for one remaining spectral coordinate. -/
def wallDifference (B : ℕ) (q t : K) :=
  (t^B)⁻¹*(1-q*t)*(1-t)*(q*t^B-t^B/(1-t))

/-- The singleton cutoff stratum cancels after the global permutation and
reflection sums. The finite right-boundary mark is present in wallDifference. -/
theorem full_one_tail (ι : Fin (m+1) ↪ Fin N) (G : (Fin m → Marked N) → Marked N)
    (B : ℕ) (q : Marked N) :
    (∑ ε : Projection.Mask (m+1), GogRowTransfer.signedMask ε *
      FH.asym (fun y => G (pre y)*cross (pre y) (suf y)*wallDifference B q (suf y 0)) (arm ι ε))=0 := by
  simp only [FH.asym,mul_sum]
  rw [sum_comm]
  apply sum_eq_zero
  intro σ _
  rw [←(masks m 1 σ).sum_comp,Fintype.sum_prod_type]
  apply sum_eq_zero
  intro α _
  simp_rw [split_sign,split_pre,split_suf]
  let u := arm (preIdx ι σ) α
  let e := tailIdx ι σ
  let t := ConcreteWeight.z N (e 0)
  let f := fun y => (∏ i, D (u i) y*E (u i) y)*wallDifference B q y
  have zero : f t-f (1-t)=0 := GogFaceWallTail.one_tail_cancellation u B q t
    (MarkedRegularity.branch_ne_zero _ false) (MarkedRegularity.branch_ne_zero _ true)
  let ev := (Equiv.funUnique (Fin 1) Bool).symm
  calc
    _ = ∑ ε : Projection.Mask 1, (GogRowTransfer.signedMask α*FH.sign σ*G u) *
        (MagogDeterminant.sign (ε 0)*f (branch t (ε 0))) := by
      apply sum_congr rfl;intro ε _
      change (GogRowTransfer.signedMask α*GogRowTransfer.signedMask ε)*
        (FH.sign σ*(G u*cross u (arm e ε)*wallDifference B q (arm e ε 0))) = _
      simp only [cross,Fin.prod_univ_one,GogRowTransfer.signedMask,f,arm,t]
      ring
    _ = _ := by
      rw [←mul_sum,←ev.sum_comp,Fintype.sum_bool]
      change _*((-1)*f (1-t)+1*f t)=0
      linear_combination (GogRowTransfer.signedMask α*FH.sign σ*G u)*zero

end
end GogMagog.GogFaceWallFold
