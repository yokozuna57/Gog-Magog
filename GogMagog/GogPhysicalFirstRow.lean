import GogMagog.GogCapDecomposition
import GogMagog.GogSharedInitial
import GogMagog.GogFaceWallFold

/-! The actual ordered first-row sum equals two ordinary Q-capped finite
strict-row polynomials, according as the first entry is free or forced to 1.
This is uniform in positive rank of the remaining suffix. -/
namespace GogMagog.GogPhysicalFirstRow
open Finset EndpointCollapse GogPhysicalEnumeration GogPhysicalSplit GogPhysicalTransfer
open GogMarkedRows RowBranching GogCapDecomposition GogRowTransfer GogSpectralPropagation
open private split prepend shift from GogMagog.LittlewoodFinite
noncomputable section
variable {K : Type*} [Field K]

private def ofLabels {w B : ℕ} (p : Labels (w+1) B) : Start w (B:ℤ) := by
  let f := fun j : ℕ => if h : j<w+1 then (↑((p.val ⟨j,h⟩).val):ℤ)+1 else 0
  refine ⟨f,?_,?_,?_,?_⟩
  · intro j h
    have hl := p.property (show (⟨j,by omega⟩:Fin (w+1))<⟨j+1,h⟩ from by exact Nat.lt_succ_self _)
    dsimp only [f]
    rw [dif_pos (by omega),dif_pos h]
    have hval : (p.val ⟨j,by omega⟩).val < (p.val ⟨j+1,h⟩).val := hl
    omega
  · intro j h
    dsimp only [f];rw [dif_pos (by omega)];omega
  · dsimp only [f];rw [dif_pos (by omega)]
    have lim := (p.val (Fin.last w)).isLt
    change (p.val ⟨w,_⟩).val+1 ≤ (B:ℤ)
    omega
  · intro j hj
    exact dif_neg (by omega)

private theorem ofLabels_val {w B : ℕ} (p : Labels (w+1) B) (i : Fin (w+1)) :
    (ofLabels p).val i = (p.val i).val+1 := dif_pos i.isLt

/-- The finite physical starting rows are exactly increasing labels after
subtracting one at every active position. -/
def labelsEquiv (w B : ℕ) : Labels (w+1) B ≃ Start w (B:ℤ) := by
  apply Equiv.ofBijective ofLabels
  constructor
  · intro p q eq
    apply Subtype.ext;funext i;apply Fin.ext
    have h := congrArg (fun r : Start w (B:ℤ) => r.val i) eq
    simp only [ofLabels_val] at h
    omega
  · intro s
    have inc : StrictMono (fun i : Fin (w+1) => s.val i) :=
      Fin.strictMono_iff_lt_succ.mpr (fun j => s.property.1 j (by omega))
    have bounds (i : Fin (w+1)) : 1≤s.val i ∧ s.val i≤B :=
      ⟨s.property.2.1 _ i.is_le,(inc.monotone (Fin.le_last i)).trans s.property.2.2.1⟩
    let u : Fin (w+1) → Fin B := fun i => ⟨(s.val i-1).toNat,by have := bounds i;omega⟩
    let p : Labels (w+1) B := ⟨u,by
      intro i j ij
      have lt := inc ij
      have := bounds i
      have := bounds j
      change s.val i.val < s.val j.val at lt
      change (s.val i.val-1).toNat<(s.val j.val-1).toNat
      omega⟩
    refine ⟨p,Subtype.ext (funext fun j => ?_)⟩
    by_cases hj : j<w+1
    · let i : Fin (w+1) := ⟨j,hj⟩
      have eq := ofLabels_val p i
      have bj := bounds i
      change (ofLabels p).val i=s.val i
      rw [eq]
      change ((s.val i.val-1).toNat:ℤ)+1=s.val i.val
      omega
    · rw [s.property.2.2.2 j (by omega),(ofLabels p).property.2.2.2 j (by omega)]

private theorem row_ordered (w : ℕ) (p : GogMarkedRows.Row) (P : K) (u : Point K) :
    row P w p u =
      (if p 0=1 then GogTransition.firstWave P (u 0) else (u 0:K)^(p 0)) *
      ∏ j : Fin w, (u (j.val+1):K)^(p (j.val+1)) := by
  simp only [row,lead,Pi.add_apply,weight,monomial,←Fin.prod_univ_eq_prod_range,RowBranching.shift]
  rw [Fin.prod_univ_succ]
  simp only [Fin.val_succ,Fin.val_zero]
  by_cases hd : p 0=1
  · simp [headCorrection,hd]; ring
  · simp [headCorrection,hd]

/-- Shared square monomial for both first-entry possibilities. -/
def squares (x : ℕ → K) (k : ℕ) := ∏ i : Fin k, x i^2

private theorem shifted_sum (w B : ℕ) (P Q : K) (u : Point K) (a : Labels (w+1) (B+1)) :
    let s := ofLabels (shift a)
    initialWeight P Q w (B+2:ℕ) s.val * row P w s.val u =
      squares (fun i => (u i:K)) (w+1) *
      ((if (a.val (Fin.last w)).val=B then Q else 1)*∏ i : Fin (w+1),(u i:K)^(a.val i).val) := by
  intro s
  have ev (i : Fin (w+1)) : s.val i=((a.val i).val:ℤ)+2 := by
    rw [show s.val i=(ofLabels (shift a)).val i by rfl,ofLabels_val]
    change ((a.val i).val+1:ℕ)+1=((a.val i).val:ℤ)+2
    push_cast;ring
  have z0 : s.val 0 ≠ 1 := by have hh:=ev 0;change s.val 0=_ at hh;omega
  have endp : s.val w=((B+2:ℕ):ℤ) ↔ (a.val (Fin.last w)).val=B := by
    have hh := ev (Fin.last w);change s.val w=_ at hh;omega
  have mon : RowBranching.weight (w+1) s.val u =
      squares (fun i => (u i:K)) (w+1)*(∏ i : Fin (w+1),(u i:K)^(a.val i).val) := by
    simp only [RowBranching.weight,monomial,←Fin.prod_univ_eq_prod_range,ev,squares,←prod_mul_distrib]
    apply prod_congr rfl;intro i _
    rw [zpow_add₀ (u i).ne_zero,zpow_natCast]
    norm_num [zpow_ofNat];ring
  change initialWeight P Q w (B+2:ℕ) s.val*_=_
  simp only [initialWeight,leftMark,rightMark,if_neg z0,endp,one_mul,row,Pi.add_apply,lead,
    headCorrection,if_neg z0,zero_mul,add_zero,mon]
  ring

private theorem forced_sum (n B : ℕ) (P Q : K) (u : Point K) (a : Labels (n+1) (B+1)) :
    let s := ofLabels (prepend a)
    initialWeight P Q (n+1) (B+2:ℕ) s.val * row P (n+1) s.val u =
      squares (fun i => (u i:K)) (n+2) * (P/(1-P*(1-(u 0:K)))) *
      ((if (a.val (Fin.last n)).val=B then Q else 1)*∏ i : Fin (n+1),(u (i.val+1):K)^(a.val i).val) := by
  intro s
  have z0 : s.val 0=1 := by
    change (ofLabels (prepend a)).val (0:Fin (n+2))=_
    rw [ofLabels_val];simp [prepend]
  have ev (i : Fin (n+1)) : s.val (i.val+1)=((a.val i).val:ℤ)+2 := by
    change (ofLabels (prepend a)).val i.succ=_
    rw [ofLabels_val];simp [prepend];ring
  have endp : s.val (n+1)=((B+2:ℕ):ℤ) ↔ (a.val (Fin.last n)).val=B := by
    have hh := ev (Fin.last n);change s.val (n+1)=_ at hh;omega
  have tail : (∏ i : Fin (n+1),(u (i.val+1):K)^(s.val (i.val+1))) =
      (∏ i : Fin (n+1),(u (i.val+1):K)^2)*(∏ i : Fin (n+1),(u (i.val+1):K)^(a.val i).val) := by
    rw [←prod_mul_distrib]
    apply prod_congr rfl;intro i _
    rw [ev,zpow_add₀ (u _).ne_zero,zpow_natCast]
    norm_num [zpow_ofNat];ring
  rw [row_ordered,if_pos z0,tail]
  simp only [initialWeight,leftMark,rightMark,if_pos z0,endp,GogTransition.firstWave,squares,
    Fin.prod_univ_succ (fun i : Fin (n+2) => (u i:K)^2),Fin.val_zero,Fin.val_succ,div_eq_mul_inv]
  ring

/-- Ordered physical first row, including both boundary marks. No assumptions
on their values are needed. Both Q-capped polynomials use exactly the cap B. -/
theorem physical_caps (n B : ℕ) (P Q : K) (u : Point K) :
    (∑ s : Start (n+1) (B+2:ℕ), initialWeight P Q (n+1) (B+2:ℕ) s.val * row P (n+1) s.val u) =
    squares (fun i => (u i:K)) (n+2) * (cap (fun i => (u i:K)) (n+1) B Q +
      P/(1-P*(1-(u 0:K)))*cap (fun i => (u (i+1):K)) n B Q) := by
  let F := fun s : Start (n+1) (B+2:ℕ) => initialWeight P Q (n+1) (B+2:ℕ) s.val * row P (n+1) s.val u
  change (∑ s,F s)=_
  rw [←(labelsEquiv (n+1) (B+2)).sum_comp F,←(split (n+1) (B+1)).sum_comp,Fintype.sum_sum_type]
  change (∑ a : Labels (n+2) (B+1),F (ofLabels (shift a)))+(∑ a : Labels (n+1) (B+1),F (ofLabels (prepend a)))=_
  simp_rw [show ∀ a : Labels (n+2) (B+1),F (ofLabels (shift a)) = _ from
      fun a => shifted_sum (n+1) B P Q u a,
    show ∀ a : Labels (n+1) (B+1),F (ofLabels (prepend a)) = _ from
      fun a => forced_sum n B P Q u a]
  simp only [GogCapDecomposition.cap,mul_add,mul_sum,mul_assoc]

end
end GogMagog.GogPhysicalFirstRow
