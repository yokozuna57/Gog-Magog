import GogMagog.ProjectionConvergence

/-! Global endpoint Cauchy projection for genuine completed triangles,
by absolute convergence and regrouping by the first lower row. -/
namespace GogMagog.TerminalProjection
open Finset Equiv RowBranching TerminalCompletion ConfluentCauchy Filter Topology Matrix OrbitRows
noncomputable section

/-- A top row lying immediately above q. -/
abbrev Parent {n : ℕ} (q : Row n) := {s : Row (n+1) //
  ∀ j : ℕ, j<n → s.val j≤q.val j ∧ q.val j≤s.val (j+1)}

private def childRow {n : ℕ} (s : Row (n+1)) (a : NextRow n s.val) : Row n :=
  ⟨a.val,a.property.1,fun j hj => (s.property.2.1 j (by omega)).trans (a.property.2.1 j hj).1,
    a.property.2.2⟩

private def regroup (n : ℕ) : (Σ s : Row (n+1), Σ a : NextRow n s.val, Completion n a.val) ≃
    Σ T : Triangle n, Parent T.1 where
  toFun := fun ⟨s,a,A⟩ => ⟨⟨childRow s a,A⟩,s,a.property.2.1⟩
  invFun := fun ⟨⟨q,A⟩,s⟩ => ⟨s.val,⟨q.val,q.property.1,s.property,q.property.2.2⟩,A⟩
  left_inv := by rintro ⟨s,a,A⟩; rfl
  right_inv := by rintro ⟨⟨q,A⟩,s⟩; rfl

private def grow (n : ℕ) : Triangle (n+1) ≃ Σ T : Triangle n, Parent T.1 :=
  (Equiv.sigmaCongrRight (fun s : Row (n+1) => rowBranchEquiv s.property.1)).trans (regroup n)

private theorem grow_top {n : ℕ} (v : Σ T : Triangle n, Parent T.1) :
    ((grow n).symm v).1 = v.2.val := rfl

private abbrev capped {n : ℕ} (q : Row n) (M : ℕ) :=
  NextRow (n+1) (cap (n+1) (prependZero q.val) (M:ℤ))

private theorem cap_lower {n : ℕ} (q : Row n) (M : ℕ) (i : ℕ) (hi : i<n) :
    cap (n+1) (prependZero q.val) M (i+1)=q.val i := by
  simp [cap,prependZero,show i≠n by omega]

private def includeParent {n : ℕ} (q : Row n) (M : ℕ) (p : capped q M) : Parent q := by
  let row : Row (n+1) := ⟨p.val,p.property.1,by
    intro j hj
    have a := (p.property.2.1 j hj).1
    cases j with
    | zero => simpa [cap,prependZero] using a
    | succ j =>
      rw [cap_lower q M j (by omega)] at a
      exact (q.property.2.1 j (by omega)).trans a,p.property.2.2⟩
  refine ⟨row,?_⟩
  intro j hj
  have u := (p.property.2.1 j (by omega)).2
  have l := (p.property.2.1 (j+1) (by omega)).1
  rw [cap_lower q M j hj] at l u
  exact ⟨u,l⟩

private def encodeCapped {n : ℕ} (q : Row n) (M : ℕ) (s : Parent q) (hs : s.val.val n ≤ M) : capped q M := by
  refine ⟨s.val.val,s.val.property.1,?_,s.val.property.2.2⟩
  intro i hi
  constructor
  · cases i with
    | zero => simpa [cap,prependZero] using s.val.property.2.1 0 (by omega)
    | succ i => rw [cap_lower q M i (by omega)]; exact (s.property i (by omega)).2
  · by_cases h : i=n
    · subst i; simpa [cap] using hs
    · rw [cap_lower q M i (by omega)]; exact (s.property i (by omega)).1

private def includeEmb {n : ℕ} (q : Row n) (M : ℕ) : capped q M ↪ Parent q :=
  ⟨includeParent q M,fun _ _ e => Subtype.ext (congrArg (fun s : Parent q => s.val.val) e)⟩

private def capSet {n : ℕ} (q : Row n) (M : ℕ) := (univ : Finset (capped q M)).map (includeEmb q M)

private theorem capSet_large {n : ℕ} (q : Row n) : Tendsto (capSet q) atTop atTop := by
  classical
  apply tendsto_atTop.mpr
  intro s
  filter_upwards [eventually_ge_atTop (s.sup (fun j : Parent q => (j.val.val n).toNat))] with M hm
  intro j hj
  have le := le_sup (f:=fun j : Parent q => (j.val.val n).toNat) hj
  change (j.val.val n).toNat ≤ _ at le
  apply Finset.mem_map.mpr
  exact ⟨encodeCapped q M j (by omega),mem_univ _,rfl⟩

private theorem pweak {n : ℕ} (q : Row n) : WeakFirst (n+1) (prependZero q.val) := by
  intro i hi
  cases i with
  | zero => simpa [prependZero] using q.property.2.1 0 (by omega)
  | succ j => simpa [prependZero] using q.property.1 j (by omega)

private theorem sum_parents {n : ℕ} (x : Fin (n+1) → ℝˣ) (q : Row n)
    (hx : ∀ i, |(x i:ℝ)|<1) (sum : Summable (fun s : Parent q => psi x s.val.val)) :
    (∏ i, (1-(x i:ℝ))) * (∑' s : Parent q, psi x s.val.val) = psi x (prependZero q.val) := by
  have h := parent_projection_limit x (prependZero q.val) (pweak q)
    (fun i => tendsto_pow_atTop_nhds_zero_of_abs_lt_one (hx i))
  have t := (sum.hasSum.comp (capSet_large q)).const_mul (∏ i, (1-(x i:ℝ)))
  apply tendsto_nhds_unique t
  convert h using 1
  funext M
  change _ * (∑ s ∈ (univ : Finset (capped q M)).map (includeEmb q M), psi x s.val.val)=_
  rw [sum_map]
  rfl

/-- Sum of the actual triangle weights in the absolutely convergent chamber. -/
def total {n : ℕ} (x : Fin n → ℝˣ) := ∑' T : Triangle n, psi x T.1.val

set_option maxHeartbeats 1200000 in
private theorem total_step {n : ℕ} (x : Fin (n+1) → ℝˣ) {r : ℝ}
    (h0 : 0<r) (h1 : r<1) (hx : ∀ i, |(x i:ℝ)|≤r) :
    (∏ i, (1-(x i:ℝ))) * total x =
      ∑ i, firstFactor (fun j => (x j:ℝ)) i * total (x ∘ i.succAbove) := by
  let G (s : Σ T : Triangle n, Parent T.1) := psi x s.2.val.val
  have top (v : Σ T : Triangle n, Parent T.1) : psi x ((grow n).symm v).1.val = G v := by rw [grow_top]
  have summ := (summable_triangles x h0 h1 hx).comp_injective (i:=(grow n).symm) (grow n).symm.injective
  change Summable (fun v => psi x ((grow n).symm v).1.val) at summ
  simp only [top] at summ
  have e : total x = ∑' T : Triangle n, ∑' s : Parent T.1, psi x s.val.val := by
    calc
      _ = ∑' v, G v := by simpa only [top] using ((grow n).symm.tsum_eq (fun T => psi x T.1.val)).symm
      _ = _ := summ.tsum_sigma
  have fixed (T : Triangle n) := sum_parents x T.1 (fun i => (hx i).trans_lt h1) (summ.sigma_factor T)
  rw [e,←tsum_mul_left]
  simp_rw [fixed,psi_prependZero]
  have term (i : Fin (n+1)) : Summable (fun T : Triangle n =>
      firstFactor (fun j => (x j:ℝ)) i * psi (x ∘ i.succAbove) T.1.val) :=
    (summable_triangles _ h0 h1 (fun j => hx (i.succAbove j))).mul_left _
  rw [Summable.tsum_finsetSum (fun i _ => term i)]
  simp only [total,tsum_mul_left]

private theorem group_rows {n : ℕ} (x : Fin n → ℝˣ) {r : ℝ}
    (h0 : 0<r) (h1 : r<1) (hx : ∀ i, |(x i:ℝ)|≤r) :
    total x = ∑' p : Row n, (Nat.card (Completion n p.val):ℝ)*psi x p.val := by
  rw [total,(summable_triangles x h0 h1 hx).tsum_sigma]
  apply tsum_congr; intro p
  simp [tsum_fintype,Nat.card_eq_fintype_card]

private theorem total_eq_det {n : ℕ} (x : Fin n → ℝˣ) {r : ℝ}
    (h0 : 0<r) (h1 : r<1) (hx : ∀ i, |(x i:ℝ)|≤r) :
    total x = (Matrix.of (fun (i j : Fin n) => g (x i:ℝ) j.val)).det := by
  induction n with
  | zero =>
    rw [group_rows x h0 h1 hx]
    simp only [count_empty,Nat.cast_one,one_mul]
    rw [tsum_fintype]
    simp only [Finset.univ_unique,Finset.sum_singleton]
    simp [psi,weightedAlt,scatter,RowBranching.weight,RowBranching.monomial,
      show ∀ σ : Perm (Fin 0), σ=1 from fun σ => Subsingleton.elim _ _]
  | succ n ih =>
    have hz (i : Fin (n+1)) : 1-(x i:ℝ)≠0 := by
      have hi := le_abs_self (x i:ℝ); linarith [hx i]
    apply (mul_right_inj' (prod_ne_zero_iff.mpr (fun i _ => hz i))).mp
    rw [total_step x h0 h1 hx,endpoint_recurrence _ hz]
    apply sum_congr rfl; intro i _
    rw [ih (x ∘ i.succAbove) (fun j => hx _)]
    rfl

end
end GogMagog.TerminalProjection
