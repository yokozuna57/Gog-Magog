import GogMagog.GogMarkedRows

namespace GogMagog.GogMarkedRows
open Finset RowBranching TerminalCompletion
open private markedNormal markedCuts finite_left normalized marked_cap from GogMagog.GogMarkedRows
noncomputable section
variable {K : Type*} [Field K]

private def take (n : ℕ) (p : Row) (j : ℕ) : ℤ := if j<n then p j else 0
private def snoc (n : ℕ) (p : Row) (B : ℤ) (j : ℕ) : ℤ := if j=n then B else p j

private def hitEquiv (n : ℕ) (p : Row) (B : ℤ) (hB : p n<B) :
    {q : NextRow (n+1) (cap (n+1) p B) // q.val n=B} ≃ NextRow n p where
  toFun q := ⟨take n q.val.val,by
    refine ⟨?_,?_,?_⟩
    · intro i hi; simpa [take,hi,show i<n by omega] using q.val.property.1 i (by omega)
    · intro i hi
      have e := q.val.property.2.1 i (by omega)
      simpa [cap,take,hi,hi.ne,show i≠n+1 by omega,show i+1≠n+1 by omega] using e
    · intro i hi; simp [take,Nat.not_lt.mpr hi]⟩
  invFun q := ⟨⟨snoc n q.val B,by
    refine ⟨?_,?_,?_⟩
    · intro i hi
      by_cases eq : i+1=n
      · have h := (q.property.2.1 i (by omega)).2
        rw [eq] at h; simpa [snoc,eq,show i≠n by omega] using h.trans_lt hB
      · simpa [snoc,eq,show i≠n by omega] using q.property.1 i (by omega)
    · intro i hi
      by_cases eq : i=n
      · subst i; simp [snoc,cap,hB.le]
      · simpa [cap,snoc,eq,show i≠n+1 by omega,show i+1≠n+1 by omega] using q.property.2.1 i (by omega)
    · intro i hi; simp [snoc,show i≠n by omega,q.property.2.2 i (by omega)]⟩,by simp [snoc]⟩
  left_inv q := by
    apply Subtype.ext; apply Subtype.ext; funext j
    by_cases hj : j=n
    · subst j; simpa [snoc] using q.property.symm
    · by_cases h : j<n
      · simp [snoc,take,h,hj]
      · simp [snoc,take,h,hj,q.val.property.2.2 j (by omega)]
  right_inv q := by
    apply Subtype.ext; funext i
    by_cases h : i<n
    · simp [snoc,take,h,show i≠n by omega]
    · simp [take,h,q.property.2.2 i (by omega)]

private theorem weight_take (n : ℕ) (p : Row) (x : Point K) :
    weight (n+1) p x = weight n (take n p) x*(x n:K)^(p n) := by
  simp only [weight,monomial,prod_range_succ]
  congr 1
  apply prod_congr rfl; intro j hj
  simp [take,mem_range.mp hj]

private theorem row_take (P : K) (n : ℕ) (p : Row) (x : Point K) :
    row P (n+1) p x = row P n (take (n+1) p) x * (x (n+1):K)^(p (n+1)) := by
  have sh : shift (take (n+1) p) = take n (shift p) := by funext j; simp [take,shift]
  have he : headCorrection P (take (n+1) p) (x 0)=headCorrection P p (x 0) := by simp [headCorrection,take]
  simp only [row,Pi.add_apply,lead,weight_take (n+1) p x,weight_take n (shift p) (shift x),sh,he,shift]
  ring

def rightMark (Q : K) (a b : ℤ) : K := if a=b then Q else 1

/-- The genuine doubly marked finite sum from a width-(n+2) row at right wall
B−1 to a row of the same width at wall B. -/
def cappedSum (P Q : K) (n : ℕ) (p : Row) (B : ℤ) : Expr K := fun x =>
  ∑ q : NextRow (n+2) (cap (n+2) p B),
    leftMark P q.val * rightMark Q (q.val (n+1)) B * row P (n+1) q.val x

private theorem split_cap (P Q : K) (n : ℕ) (p : Row) (B : ℤ) (hB : p (n+1)<B)
    (x : Point K) : cappedSum P Q n p B x = sumRows P (n+1) (cap (n+2) p B) x +
      (Q-1)*((x (n+1):K)^B*sumRows P n p x) := by
  classical
  let F (q : NextRow (n+2) (cap (n+2) p B)) := leftMark P q.val * row P (n+1) q.val x
  let H (q : NextRow (n+2) (cap (n+2) p B)) := q.val (n+1)=B
  have entry (q : NextRow (n+2) (cap (n+2) p B)) :
      leftMark P q.val * rightMark Q (q.val (n+1)) B * row P (n+1) q.val x =
        F q + (Q-1)*(if H q then F q else 0) := by
    by_cases h : H q <;> simp_all [F,rightMark,H]
    ring
  simp only [cappedSum,entry,sum_add_distrib,←mul_sum]
  congr 2
  rw [←Finset.sum_filter,←Finset.sum_subtype_eq_sum_filter]
  rw [Finset.subtype_univ,sumRows,mul_sum]
  apply Fintype.sum_equiv (hitEquiv (n+1) p B hB)
  intro q
  have h := row_take P n q.val.val x
  rw [q.property] at h
  change leftMark P q.val.val * _ = _ * (leftMark P (take (n+1) q.val.val) * _)
  rw [h]
  simp [hitEquiv,leftMark,take,mul_comm,mul_left_comm]

private def post (j : ℕ) (g : Kˣ → K) (A : Expr K →+ K) : Expr K →+ K where
  toFun f := A (fun x => g (x j)*f x)
  map_zero' := by change A (fun x => _ * (0:K))=_; rw [show (fun x : Point K => g (x j)*(0:K))=0 by funext; simp];exact A.map_zero
  map_add' f t := by change A _=A _+A _; rw [←map_add]; congr 1; funext; simp [mul_add]

private theorem post_ex {j : ℕ} {A : Expr K →+ K} (ex : Exchanges (j+1) A) (g : Kˣ → K) :
    Exchanges j (post j g A) := by
  intro i hi f hf
  change A _=0
  convert ex i (by omega) (fun x => g (x j)*f x) (fun x => by
    dsimp only; rw [hf]; simp [atPair,show j≠i by omega,show j≠i+1 by omega]) using 2
  funext; ring

private theorem strict_cap {n : ℕ} {p : Row} {B : ℤ} (sp : RowStrict (n+1) p) (hB : p n<B) :
    RowStrict (n+2) (cap (n+1) p B) := by
  intro j hj
  by_cases h : j=n
  · subst j; simp [cap,hB]
  · simp [cap,h,show j≠n+1 by omega,show j+1≠n+1 by omega,sp j (by omega)]

/-- Exact transfer of the two-mark sum before reflection. The endpoint error
is explicitly supported on the last spectral coordinate times a prefix sum. -/
theorem transfer_before_reflection (P Q : K) {n : ℕ} (p : Row) (B : ℤ)
    (sp : RowStrict (n+2) p) (hp : 1≤p 0) (hB : p (n+1)<B)
    (z : Fin (n+2) → Kˣ) (reg : ∀ i,1-P*(1-(z i:K))≠0) :
    weightedAlt z (fun x => den (n+2) x * cappedSum P Q n p B x) =
      weightedAlt z (row P (n+1) p) +
      weightedAlt z (fun x => (x (n+1):K)^B*(Q*(1-(x (n+1):K))-1)*den (n+1) x*sumRows P n p x) := by
  classical
  let C := cap (n+2) p B
  let A := weightedAlt z
  have ex := weightedAlt_exchanges z
  have r (σ : Equiv.Perm (Fin (n+2))) :
      1-P*(1-(coords σ z 0:K))≠0 := by simp [coords,reg]
  have e := normalized P (n+1) C (strict_cap sp hB) A ex
  let g (x : Point K) := (x (n+1):K)^(B+1)
  have e2 := normalized P n p sp (post (n+1) (fun u => (u:K)^(B+1)) A) (post_ex ex _)
  change A (fun x => g x*markedNormal P n p x) = A (fun x => g x*markedCuts P n p x) at e2
  have mc : markedCuts P (n+1) C = row P (n+1) p -
      (fun x => g x*markedCuts P n p x) := by funext x; exact marked_cap P n p B x
  rw [mc,map_sub,←e2] at e
  have norm (σ : Equiv.Perm (Fin (n+2))) :
      markedNormal P n p (coords σ z) = den (n+1) (coords σ z)*sumRows P n p (coords σ z) :=
    (finite_left _ _ _ _ hp (sp 0 (by omega)) (r σ)).symm
  have cnorm (σ : Equiv.Perm (Fin (n+2))) :
      markedNormal P (n+1) C (coords σ z) = den (n+2) (coords σ z)*sumRows P (n+1) C (coords σ z) :=
    (finite_left _ _ _ _ (by simpa [C,cap] using hp) (by simpa [C,cap] using sp 0 (by omega)) (r σ)).symm
  let E := fun x : Point K => (x (n+1):K)^B*(Q*(1-(x (n+1):K))-1)*den (n+1) x*sumRows P n p x
  let R := fun x : Point K => row P (n+1) p x
  suffices h : A (fun x => den (n+2) x * cappedSum P Q n p B x) =
      A (markedNormal P (n+1) C) + A (fun x => g x * markedNormal P n p x) + A E by
    rw [e] at h; simpa [A,E,sub_add_cancel] using h
  rw [←map_add,←map_add]
  apply sum_congr rfl
  intro σ _
  apply congrArg (fun v : K => ((↑(Equiv.Perm.sign σ):ℤ):K) * scatter (n+2) (coords σ z) * v)
  change den _ _ * cappedSum _ _ _ _ _ _ = markedNormal P (n+1) C (coords σ z) +
      g _ * markedNormal P n p (coords σ z) + E _
  rw [cnorm,norm,split_cap P Q n p B hB]
  let x := coords σ z
  have d : den (n+2) x=den (n+1) x*(1-(x (n+1):K)) := by rw [den,prod_range_succ];rfl
  change den (n+2) x*(sumRows P (n+1) C x+_)= den (n+2) x*sumRows P (n+1) C x+g x*(den (n+1) x*sumRows P n p x)+E x
  dsimp only [g,E]
  rw [d,zpow_add₀ (x (n+1)).ne_zero]
  simp only [zpow_one]
  ring

end
end GogMagog.GogMarkedRows
