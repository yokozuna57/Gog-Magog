import GogMagog.CompletionBranching
import Mathlib.Algebra.GeomSum
import Mathlib.Tactic.LinearCombination

/-! An all-rank transfer recurrence for the Laurent weight of the actual
strict child rows. The two-step correction removes an adjacent equality. -/
namespace GogMagog.RowBranching
open TerminalCompletion Finset
noncomputable section

def shift {A : Type*} (p : ℕ → A) (j : ℕ) := p (j+1)
abbrev Allowed (k : ℕ) (p : ℕ → ℤ) (t : Bool) :=
  {q : NextRow k p // t=true → 0<k → p 0 < q.val 0}

def headMin (p : ℕ → ℤ) (t : Bool) := p 0 + (if t then 1 else 0)
abbrev Head (p : ℕ → ℤ) (t : Bool) := ↥(Icc (headMin p t) (p 1))

private def head (p : ℕ → ℤ) (t : Bool) {k : ℕ} (q : Allowed (k+1) p t) : Head p t := by
  have h := q.val.property.2.1 0 (by omega)
  refine ⟨q.val.val 0, mem_Icc.mpr ⟨?_,h.2⟩⟩
  cases t with
  | false => simpa [headMin] using h.1
  | true => have e := q.property rfl (by omega); unfold headMin; simp; omega

private def tail (p : ℕ → ℤ) (t : Bool) {k : ℕ} (q : Allowed (k+1) p t) :
    Allowed k (shift p) (decide ((head p t q).val = p 1)) := by
  refine ⟨⟨shift q.val.val,?_,?_,?_⟩,?_⟩
  · intro j hj; exact q.val.property.1 (j+1) (by omega)
  · intro j hj; exact q.val.property.2.1 (j+1) (by omega)
  · intro j hj; exact q.val.property.2.2 (j+1) (by omega)
  · intro hit hk
    have h : q.val.val 0=p 1 := of_decide_eq_true hit
    change p 1<q.val.val 1
    rw [←h]
    exact q.val.property.1 0 (by omega)

private def cons (p : ℕ → ℤ) (t : Bool) {k : ℕ} (a : Head p t)
    (s : Allowed k (shift p) (decide (a.val=p 1))) : Allowed (k+1) p t := by
  let q : ℕ → ℤ := fun j => match j with | 0 => a.val | j+1 => s.val.val j
  have ha := mem_Icc.mp a.property
  refine ⟨⟨q,?_,?_,?_⟩,?_⟩
  · intro j hj
    cases j with
    | zero =>
      change a.val < s.val.val 0
      have lo : p 1≤s.val.val 0 := (s.val.property.2.1 0 (by omega)).1
      by_cases hit : a.val=p 1
      · exact lt_of_le_of_lt ha.2 (s.property (decide_eq_true hit) (by omega))
      · omega
    | succ j => exact s.val.property.1 j (by omega)
  · intro j hj
    cases j with
    | zero => change p 0≤a.val ∧ a.val≤p 1; cases t <;> simp [headMin] at ha <;> omega
    | succ j => exact s.val.property.2.1 j (by omega)
  · intro j hj
    cases j with
    | zero => omega
    | succ j => exact s.val.property.2.2 j (by omega)
  · intro ht _
    change p 0 < a.val
    simp [headMin,ht] at ha
    omega

private def headEquiv (k : ℕ) (p : ℕ → ℤ) (t : Bool) : Allowed (k+1) p t ≃
    Σ a : Head p t, Allowed k (shift p) (decide (a.val=p 1)) where
  toFun q := ⟨head p t q,tail p t q⟩
  invFun q := cons p t q.1 q.2
  left_inv q := by apply Subtype.ext; apply Subtype.ext; funext j; cases j <;> rfl
  right_inv := by rintro ⟨⟨a,ha⟩,⟨⟨q,hq⟩,tq⟩⟩; rfl

variable {K : Type*} [Field K]

/-- The product of the coordinate Laurent monomials of an integral row. -/
def monomial (n : ℕ) (p : ℕ → ℤ) (x : ℕ → K) : K :=
  ∏ i ∈ range n, (x i)^(p i)

theorem monomial_cons (n : ℕ) (p : ℕ → ℤ) (x : ℕ → K) :
    monomial (n+1) p x = x 0 ^ p 0 * monomial n (shift p) (shift x) := by
  rw [monomial,prod_range_succ']
  exact mul_comm _ _

/-- Unnormalized weight sum, optionally excluding the first lower endpoint. -/
def total (n : ℕ) (p : ℕ → ℤ) (x : ℕ → K) (t : Bool) : K :=
  ∑ q : Allowed n p t, monomial n q.val.val x

theorem total_zero (p : ℕ → ℤ) (x : ℕ → K) (t : Bool) : total 0 p x t=1 := by
  let z : Allowed 0 p t := ⟨⟨fun _ => 0,by intro _; omega,by intro _; omega,by simp⟩,by omega⟩
  letI : Unique (Allowed 0 p t) := ⟨⟨z⟩, fun q => by
    apply Subtype.ext; apply Subtype.ext; funext j; exact q.val.property.2.2 j (by omega)⟩
  simp [total,monomial]

theorem total_succ (n : ℕ) (p : ℕ → ℤ) (x : ℕ → K) (t : Bool) :
    total (n+1) p x t =
      ∑ a ∈ Icc (headMin p t) (p 1), x 0 ^ a * total n (shift p) (shift x) (decide (a=p 1)) := by
  classical
  rw [←Finset.sum_attach]
  let f (s : Σ a : Head p t, Allowed n (shift p) (decide (a.val=p 1))) :=
    x 0 ^ s.1.val * monomial n s.2.val.val (shift x)
  calc
    _ = ∑ s, f s := Fintype.sum_equiv (headEquiv n p t) _ _ (fun q => monomial_cons _ _ _)
    _ = _ := by
      rw [Fintype.sum_sigma]
      simp only [f,total,Finset.mul_sum,Finset.attach_eq_univ]

theorem total_eq_children (n : ℕ) (p : ℕ → ℤ) (x : ℕ → K) :
    total n p x false = ∑ q : NextRow n p, monomial n q.val x := by
  let e : Allowed n p false ≃ NextRow n p := ⟨Subtype.val,fun q => ⟨q,by simp⟩,fun _ => rfl,fun _ => rfl⟩
  exact Fintype.sum_equiv e _ _ (fun _ => rfl)

private theorem add_lower (a b : ℤ) (h : a≤b) :
    insert a (Icc (a+1) b) = Icc a b := by
  ext u
  simp only [mem_insert,mem_Icc]; omega

private theorem lower_diff (n : ℕ) (p : ℕ → ℤ) (x : ℕ → K) (hp : p 0 < p 1) :
    total (n+1) p x false = total (n+1) p x true + (x 0)^p 0 * total n (shift p) (shift x) false := by
  rw [total_succ n _ _ false,total_succ n _ _ true]
  simp only [headMin,Bool.false_eq_true,if_false,if_true,add_zero]
  rw [←add_lower _ _ hp.le,sum_insert (by simp)]
  simp [ne_of_lt hp,add_comm]

theorem total_two (n : ℕ) (p : ℕ → ℤ) (x : ℕ → K) (h0 : p 0≤p 1) (h1 : p 1<p 2) :
    total (n+2) p x false = (∑ v ∈ Icc (p 0) (p 1), (x 0)^v) * total (n+1) (shift p) (shift x) false
        - (x 0)^p 1*(x 1)^p 1*total n (shift (shift p)) (shift (shift x)) false := by
  classical
  let F := total (n+1) (shift p) (shift x) false
  let T := total (n+1) (shift p) (shift x) true
  have diff : F=T+(x 1)^p 1*total n (shift (shift p)) (shift (shift x)) false :=
    lower_diff n (shift p) (shift x) h1
  rw [total_succ]
  simp only [headMin,Bool.false_eq_true,if_false,add_zero]
  have id (v : ℤ) : (x 0)^v*total (n+1) (shift p) (shift x) (decide (v=p 1)) =
      (x 0)^v*F + (if v=p 1 then (x 0)^p 1*(T-F) else 0) := by
    by_cases h : v=p 1
    · subst v; simp [T]; ring
    · simp [h,F]
  simp_rw [id]
  rw [sum_add_distrib, ←sum_mul]
  simp only [sum_ite_eq',mem_Icc,h0,le_rfl,and_self,if_true]
  change _ + _ * (T-F) = _ * F - _
  linear_combination -(x 0)^p 1*diff

end
end GogMagog.RowBranching
