import GogMagog.InterlacingRowSum
import GogMagog.ReflectionAlgebra
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! The branching transfer after multiplying by the factors 1-x_i.
Only the k+1 ordered cuts survive adjacent-pair antisymmetrization. -/
namespace GogMagog.RowBranching
open Finset Reflection TerminalCompletion
noncomputable section
variable {K : Type*} [Field K]
abbrev Point (K : Type*) [Field K] := ℕ → Kˣ
abbrev Expr (K : Type*) [Field K] := Point K → K

def atPair (i : ℕ) (x : Point K) (j : ℕ) :=
  if j=i then x (i+1) else if j=i+1 then x i else x j

theorem shift_pair (i : ℕ) (x : Point K) :
    shift (atPair (i+1) x) = atPair i (shift x) := by
  funext j
  simp only [atPair,shift]
  split_ifs <;> first | rfl | omega

private theorem shift_twice (x : Point K) :
    shift (shift (atPair 0 x)) = shift (shift x) := by
  funext j
  simp [shift,atPair]

def lead (g : Kˣ → K) (f : Expr K) : Expr K := fun x => g (x 0)*f (shift x)

def low (p : ℕ → ℤ) (u : Kˣ) : K := (u:K)^(p 0)
def high (p : ℕ → ℤ) (u : Kˣ) : K := -(u:K)^(p 1+1)

def normalize (n : ℕ) (p : ℕ → ℤ) : Expr K := fun x =>
  (∏ i ∈ range n, (1-(x i:K))) * total n p (fun i => (x i:K)) false

/-- Sum over endpoint choices starting in the upper state after cancellation. -/
def upperPart : (n : ℕ) → (ℕ → ℤ) → Expr K
  | 0,_ => 1
  | n+1,p => normalize (n+1) p - lead (low p) (normalize n (shift p))

def upperWord : (n : ℕ) → (ℕ → ℤ) → Expr K
  | 0,_ => 1
  | n+1,p => lead (high p) (upperWord n (shift p))

def cuts : (n : ℕ) → (ℕ → ℤ) → Expr K
  | 0,_ => 1
  | n+1,p => lead (low p) (cuts n (shift p)) + upperWord (n+1) p

private theorem geom (u : Kˣ) (a b : ℤ) (h : a≤b) :
    (1-(u:K))*(∑ v ∈ Icc a b, (u:K)^v) = (u:K)^a-(u:K)^(b+1) := by
  apply Int.le_induction (m:=a) ?_ ?_ b h
  · simp [zpow_add₀ u.ne_zero]; ring
  · intro v hv ih
    have e : Icc a (v+1) = insert (v+1) (Icc a v) := by ext j; simp; omega
    rw [e,sum_insert (by simp),mul_add,ih,zpow_add₀ u.ne_zero (v+1) 1,zpow_one]
    ring

private theorem upper_one (p : ℕ → ℤ) (hp : p 0≤p 1) :
    upperPart 1 p = (upperWord 1 p : Expr K) := by
  funext x
  simp only [upperPart,upperWord,lead,normalize,total_zero,Pi.sub_apply,Pi.one_apply,prod_range_one,prod_range_zero,one_mul,mul_one,high,low]
  rw [total_succ]
  simp only [total_zero,mul_one,headMin,Bool.false_eq_true,if_false,add_zero,
    upperWord,lead,high,Pi.one_apply]
  rw [show (0+1:ℕ)=1 from rfl,prod_range_one,geom _ _ _ hp]
  ring

/-- The symmetric coefficient left after the free UL term and the collision
correction have been combined. -/
def collision (n : ℕ) (p : ℕ → ℤ) : Expr K := fun x =>
  D (x 1:K) (x 0:K) * ( -((x 0:K)*(x 1:K))^(p 1) *
    normalize n (shift (shift p)) (shift (shift x)) )

private theorem upper_two (n : ℕ) (p : ℕ → ℤ) (h0 : p 0≤p 1) (h1 : p 1<p 2) :
    upperPart (n+2) p = lead (high p) (upperPart (n+1) (shift p)) + (collision n p : Expr K) := by
  funext x
  simp only [upperPart,Pi.sub_apply,Pi.add_apply,lead,low,high,normalize,collision,shift]
  rw [prod_range_succ' (fun i => 1-(x i:K)) (n+1),
    prod_range_succ' (fun i => 1-(x (i+1):K)) n,total_two n p _ h0 h1]
  have g := geom (x 0) _ _ h0
  simp only [mul_zpow,zpow_add₀ (x 0).ne_zero (p 1) 1,zpow_one,shift] at *
  unfold D
  let P := ∏ i ∈ range n, (1-(x (i+1+1):K))
  let F := total (n+1) (shift p) (shift (fun i => (x i:K))) false
  let T := total n (shift (shift p)) (shift (shift (fun i => (x i:K)))) false
  let u : K := x 0
  let v : K := x 1
  let S := ∑ a ∈ Icc (p 0) (p 1), u^a
  change P*(1-v)*(1-u)*(S*F - u^(p 1)*v^(p 1)*T) - u^(p 0)*(P*(1-v)*F)
    = -(u^(p 1)*u)*(P*(1-v)*F - v^(p 1)*(P*T)) +
      (1-v+v*u)*(-(u^(p 1)*v^(p 1))*(P*T))
  change (1-u)*S = u^(p 0)-u^(p 1)*u at g
  linear_combination P*(1-v)*F*g

/-- An additive functional carrying the adjacent exchange relations of
the scattering-weighted antisymmetrizer. -/
def Exchanges (n : ℕ) (A : Expr K →+ K) : Prop :=
  ∀ i, i+1<n → ∀ f : Expr K, (∀ x, f (atPair i x)=f x) →
    A (fun x => D (x (i+1):K) (x i:K) * f x)=0

def push (g : Kˣ → K) (A : Expr K →+ K) : Expr K →+ K where
  toFun f := A (lead g f)
  map_zero' := by change A (lead g 0)=_; rw [show lead g 0=0 by funext; simp [lead], A.map_zero]
  map_add' f h := by
    change A (lead g (f+h))=_
    rw [show lead g (f+h)=lead g f+lead g h by funext x; simp [lead,mul_add], A.map_add]

private theorem push_exchanges (g : Kˣ → K) {A : Expr K →+ K} {n : ℕ}
    (h : Exchanges (n+1) A) : Exchanges n (push g A) := by
  intro i hi f hf
  let v : Expr K := lead g f
  have e := h (i+1) (by omega) v (by
    intro x
    change g (atPair (i+1) x 0) * f (shift (atPair (i+1) x)) = _
    rw [shift_pair,hf]; simp [v,lead,atPair])
  convert e using 1
  change A _=A _
  congr 1
  funext x
  simp [lead,v,shift]; ring

theorem normalize_cuts (n : ℕ) (p : ℕ → ℤ) (sp : RowStrict (n+1) p)
    (A : Expr K →+ K) (ex : Exchanges n A) :
    A (normalize n p)=A (cuts n p) ∧ A (upperPart n p)=A (upperWord n p) := by
  induction n generalizing p A with
  | zero =>
    have z : normalize 0 p = (1 : Expr K) := by funext x; simp [normalize,total_zero]
    rw [z]; exact ⟨rfl,rfl⟩
  | succ n ih =>
    have sp' : RowStrict (n+1) (shift p) := fun j hj => sp (j+1) (by omega)
    have lo := (ih (shift p) sp' (push (low p) A) (push_exchanges _ ex)).1
    have up := (ih (shift p) sp' (push (high p) A) (push_exchanges _ ex)).2
    have hu : A (upperPart (n+1) p) = A (upperWord (n+1) p) := by
      cases n with
      | zero => rw [upper_one p (sp 0 (by omega)).le]
      | succ n =>
        have symm : A (collision n p)=0 := by
          apply ex 0 (by omega)
          intro x
          rw [shift_twice]
          simp [atPair,mul_comm]
        rw [upper_two n p (sp 0 (by omega)).le (sp 1 (by omega)),map_add,symm,add_zero]
        exact up
    refine ⟨?_,hu⟩
    have de : normalize (n+1) p = lead (low p) (normalize n (shift p)) + (upperPart (n+1) p : Expr K) := by
      rw [upperPart,add_sub_cancel]
    rw [de,cuts,map_add,map_add,hu]
    exact congrArg (fun v => v+A (upperWord (n+1) p)) lo

end
end GogMagog.RowBranching
