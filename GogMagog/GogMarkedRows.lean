import GogMagog.ParentProjection
import GogMagog.GogTransition

/-! The finite transfer of the Gog wave with the left boundary mark, and the
exact right endpoint error before taking its independent reflection. -/
namespace GogMagog.GogMarkedRows
open Finset RowBranching TerminalCompletion
open private headEquiv head tail from GogMagog.InterlacingRowSum
open private upperCoeff cap_words cap_shift from GogMagog.ParentProjection
open private push_exchanges from GogMagog.BranchingCuts
noncomputable section
variable {K : Type*} [Field K]
abbrev Row := ℕ → ℤ

def leftMark (P : K) (p : Row) : K := if p 0=1 then P else 1

def headCorrection (P : K) (p : Row) (u : Kˣ) : K :=
  if p 0=1 then GogTransition.firstWave P (u:K) - u else 0

/-- Marked row monomial; for first entry 1 its first spectral factor is
x²/(1−P(1−x)). The function takes n+1 row entries. -/
def row (P : K) (n : ℕ) (p : Row) : Expr K :=
  weight (n+1) p + lead (headCorrection P p) (weight n (shift p))

def sumRows (P : K) (n : ℕ) (p : Row) : Expr K := fun x =>
  ∑ q : NextRow (n+1) p, leftMark P q.val * row P n q.val x

def den (n : ℕ) (x : Point K) := ∏ i ∈ range n, (1-(x i:K))

private theorem head_sum (n : ℕ) (p : Row) (x : Point K) (p0 : p 0=1) (p1 : 1<p 1) :
    (∑ q : NextRow (n+1) p, if q.val 0=1 then weight n (shift q.val) (shift x) else 0)
      = total n (shift p) (fun j => (x (j+1):K)) false := by
  classical
  let e : NextRow (n+1) p ≃ Allowed (n+1) p false :=
    ⟨fun q => ⟨q,by simp⟩,Subtype.val,fun _ => rfl,fun _ => rfl⟩
  let f (s : Σ a : Head p false, Allowed n (shift p) (decide (a.val=p 1))) :=
    if s.1.val=1 then weight n s.2.val.val (shift x) else 0
  calc
    _ = ∑ s, f s := Fintype.sum_equiv (e.trans (headEquiv n p false)) _ _ (fun q => rfl)
    _ = _ := by
      rw [Fintype.sum_sigma]
      have a : (1:ℤ) ∈ Icc (headMin p false) (p 1) := by simp [headMin,p0,p1.le]
      let a0 : Head p false := ⟨1,a⟩
      rw [sum_eq_single a0]
      · simp only [f,a0,if_true,ne_of_lt p1,decide_false]
        unfold total
        let e' : Allowed n (shift p) (decide ((1:ℤ)=p 1)) ≃ Allowed n (shift p) false :=
          Equiv.subtypeEquivRight (fun q => by simp [ne_of_lt p1])
        exact Fintype.sum_equiv e' _ _ (fun _ => rfl)
      · intro b _ ne
        have h : b.val≠1 := fun h => ne (Subtype.ext h)
        simp [f,h]
      · simp

private theorem finite_left (P : K) (n : ℕ) (p : Row) (x : Point K) (hp : 1≤p 0)
    (sp : p 0<p 1) (reg : 1-P*(1-(x 0:K))≠0) :
    den (n+1) x * sumRows P n p x =
      normalize (n+1) p x + headCorrection P p (x 0)*normalize n (shift p) (shift x) := by
  classical
  let u : K := x 0
  let c : K := P*GogTransition.firstWave P u-u
  have base : total (n+1) p (fun i => (x i:K)) false = ∑ q : NextRow (n+1) p, weight (n+1) q.val x :=
    total_eq_children _ _ _
  have h (q : NextRow (n+1) p) :
      leftMark P q.val * row P n q.val x = weight (n+1) q.val x +
        c*(if q.val 0=1 then weight n (shift q.val) (shift x) else 0) := by
    by_cases he : q.val 0=1
    · have w : weight (n+1) q.val x = u*weight n (shift q.val) (shift x) := by
        change monomial _ _ _=_
        rw [monomial_cons,he,zpow_one];rfl
      simp only [leftMark,row,Pi.add_apply,lead,headCorrection,he,if_true,w]
      dsimp only [c,u]; ring
    · simp [leftMark,row,lead,headCorrection,he]
  unfold sumRows
  simp_rw [h]
  rw [sum_add_distrib,←mul_sum,←base]
  have d : den (n+1) x=(1-u)*den n (shift x) := by
    rw [den,prod_range_succ']; exact mul_comm _ _
  by_cases he : p 0=1
  · rw [head_sum n p x he (by omega)]
    have e : (1-u)*c=GogTransition.firstWave P u-u := by
      change 1-P*(1-u)≠0 at reg
      dsimp only [c,GogTransition.firstWave]; field_simp [reg]; ring
    change _ = den (n+1) x * _ + headCorrection P p (x 0)*(den n (shift x)*_)
    rw [d,headCorrection,if_pos he]
    change (1-u)*den n (shift x)*(_+c*total n (shift p) (fun j => (x (j+1):K)) false) =
      (1-u)*den n (shift x)*_ + (GogTransition.firstWave P u-u)*(den n (shift x)*total n (shift p) (fun j => (x (j+1):K)) false)
    linear_combination den n (shift x)*total n (shift p) (fun j => (x (j+1):K)) false *e
  · have en (q : NextRow (n+1) p) : q.val 0≠1 := by have hh := (q.property.2.1 0 (by omega)).1; omega
    simp [en,headCorrection,he,RowBranching.normalize,den]

private def markedCuts (P : K) (n : ℕ) (p : Row) : Expr K :=
  cuts (n+1) p + lead (headCorrection P p) (cuts n (shift p))

private def markedNormal (P : K) (n : ℕ) (p : Row) : Expr K :=
  RowBranching.normalize (n+1) p + lead (headCorrection P p) (RowBranching.normalize n (shift p))

private theorem normalized (P : K) (n : ℕ) (p : Row) (sp : RowStrict (n+2) p)
    (A : Expr K →+ K) (ex : Exchanges (n+1) A) :
    A (markedNormal P n p) = A (markedCuts P n p) := by
  rw [markedNormal,markedCuts,map_add,map_add,(normalize_cuts _ _ sp _ ex).1]
  congr 1
  exact (normalize_cuts n (shift p) (fun j hj => sp (j+1) (by omega))
    (push (headCorrection P p) A) (push_exchanges _ ex)).1

private theorem upperCoeff_eq (n : ℕ) (p : Row) (x : Point K) :
    upperCoeff n p x = -upperWord n p x := by
  induction n generalizing p x with
  | zero => simp [upperCoeff,upperWord]
  | succ n ih => simp [upperCoeff,upperWord,lead,ih]

private theorem endpoint_eq (n : ℕ) (p : Row) (x : Point K) :
    endpointError n p x = -cuts n p x := by
  induction n generalizing p x with
  | zero => simp [endpointError,cuts]
  | succ n ih => simp [endpointError,cuts,lead,ih,upperCoeff_eq]; ring

private theorem marked_cap (P : K) (n : ℕ) (p : Row) (B : ℤ) (x : Point K) :
    markedCuts P (n+1) (cap (n+2) p B) x =
      row P (n+1) p x - (x (n+1):K)^(B+1)*markedCuts P n p x := by
  have hc : headCorrection P (cap (n+2) p B) (x 0)=headCorrection P p (x 0) := by simp [headCorrection,cap]
  simp only [markedCuts,row,Pi.add_apply,lead,cap_shift,hc,
    (cap_words (n+1) p B x).1,(cap_words n (shift p) B (shift x)).1,endpoint_eq]
  change _ + _ * (_ + (x (n+1):K)^(B+1)*_) = _
  ring

end
end GogMagog.GogMarkedRows
