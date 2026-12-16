import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Tactic.Ring

/-! The boundary-modified Vandermonde determinant of arbitrary order appearing
on the Magog side. The polynomial numerator identity holds even over rings
with zero divisors. The rational specialization only needs nonzero one-body
denominators. -/
namespace GogMagog.MagogDeterminant

open Matrix
open scoped BigOperators Matrix

variable {R : Type*} {n : ℕ}

/-- The last row is unchanged, while each earlier row gains c times its successor. -/
private def shear [CommRing R] (n : Nat) (c : R) : Matrix (Fin (n+1)) (Fin (n+1)) R :=
  .of fun i j => (if i=j then 1 else 0) +
    (if h : i.val < n then (if j=⟨i.val+1,by omega⟩ then c else 0) else 0)

private theorem det_shear [CommRing R] (c : R) : (shear n c).det = 1 := by
  have upper : (shear n c).BlockTriangular id := by
    intro i j hji
    change j < i at hji
    have ne : i ≠ j := (ne_of_lt hji).symm
    simp only [shear, of_apply, if_neg ne, zero_add]
    split
    · split
      · rename_i e
        have e' : j.val = i.val+1 := congrArg Fin.val e
        have := Fin.lt_iff_val_lt_val.mp hji
        omega
      · rfl
    · rfl
  rw [Matrix.det_of_upperTriangular upper]
  apply Finset.prod_eq_one
  intro i _
  by_cases hi : i.val < n
  · have ne : i ≠ (⟨i.val+1,by omega⟩ : Fin (n+1)) := by
      intro eq; have e : i.val=i.val+1 := congrArg Fin.val eq; omega
    simp [shear,hi,ne]
  · simp [shear,hi]

/-- Clearing the last-row denominators produces this matrix for all offsets c. -/
def numerator [CommRing R] (r : Fin (n+1) → R) (c : R) : Matrix (Fin (n+1)) (Fin (n+1)) R :=
  .of fun i j => if i.val < n then (1 + c * r j) * r j ^ i.val else r j ^ i.val

private theorem numerator_factor [CommRing R] (r : Fin (n+1) → R) (c : R) :
    numerator r c = shear n c * (vandermonde r)ᵀ := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, vandermonde_apply, shear, of_apply,
    add_mul, Finset.sum_add_distrib, numerator]
  by_cases h : i.val < n
  · simp [h, ite_mul, pow_succ]; ring
  · simp [h, ite_mul]

theorem numerator_det [CommRing R] (r : Fin (n+1) → R) (c : R) :
    (numerator r c).det = ∏ i, ∏ j ∈ Finset.Ioi i, (r j-r i) := by
  rw [numerator_factor, Matrix.det_mul, det_shear, one_mul, Matrix.det_transpose,
    Matrix.det_vandermonde]

/-- Entries are r_j^i except in the last row, where they are r_j^n/(1+c r_j). -/
def marked [Field R] (r : Fin (n+1) → R) (c : R) : Matrix (Fin (n+1)) (Fin (n+1)) R :=
  .of fun i j => if i.val < n then r j ^ i.val else r j ^ i.val / (1+c*r j)

theorem marked_det [Field R] (r : Fin (n+1) → R) (c : R) (hn : ∀ i, 1+c*r i ≠ 0) :
    (marked r c).det = (∏ i, ∏ j ∈ Finset.Ioi i, (r j-r i)) / (∏ i, (1+c*r i)) := by
  apply (eq_div_iff (Finset.prod_ne_zero_iff.mpr (fun i _ => hn i))).mpr
  rw [mul_comm, ← Matrix.det_mul_row, ← numerator_det r c]
  apply congrArg Matrix.det
  ext i j
  simp only [marked,numerator,Matrix.of_apply]
  split
  · rfl
  · exact mul_div_cancel₀ _ (hn _)

/-- All columns choose their two branches independently. -/
theorem det_column_branches {ι : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    (v : ι → Bool → ι → R) :
    (Matrix.of (fun i j => ∑ b, v j b i)).det =
      ∑ f : ι → Bool, (Matrix.of (fun i j => v j (f j) i)).det := by
  have h := (Matrix.detRowAlternating (n:=ι) (R:=R)).toMultilinearMap.map_sum v
  change (Matrix.of (fun i j => ∑ b, v j b i)).det = _
  calc
    _ = (Matrix.of (fun j i => ∑ b, v j b i)).det := Matrix.det_transpose _
    _ = ∑ f : ι → Bool, (Matrix.of (fun j i => v j (f j) i)).det := by
      simpa only [← Finset.sum_apply] using h
    _ = _ := Finset.sum_congr rfl (fun f _ => (Matrix.det_transpose _).symm)

/-- The branch expansion used in the reflection form of the Magog determinant.
A choice b in column j provides parameter r_j(b) and a column weight w_j(b). -/
theorem marked_branches [Field R] (r w : Fin (n+1) → Bool → R) (c : R)
    (hn : ∀ j b, 1+c*(r j b) ≠ 0) :
    (Matrix.of (fun (i j : Fin (n+1)) => ∑ b : Bool, w j b *
        (if i.val < n then r j b ^ i.val else r j b ^ i.val/(1+c*r j b)))).det =
      ∑ f : Fin (n+1) → Bool, (∏ j, w j (f j)) *
        ((∏ i, ∏ j ∈ Finset.Ioi i, (r j (f j)-r i (f i))) /
          ∏ j, (1+c*r j (f j))) := by
  rw [det_column_branches]
  apply Finset.sum_congr rfl
  intro f _
  change (Matrix.of (fun i j => w j (f j) * marked (fun q => r q (f q)) c i j)).det = _
  rw [Matrix.det_mul_row, marked_det _ _ (fun j => hn j (f j))]

def delta [CommRing R] {k : ℕ} (t : Fin k → R) :=
  ∏ i, ∏ j ∈ Finset.Ioi i, (t j-t i)

private theorem pairs (k : Nat) : (∑ i : Fin k, (Finset.Ioi i).card) = k.choose 2 := by
  have h (i : Fin k) : (Finset.Ioi i).card = i.rev.val := by
    rw [Fin.card_Ioi, Fin.val_rev]; omega
  simp_rw [h]
  calc
    _ = ∑ i : Fin k, i.val := Equiv.sum_comp Fin.revPerm (fun i : Fin k => i.val)
    _ = ∑ i ∈ Finset.range k, i := Fin.sum_univ_eq_sum_range id k
    _ = _ := by rw [Finset.sum_range_id, Nat.choose_two_right]

/-- Exact Vandermonde change of variables, including the orientation sign. -/
theorem delta_ratio [Field R] (t : Fin (n+1) → R) (ht : ∀ i, t i ≠ 0) :
    delta (fun i => (1-t i)/t i) =
      (-1 : R)^((n+1).choose 2) * delta t / ∏ i, (t i)^n := by
  let r (i : Fin (n+1)) := (1 - t i) / t i
  have mat : Matrix.of (fun i j => (t i)^n * vandermonde r i j) =
      projVandermonde (fun i => 1-t i) t := by
    ext i j
    simp only [of_apply, vandermonde_apply, projVandermonde_apply, r, div_pow]
    have e : n = j.val + j.rev.val := by
      simp only [Fin.val_rev]; have := j.isLt; omega
    have hp : (t i)^n = (t i)^j.val * (t i)^j.rev.val :=
      (congrArg (fun x : ℕ => t i ^ x) e).trans (pow_add _ _ _)
    rw [hp]
    field_simp [ht i]
    ring
  apply (eq_div_iff (Finset.prod_ne_zero_iff.mpr (fun i _ => pow_ne_zero _ (ht i)))).mpr
  change delta r * _ = _
  rw [mul_comm, show delta r = (vandermonde r).det by exact (det_vandermonde r).symm,
    ← det_mul_column,mat,det_projVandermonde]
  have dif (i j : Fin (n+1)) : (1-t j)*t i-(1-t i)*t j = -(t j-t i) := by ring
  simp_rw [dif,Finset.prod_neg]
  rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, pairs]
  rfl

end GogMagog.MagogDeterminant
namespace GogMagog.MagogDeterminant
open Matrix
open scoped BigOperators Matrix
variable {R : Type*} [Field R] {n : ℕ}

def branch (z : R) : Bool → R
  | false => z
  | true => 1-z

def sign (b : Bool) : R := if b then -1 else 1
def amp (P t : R) := (1-P*t)*(1-t)/(1-2*t)
def lambda (z : R) := (z*(1-z))⁻¹
def rat (t : R) := (1-t)/t

private theorem branch_invariant (z : R) (b : Bool) : lambda (branch z b) = lambda z := by
  cases b <;> simp [lambda,branch,mul_comm]

private theorem amp_sign (P z : R) (b : Bool) :
    amp P (branch z b) =
      (sign b : R) * (1-P*branch z b)*(1-branch z b)/(1-2*z) := by
  cases b
  · simp [branch,amp,sign]
  · simp only [branch,amp,sign,if_true]
    rw [show (1-2*(1-z)) = -(1-2*z) by ring, div_neg]
    ring

private theorem rat_denom (Q t : R) (ht : t≠0) :
    1 + (1-Q)*rat t = (1-Q+Q*t)/t := by
  unfold rat
  field_simp
  ring

private theorem branch_term {t : R} (ht : t≠0) (hb : 1-t≠0) (n i : Nat)
    (hi : i≤n+1) (d : Int) :
    lambda t ^ (n+1-i) * t^(d-2*(i : Int)) =
      lambda t^(n+1) * t^d * (rat t)^i := by
  have hz : lambda t ≠ 0 := inv_ne_zero (mul_ne_zero ht hb)
  have hi' : t^(2*(i:Int)) = (t^i)^2 := by
    rw [mul_comm, zpow_mul, zpow_natCast, zpow_ofNat]
  simp only [pow_sub₀ _ hz hi, zpow_sub₀ ht, hi', rat, div_pow]
  unfold lambda
  simp only [inv_pow, mul_pow, inv_inv]
  field_simp [ht,hb]
  ring

/-- The one-column contribution before summing the two reflected branches.
Here d=1-m is an integer, so the edge case m=0 uses the same formula. -/
def magogMatrix (z : Fin (n+1) → R) (P Q : R) (d : Int) : Matrix (Fin (n+1)) (Fin (n+1)) R :=
  .of fun i j => ∑ b : Bool,
    let t := branch (z j) b
    lambda (z j)^(n+1-i.val) * t^(d-2*(i.val : Int)) * amp P t *
    (if i.val < n then 1 else t/(1-Q+Q*t))

private theorem rawToBranches (z : Fin (n+1) → R) (P Q : R) (d : Int)
    (hz : ∀ j b, branch (z j) b ≠ 0) :
    magogMatrix z P Q d = Matrix.of (fun i j => ∑ b : Bool,
      let t := branch (z j) b
      (lambda (z j)^(n+1)*amp P t*t^d) *
      (if i.val < n then rat t ^ i.val else rat t ^ i.val/(1+(1-Q)*rat t))) := by
  ext i j
  simp only [magogMatrix,Matrix.of_apply]
  apply Finset.sum_congr rfl
  intro b _
  let t := branch (z j) b
  have ht : t≠0 := hz _ _
  have hb : 1-t ≠ 0 := by
    cases b with
    | false => exact hz _ true
    | true => simpa [t,branch] using hz j false
  have hlam : lambda t = lambda (z j) := branch_invariant _ _
  have bt := branch_term ht hb n i.val (by omega) d
  rw [hlam] at bt
  change lambda (z j)^(n+1-i.val)*t^(d-2*(i.val:Int))*amp P t*
    (if i.val<n then 1 else t/(1-Q+Q*t)) = _
  rw [bt]
  change _ = lambda (z j)^(n+1) * amp P t * t^d *
      (if i.val < n then rat t ^ i.val else rat t ^ i.val/(1+(1-Q)*rat t))
  split
  · ring
  · rw [rat_denom _ _ ht, div_div_eq_mul_div]
    ring
/-- The reflection-alternating form of the Magog determinant, in every rank.
Substitute d=1-m to recover equation (3): the power d+1-n is 3-(m+k)
where k=n+1. No assumption of distinct branches occurs. -/
theorem magog_reflection_det (z : Fin (n+1) → R) (P Q : R) (d : Int)
    (hz : ∀ j b, branch (z j) b ≠ 0)
    (hq : ∀ j b, 1-Q+Q*branch (z j) b ≠ 0) :
    (magogMatrix z P Q d).det =
    ((-1:R)^((n+1).choose 2) * ∏ j, lambda (z j)^(n+1)/(1-2*z j)) *
      ∑ f : Fin (n+1) → Bool,
        let t := fun j => branch (z j) (f j)
        (∏ j, (sign (f j) : R)) * delta t *
        ∏ j, (1-P*t j)*(1-t j)*(t j)^(d+1-(n:Int))/(1-Q+Q*t j) := by
  rw [rawToBranches _ _ _ _ hz]
  have denom (j : Fin (n+1)) (b : Bool) : 1+(1-Q)*rat (branch (z j) b) ≠ 0 := by
    rw [rat_denom _ _ (hz j b)]
    exact div_ne_zero (hq _ _) (hz _ _)
  rw [marked_branches _ _ _ denom, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro f _
  let t := fun j => branch (z j) (f j)
  have h0 (j) : t j ≠ 0 := hz j _
  change (∏ j, lambda (z j)^(n+1)*amp P (t j)*(t j)^d) *
      (delta (fun j => rat (t j)) / ∏ j, (1+(1-Q)*rat (t j))) = _
  rw [show delta (fun j => rat (t j)) = _ from delta_ratio t h0]
  have col (j) :
      ((lambda (z j)^(n+1)*amp P (t j)*(t j)^d)/(t j)^n) /
      (1+(1-Q)*rat (t j)) =
      (lambda (z j)^(n+1)/(1-2*z j))*(sign (f j):R) *
      ((1-P*t j)*(1-t j)*(t j)^(d+1-(n:Int))/(1-Q+Q*t j)) := by
    rw [rat_denom _ _ (h0 j), zpow_sub₀ (h0 j), zpow_add₀ (h0 j), zpow_one, zpow_natCast,
      show amp P (t j) = _ from amp_sign P _ (f j), div_div_eq_mul_div]
    ring
  have many := Finset.prod_congr (s₁ := Finset.univ) rfl (fun j _ => col j)
  simp only [Finset.prod_div_distrib,Finset.prod_mul_distrib] at many
  change _ = ((-1:R)^((n+1).choose 2) * ∏ j, lambda (z j)^(n+1)/(1-2*z j)) *
        ((∏ j, (sign (f j) : R)) * delta t *
        ∏ j, (1-P*t j)*(1-t j)*(t j)^(d+1-(n:Int))/(1-Q+Q*t j))
  simp only [Finset.prod_div_distrib,Finset.prod_mul_distrib]
  calc
    _ = _ := by
      apply Eq.trans _ (congrArg (fun x : R => ((-1:R)^((n+1).choose 2)*delta t)*x) many)
      ring
    _ = _ := by ring
end GogMagog.MagogDeterminant
