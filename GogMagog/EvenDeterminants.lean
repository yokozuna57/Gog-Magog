import GogMagog.SchurReflection
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-! Even-rank comparison (A6) from the Ishikawa–Okada–Tagawa–Zeng
Pfaffian identity and the two determinant representations (A3). -/
namespace GogMagog.EvenDeterminants
open Finset GogMagog.Schur GogMagog.SchurReflection GogMagog.Reflection
variable {K : Type*} [Field K]

def pairProd (n : Nat) (f : Nat → Nat → K) := pairsProduct (range n) f
def vand (n : Nat) (x : Nat → K) := pairProd n (fun i j => x j-x i)
def J (x : K) := (1-x)^3/x^2
def L (t x y : K) := (x-y)*(1+t*x*y)/V x y

theorem pair_succ (n : Nat) (f : Nat → Nat → K) :
    pairProd (n+1) f = (∏ i ∈ range n, f i n)*pairProd n f := by
  unfold pairProd
  have eq : (range (n+1)).erase n = range n := by simp [range_succ]
  rw [pairs_delete (range (n+1)) f n (by simp),eq]
  congr 1
  apply Finset.prod_congr rfl
  intro i hi
  have lt := mem_range.mp hi
  simp [directed,lt, Nat.not_lt.mpr (Nat.le_of_lt lt)]

theorem pair_mul (n : Nat) (f g : Nat → Nat → K) :
    pairProd n (fun i j => f i j*g i j) = pairProd n f*pairProd n g := by
  induction n with
  | zero => simp [pairProd,pairsProduct]
  | succ n ih => simp only [pair_succ,Finset.prod_mul_distrib,ih];ring

theorem pair_const (n : Nat) (a : K) :
    pairProd n (fun _ _ => a) = a^(n.choose 2) := by
  induction n with
  | zero => simp [pairProd,pairsProduct]
  | succ n ih =>
    simp only [pair_succ,Finset.prod_const,Finset.card_range,ih]
    rw [show (n+1).choose 2 = n + n.choose 2 by rw [Nat.choose_succ_succ];simp,pow_add]

theorem pair_vertices (n : Nat) (u : Nat → K) :
    pairProd n (fun i j => u i*u j) = (∏ i ∈ range n,u i)^(n-1) := by
  induction n with
  | zero => simp [pairProd,pairsProduct]
  | succ n ih =>
    rw [pair_succ,ih,Finset.prod_mul_distrib,Finset.prod_const,Finset.card_range,
      Finset.prod_range_succ,mul_pow,Nat.succ_sub_one]
    cases n with
    | zero => simp
    | succ k => simp only [Nat.succ_sub_one,pow_succ];ring

private theorem j_diff (x y : K) (hx : x ≠ 0) (hy : y ≠ 0) :
    (J y-J x)*(x^2*y^2) = -(y-x)*V x y := by
  unfold J
  field_simp [hx,hy]
  unfold V;ring

/-- The Vandermonde change of variables in (A6), including the sign
and every incident vertex factor. -/
theorem vand_J (n : Nat) (v : Nat → K) (hn : ∀ i < n, v i ≠ 0) :
    vand n (fun i => J (v i)) * ((∏ i ∈ range n, v i)^2)^(n-1) =
      (-1:K)^(n.choose 2) * vand n v * pairProd n (fun i j => V (v i) (v j)) := by
  have eq : pairProd n (fun i j => (J (v j)-J (v i))*(v i^2*v j^2)) =
    pairProd n (fun i j => ((-1)*(v j-v i))*V (v i) (v j)) := by
    apply pairs_congr
    intro i hi j hj _
    simpa using j_diff (v i) (v j) (hn i (mem_range.mp hi)) (hn j (mem_range.mp hj))
  rw [pair_mul,pair_vertices,Finset.prod_pow] at eq
  rw [pair_mul,pair_mul,pair_const] at eq
  exact eq

/-- Homogeneous two-block alternant, with columns in the order
a_i X_i^j (0 ≤ j < r), then b_i X_i^j (0 ≤ j < r). -/
noncomputable def alternant (r : Nat) (x a b : Nat → K) : K :=
  Matrix.det (fun i j : Fin (2*r) =>
    if j.val < r then a i * x i ^ j.val else b i * x i ^ (j.val-r))

/-- The general IOTZ identity used in (A4), before any specialization
to v or to the deformation parameter. -/
def IOTZ (r : Nat) (K : Type*) [Field K] : Prop :=
  ∀ x a b c d : Nat → K, (∀ i < 2*r, ∀ j < 2*r, i ≠ j → x i ≠ x j) →
    recursivePf (fun i j =>
      (a i*b j-b i*a j)*(c i*d j-d i*c j)/(x j-x i)) r (range (2*r)) *
      vand (2*r) x = alternant r x a b * alternant r x c d

noncomputable def H (r : Nat) (t : K) (v : Nat → K) : K :=
  alternant r (fun i => J (v i)) (fun i => 1-t*(v i)^2) v

/-- The IOTZ substitution computes the product of the two actual determinants
H(0)H(t) in arbitrary even rank. -/
theorem H_product_of_IOTZ (r : Nat) (hyp : IOTZ r K) (t : K) (v : Nat → K)
    (nonzero : ∀ i < 2*r, v i ≠ 0)
    (distinct : ∀ i < 2*r, ∀ j < 2*r, i ≠ j → J (v i) ≠ J (v j))
    (regular : ∀ i < 2*r, ∀ j < 2*r, i ≠ j → V (v i) (v j) ≠ 0) :
    H r 0 v * H r t v = ((∏ i ∈ range (2*r),v i)^2) *
      recursivePf (fun i j => L t (v i) (v j)) r (range (2*r)) *
      vand (2*r) (fun i => J (v i)) := by
  have I := hyp (fun i => J (v i)) (fun _ => 1) v (fun i => 1-t*(v i)^2) v distinct
  unfold H
  simp only [zero_mul,sub_zero]
  rw [←I]
  congr 1
  have ve := vertex_factors r (range (2*r)) (by simp) (fun i => (v i)^2)
      (fun i j => L t (v i) (v j))
  rw [Finset.prod_pow] at ve
  rw [←ve]
  apply rec_congr
  intro i hi j hj hlt
  replace hi := mem_range.mp hi
  replace hj := mem_range.mp hj
  have hd := sub_ne_zero.mpr (distinct i hi j hj hlt.ne).symm
  have hr := regular i hi j hj hlt.ne
  have h := j_diff (v i) (v j) (nonzero i hi) (nonzero j hj)
  unfold L
  field_simp [hd,hr]
  linear_combination (v j-v i)*(1+t*v i*v j)*h

/-- Draft (A6) for every positive even rank, conditional on the independent
Pfaffian identity (A4) and the two explicit determinant evaluations (A3).
No equality of counts or of the Gog and Magog kernels is assumed. -/
theorem A6_even (r : Nat) (positive : 0 < r) (hyp : IOTZ r K)
    (t : K) (v : Nat → K) (F₀ Nₚ : K)
    (nonzero : ∀ i < 2*r, v i ≠ 0)
    (distinct : ∀ i < 2*r, ∀ j < 2*r, i ≠ j → J (v i) ≠ J (v j))
    (regular : ∀ i < 2*r, ∀ j < 2*r, i ≠ j → V (v i) (v j) ≠ 0)
    (dv : vand (2*r) v ≠ 0)
    (A3_zero : F₀ = (-1:K)^(r*(r-1)/2) * (∏ i ∈ range (2*r),v i)^(2*r-2) /
                    vand (2*r) v * H r 0 v)
    (A3_deformed : Nₚ = (-1:K)^(r*(r-1)/2) * (∏ i ∈ range (2*r),v i)^(2*r-2) /
                    vand (2*r) v * H r t v) :
    (-1:K)^((2*r).choose 2) * pairProd (2*r) (fun i j => V (v i) (v j)) /
      vand (2*r) v * recursivePf (fun i j => L t (v i) (v j)) r (range (2*r))
      = F₀*Nₚ := by
  let B := ∏ i ∈ range (2*r), v i
  let d := vand (2*r) v
  let S : K := (-1)^(r*(r-1)/2)
  let q := recursivePf (fun i j => L t (v i) (v j)) r (range (2*r))
  let D := vand (2*r) (fun i => J (v i))
  let pv := pairProd (2*r) (fun i j => V (v i) (v j))
  let sg : K := (-1)^((2*r).choose 2)
  have dd : d ≠ 0 := dv
  have s2 : S*S = 1 := by unfold S;rw [←mul_pow];simp
  have poweq : B^(2*r-2)*B^(2*r-2)*B^2 = (B^2)^(2*r-1) := by
    rw [←pow_add,←pow_add,←pow_mul]
    congr 1;omega
  have Jc : D*(B^2)^(2*r-1) = sg*d*pv := vand_J _ v nonzero
  have dets : H r 0 v*H r t v = B^2*q*D := H_product_of_IOTZ r hyp t v nonzero distinct regular
  rw [A3_zero,A3_deformed]
  change sg*pv/d*q = (S*B^(2*r-2)/d*H r 0 v)*(S*B^(2*r-2)/d*H r t v)
  field_simp [dd]
  calc
    _ = (sg*d*pv)*q*d := by ring
    _ = (D*(B^2)^(2*r-1))*q*d := by rw [Jc]
    _ = (B^(2*r-2)*B^(2*r-2))*(H r 0 v*H r t v)*d := by rw [dets,←poweq];ring
    _ = (S*S)*(B^(2*r-2)*B^(2*r-2))*(H r 0 v*H r t v)*d := by rw [s2];ring
    _ = _ := by ring

end GogMagog.EvenDeterminants
