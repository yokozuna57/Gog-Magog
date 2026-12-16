import GogMagog.IOTZDet

/-! A degree bound for a moving node in the two-block determinant, and its
Lagrange interpolation on the remaining nodes. -/
namespace GogMagog.IOTZProof
open Matrix Finset Polynomial Lagrange
noncomputable section
variable {K : Type*} [Field K]

private def rowPoly {r : ℕ} (a b : K) : Col r → K[X] :=
  Sum.elim (fun j => C a * X^j.val) (fun j => C b * X^j.val)

private theorem rowPoly_eval {r : ℕ} (a b z : K) (i : Col r) :
    (rowPoly a b i).eval z = row z a b i := by
  cases i <;> simp [rowPoly,row]

private theorem rowPoly_bound {r : ℕ} (a b : K) (i : Col (r+1)) :
    (rowPoly a b i).natDegree ≤ r := by
  rcases i with i|i <;> exact (natDegree_C_mul_le _ _).trans <|
    (natDegree_X_pow_le _).trans (Nat.le_of_lt_succ i.isLt)

/-- With the other rows fixed, one alternant is a polynomial of degree ≤ r
in the selected coordinate for a matrix of order 2(r+1). -/
theorem det_polynomial {r : ℕ} (s : Col (r+1) → ℕ) (hs : Function.Injective s)
    (u : Col (r+1)) (x a b : ℕ → K) :
    ∃ F : K[X], F.natDegree ≤ r ∧ ∀ z,
      F.eval z = (mat s (Function.update x (s u) z) a b).det := by
  classical
  let k (p : Equiv.Perm (Col (r+1))) := p.symm u
  let w (p : Equiv.Perm (Col (r+1))) : K :=
    ((Equiv.Perm.sign p : ℤ) : K) * ∏ i ∈ univ.erase (k p), mat s x a b (p i) i
  let term (p : Equiv.Perm (Col (r+1))) := C (w p) * rowPoly (a (s u)) (b (s u)) (k p)
  refine ⟨∑ p, term p, natDegree_sum_le_of_forall_le univ term (fun p _ =>
    (natDegree_C_mul_le _ _).trans (rowPoly_bound _ _ _)), ?_⟩
  intro z
  rw [eval_finset_sum,det_apply']
  apply sum_congr rfl
  intro p _
  rw [←mul_prod_erase univ (fun i => mat s (Function.update x (s u) z) a b (p i) i) (mem_univ (k p))]
  have stable : ∀ i ∈ univ.erase (k p), mat s (Function.update x (s u) z) a b (p i) i =
      mat s x a b (p i) i := by
    intro i hi
    have ne : s (p i) ≠ s u := fun h => (mem_erase.mp hi).1 (p.apply_eq_iff_eq_symm_apply.mp (hs h))
    simp [mat,Function.update_of_ne ne]
  rw [prod_congr rfl stable]
  simp only [term,w,eval_mul,eval_C,rowPoly_eval,mat,of_apply,k,Equiv.apply_symm_apply,
    Function.update_self]
  ring

/-- Exact interpolation of the determinant product at the other 2r+1 nodes. -/
theorem pair_interpolate {r : ℕ} (s : Col (r+1) → ℕ) (hs : Function.Injective s)
    (u : Col (r+1)) (x a b c d : ℕ → K) (nodes : Finset ℕ)
    (size : nodes.card = 2*r+1) (inj : Set.InjOn x nodes) :
    pairDet s x a b c d = ∑ j ∈ nodes,
      pairDet s (Function.update x (s u) (x j)) a b c d *
      ∏ l ∈ nodes.erase j, ((x l - x (s u))/(x l - x j)) := by
  classical
  obtain ⟨F,df,hf⟩ := det_polynomial s hs u x a b
  obtain ⟨G,dg,hg⟩ := det_polynomial s hs u x c d
  let P := F*G
  have de : P.degree < nodes.card := by
    refine lt_of_le_of_lt degree_le_natDegree (WithBot.coe_lt_coe.mpr ?_)
    have := (natDegree_mul_le (p:=F) (q:=G)).trans (Nat.add_le_add df dg)
    change (F*G).natDegree < nodes.card
    omega
  have ev (z : K) : P.eval z = pairDet s (Function.update x (s u) z) a b c d := by
    simp [P,pairDet,hf,hg]
  calc
    _ = P.eval (x (s u)) := by rw [ev,Function.update_eq_self]
    _ = (interpolate nodes x (fun j => P.eval (x j))).eval (x (s u)) :=
      congrArg (Polynomial.eval (x (s u))) (eq_interpolate inj de)
    _ = _ := by
      rw [interpolate_apply,eval_finset_sum]
      apply sum_congr rfl
      intro j _
      simp only [eval_mul,eval_C,ev,Lagrange.basis,eval_prod,basisDivisor,eval_sub,eval_X]
      congr 1
      apply prod_congr rfl
      intro l _
      rw [←neg_div_neg_eq,neg_sub,neg_sub,div_eq_mul_inv]
      ring
end
end GogMagog.IOTZProof
