import GogMagog.BranchingAlternation

/-! Ordered insertions of the spectral value 1, including their permutation signs. -/
namespace GogMagog.RowBranching
open Finset Reflection Equiv TerminalCompletion
noncomputable section
variable {K : Type*} [Field K]

def weight (n : ℕ) (p : ℕ → ℤ) : Expr K := fun x => monomial n p (fun a => (x a:K))

/-- The numerator Ψ for an arbitrary integral row. -/
def psi {n : ℕ} (x : Fin n → Kˣ) (p : ℕ → ℤ) : K := weightedAlt x (weight n p)

private theorem normalized_alt {n : ℕ} (x : Fin n → Kˣ) (p : ℕ → ℤ) :
    weightedAlt x (normalize n p) = (∏ i : Fin n, (1-(x i:K)))* ∑ q : NextRow n p, psi x q.val := by
  have prodEq (σ : Perm (Fin n)) : (∏ i ∈ range n, (1-(coords σ x i:K))) = ∏ i : Fin n, (1-(x i:K)) := by
    rw [←Fin.prod_univ_eq_prod_range]
    simp only [coords,Fin.is_lt,dif_pos,Fin.eta]
    exact Equiv.prod_comp σ (fun i => 1-(x i:K))
  simp only [weightedAlt,AddMonoidHom.coe_mk,ZeroHom.coe_mk,normalize,prodEq,total_eq_children,psi,weight]
  simp only [Finset.mul_sum]
  rw [sum_comm]
  apply sum_congr rfl; intro q _
  apply sum_congr rfl; intro σ _
  ring

end
end GogMagog.RowBranching
