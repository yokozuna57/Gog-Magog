import GogMagog.EvenDeterminants

/-! Polynomial uniqueness used in the interpolation argument for IOTZ. -/
namespace GogMagog.IOTZInterpolation
open Polynomial Lagrange Finset
variable {K : Type*} [Field K]

/-- Agreement at N distinct nodes determines polynomials of degree < N. -/
theorem equal_of_eval {ι : Type*} [DecidableEq ι]
    (nodes : Finset ι) (x : ι → K) (inj : Set.InjOn x nodes)
    (f g : Polynomial K) (df : f.degree < nodes.card) (dg : g.degree < nodes.card)
    (same : ∀ i ∈ nodes, f.eval (x i) = g.eval (x i)) : f=g := by
  have hf := eq_interpolate_of_eval_eq (r := fun i => g.eval (x i)) inj df same
  have hg := eq_interpolate_of_eval_eq (r := fun i => g.eval (x i)) inj dg (fun _ _ => rfl)
  exact hf.trans hg.symm

end GogMagog.IOTZInterpolation
