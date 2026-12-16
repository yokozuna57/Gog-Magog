import GogMagog.GogFoldPolynomial
import Mathlib.Logic.Equiv.Fin.Basic
import GogMagog.MagogFoldOdd
import GogMagog.OddMarkedCoordinates

/-! Folded-kernel comparison from one unmarked terminal polynomial identity. -/
namespace GogMagog.GogFold
open Finset TowerReduction Reflection ConcreteKernels IOTZProof EvenDeterminants
noncomputable section

def signs (k : ℕ) := ∏ i, (2*ConcreteWeight.z k i-1)
def dV (k : ℕ) := MagogDeterminant.delta (v ∘ ConcreteWeight.z k)
def target (k : ℕ) := (-1:Marked k)^(k.choose 2)*dV k*
  initialFactor (ConcreteWeight.z k) 0 *signs k

private theorem marked_prefactor (k : ℕ) :
    MagogFold.prefactor k = signs k /
      ((∏ i, (v (ConcreteWeight.z k i))^2) *
       (∏ i, boundary (ConcreteWeight.P k) (v (ConcreteWeight.z k i)))) := by
  simp only [MagogFold.prefactor,signs,←Fin.prod_univ_eq_prod_range,
    node_of_lt (Fin.isLt _), prod_div_distrib,prod_mul_distrib]

private theorem vand_coords (k : ℕ) : vand k (fun i => v (node k i))=dV k := by
  simp only [vand, pair_fin,dV,MagogDeterminant.delta,node_of_lt (Fin.isLt _),Function.comp_apply]

private theorem pair_coords (k : ℕ) :
    pairProd k (fun i j => V (v (node k i)) (v (node k j)))=
    pair (v ∘ ConcreteWeight.z k) V := by
  simp only [pair_fin,node_of_lt (Fin.isLt _),pair,Function.comp_apply]

private theorem dv_ne_zero (k : ℕ) : dV k ≠ 0 := by
  unfold dV MagogDeterminant.delta
  apply prod_ne_zero_iff.mpr; intro i _
  apply prod_ne_zero_iff.mpr; intro j hj
  exact sub_ne_zero.mpr ((two_nodes i j (mem_Ioi.mp hj).ne).1).symm

open private boundary_ne_zero from GogMagog.EvenReflection

private theorem compare_scalars (k : ℕ) (pf : Marked k)
    (folded : Projection.alternant (maskAction k) (kernel .magog k) = MagogFold.prefactor k * pf)
    (e : let y := fun i => v (node k i)
         (-1:Marked k)^(k.choose 2)*pairProd k (fun i j => V (y i) (y j)) / vand k y * pf =
          initialFactor (ConcreteWeight.z k) 0 * initialNumerator (ConcreteWeight.z k) (ConcreteWeight.P k)) :
    denominator (ConcreteWeight.z k) * Projection.alternant (maskAction k) (kernel .magog k) =
      initialFactor (ConcreteWeight.z k) (ConcreteWeight.P k) * target k := by
  dsimp only at e
  let z := ConcreteWeight.z k
  let p := ConcreteWeight.P k
  let T := ∏ i, (v (z i))^2
  let B := ∏ i, boundary p (v (z i))
  let Vp := pair (v ∘ z) V
  let d := dV k
  let c := (-1:Marked k)^(k.choose 2)
  have tb : T≠0 := prod_ne_zero_iff.mpr (fun i _ => pow_ne_zero _ (coordinate_v_ne i))
  have bb : B≠0 := prod_ne_zero_iff.mpr (fun i _ => boundary_ne_zero i)
  have dd : d≠0 := dv_ne_zero k
  have ss : c*c=1 := by dsimp [c]; rw [←mul_pow]; simp
  rw [vand_coords,pair_coords] at e
  change c*Vp/d*pf = initialFactor z 0 * (initialFactor z p*B) at e
  have fact : Vp*pf = c*d*initialFactor z 0 * initialFactor z p * B := by
    field_simp only [dd] at e
    linear_combination c*e - Vp*pf*ss
  rw [folded,marked_prefactor]
  change (T*Vp)*(signs k/(T*B)*pf) = initialFactor z p*(c*d*initialFactor z 0*signs k)
  rw [div_eq_mul_inv, mul_inv_rev]
  calc
    _ = (T*T⁻¹)*(Vp*pf)*B⁻¹*signs k := by ring
    _ = initialFactor z p*(c*d*initialFactor z 0*signs k) := by
      rw [mul_inv_cancel₀ tb,one_mul,fact]
      field_simp [bb]; ring

theorem cleared_magog_even (r : ℕ) (hr : 0<r) :
    let k := 2*r
    denominator (ConcreteWeight.z k) * Projection.alternant (maskAction k) (kernel .magog k) =
      initialFactor (ConcreteWeight.z k) (ConcreteWeight.P k) * target k :=
  compare_scalars _ _ (MagogFold.folded_even r) (A6_marked_coordinates r hr)

/-- The folded Magog side, in the same denominator as the endpoint polynomial,
for every strictly positive width, including the odd bordered Pfaffian. -/
theorem cleared_magog (k : ℕ) (hk : 0<k) :
    denominator (ConcreteWeight.z k) * Projection.alternant (maskAction k) (kernel .magog k) =
      initialFactor (ConcreteWeight.z k) (ConcreteWeight.P k) * target k := by
  rcases Nat.even_or_odd k with ⟨r,hr⟩|⟨r,hr⟩
  · rw [show k=2*r by omega]
    exact cleared_magog_even r (by omega)
  · rw [show k=2*r+1 by omega]
    exact compare_scalars _ _ (MagogFold.folded_odd r) (A6_marked_odd_coordinates r)

/-- In every width, the terminal polynomial (A8) implies the full marked
kernel comparison (A9). P is absent from the remaining identity. -/
theorem folded_of_terminal (n : ℕ)
    (h8 : reflectedSum (ConcreteWeight.z (n+1)) (ConcreteWeight.Q (n+1))=target (n+1)) :
    Projection.alternant (maskAction (n+1)) (kernel .gog (n+1)) =
      Projection.alternant (maskAction (n+1)) (kernel .magog (n+1)) := by
  apply mul_left_cancel₀ (denominator_ne_zero (n+1))
  rw [folded_gog_all _ (by omega),mul_left_comm,clear_alternant,h8,cleared_magog _ (by omega)]

end
end GogMagog.GogFold
