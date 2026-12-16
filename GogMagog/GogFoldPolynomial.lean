import GogMagog.EvenReflection
import GogMagog.FormalTerminalProjection

/-! Clearing the invariant denominator of the terminal Gog kernel before folding. -/
namespace GogMagog.GogFold
open Finset TowerReduction ConcreteKernels ConcreteAlternation Reflection
noncomputable section
variable {R K : Type*} [CommRing R] [Field K] {k : ℕ}

def pair (z : Fin k → R) (f : R → R → R) := ∏ i, ∏ j ∈ Ioi i, f (z i) (z j)

def denominator (x : Fin k → R) :=
  (∏ i, (v (x i))^2) * pair (v ∘ x) V

/-- A single oriented summand of the cleared polynomial (A8). -/
def term {n : ℕ} (x : Fin (n+1) → R) (q : R) :=
  (Matrix.of (fun i j : Fin (n+1) => OrbitRows.clearEntry n j.val (x i))).det *
  (∏ i, (x i)^(n+1)*(1-q*(1-x i))) * pair x S

def reflectedSum {n : ℕ} (x : Fin (n+1) → R) (q : R) :=
  ∑ ε : Projection.Mask (n+1), (∏ i, (if ε i then (-1:R) else 1)) *
    term (fun i => if ε i then 1-x i else x i) q

private theorem pair_mul (z : Fin k → R) (f g : R → R → R) :
    pair z (fun a b => f a b * g a b) = pair z f * pair z g := by
  simp only [pair,prod_mul_distrib]

theorem clear_terminal {n : ℕ} (x : Fin (n+1) → K) (q : K)
    (hx : ∀ i,v (x i) ≠ 0)
    (hp : ∀ i j : Fin (n+1), i<j → V (v (x i)) (v (x j)) ≠ 0) :
    denominator x * gogKernel x q = term x q := by
  let d := fun a b : K => E a b * D a b * D b a
  have pv : pair (v ∘ x) V = pair x d * pair x S := by
    rw [←pair_mul]
    unfold pair
    apply prod_congr rfl; intro i _
    apply prod_congr rfl; intro j _
    simp only [Function.comp_apply,←reflected_denominators,d]; ring
  have nz : pair (v ∘ x) V ≠0 := by
    apply prod_ne_zero_iff.mpr; intro i _
    exact prod_ne_zero_iff.mpr (fun j hj => hp i j (mem_Ioi.mp hj))
  have dn : pair x d≠0 := left_ne_zero_of_mul (pv ▸ nz : _)
  have det := fun (i j : Fin (n+1)) => OrbitRows.clearEntry_eval (Fin.is_le j) (x i)
    (right_ne_zero_of_mul (hx i))
  have cr : (Matrix.of (fun i j : Fin (n+1) => OrbitRows.clearEntry n j.val (x i))).det =
      (∏ i, (1-x i)^(n+1))*(Matrix.of (fun i j : Fin (n+1) => OrbitRows.g (x i) j.val)).det := by
    simp_rw [det]
    rw [Matrix.det_mul_column]
    rfl
  let W := fun i : Fin (n+1) => (1-q*(1-x i))
  change ((∏ i,v (x i)^2)*pair (v ∘ x) V) *
    (_/pair x d * ∏ i, (v (x i)^((↑(n+1:ℕ):ℤ)-2)*W i)) = _
  rw [pv,term,cr,Finset.prod_mul_distrib,Finset.prod_mul_distrib]
  have poweq (i : Fin (n+1)) : v (x i)^2*v (x i)^((↑(n+1:ℕ):ℤ)-2) =
      (1-x i)^(n+1)*(x i)^(n+1) := by
    rw [show v (x i)^2=v (x i)^(2:ℤ) by exact (zpow_natCast _ 2).symm,←zpow_add₀ (hx i)]
    rw [show (2:ℤ)+(↑(n+1:ℕ)-2)=(n+1:ℕ) by omega,zpow_natCast,v,bar,mul_pow,mul_comm]
  have prod := Finset.prod_congr (show (univ : Finset (Fin (n+1)))=univ from rfl) (fun i _ => poweq i)
  rw [Finset.prod_mul_distrib,Finset.prod_mul_distrib] at prod
  dsimp only [W]
  field_simp only [dn]
  linear_combination (pair x d * pair x S * (Matrix.of (fun i j : Fin (n+1) => OrbitRows.g (x i) j.val)).det * (∏ i,(1-q*(1-x i)))) * prod

open private mask_v from GogMagog.EvenReflection
open private mask_sign gog_map from GogMagog.ConcreteAlternation

theorem denominator_fixed (ε : Projection.Mask k) :
    maskAction k ε (denominator (ConcreteWeight.z k)) = denominator (ConcreteWeight.z k) := by
  simp only [denominator,pair,Function.comp_apply,V,map_mul,map_add,map_sub,map_pow,
    map_ofNat,map_prod,mask_v]

theorem coordinate_v_ne (i : Fin k) : v (ConcreteWeight.z k i) ≠ 0 :=
  (IOTZProof.node_of_lt i.isLt) ▸ IOTZProof.nonzero_node i.val i.isLt

theorem coordinate_V_ne (i j : Fin k) (ne : i≠j) :
    V (v (ConcreteWeight.z k i)) (v (ConcreteWeight.z k j)) ≠0 := (IOTZProof.two_nodes i j ne).2.2.2

theorem denominator_ne_zero (k : ℕ) : denominator (ConcreteWeight.z k) ≠ 0 :=
  mul_ne_zero (prod_ne_zero_iff.mpr (fun i _ => pow_ne_zero _ (coordinate_v_ne i)))
    (prod_ne_zero_iff.mpr (fun i _ => prod_ne_zero_iff.mpr (fun j hj =>
      coordinate_V_ne i j (mem_Ioi.mp hj).ne)))

private theorem map_term {L : Type*} [Field L] (φ : K →+* L) {n : ℕ} (x : Fin (n+1) → K) (q : K) :
    φ (term x q) = term (fun i => φ (x i)) (φ q) := by
  have hm (a b : K) (j : ℕ) : φ (OrbitRows.hom a b j) = OrbitRows.hom (φ a) (φ b) j := by
    induction j with
    | zero => simp [OrbitRows.hom]
    | succ j ih => simp [OrbitRows.hom,ih]
  simp only [term,pair,S,map_mul,map_sub,map_prod,map_pow,map_one,map_add,RingHom.map_det]
  congr 2
  apply congrArg Matrix.det
  ext i j
  simp [OrbitRows.clearEntry,hm]

theorem clear_alternant (n : ℕ) :
    let k := n+1
    denominator (ConcreteWeight.z k) *
      Projection.alternant (maskAction k) (gogKernel (ConcreteWeight.z k) (ConcreteWeight.Q k)) =
      reflectedSum (ConcreteWeight.z k) (ConcreteWeight.Q k) := by
  dsimp only
  unfold Projection.alternant reflectedSum
  rw [mul_sum]; apply sum_congr rfl; intro ε _
  rw [mask_sign]; rw [mul_left_comm,←denominator_fixed ε,←map_mul,
    clear_terminal _ _ coordinate_v_ne (fun i j h => coordinate_V_ne i j h.ne),map_term,mask_Q]
  simp only [mask_z, MagogDeterminant.sign]
  congr 2
  funext i
  cases ε i <;> rfl

end
end GogMagog.GogFold
