import GogMagog.IOTZPfUpdate

/-! Singular interpolation values of the cleared initial Pfaffian. -/
namespace GogMagog.IOTZProof
open Finset Schur EvenDeterminants Reflection
noncomputable section
variable {K : Type*} [Field K]

/-- If one vertex factor vanishes, the rank-two update is exactly the
bordered cofactor on the remaining odd vertex set. -/
theorem pf_at_zero_vertex [CharZero K] (r : ℕ) (t : Finset ℕ) (size : t.card=2*(r+1))
    (e : ℕ → ℕ → K) (d u : ℕ → K) (i : ℕ) (hi : i∈t) (zero : u i=0) :
    recursivePf (fun j l => u j*u l*e j l+(d j*u l-u j*d l)) (r+1) t =
      cofactorSign t i * d i * (∏ j ∈ t.erase i,u j) *
        del (fun _ => 1) (recursivePf e r) (t.erase i) := by
  let f := fun j l => u j*u l*e j l
  have h (j : ℕ) (hj : j∈t) : del u (recursivePf f r) (t.erase j) =
      (∏ l ∈ t.erase j,u l)*del (fun _ => 1) (recursivePf e r) (t.erase j) := by
    unfold del
    rw [Finset.mul_sum]
    apply sum_congr rfl; intro l hl
    have sz : ((t.erase j).erase l).card=2*r := by
      rw [card_erase_of_mem hl,card_erase_of_mem hj,size]; omega
    rw [SchurReflection.vertex_factors r _ sz]
    rw [←mul_prod_erase (t.erase j) u hl]; ring
  rw [pf_rank_two r t size (fun j l => u j*u l*e j l) d u,
    SchurReflection.vertex_factors _ t size,prod_eq_zero hi zero,zero_mul,zero_add]
  unfold del
  rw [sum_eq_single i]
  · change cofactorSign t i * d i * del u (recursivePf f r) (t.erase i) = _
    rw [h i hi]; simp only [del,mul_one]; ring
  · intro j hj ji
    change _*del u (recursivePf f r) (t.erase j)=0
    rw [h j hj,prod_eq_zero (mem_erase.mpr ⟨ji.symm,hi⟩) zero,zero_mul,mul_zero]
  · simp [hi]

def tailProduct {k : ℕ} (z : Fin k → K) (i : Fin k) : K :=
  ∏ j ∈ univ.erase i,D (z i) (z j)/S (z i) (z j)

def extend {k : ℕ} (z : Fin k → K) (j : ℕ) : K := if h : j<k then z ⟨j,h⟩ else 0

/-- At P=(1-zᵢ)⁻¹ every term is evaluated without division by its vanishing
endpoint factor. What remains is the ordinary *unmarked* odd Pfaffian
with last border 1 on the other labels. -/
theorem numerator_at_node [CharZero K] (r : ℕ) (z : Fin (2*(r+1)) → K)
    (i : Fin (2*(r+1))) (nz : 1-z i≠0) :
    let k := 2*(r+1)
    let t := range k
    let p := (1-z i)⁻¹
    let u := fun j => 1-p*(1-extend z j)
    let e := fun j l => (extend z l-extend z j)/ConcreteKernels.C (extend z j) (extend z l)
    (numeratorPolynomial (r+1) z).eval p =
      factor z * (cofactorSign t i.val * tailProduct z i *
        (∏ j ∈ t.erase i.val, u j) *
        recursivePf (lastEdge k e (fun _ => 1)) (r+1) (insert k (t.erase i.val))) := by
  intro k t p u e
  let d := fun j => p*(1-extend z j)*extend (tailProduct z) j
  have hi : i.val∈t := mem_range.mpr i.isLt
  have us : u i.val=0 := by simp [u,p,extend,i.isLt,nz]
  have ds : d i.val=tailProduct z i := by simp [d,p,extend,i.isLt,nz]
  have sy : t.card=2*(r+1) := card_range _
  have orig := pf_at_zero_vertex r t sy e d u i.val hi us
  have eq := rec_congr (r+1) t (e:=fun j l => (clearedEdge z j l).eval p)
    (f:=fun j l => u j*u l*e j l+(d j*u l-u j*d l)) (by
      intro j hj l hl _
      have jh : j<2*(r+1) := mem_range.mp hj
      have lh : l<2*(r+1) := mem_range.mp hl
      simp only [clearedEdge,dif_pos jh,dif_pos lh,extend,tailProduct,upper,markedPart,
        Polynomial.eval_mul,Polynomial.eval_sub,Polynomial.eval_C,Polynomial.eval_one,
        Polynomial.eval_X,Polynomial.eval_add,u,d,e]
      ring)
  have sz : (t.erase i.val).card=2*r+1 := by rw [card_erase_of_mem hi,sy]; omega
  rw [numeratorPolynomial,Polynomial.eval_mul,Polynomial.eval_C,eval_pfPolynomial]
  change factor z * recursivePf _ (r+1) t = _
  rw [eq,orig,ds,last_column r _ sz k (fun j hj => mem_range.mp (mem_of_mem_erase hj))]
end
end GogMagog.IOTZProof
