import GogMagog.GogScatteringSpecialization

/-! Splitting an ordered scattering numerator at the largest spectral label.
The free suffix is an actual polynomial alternant. Its Vandermonde and all
of its minimal monomial powers can be removed simultaneously over the
coefficient ring, without localizing on any diagonal. -/
namespace GogMagog.TW10Block
open Finset Equiv Matrix GogScatteringSpecialization
open private polyAlt from GogMagog.BranchingRegularity
open private scatter_map from GogMagog.GogScatteringSpecialization
noncomputable section
variable {R : Type*} [CommRing R]

def d (c x y : R) := 1-x+c*x*y

theorem scatter_box (c : R) {n : ℕ} (z : Fin n → R) :
    scatter c n z = ∏ i, ∏ j, if i<j then d c (z i) (z j) else 1 := by
  induction n with
  | zero => simp [scatter]
  | succ n ih =>
    rw [scatter,Fin.prod_univ_succ,Fin.prod_univ_succ]
    simp only [lt_irrefl,ite_false,Fin.succ_pos,ite_true,one_mul]
    rw [ih]
    congr 1
    apply prod_congr rfl; intro i _
    rw [Fin.prod_univ_succ]
    simp

theorem scatter_append (c : R) {a b : ℕ} (u : Fin a → R) (v : Fin b → R) :
    scatter c (a+b) (Fin.append u v) =
      scatter c a u * (∏ i, ∏ j, d c (u i) (v j)) * scatter c b v := by
  simp only [scatter_box]
  rw [Fin.prod_univ_add]
  simp only [Fin.prod_univ_add,Fin.append_left,Fin.append_right]
  have low (i : Fin a) (j : Fin b) : i.castAdd b < j.natAdd a := by
    change i.val < a+j.val; omega
  have hi (i : Fin b) (j : Fin a) : ¬ i.natAdd a < j.castAdd b :=
    not_lt_of_ge (low j i).le
  have le₁ (i j : Fin a) : (i.castAdd b < j.castAdd b) ↔ i<j := Iff.rfl
  have le₂ (i j : Fin b) : (i.natAdd a < j.natAdd a) ↔ i<j := by change a+i.val<a+j.val ↔ _; exact Nat.add_lt_add_iff_left
  simp [low,hi,le₁,le₂,prod_mul_distrib]

def term {n : ℕ} (c : R) (z : Fin n → R) (p : Fin n → ℕ) :=
  scatter c n z * ∏ i, (z i)^(p i)

def alt {n : ℕ} (c : R) (z : Fin n → R) (p : Fin n → ℕ) :=
  ∑ τ : Perm (Fin n), ((↑(Perm.sign τ):ℤ):R) * term c (z ∘ τ) p

/-- The suffix alternant after stripping its common powers contains its full
Vandermonde over the same coefficient ring. -/
theorem floor_vand [Nontrivial R] {n : ℕ} (z : Fin n → R) (p : Fin n → ℕ)
    (s : ℕ) (hp : ∀ i,s ≤ p i) :
    (∏ i, (z i)^s) * (vandermonde z).det ∣ alt 1 z p := by
  let P : MvPolynomial (Fin n) ℤ :=
    scatter 1 n MvPolynomial.X * ∏ i,(MvPolynomial.X i)^(p i-s)
  have v := RowBranching.vand_dvd_polyAlt z P
  obtain ⟨t, ht⟩ := v
  refine ⟨t,?_⟩
  rw [mul_assoc,←ht,alt,polyAlt,mul_sum]
  apply sum_congr rfl;intro σ _
  simp only [P,map_mul,map_prod,map_pow,MvPolynomial.eval₂Hom_X,scatter_map,map_one]
  rw [←Equiv.prod_comp σ (fun i => (z i)^s)]
  have poweq : (∏ i, (z (σ i))^s)*(∏ i, (z (σ i))^(p i-s)) =
      ∏ i, (z (σ i))^(p i) := by
    rw [←prod_mul_distrib]
    apply prod_congr rfl; intro i _
    rw [←pow_add,Nat.add_sub_of_le (hp i)]
  simp only [term,Function.comp_apply, MvPolynomial.eval₂Hom_X]
  have ex (j : Fin n) : (MvPolynomial.eval₂Hom (Int.castRingHom R) (fun j => z (σ j))) (MvPolynomial.X j) = z (σ j) := MvPolynomial.eval₂Hom_X' _ _ _
  simp only [Function.comp_def,ex]
  rw [←poweq]
  ring

/-- All terms with the same ordered prefix. The suffix permutation retains
the complete scattering interaction with each prefix coordinate. -/
def fixedPrefix {a b : ℕ} (c : R) (u : Fin a → R) (v : Fin b → R)
    (p : Fin a → ℕ) (q : Fin b → ℕ) : R :=
  ∑ τ : Perm (Fin b), ((↑(Perm.sign τ):ℤ):R) *
    term c (Fin.append u (v ∘ τ)) (Fin.append p q)

theorem fixedPrefix_eq {a b : ℕ} (c : R) (u : Fin a → R) (v : Fin b → R)
    (p : Fin a → ℕ) (q : Fin b → ℕ) :
    fixedPrefix c u v p q =
      term c u p * (∏ i, ∏ j, d c (u i) (v j)) * alt c v q := by
  rw [fixedPrefix,alt,mul_sum]
  apply sum_congr rfl;intro τ _
  simp only [term,scatter_append,Fin.prod_univ_add,Fin.append_left,Fin.append_right,
    Function.comp_apply]
  have cross (i : Fin a) : (∏ j, d c (u i) (v (τ j))) = ∏ j, d c (u i) (v j) :=
    Equiv.prod_comp τ (fun j => d c (u i) (v j))
  simp only [cross]
  ring

end
end GogMagog.TW10Block
