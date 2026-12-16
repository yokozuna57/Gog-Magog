import GogMagog.IOTZOddCoordinates

/-! Specialization at the constant term of a Laurent-series expression
which is regular at the origin. -/
namespace GogMagog.OddSpecialization
open Finset Matrix Schur
noncomputable section
variable {K : Type*} [Field K]

abbrev embed : PowerSeries K →+* LaurentSeries K := algebraMap _ _
abbrev scalar : K →+* LaurentSeries K := embed.comp (PowerSeries.C K)

def Specializes (x : LaurentSeries K) (a : K) : Prop :=
  ∃ p : PowerSeries K, embed p=x ∧ PowerSeries.constantCoeff K p=a

namespace Specializes
variable {x y : LaurentSeries K} {a b : K}

theorem unique (h : Specializes x a) (g : Specializes x b) : a=b := by
  obtain ⟨p,hp,rfl⟩ := h
  obtain ⟨q,hq,rfl⟩ := g
  exact congrArg (PowerSeries.constantCoeff K) ((IsFractionRing.injective _ _) (hp.trans hq.symm))

theorem scalar (a : K) : Specializes (OddSpecialization.scalar a) a :=
  ⟨PowerSeries.C K a,rfl,PowerSeries.constantCoeff_C _⟩

theorem zero : Specializes (0:LaurentSeries K) 0 := ⟨0,map_zero _,map_zero _⟩
theorem one : Specializes (1:LaurentSeries K) 1 := ⟨1,map_one _,map_one _⟩
theorem nat (m : ℕ) : Specializes (m:LaurentSeries K) (m:K) := ⟨m,map_natCast _ _,map_natCast _ _⟩
theorem nonzero (h : Specializes x a) (ha : a≠0) : x≠0 := fun e => ha <| h.unique (e ▸ zero)
theorem add (h : Specializes x a) (g : Specializes y b) : Specializes (x+y) (a+b) := by
  obtain ⟨p,rfl,rfl⟩ := h; obtain ⟨q,rfl,rfl⟩ := g; exact ⟨p+q,map_add ..,map_add ..⟩
theorem sub (h : Specializes x a) (g : Specializes y b) : Specializes (x-y) (a-b) := by
  obtain ⟨p,rfl,rfl⟩ := h; obtain ⟨q,rfl,rfl⟩ := g; exact ⟨p-q,map_sub ..,map_sub ..⟩
theorem mul (h : Specializes x a) (g : Specializes y b) : Specializes (x*y) (a*b) := by
  obtain ⟨p,rfl,rfl⟩ := h; obtain ⟨q,rfl,rfl⟩ := g; exact ⟨p*q,map_mul ..,map_mul ..⟩
theorem neg (h : Specializes x a) : Specializes (-x) (-a) := by
  obtain ⟨p,rfl,rfl⟩ := h; exact ⟨-p,map_neg ..,map_neg ..⟩
theorem pow (h : Specializes x a) (m : ℕ) : Specializes (x^m) (a^m) := by
  obtain ⟨p,rfl,rfl⟩ := h; exact ⟨p^m,map_pow ..,map_pow ..⟩
theorem inv (h : Specializes x a) (ha : a≠0) : Specializes x⁻¹ a⁻¹ := by
  obtain ⟨p,rfl,rfl⟩ := h
  obtain ⟨u,rfl⟩ := (PowerSeries.isUnit_iff_constantCoeff).mpr (isUnit_iff_ne_zero.mpr ha)
  exact ⟨↑u⁻¹,map_units_inv _ _,map_units_inv _ _⟩
theorem div (h : Specializes x a) (g : Specializes y b) (hb : b≠0) : Specializes (x/y) (a/b) := by
  simpa only [div_eq_mul_inv] using h.mul (g.inv hb)
theorem prod {ι : Type*} (s : Finset ι) {f : ι → LaurentSeries K} {g : ι → K}
    (h : ∀ i∈s,Specializes (f i) (g i)) : Specializes (∏ i ∈ s,f i) (∏ i ∈ s,g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (one (K:=K))
  | insert i s hi ih =>
    rw [prod_insert hi,prod_insert hi]
    exact (h i (mem_insert_self ..)).mul (ih (fun j hj => h j (mem_insert_of_mem hj)))
theorem sum {ι : Type*} (s : Finset ι) {f : ι → LaurentSeries K} {g : ι → K}
    (h : ∀ i∈s,Specializes (f i) (g i)) : Specializes (∑ i ∈ s,f i) (∑ i ∈ s,g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (zero (K:=K))
  | insert i s hi ih =>
    rw [sum_insert hi,sum_insert hi]
    exact (h i (mem_insert_self ..)).add (ih (fun j hj => h j (mem_insert_of_mem hj)))

theorem det {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι (LaurentSeries K)) (B : Matrix ι ι K)
    (h : ∀ i j, Specializes (A i j) (B i j)) : Specializes A.det B.det := by
  choose C h1 h2 using h
  let T : Matrix ι ι (PowerSeries K) := of C
  refine ⟨T.det,?_,?_⟩ <;> rw [RingHom.map_det] <;> apply congrArg Matrix.det
  · exact Matrix.ext h1
  · exact Matrix.ext h2

theorem pf (r : ℕ) (s : Finset ℕ) {f : ℕ → ℕ → LaurentSeries K} {g : ℕ → ℕ → K}
    (h : ∀ i∈s, ∀ j∈s, i<j → Specializes (f i j) (g i j)) :
    Specializes (recursivePf f r s) (recursivePf g r s) := by
  induction r generalizing s with
  | zero => exact one
  | succ r ih =>
    by_cases hs : s.Nonempty
    · simp only [recursivePf,dif_pos hs]
      apply sum
      intro j hj
      apply mul _ (ih _ (fun i hi l hl ne => h i (mem_of_mem_erase (mem_of_mem_erase hi)) l
        (mem_of_mem_erase (mem_of_mem_erase hl)) ne))
      apply mul _ (h _ (min'_mem s hs) j (mem_of_mem_erase hj)
        (lt_of_le_of_ne (min'_le s j (mem_of_mem_erase hj)) (mem_erase.mp hj).1.symm))
      unfold cofactorSign; apply prod; intro i _; split_ifs <;> first | exact one | exact one.neg
    · simp only [recursivePf,dif_neg hs]; exact zero

end Specializes
end
end GogMagog.OddSpecialization
