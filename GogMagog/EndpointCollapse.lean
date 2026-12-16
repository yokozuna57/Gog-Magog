import GogMagog.MagogBinomial
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! Collapsing a finite block of ordered endpoint columns supported in the last row. -/
namespace GogMagog.EndpointCollapse
open Finset Matrix
noncomputable section
variable {R : Type*} [CommRing R]

abbrev Labels (k n : ℕ) := {f : Fin k → Fin n // StrictMono f}

private def keep {k n : ℕ} (f : Labels k n) : Labels k (n+1) :=
  ⟨fun i => (f.val i).castSucc, Fin.strictMono_castSucc.comp f.property⟩

private def snoc {k n : ℕ} (f : Labels k n) : Labels (k+1) (n+1) :=
  ⟨Fin.lastCases (Fin.last n) (fun i => (f.val i).castSucc), by
    intro i
    refine Fin.lastCases ?_ (fun a => ?_) i
    · intro j h; exact False.elim ((not_lt_of_ge (Fin.le_last j)) h)
    · intro j
      refine Fin.lastCases ?_ (fun b => ?_) j
      · intro _
        simp
      · intro h
        simpa using Fin.strictMono_castSucc (f.property (show a<b from h))⟩

private def splitLabels (k n : ℕ) : Labels (k+1) n ⊕ Labels k n ≃ Labels (k+1) (n+1) :=
  Equiv.ofBijective (Sum.elim keep snoc) <| by
    constructor
    · intro a b e
      cases a with
      | inl a =>
        cases b with
        | inl b =>
          congr 1; apply Subtype.ext; funext j; apply Fin.ext
          exact congrArg (fun g : Labels (k+1) (n+1) => (g.val j).val) e
        | inr b =>
          have h := congrArg (fun g : Labels (k+1) (n+1) => (g.val (Fin.last k)).val) e
          have hb := (a.val (Fin.last k)).isLt
          simp [keep,snoc] at h
          omega
      | inr a =>
        cases b with
        | inl b =>
          have h := congrArg (fun g : Labels (k+1) (n+1) => (g.val (Fin.last k)).val) e
          have hb := (b.val (Fin.last k)).isLt
          simp [keep,snoc] at h
          omega
        | inr b =>
          congr 1; apply Subtype.ext; funext j; apply Fin.ext
          have h := congrArg (fun g : Labels (k+1) (n+1) => (g.val j.castSucc).val) e
          simpa [snoc] using h
    · intro g
      by_cases h : g.val (Fin.last k) = Fin.last n
      · have bd (j : Fin k) : (g.val j.castSucc).val < n := by
          have hlt := g.property (Fin.castSucc_lt_last j)
          rw [h] at hlt
          exact hlt
        let f : Labels k n := ⟨fun j => ⟨(g.val j.castSucc).val,bd j⟩,
          fun a b hab => g.property (Fin.strictMono_castSucc hab)⟩
        refine ⟨Sum.inr f, Subtype.ext ?_⟩
        funext j
        refine Fin.lastCases ?_ (fun a => ?_) j
        · simpa [snoc] using h.symm
        · simp [snoc,f]
      · have bd (j : Fin (k+1)) : (g.val j).val < n := by
          have hm := g.property.monotone (Fin.le_last j)
          have he : (g.val (Fin.last k)).val ≠ n := fun e => h (Fin.ext e)
          have hn := (g.val (Fin.last k)).isLt
          change (g.val j).val ≤ (g.val (Fin.last k)).val at hm
          omega
        let f : Labels (k+1) n := ⟨fun j => ⟨(g.val j).val,bd j⟩,g.property⟩
        exact ⟨Sum.inl f,rfl⟩

/-- The sum of every ordered k-column minor with endpoint labels in [0,n). -/
def minors (k n : ℕ) (A : Fin k → ℕ → R) : R :=
  ∑ f : Labels k n, (Matrix.of (fun i j : Fin k => A i (f.val j).val)).det

private theorem last_minor {k n : ℕ} (A : Fin (k+1) → ℕ → R)
    (h : ∀ i : Fin k, A i.castSucc n = 0) (f : Labels k n) :
    (Matrix.of (fun i j => A i ((snoc f).val j).val)).det =
      A (Fin.last k) n * (Matrix.of (fun i j : Fin k => A i.castSucc (f.val j).val)).det := by
  rw [Matrix.det_succ_column _ (Fin.last k),Fin.sum_univ_castSucc]
  simp only [Matrix.of_apply, snoc, Fin.lastCases_last, Fin.val_last, h, mul_zero, zero_mul,
    sum_const_zero, zero_add, ← two_mul, Even.neg_one_pow (even_two_mul _), one_mul]
  congr 1
  apply congrArg Matrix.det
  ext i j
  simp [Matrix.submatrix_apply,snoc]

/-- Adding one last-row-only column yields its coefficient times the smaller
ordered-minor sum, in addition to the old sum. -/
theorem minors_succ {k n : ℕ} (A : Fin (k+1) → ℕ → R)
    (h : ∀ i : Fin k, A i.castSucc n = 0) :
    minors (k+1) (n+1) A = minors (k+1) n A +
      A (Fin.last k) n * minors k n (fun i => A i.castSucc) := by
  classical
  let W (f : Labels (k+1) (n+1)) := (Matrix.of (fun i j => A i (f.val j).val)).det
  change (∑ f, W f) = _
  rw [← Equiv.sum_comp (splitLabels k n) W, Fintype.sum_sum_type]
  congr 1
  rw [minors, Finset.mul_sum]
  apply sum_congr rfl
  intro f _
  exact last_minor A h f

private theorem minors_zero (n : ℕ) (A : Fin 0 → ℕ → R) : minors 0 n A = 1 := by
  classical
  letI : Unique (Labels 0 n) :=
    ⟨⟨⟨Fin.elim0, fun i => Fin.elim0 i⟩⟩, fun _ => Subsingleton.elim _ _⟩
  simp [minors]

private theorem no_more_columns {k D : ℕ} (A : Fin k → ℕ → R)
    (h : ∀ i j, D≤j → A i j = 0) (t : ℕ) : minors k (D+t) A = minors k D A := by
  induction t with
  | zero => rfl
  | succ t ih =>
    cases k with
    | zero => rw [minors_zero,minors_zero]
    | succ k =>
      rw [Nat.add_succ D t, minors_succ (n:=D+t) A (fun i => h i.castSucc _ (by omega)),
        h (Fin.last k) _ (by omega), zero_mul, add_zero, ih]

/-- All tail endpoint labels contribute linearly in the sum of their
last-row entries. The interior columns and all selected endpoints are ordered. -/
theorem tail_expansion {k D : ℕ} (A : Fin (k+1) → ℕ → R)
    (h : ∀ (i : Fin k) j, D≤j → A i.castSucc j=0) (t : ℕ) :
    minors (k+1) (D+t) A = minors (k+1) D A +
      (∑ s ∈ range t, A (Fin.last k) (D+s)) * minors k D (fun i => A i.castSucc) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Nat.add_succ D t, minors_succ (n:=D+t) A (fun i => h i _ (by omega)), ih,
      no_more_columns (fun i => A i.castSucc) h t, sum_range_succ, add_mul, add_assoc]

private theorem minors_congr {k n : ℕ} {A B : Fin k → ℕ → R}
    (h : ∀ i j, j<n → A i j = B i j) : minors k n A = minors k n B := by
  unfold minors
  apply sum_congr rfl
  intro f _
  apply congrArg Matrix.det
  ext i j
  exact h i _ (f.val j).isLt

/-- Replace the last row at the distinguished endpoint D by v. -/
def merged {k : ℕ} (D : ℕ) (A : Fin (k+1) → ℕ → R) (v : R) (i : Fin (k+1)) (j : ℕ) : R :=
  if i=Fin.last k ∧ j=D then v else A i j

/-- The finite tail of an ordered-minor sum can be replaced by one endpoint at D. -/
theorem collapse {k D : ℕ} (A : Fin (k+1) → ℕ → R)
    (h : ∀ (i : Fin k) j, D≤j → A i.castSucc j=0) (t : ℕ) :
    minors (k+1) (D+t) A = minors (k+1) (D+1)
      (merged D A (∑ s ∈ range t, A (Fin.last k) (D+s))) := by
  let v := ∑ s ∈ range t, A (Fin.last k) (D+s)
  rw [tail_expansion A h t]
  change _ = minors (k+1) (D+1) (merged D A v)
  have hu (i : Fin k) (z : ℕ) : merged D A v i.castSucc z = A i.castSucc z := by
    simp [merged, Fin.castSucc_ne_last]
  rw [minors_succ (merged D A v) (fun i => by rw [hu,h i D le_rfl])]
  simp only [merged, and_self, if_true, hu]
  congr 1
  · apply minors_congr
    intro i j hj
    simp [merged,Nat.ne_of_lt hj]
  · congr 1
    apply minors_congr
    intro i j hj
    simp [merged,Nat.ne_of_lt hj]

open GogMagog.MagogWallWalk

/-- Coefficient j of the Magog endpoint tail.  The column at D+s has
coefficient index j-s.  Reversing this finite interval gives endpoint_tail. -/
theorem collapse_binomial {k D : ℕ} (a j : ℕ) (A : Fin (k+1) → ℕ → R)
    (h : ∀ (i : Fin k) z, D≤z → A i.castSucc z=0)
    (hrow : ∀ s, s≤j → A (Fin.last k) (D+s) =
      coeffZ (endpointPower (R:=R) a j) ((j-s : ℕ) : ℤ)) :
    minors (k+1) (D+(j+1)) A =
      minors (k+1) (D+1) (merged D A ((a+1).choose j : R)) := by
  rw [collapse A h (j+1)]
  congr 2
  apply congrArg (merged D A)
  calc
    _ = ∑ s ∈ range (j+1), coeffZ (endpointPower (R:=R) a j) ((j-s : ℕ) : ℤ) :=
      sum_congr rfl (fun s hs => hrow s (by have := mem_range.mp hs; omega))
    _ = ∑ s ∈ range (j+1), coeffZ (endpointPower (R:=R) a j) (s : ℤ) := by
      simpa using (Finset.sum_range_reflect
        (fun s => coeffZ (endpointPower (R:=R) a j) (s : ℤ)) (j+1))
    _ = _ := endpoint_tail a j

/-- The tail entry at offset s, truncated through degree B in q−1. -/
def tailEntry (a B : ℕ) (q : R) (s : ℕ) : R :=
  ∑ j ∈ range (B+1), (q-1)^j * coeffZ (endpointPower (R:=R) a j) ((j:ℤ)-(s:ℤ))

private theorem tail_coeff_sum (a B j : ℕ) (hj : j≤B) :
    ∑ s ∈ range (B+1), coeffZ (endpointPower (R:=R) a j) ((j:ℤ)-(s:ℤ)) =
      ((a+1).choose j : R) := by
  calc
    _ = ∑ s ∈ range (j+1), coeffZ (endpointPower (R:=R) a j) ((j:ℤ)-(s:ℤ)) := by
      symm
      apply sum_subset (range_mono (by omega))
      intro s _ hs
      exact coeffZ_neg _ _ (by have := not_lt.mp (mt mem_range.mpr hs); omega)
    _ = ∑ s ∈ range (j+1), coeffZ (endpointPower (R:=R) a j) ((j-s:ℕ):ℤ) := by
      apply sum_congr rfl
      intro s hs
      rw [Nat.cast_sub (by have := mem_range.mp hs; omega)]
    _ = ∑ s ∈ range (j+1), coeffZ (endpointPower (R:=R) a j) (s:ℤ) := by
      simpa using (sum_range_reflect (fun s => coeffZ (endpointPower (R:=R) a j) (s:ℤ)) (j+1))
    _ = _ := endpoint_tail a j

/-- Summing the finite tail through any cutoff B≥a+1 yields q^(a+1),
including polynomial weights over arbitrary commutative coefficient rings. -/
theorem tailEntry_sum (a B : ℕ) (q : R) (hB : a+1≤B) :
    ∑ s ∈ range (B+1), tailEntry a B q s = q^(a+1) := by
  unfold tailEntry
  rw [Finset.sum_comm]
  calc
    _ = ∑ j ∈ range (B+1), (q-1)^j * ((a+1).choose j : R) := by
      apply sum_congr rfl
      intro j hj
      rw [←Finset.mul_sum, tail_coeff_sum a B j (by have := mem_range.mp hj; omega)]
    _ = ∑ j ∈ range (a+1+1), (q-1)^j * ((a+1).choose j : R) := by
      symm
      apply sum_subset (range_mono (by omega))
      intro j _ hj
      have hg := not_lt.mp (mt mem_range.mpr hj)
      rw [Nat.choose_eq_zero_of_lt (by omega),Nat.cast_zero,mul_zero]
    _ = ((q-1)+1)^(a+1) := by rw [add_pow]; simp only [one_pow, mul_one]
    _ = _ := by rw [sub_add_cancel]

/-- The truncated unphysical endpoints may be replaced by the single
physical endpoint with entry q^(a+1). All lower-degree cancellations occur
inside the commutative coefficient ring. -/
theorem collapse_physical_endpoint {k D : ℕ} (a B : ℕ) (q : R) (hB : a+1≤B)
    (A : Fin (k+1) → ℕ → R)
    (h : ∀ (i : Fin k) z, D≤z → A i.castSucc z=0)
    (hrow : ∀ s, s≤B → A (Fin.last k) (D+s) = tailEntry a B q s) :
    minors (k+1) (D+(B+1)) A =
      minors (k+1) (D+1) (merged D A (q^(a+1))) := by
  rw [collapse A h (B+1), ←tailEntry_sum a B q hB]
  congr 2
  apply congrArg (merged D A)
  exact sum_congr rfl (fun s hs => hrow s (by have := mem_range.mp hs; omega))

end
end GogMagog.EndpointCollapse
