import GogMagog.Andreief

/-! Decomposing the free-endpoint alternant by its least endpoint. -/
namespace GogMagog.LittlewoodFinite
open Finset Matrix EndpointCollapse
noncomputable section
variable {R : Type*} [CommRing R]

private def shift {k N : ℕ} (a : Labels k N) : Labels k (N+1) :=
  ⟨fun i => (a.val i).succ,Fin.strictMono_succ.comp a.property⟩

private def prepend {k N : ℕ} (a : Labels k N) : Labels (k+1) (N+1) :=
  ⟨Fin.cons 0 (fun i => (a.val i).succ), by
    intro i
    refine Fin.cases ?_ (fun x => ?_) i
    · intro j
      refine Fin.cases ?_ (fun y => ?_) j
      · simp
      · intro _; simp
    · intro j
      refine Fin.cases ?_ (fun y => ?_) j
      · simp
      · intro h
        simpa using a.property (Fin.succ_lt_succ_iff.mp h)⟩

private def split (k N : ℕ) : Labels (k+1) N ⊕ Labels k N ≃ Labels (k+1) (N+1) :=
  Equiv.ofBijective (Sum.elim shift prepend) <| by
    constructor
    · intro a b e
      cases a with
      | inl a =>
        cases b with
        | inl b =>
          congr 1; apply Subtype.ext; funext i
          exact Fin.succ_injective _ (congrArg (fun v : Labels (k+1) (N+1) => v.val i) e)
        | inr b =>
          have h := congrArg (fun v : Labels (k+1) (N+1) => v.val 0) e
          simp [shift,prepend] at h
      | inr a =>
        cases b with
        | inl b =>
          have h := congrArg (fun v : Labels (k+1) (N+1) => v.val 0) e
          simp [shift,prepend] at h
          exact False.elim (Fin.succ_ne_zero _ h.symm)
        | inr b =>
          congr 1; apply Subtype.ext; funext i
          have h := congrArg (fun v : Labels (k+1) (N+1) => v.val i.succ) e
          simpa [prepend] using h
    · intro g
      by_cases h : g.val 0 = 0
      · have pos (j : Fin k) : 0<(g.val j.succ).val := by
          have hlt := g.property (Fin.succ_pos j)
          rw [h] at hlt
          exact hlt
        let a : Labels k N := ⟨fun j => ⟨(g.val j.succ).val-1,by
          have := (g.val j.succ).isLt; have := pos j; omega⟩,by
          intro i j hij
          have lt := g.property (Fin.strictMono_succ hij)
          change (g.val i.succ).val < (g.val j.succ).val at lt
          change (g.val i.succ).val-1 < (g.val j.succ).val-1
          have := pos i; omega⟩
        refine ⟨Sum.inr a,Subtype.ext ?_⟩
        funext i
        refine Fin.cases ?_ (fun j => ?_) i
        · simpa [prepend] using h.symm
        · apply Fin.ext
          simp only [Sum.elim_inr,prepend,Fin.cons_succ,Fin.val_succ,a]
          have := pos j; omega
      · have pos (j : Fin (k+1)) : 0<(g.val j).val := by
          have lo := g.property.monotone (Fin.zero_le j)
          have ne : (g.val 0).val ≠ 0 := fun eq => h (Fin.ext eq)
          change (g.val 0).val ≤ (g.val j).val at lo
          omega
        let a : Labels (k+1) N := ⟨fun j => ⟨(g.val j).val-1,by
          have := (g.val j).isLt; have := pos j; omega⟩,by
          intro i j hij
          have lt := g.property hij
          change (g.val i).val < (g.val j).val at lt
          change (g.val i).val-1 < (g.val j).val-1
          have := pos i; omega⟩
        refine ⟨Sum.inl a,Subtype.ext ?_⟩
        funext j; apply Fin.ext
        simp only [Sum.elim_inl,shift,a,Fin.val_succ]
        have := pos j; omega

/-- Sum over d₀<⋯<dₖ<N of det[xⱼ^dᵢ]. -/
def alt {k : ℕ} (x : Fin k → R) (N : ℕ) : R :=
  ∑ a : Labels k N, (Matrix.of (fun i j => x j^(a.val i).val)).det

theorem endpointSum_eq (K : Type*) [Field K] (k N : ℕ) :
    Andreief.endpointSum K k N = alt (fun j => Andreief.embed K k j RatFunc.X) N := by
  simp [Andreief.endpointSum,alt,map_pow]

/-- Either all endpoints are positive (remove one from each), or the first
is zero (expand the first determinant row and shift the remaining endpoints). -/
theorem recurrence (k N : ℕ) (x : Fin (k+1) → R) :
    alt x (N+1) = (∏ j, x j)*alt x N +
      ∑ j : Fin (k+1), (-1:R)^j.val * (∏ l : Fin k, x (j.succAbove l)) *
        alt (fun l => x (j.succAbove l)) N := by
  classical
  let W (a : Labels (k+1) (N+1)) := (Matrix.of (fun i j => x j^(a.val i).val)).det
  change (∑ a, W a) = _
  rw [← Equiv.sum_comp (split k N) W,Fintype.sum_sum_type]
  congr 1
  · rw [alt,mul_sum]
    apply sum_congr rfl
    intro a _
    change (Matrix.of (fun i j => x j ^ ((a.val i).val+1))).det = _
    simp_rw [pow_succ']
    exact Matrix.det_mul_row _ (Matrix.of (fun i j => x j^(a.val i).val))
  · simp_rw [alt,mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro a _
    change (Matrix.of (fun i j => x j ^ ((prepend a).val i).val)).det = _
    rw [Matrix.det_succ_row_zero]
    apply sum_congr rfl
    intro j _
    simp only [Matrix.of_apply,prepend,Fin.cons_zero,Fin.val_zero,pow_zero,mul_one]
    rw [mul_assoc]
    congr 1
    change (Matrix.of (fun i l => x (j.succAbove l)^((a.val i).val+1))).det = _
    simp_rw [pow_succ']
    exact Matrix.det_mul_row _ (Matrix.of (fun i l => x (j.succAbove l)^(a.val i).val))

end
end GogMagog.LittlewoodFinite
