import GogMagog.Schur

/-! Laplace recurrence for the product form of Littlewood's free-endpoint
alternant, via interpolation at the negatives of the spectral variables. -/
namespace GogMagog.LittlewoodRecurrence
open Polynomial Finset Lagrange
noncomputable section
variable {K : Type*} [Field K] {I : Type*} [DecidableEq I]

/-- The scalar partial-fraction identity for deleting one spectral variable.
There is no parity or characteristic restriction. -/
theorem interpolation (t : Finset I) (z : I → K) (hd : Set.InjOn z t)
    (hz : ∀ i ∈ t, 1+z i ≠ 0) :
    1-(∏ i ∈ t, z i) = ∑ j ∈ t, (1-z j)*
      ∏ i ∈ t.erase j, (z i*(1-z i*z j)/(z i-z j)) := by
  let A : Polynomial K := ∏ i ∈ t, (X+C (z i))
  let B : Polynomial K := ∏ i ∈ t, (1+C (z i)*X)
  have root : IsRoot (A-B) 1 := by
    simp [IsRoot,A,B,eval_prod,add_comm]
  obtain ⟨H,hH⟩ := dvd_iff_isRoot.mpr root
  have prod_bound (f : I → Polynomial K) (hf : ∀ i ∈ t, (f i).natDegree ≤ 1) :
      (∏ i ∈ t, f i).natDegree ≤ t.card := by
    apply (natDegree_prod_le ..).trans
    simpa using (sum_le_sum hf)
  have ha : A.natDegree≤t.card := prod_bound _ (fun i _ =>
    (natDegree_add_le _ _).trans (by simp))
  have hb : B.natDegree≤t.card := prod_bound _ (fun i _ =>
    (natDegree_add_le _ _).trans (by simp only [natDegree_one,zero_le,max_eq_right]; exact (natDegree_mul_le.trans (by simp))))
  have bound : H.degree < t.card := by
    by_cases h0 : H=0
    · simp only [h0,degree_zero,Nat.cast_withBot]; exact WithBot.bot_lt_coe _
    rw [degree_eq_natDegree h0]
    have he := natDegree_sub_le A B
    rw [hH,natDegree_mul (X_sub_C_ne_zero (1:K)) h0,natDegree_X_sub_C] at he
    have lt : H.natDegree<t.card := by omega
    exact_mod_cast lt
  have hn (j : I) (hj : j∈t) : H.eval (-z j) =
      (1-z j) * ∏ i ∈ t.erase j, (1-z i*z j) := by
    have eq := congrArg (Polynomial.eval (-z j)) hH
    have a0 : A.eval (-z j) = 0 := by
      simp only [A,eval_prod,eval_add,eval_X,eval_C]
      exact prod_eq_zero hj (by simp)
    simp only [eval_sub,eval_mul,eval_X,eval_C,a0,zero_sub,B,eval_prod,eval_add,eval_one,mul_neg,
      ←sub_eq_add_neg] at eq
    rw [←mul_prod_erase t (fun i => 1-z i*z j) hj] at eq
    apply (mul_left_cancel₀ (hz j hj))
    linear_combination eq
  have hi : Set.InjOn (fun i => -z i) t := fun i hi j hj e => hd hi hj (neg_inj.mp e)
  have ip := eq_interpolate_of_eval_eq (r:=fun j => (1-z j)*∏ i ∈ t.erase j, (1-z i*z j))
    hi bound hn
  have val0 : H.eval 0 = 1-∏ i ∈ t, z i := by
    have h0 := congrArg (Polynomial.eval 0) hH
    simpa [A,B,eval_prod] using (congrArg Neg.neg h0).symm
  rw [←val0,ip]
  simp only [Lagrange.interpolate,LinearMap.coe_mk,AddHom.coe_mk,eval_finset_sum,eval_mul,eval_C,
    Lagrange.basis,Lagrange.basisDivisor,eval_prod,eval_sub,eval_X,zero_sub,neg_neg,neg_sub_neg]
  apply sum_congr rfl
  intro j _
  rw [mul_assoc,←prod_mul_distrib]
  congr 1
  apply prod_congr rfl
  intro i _
  ring

end
end GogMagog.LittlewoodRecurrence
