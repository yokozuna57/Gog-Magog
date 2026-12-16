import GogMagog.IOTZCoordinates

/-! Polynomial interpolation in the boundary parameter of the even (A3) formula. -/
namespace GogMagog.IOTZProof
open Finset Matrix EvenDeterminants Schur Reflection Polynomial
noncomputable section
variable {K : Type*} [Field K]

/-- A Pfaffian with polynomial entries. Evaluation recovers the project's
ordered, first-row recursive Pfaffian. -/
def pfPolynomial (f : ℕ → ℕ → K[X]) : ℕ → Finset ℕ → K[X]
  | 0, _ => 1
  | n+1, t => if hn : t.Nonempty then
      let m := t.min' hn
      let u := t.erase m
      ∑ j ∈ u, C (cofactorSign u j : K) * f m j * pfPolynomial f n (u.erase j)
    else 0

theorem eval_pfPolynomial (f : ℕ → ℕ → K[X]) (p : K) (r : ℕ) (t : Finset ℕ) :
    (pfPolynomial f r t).eval p = recursivePf (fun i j => (f i j).eval p) r t := by
  induction r generalizing t with
  | zero => simp [pfPolynomial,recursivePf]
  | succ r ih =>
    by_cases h : t.Nonempty <;> simp [pfPolynomial,recursivePf,h,eval_finset_sum,ih]

theorem degree_pfPolynomial (f : ℕ → ℕ → K[X]) (m : ℕ)
    (bounded : ∀ i j, (f i j).natDegree ≤ m) (r : ℕ) (t : Finset ℕ) :
    (pfPolynomial f r t).natDegree ≤ m*r := by
  induction r generalizing t with
  | zero => simp [pfPolynomial]
  | succ r ih =>
    by_cases h : t.Nonempty
    · simp only [pfPolynomial,dif_pos h]
      apply natDegree_sum_le_of_forall_le
      intro j _
      exact natDegree_mul_le.trans <| (Nat.add_le_add ((natDegree_C_mul_le _ _).trans (bounded _ _))
        (ih _)).trans_eq (by rw [Nat.mul_succ]; omega)
    · simp [pfPolynomial,h]

def upper (u : K) : K[X] := 1-X*C u
def markedPart (u c : K) : K[X] := X*C (u*c)

def clearedEdge {k : ℕ} (z : Fin k → K) (i j : ℕ) : K[X] :=
  if hi : i<k then if hj : j<k then
    let a : Fin k := ⟨i,hi⟩
    let b : Fin k := ⟨j,hj⟩
    let u := fun l => 1-z l
    let q := fun (l : Fin k) => ∏ h ∈ univ.erase l, D (z l) (z h) / S (z l) (z h)
    C ((z b-z a)/ConcreteKernels.C (z a) (z b))*upper (u a)*upper (u b) +
      markedPart (u a) (q a)*upper (u b) - markedPart (u b) (q b)*upper (u a)
  else 0 else 0

private theorem edge_bound {k : ℕ} (z : Fin k → K) (i j : ℕ) : (clearedEdge z i j).natDegree ≤ 2 := by
  have up (u : K) : (upper u).natDegree ≤ 1 := by
    apply (natDegree_sub_le _ _).trans
    simp only [natDegree_one,zero_le,max_le_iff,true_and]
    simpa using (natDegree_mul_le (p:=X) (q:=C u))
  have mp (u c : K) : (markedPart u c).natDegree ≤ 1 := by
    simpa only [markedPart,natDegree_C,natDegree_X,add_zero] using (natDegree_mul_le (p:=X) (q:=C (u*c)))
  unfold clearedEdge
  split_ifs <;> try simp
  refine (natDegree_sub_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le ?_ ?_)) ?_)
  · exact natDegree_mul_le.trans (Nat.add_le_add ((natDegree_C_mul_le _ _).trans (up _)) (up _))
  · exact natDegree_mul_le.trans (Nat.add_le_add (mp _ _) (up _))
  · exact natDegree_mul_le.trans (Nat.add_le_add (mp _ _) (up _))

def factor {k : ℕ} (z : Fin k → K) :=
  (∏ i, ∏ j ∈ Ioi i, ConcreteKernels.C (z i) (z j))/MagogDeterminant.delta z

/-- The denominator-cleared numerator of (A1) as an actual polynomial in P. -/
def numeratorPolynomial (r : ℕ) (z : Fin (2*r) → K) : K[X] :=
  C (factor z) * pfPolynomial (clearedEdge z) r (range (2*r))

theorem numeratorPolynomial_degree (r : ℕ) (z : Fin (2*r) → K) :
    (numeratorPolynomial r z).natDegree ≤ 2*r :=
  (natDegree_C_mul_le _ _).trans (degree_pfPolynomial _ _ (edge_bound z) _ _)

/-- Regular evaluations of the polynomial agree with the numerator formed from
the concrete initial Pfaffian and all boundary factors. -/
theorem numeratorPolynomial_eval (r : ℕ) (z : Fin (2*r) → K) (p : K)
    (minus : ∀ i, 1-p*(1-z i)≠0) (plus : ∀ i, 1-p*z i≠0) :
    (numeratorPolynomial r z).eval p = initialNumerator z p := by
  let u : ℕ → K := fun i => if hi : i<2*r then 1-p*(1-z ⟨i,hi⟩) else 1
  let f := ConcreteKernels.initialEdge z p
  have h := rec_congr r (range (2*r)) (e:=fun i j => (clearedEdge z i j).eval p)
    (f:=fun i j => u i*u j*f i j) (by
      intro i hi j hj _
      have hi' := mem_range.mp hi
      have hj' := mem_range.mp hj
      let ii : Fin (2*r) := ⟨i,hi'⟩
      let jj : Fin (2*r) := ⟨j,hj'⟩
      have deni := minus ii
      have denj := minus jj
      have even : Even (2*r) := ⟨r,by omega⟩
      simp only [clearedEdge,dif_pos hi',dif_pos hj',upper,markedPart,eval_sub,eval_one,eval_C,
        eval_X,eval_add,eval_mul,u,f,ConcreteKernels.initialEdge,ConcreteKernels.correction,
        even,if_true]
      have clear (x y c d v w e : K) (hv : v≠0) (hw : w≠0) :
          e*v*w + p*(x*c)*w-p*(y*d)*v = v*w*(e+(p*x/v*c-p*y/w*d)) := by
        field_simp; ring
      exact clear _ _ _ _ _ _ _ deni denj)
  rw [SchurReflection.vertex_factors r (range (2*r)) (by simp)] at h
  have U : (∏ i ∈ range (2*r),u i) = ∏ i : Fin (2*r), (1-p*(1-z i)) := by
    rw [←Fin.prod_univ_eq_prod_range]; simp [u]
  have bd : (∏ i, Reflection.boundary p (v (z i))) =
      (∏ i, (1-p*z i)) * ∏ i, (1-p*(1-z i)) := by
    simp [Reflection.boundary_factor,Reflection.bar,prod_mul_distrib]
  have plus0 := prod_ne_zero_iff.mpr (fun i (_ : i ∈ univ) => plus i)
  have nr : (2*r+1)/2=r := by omega
  rw [numeratorPolynomial,eval_mul,eval_C,eval_pfPolynomial,h,U,initialNumerator,bd]
  unfold ConcreteKernels.initialFactor
  rw [nr]
  let W := ∏ i, ∏ j ∈ Ioi i, ConcreteKernels.C (z i) (z j)
  change (W/_)*(_*_)=(W/(_*_)*_)*(_*_)
  have clear (a d plus minus value : K) (hn : plus ≠ 0) :
      a/d*(minus*value)=a/(d*plus)*value*(plus*minus) := by
    rw [←div_div]; generalize a/d=x; field_simp; ring
  exact clear _ _ _ _ _ plus0

/-- The independent determinant in (A3) is also of degree at most 2r. -/
theorem H_polynomial (r : ℕ) (y : ℕ → K) : ∃ F : K[X], F.natDegree≤2*r ∧
    ∀ p, F.eval p = H r (p*(p-1)) y := by
  let s := fun i => ((rangeRows r) i).val
  let M : Matrix (Col r) (Col r) K[X] := of fun i =>
    Sum.elim (fun j => (1-X*(X-1)*C ((y (s i))^2)) * C (J (y (s i))^j.val))
      (fun j => C (y (s i)*J (y (s i))^j.val))
  refine ⟨M.det,?_,?_⟩
  · let d : Col r → ℕ := Sum.elim (fun _ => 2) (fun _ => 0)
    have co (c : K) : (1-X*(X-1)*C c).natDegree ≤ 2 := by
      refine (natDegree_sub_le _ _).trans (max_le (by simp) ?_)
      refine natDegree_mul_le.trans ?_
      simp only [natDegree_C,add_zero]
      apply natDegree_mul_le.trans
      have h := natDegree_sub_le (X : K[X]) 1
      simp only [natDegree_X,natDegree_one,sup_eq_left.mpr (show 0≤1 by decide)] at h
      simp only [natDegree_X]; omega
    have bd (i j : Col r) : (M i j).natDegree ≤ d j := by
      rcases j with j|j
      · simp only [M,of_apply,row,Sum.elim_inl,←map_pow]
        refine natDegree_mul_le.trans ?_
        simp only [natDegree_C,add_zero]; exact co _
      · simp [M,row,d,←map_pow,←map_mul]
    rw [det_apply']
    apply natDegree_sum_le_of_forall_le
    intro σ _
    have e : ((∏ i, M (σ i) i)).natDegree ≤ 2*r := by
      refine (natDegree_prod_le _ _).trans ((sum_le_sum (fun i _ => bd (σ i) i)).trans ?_)
      simp [d,Fintype.sum_sum_type,Nat.mul_comm]
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h|h <;> simpa [h] using e
  · intro p
    rw [←Polynomial.coe_evalRingHom,RingHom.map_det,H,←det_alternant]
    apply congrArg det
    ext i j; rcases j with j|j <;> simp [M,mat,row,s]
/-- The k nonzero interpolation nodes of (A5), together with P=0, determine
the marked (A3) value. At a node one evaluates the denominator-cleared
polynomial, which remains defined there. -/
theorem marked_A3_of_nodes [CharZero K] (r : ℕ) (hr : 0<r) (z : ℕ → K)
    (nz : ∀ i<2*r, v (z i)≠0)
    (dv : ∀ i<2*r, ∀ j<2*r, i≠j → v (z i) ≠ v (z j))
    (reg : ∀ i<2*r, ∀ j<2*r, i≠j → ConcreteKernels.C (z i) (z j)≠0)
    (distinct : ∀ i<2*r, ∀ j<2*r, i≠j → J (v (z i)) ≠ J (v (z j))) :
    let coords := fun i : Fin (2*r) => z i
    let y := fun i => v (z i)
    let scalar := (-1:K)^(r*(r-1)/2)*(∏ i ∈ range (2*r),y i)^(2*r-2)/vand (2*r) y
    (∀ i : Fin (2*r), let u := (1-z i)⁻¹
      (numeratorPolynomial r coords).eval u = scalar*H r (u*(u-1)) y) →
      ∀ p, (∀ i, 1-p*(1-coords i)≠0) → (∀ i, 1-p*coords i≠0) →
        initialNumerator coords p = scalar * H r (p*(p-1)) y := by
  classical
  intro coords y scalar nodes p hm hp
  obtain ⟨F,deg,ev⟩ := H_polynomial r y
  let loc : Fin (2*r+1) → K := Fin.cases 0 (fun i => (1-z i)⁻¹)
  have ne (i : Fin (2*r)) : 1-z i ≠ 0 := right_ne_zero_of_mul (nz _ i.isLt)
  have inj : Function.Injective loc := by
    intro i j
    refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
    · exact fun _ => rfl
    · exact fun eq => ((inv_ne_zero (ne _) eq.symm).elim)
    · exact fun eq => ((inv_ne_zero (ne _) eq).elim)
    · intro eq; apply congrArg Fin.succ; apply Fin.ext
      by_contra d
      have eq' : (1-z i)⁻¹=(1-z j)⁻¹ := eq
      have same := inv_inj.mp eq'
      exact dv _ i.isLt _ j.isLt d (congrArg v (sub_right_inj.mp same))
  have df : (numeratorPolynomial r coords).degree < (univ : Finset (Fin (2*r+1))).card := by
    simp only [card_univ,Fintype.card_fin]
    exact lt_of_le_of_lt degree_le_natDegree (WithBot.coe_lt_coe.mpr (Nat.lt_succ_of_le (numeratorPolynomial_degree _ _)))
  have dg : (C scalar * F).degree < (univ : Finset (Fin (2*r+1))).card := by
    simp only [card_univ,Fintype.card_fin]
    exact lt_of_le_of_lt degree_le_natDegree (WithBot.coe_lt_coe.mpr (Nat.lt_succ_of_le ((natDegree_C_mul_le _ _).trans deg)))
  have eq := IOTZInterpolation.equal_of_eval univ loc inj.injOn _ _ df dg (by
    intro i _
    rw [eval_mul,eval_C,ev]
    refine Fin.cases ?_ (fun j => ?_) i
    · change (numeratorPolynomial r coords).eval 0 = scalar*H r (0*(0-1)) y
      rw [numeratorPolynomial_eval _ _ _ (by simp) (by simp)]
      simp only [initialNumerator,Reflection.boundary,zero_mul,sub_zero,zero_pow (by decide : 2≠0),
        add_zero,Finset.prod_const_one,mul_one]
      exact A3_zero r hr z nz dv reg distinct
    · exact nodes j)
  rw [←numeratorPolynomial_eval _ _ _ hm hp,eq,eval_mul,eval_C,ev]

end
end GogMagog.IOTZProof
