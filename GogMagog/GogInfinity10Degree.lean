import GogMagog.GogOriginSupport

/-! Degree estimates in one meromorphic coordinate, with simultaneous
regularity in both Taylor parameters. The leading coefficient is read at
the joint origin in the power series ring. -/
namespace GogMagog.GogInfinityDegree
open Finset RationalTowerResidue GogOriginSupport
noncomputable section
variable {K : Type*} [Field K] {r : ℕ}
abbrev A (K : Type*) [Field K] (r : ℕ) := (tower K r).carrier
variable {T : A K r} {d e : ℤ} {v w : A K r} {a b : K}

def Lead (T : A K r) (d : ℤ) (v : A K r) (a : K) := Germ (T^d*v) a
def Bound (T : A K r) (d : ℤ) (v : A K r) := ∃ a:K,Lead T d v a
def UnitDeg (T : A K r) (d : ℤ) (v : A K r) := ∃ a:K, a≠0 ∧ Lead T d v a

theorem Lead.lower (h : Lead T d v a) : Bound T d v := ⟨a,h⟩
theorem UnitDeg.lower (h : UnitDeg T d v) : Bound T d v := ⟨h.choose,h.choose_spec.2⟩

theorem Lead.ofGerm (h : Germ v a) : Lead T 0 v a := by simpa [Lead] using h
theorem Lead.one (T : A K r) : Lead T 0 1 1 := .ofGerm (Germ.one _)
theorem Bound.one (T : A K r) : Bound T 0 1 := (Lead.one T).lower
theorem UnitDeg.one (T : A K r) : UnitDeg T 0 1 := ⟨1,one_ne_zero,Lead.one T⟩
theorem Lead.mul (ht : T≠0) (h : Lead T d v a) (j : Lead T e w b) : Lead T (d+e) (v*w) (a*b) := by
  have g := Germ.mul h j
  simpa only [Lead,zpow_add₀ ht,mul_mul_mul_comm] using g
theorem Bound.mul (ht : T≠0) (h : Bound T d v) (j : Bound T e w) : Bound T (d+e) (v*w) :=
  (Lead.mul ht h.choose_spec j.choose_spec).lower
theorem UnitDeg.mul (ht : T≠0) (h : UnitDeg T d v) (j : UnitDeg T e w) : UnitDeg T (d+e) (v*w) :=
  ⟨_,mul_ne_zero h.choose_spec.1 j.choose_spec.1, Lead.mul ht h.choose_spec.2 j.choose_spec.2⟩
theorem Lead.inv (h : Lead T d v a) (ha : a≠0) : Lead T (-d) v⁻¹ a⁻¹ := by
  simpa only [Lead,zpow_neg,_root_.mul_inv_rev,mul_comm] using Germ.inv h ha
theorem UnitDeg.inv (h : UnitDeg T d v) : UnitDeg T (-d) v⁻¹ :=
  ⟨_,inv_ne_zero h.choose_spec.1,Lead.inv h.choose_spec.2 h.choose_spec.1⟩
theorem Bound.div (ht : T≠0) (h : Bound T d v) (j : UnitDeg T e w) : Bound T (d-e) (v/w) := by
  simpa only [sub_eq_add_neg,div_eq_mul_inv] using h.mul ht j.inv.lower

theorem Lead.pow (h : Lead T d v a) (k : ℕ) : Lead T (d*k) (v^k) (a^k) := by
  simpa only [Lead,zpow_mul,zpow_natCast,mul_pow] using Germ.pow h k
theorem Bound.pow (h : Bound T d v) (k : ℕ) : Bound T (d*k) (v^k) := (h.choose_spec.pow k).lower
theorem Lead.zpow (h : Lead T d v a) (ha : a≠0) (k : ℤ) : Lead T (d*k) (v^k) (a^k) := by
  simpa only [Lead,zpow_mul,mul_zpow] using Germ.zpow h ha k
theorem UnitDeg.zpow (h : UnitDeg T d v) (k : ℤ) : UnitDeg T (d*k) (v^k) :=
  ⟨_,zpow_ne_zero _ h.choose_spec.1,Lead.zpow h.choose_spec.2 h.choose_spec.1 k⟩

theorem Lead.sub (h : Lead T d v a) (j : Lead T d w b) : Lead T d (v-w) (a-b) := by
  simpa only [Lead,mul_sub] using Germ.sub h j
theorem Lead.add (h : Lead T d v a) (j : Lead T d w b) : Lead T d (v+w) (a+b) := by
  simpa only [Lead,mul_add] using Germ.add h j
theorem Bound.sub (h : Bound T d v) (j : Bound T d w) : Bound T d (v-w) := (h.choose_spec.sub j.choose_spec).lower
theorem Bound.add (h : Bound T d v) (j : Bound T d w) : Bound T d (v+w) := (h.choose_spec.add j.choose_spec).lower
theorem Lead.raise (ht : T≠0) (g : Germ T (0:K)) (h : Lead T d v a) (lt : d<e) : Lead T e v 0 := by
  obtain ⟨s,hs⟩ : ∃s:ℕ,e=d+(s+1:ℕ) := by exact ⟨(e-d-1).toNat,by omega⟩
  rw [hs,Lead,zpow_add₀ ht,zpow_natCast,mul_right_comm]
  simpa only [zero_pow (Nat.succ_ne_zero _),mul_zero] using Germ.mul h (g.pow (s+1))

theorem Bound.mono (ht : T≠0) (g : Germ T (0:K)) (h : Bound T d v) (le : d≤e) : Bound T e v := by
  rcases le.eq_or_lt with rfl|lt
  · exact h
  · exact (h.choose_spec.raise ht g lt).lower
theorem Bound.zero (T : A K r) (d : ℤ) : Bound T d 0 := ⟨0,by simpa [Lead] using (Germ.zero r (K:=K))⟩

theorem Bound.finprod {ι : Type*} (ht : T≠0) (s : Finset ι) (f : ι → A K r) (d : ι → ℤ)
    (h : ∀ i∈s,Bound T (d i) (f i)) : Bound T (∑ i ∈ s,d i) (∏ i ∈ s,f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Bound.one T
  | @insert i s hi ih =>
    simp only [sum_insert hi,prod_insert hi]
    exact (h i (mem_insert_self _ _)).mul ht (ih (fun j hj => h j (mem_insert_of_mem hj)))
theorem UnitDeg.finprod {ι : Type*} (ht : T≠0) (s : Finset ι) (f : ι → A K r) (d : ι → ℤ)
    (h : ∀ i∈s,UnitDeg T (d i) (f i)) : UnitDeg T (∑ i ∈ s,d i) (∏ i ∈ s,f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using UnitDeg.one T
  | @insert i s hi ih =>
    simp only [sum_insert hi,prod_insert hi]
    exact (h i (mem_insert_self _ _)).mul ht (ih (fun j hj => h j (mem_insert_of_mem hj)))
theorem Bound.finsum {ι : Type*} (s : Finset ι) (f : ι → A K r)
    (h : ∀ i∈s,Bound T d (f i)) : Bound T d (∑ i∈s,f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Bound.zero T d
  | @insert i s hi ih =>
    rw [sum_insert hi];exact (h i (mem_insert_self _ _)).add (ih (fun j hj => h j (mem_insert_of_mem hj)))

/-- A determinant whose exceptional variable lies in one column has the
degree bound for that single column, independent of the rank. -/
theorem Bound.det {n : ℕ} (ht : T≠0) (M : Matrix (Fin n) (Fin n) (A K r)) (ds : Fin n → ℤ)
    (h : ∀ i j,Bound T (ds j) (M i j)) :
    Bound T (∑ j,ds j) M.det := by
  rw [Matrix.det_apply']
  apply Bound.finsum;intro σ _
  have prod := Bound.finprod ht univ (fun j => M (σ j) j) ds (fun j _ => h _ _)
  rcases Int.units_eq_one_or σ.sign with hs|hs <;> rw [hs]
  · simpa using prod
  · simp only [Units.val_neg,Units.val_one,Int.cast_neg,Int.cast_one,neg_one_mul]
    obtain ⟨a,ha⟩ := prod
    exact ⟨-a,by simpa only [Lead,mul_neg,zero_sub] using (Germ.zero r).sub ha⟩

def s {n : ℕ} (i : Fin (n+1)) : ℤ := if i=0 then 1 else 0

@[simp] theorem sum_s (n : ℕ) : ∑ i : Fin (n+1),s i=1 := by simp [s]

end
end GogMagog.GogInfinityDegree
