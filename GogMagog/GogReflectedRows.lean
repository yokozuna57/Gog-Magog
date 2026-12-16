import GogMagog.GogOriginSupport
import GogMagog.GogInitialTwoRows

/-! After taking a marked first-coordinate Taylor jet, each ordered summand
of the reflected terminal Bethe wave is a Laurent monomial times an ordinary
multivariate germ. Every nonidentity reflection mask forces one strictly
positive monomial exponent and hence has zero original ordered CT. -/
namespace GogMagog.GogReflectedRows
open Finset GogOriginSupport RationalTowerResidue Reflection MagogDeterminant OrbitRows
noncomputable section
variable {K : Type*} [Field K] {n : ℕ}
local notation "T" => RationalTowerResidue.Layer.carrier (tower K n)
local notation "z" => variableAt K n

private theorem germs_sum {ι : Type*} (t : Finset ι) (r : ι → T) (v : ι → K)
    (h : ∀ i,Germ (r i) (v i)) : Germ (∑ i ∈ t,r i) (∑ i ∈ t,v i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using Germ.zero (K:=K) n
  | insert i t hi ih => simp only [sum_insert hi];exact (h i).add ih

private theorem germs_prod {ι : Type*} (t : Finset ι) (r : ι → T) (v : ι → K)
    (h : ∀ i,Germ (r i) (v i)) : Germ (∏ i ∈ t,r i) (∏ i ∈ t,v i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using Germ.one (K:=K) n
  | insert i t hi ih => simp only [prod_insert hi];exact (h i).mul ih

private theorem germ_div {a b : T} {c d : K} (x : Germ a c) (y : Germ b d) (hd : d≠0) :
    Germ (a/b) (c/d) := by simpa only [div_eq_mul_inv] using x.mul (y.inv hd)

private theorem germ_D {a b : T} {c d : K} (x : Germ a c) (y : Germ b d) :
    Germ (D a b) (D c d) := ((Germ.one n).sub x).add (x.mul y)

private theorem germ_E {a b : T} {c d : K} (x : Germ a c) (y : Germ b d) :
    Germ (E a b) (E c d) := (Germ.one n).sub (x.mul y)

private theorem germ_hom {a b : T} {c d : K} (x : Germ a c) (y : Germ b d) (j : ℕ) :
    Germ (hom a b j) (hom c d j) := by
  induction j with
  | zero => exact Germ.one n
  | succ j ih => exact (x.mul ih).add (y.pow (j+1))

private theorem germ_g {r : T} (h : Germ r 0) (j : ℕ) : Germ (g r j) (g (0:K) j) := by
  have h' := (Germ.one n).sub h
  exact germ_div (germ_hom (germ_div h h' (by simp)) (h.sub (Germ.one n)) _) h' (by simp)

private theorem germ_det {k : ℕ} (m : Matrix (Fin k) (Fin k) T) (a : Matrix (Fin k) (Fin k) K)
    (h : ∀ i j,Germ (m i j) (a i j)) : Germ m.det a.det := by
  simp only [Matrix.det_apply']
  apply germs_sum;intro σ
  have sg : Germ ((↑(Equiv.Perm.sign σ):ℤ):T) ((↑(Equiv.Perm.sign σ):ℤ):K) := by
    simpa only [map_intCast] using Germ.ground n ((↑(Equiv.Perm.sign σ):ℤ):K)
  exact sg.mul (germs_prod _ _ _ (fun i => h _ _))

private def pair {F : Type*} [Field F] (a : Fin n → F) (f : F → F → F) :=
  ∏ i,∏ j ∈ Ioi i,f (a i) (a j)

private theorem germ_pair {k : ℕ} {a : Fin k → T} {b : Fin k → K} (f : T → T → T) (g : K → K → K)
    (h : ∀ i j,Germ (f (a i) (a j)) (g (b i) (b j))) :
    Germ (pair a f) (pair b g) := germs_prod _ _ _ (fun i => germs_prod _ _ _ (h i))

def core {F : Type*} [Field F] (a : Fin n → F) (Q : F) (ε : Fin n → Bool) (σ : Equiv.Perm (Fin n)) :=
  let t := fun i => branch (a i) (ε i)
  pair (t ∘ σ) D * pair t E * (Matrix.of (fun (i j : Fin n) => g (a i) j.val)).det /
    ((∏ i, (1-a i)*(1-Q*a i)) * pair a (fun u w => E u w*D u w*D w u))

theorem germ_core_at {k : ℕ} (x : Fin k → T) (q : T) (Q : K) (hq : Germ q Q)
    (r : ∀ i, Germ (x i) 0) (ε : Fin k → Bool) (σ : Equiv.Perm (Fin k)) :
    Germ (core x q ε σ) (core (fun _ => (0:K)) Q ε σ) := by
  have t (i : Fin k) : Germ (branch (x i) (ε i)) (branch (0:K) (ε i)) := by
    cases ε i
    · exact r i
    · exact (Germ.one n).sub (r i)
  have N := ((germ_pair D D (fun i j => germ_D (t (σ i)) (t (σ j)))).mul
    (germ_pair E E (fun i j => germ_E (t i) (t j)))).mul (germ_det _ _ (fun i j => germ_g (r i) j.val))
  have A := germs_prod univ _ _ (fun i => ((Germ.one n).sub (r i)).mul ((Germ.one n).sub (hq.mul (r i))))
  have B := germ_pair (fun u w => E u w*D u w*D w u) (fun u w => E u w*D u w*D w u)
    (fun i j => ((germ_E (r i) (r j)).mul (germ_D (r i) (r j))).mul (germ_D (r j) (r i)))
  apply germ_div N (A.mul B)
  simp [pair,D,E]

def termAt {F : Type*} [Field F] (x : Fin n → F) (q : F) (ε : Fin n → Bool)
    (σ : Equiv.Perm (Fin n)) (e : Fin n → ℤ) (j : Fin n → ℕ) : F :=
  core x q ε σ * ∏ i,
    let t := branch (x i) (ε i)
    t^(e i)*(1-t)^(j i+1)*(1-q*t)

def powers (ε : Fin n → Bool) (e : Fin n → ℤ) (j : Fin n → ℕ) (i : Fin n) : ℤ :=
  if ε i then ((j i+1:ℕ):ℤ) else e i

theorem term_factors {k : ℕ} (x : Fin k → T) (q : T) (Q : K) (hq : Germ q Q)
    (r : ∀ i, Germ (x i) 0) (ε : Fin k → Bool) (σ : Equiv.Perm (Fin k))
    (e : Fin k → ℤ) (j : Fin k → ℕ) :
    ∃ (f : T) (a : K), Germ f a ∧ termAt x q ε σ e j = (∏ i,(x i)^powers ε e j i)*f := by
  let t := fun i => branch (x i) (ε i)
  let f := fun i => (if ε i then (1-x i)^(e i) else (1-x i)^(j i+1))*(1-q*t i)
  let a := fun i => (1:K)*(1-Q*branch 0 (ε i))
  have fac (i : Fin k) :
      t i^(e i)*(1-t i)^(j i+1)*(1-q*t i)=(x i)^(powers ε e j i)*f i := by
    cases hi : ε i
    · simp [t,powers,f,hi,branch];ring
    · simp only [t,powers,f,hi,branch,if_true,sub_sub_cancel,zpow_natCast]
      ring
  have gr (i : Fin k) : Germ (f i) (a i) := by
    have b : Germ (1-x i) (1:K) := by simpa using (Germ.one n).sub (r i)
    cases hi : ε i
    · simpa [f,a,t,hi,branch] using (b.pow (j i+1)).mul ((Germ.one n).sub (hq.mul (r i)))
    · simpa [f,a,t,hi,branch] using (b.zpow (by simp) (e i)).mul ((Germ.one n).sub (hq.mul b))
  refine ⟨_,_,(germ_core_at x q Q hq r ε σ).mul (germs_prod univ f a gr),?_⟩
  change _*(∏ i,t i^(e i)*(1-t i)^(j i+1)*(1-q*t i))=_
  simp_rw [fac]
  rw [prod_mul_distrib]
  ring

end
end GogMagog.GogReflectedRows
