import GogMagog.IOTZNodeDet

/-! The rank-two Pfaffian update and its odd bordered cofactor. -/
namespace GogMagog.IOTZProof
open Finset Schur
noncomputable section
variable {K : Type*} [Field K]

/-- Signed single-vertex deletion, applied to any function of a finite label set. -/
def del (f : ℕ → K) (A : Finset ℕ → K) (t : Finset ℕ) : K :=
  ∑ j ∈ t, cofactorSign t j * f j * A (t.erase j)

private theorem sign_remove {t : Finset ℕ} {i j : ℕ} (hi : i ∈ t) (ij : i≠j) :
    cofactorSign t j = (if i < j then (-1:K) else 1)*cofactorSign (t.erase i) j := by
  unfold cofactorSign
  rw [←mul_prod_erase (t.erase j) (fun l => if l < j then (-1:K) else 1) (mem_erase.mpr ⟨ij,hi⟩)]
  rw [erase_right_comm (s:=t) (a:=j) (b:=i)]

theorem deletion_anticommutes (f g : ℕ → K) (A : Finset ℕ → K) (t : Finset ℕ) :
    del f (del g A) t = -del g (del f A) t := by
  unfold del
  simp_rw [Finset.mul_sum]
  rw [←Finset.sum_neg_distrib]
  rw [sum_comm' (s:=t) (t:=fun i => t.erase i) (t':=t) (s':=fun j => t.erase j) (by
    intro i j; simp [and_left_comm,and_comm,and_assoc,ne_comm])]
  apply sum_congr rfl; intro j hj
  rw [←sum_neg_distrib]
  apply sum_congr rfl; intro i hi
  obtain ⟨ij,hit⟩ := mem_erase.mp hi
  rw [erase_right_comm (s:=t) (a:=i) (b:=j),sign_remove (K:=K) hit ij,sign_remove (K:=K) (j:=i) hj ij.symm]
  by_cases h : i < j
  · simp only [if_pos h,if_neg (Nat.not_lt.mpr h.le)]; ring
  · have l : j < i := by omega
    simp only [if_neg h,if_pos l]; ring

private theorem twice_zero [CharZero K] (f : ℕ → K) (A : Finset ℕ → K) :
    del f (del f A) = 0 := by
  funext t
  have h := deletion_anticommutes f f A t
  change _=0
  apply (mul_eq_zero.mp (show (2:K)*del f (del f A) t=0 by linear_combination h)).resolve_left two_ne_zero

private theorem del_split {a : ℕ} {u : Finset ℕ} (lt : ∀ i ∈ u, a < i)
    (f : ℕ → K) (A : Finset ℕ → K) :
    del f A (insert a u) = f a*A u - del f (fun t => A (insert a t)) u := by
  have au : a∉u := fun h => (lt a h).false
  unfold del
  rw [sum_insert au]
  have sa : cofactorSign (insert a u) a=(1:K) := by
    unfold cofactorSign; rw [erase_insert au]
    apply prod_eq_one; intro i hi; simp [Nat.not_lt.mpr (lt i hi).le]
  rw [sa,one_mul,erase_insert au,sub_eq_add_neg,←sum_neg_distrib]
  congr 1
  apply sum_congr rfl; intro i hi
  have l := lt i hi
  rw [sign_remove (K:=K) (mem_insert_self a u) l.ne,if_pos l,erase_insert au,
    erase_insert_of_ne l.ne]
  ring

private theorem pf_insert {a : ℕ} {u : Finset ℕ} (lt : ∀ i ∈ u, a < i)
    (f : ℕ → ℕ → K) (r : ℕ) :
    recursivePf f (r+1) (insert a u) = del (f a) (recursivePf f r) u := by
  have au : a∉u := fun h => (lt a h).false
  have hs : (insert a u).Nonempty := insert_nonempty ..
  have m : (insert a u).min' hs=a := le_antisymm (min'_le _ a (mem_insert_self ..))
    (le_min' _ _ _ fun i hi => (mem_insert.mp hi).elim (fun eq => eq.symm.le) (fun h => (lt i h).le))
  simp [recursivePf,hs,m,erase_insert au,del]

private theorem del_congr (t : Finset ℕ) (f : ℕ → K) {A B : Finset ℕ → K}
    (h : ∀ j ∈ t,A (t.erase j)=B (t.erase j)) : del f A t=del f B t := by
  apply sum_congr rfl
  intro i hi; rw [h _ hi]

/-- First-row recursion for the odd bordered cofactor, to be compared
with the expansion along the last, constant border column. -/
theorem border_insert {a : ℕ} {u : Finset ℕ} (lt : ∀ i∈u,a < i) (e : ℕ → ℕ → K) (b : ℕ → K) (r : ℕ) :
    del b (recursivePf e (r+1)) (insert a u) =
      b a*recursivePf e (r+1) u + del (e a) (del b (recursivePf e r)) u := by
  rw [del_split lt]
  have m := del_congr u b
    (A:=fun t => recursivePf e (r+1) (insert a t)) (B:=del (e a) (recursivePf e r))
    (fun j _ => pf_insert (fun i hi => lt i (mem_of_mem_erase hi)) _ _)
  rw [m,deletion_anticommutes,sub_neg_eq_add]

private theorem del_add (f : ℕ → K) (A B : Finset ℕ → K) (u : Finset ℕ) :
    del f (fun t => A t+B t) u=del f A u+del f B u := by simp [del,mul_add,sum_add_distrib]

private theorem del_weight (e d b : ℕ → K) (c v : K) (A : Finset ℕ → K) (u : Finset ℕ) :
    del (fun j => e j+(c*b j-v*d j)) A u =
      del e A u + c*del b A u - v*del d A u := by
  simp only [del,mul_add,mul_sub,add_mul,sub_mul,sum_add_distrib,sum_sub_distrib,mul_sum]
  rw [add_sub_assoc]
  congr 2 <;> apply sum_congr rfl <;> intro i _ <;> ring

private theorem del_smul (c : K) (d : ℕ → K) (A : Finset ℕ → K) (u : Finset ℕ) :
    del d (fun t => c*A t) u = c*del d A u := by
  simp only [del,mul_sum]; apply sum_congr rfl; intro j _; ring

/-- A decomposable update d_i b_j-b_i d_j in the even Pfaffian contributes
exactly one marked pair, at every positive even order. -/
theorem pf_rank_two [CharZero K] (r : ℕ) (t : Finset ℕ) (size : t.card=2*(r+1))
    (e : ℕ → ℕ → K) (d b : ℕ → K) :
    recursivePf (fun i j => e i j+(d i*b j-b i*d j)) (r+1) t =
      recursivePf e (r+1) t + del d (del b (recursivePf e r)) t := by
  induction r generalizing t with
  | zero =>
    have ts : t.card=2 := by omega
    obtain ⟨i,j,ij,rfl⟩ := card_eq_two.mp ts
    wlog l : i < j generalizing i j
    · rw [Finset.pair_comm]
      exact this j i ij.symm (by simpa [pair_comm] using size) (by simpa [pair_comm] using ts) (by omega)
    have lo : ∀ k ∈ ({j}:Finset ℕ), i<k := by simpa
    rw [pf_insert lo,pf_insert lo,del_split lo]
    simp [del,cofactorSign,recursivePf]; ring
  | succ r ih =>
    have hn := card_pos.mp (show 0<t.card by omega)
    let a := t.min' hn
    let u := t.erase a
    have ha : a∈t := min'_mem _ _
    have ht : t=insert a u := (insert_erase ha).symm
    have lt (i) (hi : i∈u) : a < i := by
      have ne := (mem_erase.mp hi).1
      have le : a ≤ i := min'_le _ _ (mem_of_mem_erase hi)
      omega
    let P := recursivePf e (r+1)
    let B := del b (recursivePf e r)
    let H := del d B
    have ub : u.card+1=t.card := card_erase_add_one ha
    have ind (i) (hi : i∈u) := ih (u.erase i) (by rw [card_erase_of_mem hi]; omega)
    let f : ℕ → K := fun i => e a i+(d a*b i-b a*d i)
    have step := del_congr u f (A:=recursivePf (fun i j => e i j+(d i*b j-b i*d j)) (r+1))
      (B:=fun s => P s + H s) (fun i hi => ind i hi)
    rw [ht,pf_insert lt,pf_insert lt,del_split lt]
    change del f _ u = del (e a) P u + (d a*del b P u -
      del d (fun t => del b P (insert a t)) u)
    have br := del_congr u d (A:=fun t => del b P (insert a t))
      (B:=fun t => b a*P t+del (e a) B t)
      (fun j _ => border_insert (fun i hi => lt i (mem_of_mem_erase hi)) e b r)
    rw [step,del_add,br,del_add,del_smul]
    unfold f
    rw [del_weight,del_weight]
    have h1 : del b H u=0 := by
      change del b (del d B) u=0
      rw [deletion_anticommutes]
      have bz : del b B = 0 := twice_zero _ _
      rw [bz]; simp [del]
    have h2 : del d H u=0 := congrFun (twice_zero d B) u
    have h3 := deletion_anticommutes (e a) d B u
    change del (e a) H u = -_ at h3
    rw [h1,h2,h3]
    ring
private theorem del_last {s : ℕ} {u : Finset ℕ} (lt : ∀ i∈u, i < s)
    (f : ℕ → K) (A : Finset ℕ → K) :
    del f A (insert s u) = (-1:K)^u.card*f s*A u + del f (fun t => A (insert s t)) u := by
  have su : s∉u := fun h => (lt s h).false
  unfold del
  rw [sum_insert su]
  have sg : cofactorSign (insert s u) s=(-1:K)^u.card := by
    unfold cofactorSign; rw [erase_insert su]
    convert prod_congr (s₁:=u) rfl (fun i hi => if_pos (lt i hi) : ∀ i∈u, (if i<s then (-1:K) else 1)= -1) using 1
    simp
  rw [sg,erase_insert su]
  congr 1
  apply sum_congr rfl; intro i hi
  have l := lt i hi
  rw [sign_remove (K:=K) (mem_insert_self s u) l.ne.symm,if_neg (Nat.not_lt.mpr l.le),
    erase_insert su,erase_insert_of_ne l.ne.symm,one_mul]

def lastEdge (s : ℕ) (e : ℕ → ℕ → K) (b : ℕ → K) (i j : ℕ) :=
  if j=s then b i else e i j

/-- Cofactor expansion of a bordered Pfaffian along its *last* column,
using the same naturally ordered recursive Pfaffian as the even formula. -/
theorem last_column (r : ℕ) (t : Finset ℕ) (size : t.card=2*r+1)
    (s : ℕ) (lt : ∀ i∈t, i < s) (e : ℕ → ℕ → K) (b : ℕ → K) :
    recursivePf (lastEdge s e b) (r+1) (insert s t) = del b (recursivePf e r) t := by
  induction r generalizing t with
  | zero =>
    obtain ⟨a,rfl⟩ := card_eq_one.mp (by simpa using size)
    have as' : a < s := lt a (by simp)
    rw [Finset.pair_comm,pf_insert (u:={s}) (by simpa using as')]
    simp [del,recursivePf,cofactorSign,lastEdge]
  | succ r ih =>
    have hn := card_pos.mp (show 0<t.card by omega)
    let a := t.min' hn
    let u := t.erase a
    have ha : a∈t := min'_mem _ _
    have ht : t=insert a u := (insert_erase ha).symm
    have ls (i) (hi : i∈u) : i < s := lt i (mem_of_mem_erase hi)
    have la (i) (hi : i∈u) : a < i := by
      have h := (mem_erase.mp hi).1
      have le : a ≤ i := t.min'_le i (mem_of_mem_erase hi)
      omega
    have las (i) (hi : i∈insert s u) : a < i :=
      (mem_insert.mp hi).elim (fun eq => eq ▸ lt a ha) (la i)
    have cs : u.card=2*(r+1) := by dsimp [u]; rw [card_erase_of_mem ha]; omega
    have co : (-1:K)^u.card=1 := by rw [cs,pow_mul]; simp
    have rest := rec_congr (r+1) u (e:=lastEdge s e b) (f:=e) (by
      intro i _ j hj _; simp [lastEdge,(ls j hj).ne])
    rw [ht,Finset.insert_comm s a,pf_insert las,del_last ls,co,one_mul,rest,border_insert la]
    simp only [lastEdge,if_pos rfl]
    congr 1
    unfold del; apply sum_congr rfl; intro i hi
    dsimp only
    rw [ih (u.erase i) (by rw [card_erase_of_mem hi,cs]; omega) (fun j hj => ls j (mem_of_mem_erase hj))]
    simp [lastEdge,(ls i hi).ne,del]

end
end GogMagog.IOTZProof
