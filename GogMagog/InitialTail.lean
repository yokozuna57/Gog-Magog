import GogMagog.OddMarkedCoordinates

/-! The Pfaffian tail appearing in the extension of the physical initial row.
At zero boundary mark, (A3) makes the normalized Pfaffian a function of
the reflection invariants. The two lowest rows of the remaining alternant
are linearly dependent, in both parities. -/
namespace GogMagog.InitialTail
open Finset Matrix IOTZProof Schur EvenDeterminants Reflection MagogDeterminant
open ConcreteWeight (altDet altDet_expansion)
open ConcreteKernels OddSpecialization TowerReduction
noncomputable section
variable {K : Type*} [Field K] {k : ℕ}

set_option maxHeartbeats 1000000 in
theorem linear_alt_zero (x : Fin k → K) (q : K) (hk : 2≤k) :
    altDet x (fun a => 1-q*a)=0 := by
  let i₀ : Fin k := ⟨0,by omega⟩
  let i₁ : Fin k := ⟨1,by omega⟩
  have ne : i₀≠i₁ := fun e => zero_ne_one (congrArg Fin.val e)
  let M : Matrix (Fin k) (Fin k) K := of (fun i j =>
    (1-q*x j)*(x j)^i.val-(1-q*(1-x j))*(1-x j)^i.val)
  change M.det=0
  let c : Fin k → K := fun i => (if i=i₀ then 1-q else 0)+(if i=i₁ then q else 0)
  have rel : (∑ i, c i • M i)=0 := by
    funext j
    simp only [c,Finset.sum_apply,Pi.smul_apply,Pi.zero_apply,smul_eq_mul,add_mul,
      Finset.sum_add_distrib,ite_mul,zero_mul,Finset.sum_ite_eq',mem_univ,if_true,M,of_apply,
      i₀,i₁,pow_zero,pow_one,mul_one]
    ring
  by_contra hd
  have h := Fintype.linearIndependent_iff.mp (linearIndependent_rows_of_det_ne_zero hd) c rel
  have a:=h i₀
  have b:=h i₁
  simp [c,ne] at a
  simp [c,ne.symm] at b
  exact one_ne_zero (by linear_combination a+b : (1:K)=0)

private def flipNodes (z : ℕ → K) (ε : Projection.Mask k) (i : ℕ) : K :=
  if h:i<k then branch (z i) (ε ⟨i,h⟩) else z i

private theorem vflip (z : ℕ → K) (ε : Projection.Mask k) (i : ℕ) :
    v (flipNodes z ε i)=v (z i) := by
  unfold flipNodes
  split_ifs with h
  · cases ε ⟨i,h⟩
    · rfl
    · exact v_bar _
  · rfl

private theorem flip_regular [CharZero K] {z : ℕ → K} (R : Regular k z 0) (ε : Projection.Mask k) :
    Regular k (flipNodes z ε) 0 := by
  let x:=flipNodes z ε
  have y (i : ℕ) : v (x i)=v (z i) := vflip z ε i
  have nz (i : ℕ) (hi : i<k) : v (x i)≠0 := by rw [y];exact R.nz i hi
  have vr (i : ℕ) (hi : i<k) (j : ℕ) (hj : j<k) (hne : i≠j) :
      V (v (x i)) (v (x j))≠0 := by rw [y,y];exact R.vr i hi j hj hne
  refine ⟨nz,?_,?_,?_,?_,vr,by simp,by simp,by simp⟩
  · intro i hi h
    have s:=square_spectral (x i) (nz i hi)
    have t:=square_spectral (z i) (R.nz i hi)
    change spectral (x i)=0 at h
    rw [y,h,zero_pow (by decide : 2≠0),zero_add] at s
    rw [←s] at t
    exact pow_ne_zero 2 (R.xz i hi) (by linear_combination t)
  · intro i hi j hj ij; change v (x i)≠v (x j);rw [y,y];exact R.dv i hi j hj ij
  · intro i hi j hj ij
    have h:=vr i hi j hj ij
    rw [←reflected_denominators] at h
    exact left_ne_zero_of_mul (left_ne_zero_of_mul h)
  · intro i hi j hj ij;change J (v (x i))≠J (v (x j));rw [y,y];exact R.dj i hi j hj ij

theorem initial_zero_on_mask [CharZero K] {z : ℕ → K} (R : Regular k z 0) (hk : 0<k)
    (ε : Projection.Mask k) :
    initialFactor (fun i : Fin k => branch (z i) (ε i)) 0 =
      initialFactor (fun i : Fin k => z i) 0 := by
  let x:=flipNodes z ε
  have E:=flip_regular R ε
  have f (i : Fin k) : x i=branch (z i) (ε i) := dif_pos i.isLt
  rw [show (fun i : Fin k => branch (z i) (ε i))=(fun i : Fin k => x i) from funext (fun i => (f i).symm)]
  rcases Nat.even_or_odd k with ⟨r,h⟩|⟨r,h⟩
  · obtain rfl : k=2*r := by omega
    rw [A3_zero r (by omega) x E.nz E.dv E.cr E.dj,A3_zero r (by omega) z R.nz R.dv R.cr R.dj]
    simp only [x,vflip]
  · obtain rfl : k=2*r+1 := by omega
    rw [A3_zero_odd r x E.nz E.xz E.dv E.cr E.dj,A3_zero_odd r z R.nz R.xz R.dv R.cr R.dj]
    simp only [x,vflip]

/-- The pair product times the unmarked (bordered in odd width) recursive
Pfaffian, multiplied by the wall factors of the tail. -/
def tail (x : Fin k → K) (q : K) : K :=
  (∏ i : Fin k, (1-q*x i))*(∏ i, ∏ j ∈ Ioi i, ConcreteKernels.C (x i) (x j)) *
    recursivePf (initialEdge x 0) ((k+1)/2) (range (2*((k+1)/2)))

open private pairs from GogMagog.ConcreteKernels

private theorem tail_factor (x : Fin k → K) (q : K) (inj : Function.Injective x) :
    tail x q = initialFactor x 0 * (delta x * ∏ j : Fin k, (1-q*x j)) := by
  have nz : delta x≠0 := prod_ne_zero_iff.mpr (fun i _ => prod_ne_zero_iff.mpr
    (fun j hj => sub_ne_zero.mpr (fun e => (mem_Ioi.mp hj).ne (inj e).symm)))
  simp only [tail,initialFactor,zero_mul,sub_zero,prod_const_one,mul_one,pairs]
  field_simp [nz]; ring

/-- Every initial tail of length at least two vanishes after the full
reflection sum, for arbitrary wall mark q and every regular specialization. -/
theorem folded_tail_zero [CharZero K] {z : ℕ → K} (R : Regular k z 0) (hk : 2≤k) (q : K) :
    (∑ ε : Projection.Mask k, (∏ i, (sign (ε i):K))*
      tail (fun i => branch (z i) (ε i)) q)=0 := by
  let F:=initialFactor (fun i : Fin k => z i) 0
  calc
    _ = F * altDet (fun i : Fin k => z i) (fun a => 1-q*a) := by
      rw [altDet_expansion,Finset.mul_sum]
      apply sum_congr rfl;intro ε _
      let x:=fun i : Fin k => branch (z i) (ε i)
      have hy (i : Fin k) : v (x i)=v (z i) := by
        change v (branch _ _) = _; cases ε i <;> first | rfl | exact v_bar _
      have inj : Function.Injective x := by
        intro i j e; by_contra ij
        have ne := R.dv i i.isLt j j.isLt (fun h => ij (Fin.ext h))
        exact ne ((hy i).symm.trans ((congrArg v e).trans (hy j)))
      rw [tail_factor _ q inj,initial_zero_on_mask R (by omega) ε]
      dsimp only [F]; ring
    _ = 0 := by rw [linear_alt_zero _ q hk,mul_zero]

end
end GogMagog.InitialTail
