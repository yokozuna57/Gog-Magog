import GogMagog.OddBoundary
import GogMagog.OddDeformation

/-! Odd (A6) by specializing the extra even vertex. -/
namespace GogMagog.OddSpecialization
open Finset Schur IOTZProof Reflection EvenDeterminants ConcreteKernels
noncomputable section
variable {K : Type*} [Field K] [CharZero K]

theorem initial_limit {r : ℕ} {z : ℕ → K} {p : K} (R : Regular (2*r+1) z p) :
    let n:=2*r+1
    let x:=fun i : Fin (n+1) => deform n z i
    let u:=fun i : Fin n => z i
    Specializes (initialFactor x 0) (initialFactor u 0) ∧
      Specializes (initialNumerator x (scalar p)) (initialNumerator u p) := by
  intro n x u
  let z' := fun i : Fin (n+1) => limit n z i
  obtain ⟨diff,cs,hm,hp,_,_⟩ := limit_regular R
  have inj : Function.Injective z' := by
    intro i j h; by_contra e
    exact diff i i.isLt j j.isLt (fun v => e (Fin.ext v)) h
  have c (i j : Fin (n+1)) (ne : i≠j) := cs i i.isLt j j.isLt (fun v => ne (Fin.ext v))
  have sp (i : Fin (n+1)) : Specializes (x i) (z' i) := deform_spec n z i
  have b0 := Specializes.initial (r:=r+1) sp (Specializes.zero (K:=K)) inj c
    (fun _ => by simp) (fun _ => by simp)
  have bp := Specializes.numerator (r:=r+1) sp (Specializes.scalar p) inj c
    (fun i => hm i i.isLt) (fun i => hp i i.isLt)
  have hi (i : ℕ) (h : i<n) : 1-z i ≠ 0 := right_ne_zero_of_mul (R.nz i h)
  change Specializes (initialFactor x 0) (initialFactor (fun i : Fin (n+1) => withLast n z 1 i) 0) at b0
  rw [initial_remove_last r z 0 hi,sub_zero,div_one] at b0
  change Specializes (initialNumerator x (scalar p)) (initialNumerator (fun i : Fin (n+1) => withLast n z 1 i) p) at bp
  rw [numerator_remove_last r z p hi R.p1] at bp
  exact ⟨b0,bp⟩

private theorem fold_limit {r : ℕ} (y : ℕ → K) (t : K) (hy : ∀ i<2*r+1,y i≠0) :
    let n:=2*r+1
    let Y:=withLast n y 0
    (-1:K)^((n+1).choose 2) * pairProd (n+1) (fun i j => V (Y i) (Y j)) / vand (n+1) Y *
        recursivePf (fun i j => L t (Y i) (Y j)) (r+1) (range (n+1)) =
    (-1:K)^(n.choose 2) * pairProd n (fun i j => V (y i) (y j)) / vand n y *
        recursivePf (lastEdge n (fun i j => L t (y i) (y j)) (fun _ => 1)) (r+1) (range (n+1)) := by
  intro n Y
  let W:=∏ i ∈ range n,y i
  have wn : W≠0 := prod_ne_zero_iff.mpr (fun i hi => hy i (mem_range.mp hi))
  have old (i : ℕ) (hi : i<n) : Y i=y i := if_neg hi.ne
  have last : Y n=0 := if_pos rfl
  have pf : recursivePf (fun i j => L t (Y i) (Y j)) (r+1) (range (n+1)) =
      recursivePf (lastEdge n (fun i j => L t (y i) (y j)) (fun _ => 1)) (r+1) (range (n+1)) := by
    apply rec_congr; intro i hi j hj ij
    have jj := mem_range.mp hj
    have il : i<n := by omega
    rw [old i il]; by_cases eq : j=n
    · subst j; simp [last,lastEdge,L,V,hy i il]
    · rw [old j (by omega)]; simp [lastEdge,eq]
  have pp : pairProd (n+1) (fun i j => V (Y i) (Y j)) = W*pairProd n (fun i j => V (y i) (y j)) := by
    rw [pair_succ]; congr 1
    · apply prod_congr rfl; intro i hi; simp [old i (mem_range.mp hi),last,V]
    · apply pairs_congr; intro i hi j hj _;rw [old i (mem_range.mp hi),old j (mem_range.mp hj)]
  have od : Odd n := ⟨r,rfl⟩
  have vd : vand (n+1) Y = -W*vand n y := by
    rw [vand,pair_succ]; congr 1
    · calc
        _ = ∏ i ∈ range n, -y i := by apply prod_congr rfl; intro i hi; rw [last,old i (mem_range.mp hi),zero_sub]
        _ = _ := by rw [prod_neg,card_range,od.neg_one_pow,neg_one_mul]
    · apply pairs_congr; intro i hi j hj _; rw [old i (mem_range.mp hi),old j (mem_range.mp hj)]
  rw [pp,vd,pf,Nat.choose_succ_succ,Nat.choose_one_right,pow_add,od.neg_one_pow]
  simp only [div_eq_mul_inv,mul_inv_rev,inv_neg]
  linear_combination (norm := ring) ((-1:K)^(n.choose 2)*pairProd n (fun i j => V (y i) (y j)) * (vand n y)⁻¹ * recursivePf (lastEdge n (fun i j => L t (y i) (y j)) (fun _ => 1)) (r+1) (range (n+1))) * (mul_inv_cancel₀ wn)

theorem A6_odd {r : ℕ} {z : ℕ → K} {p : K} (R : Regular (2*r+1) z p) :
    let n:=2*r+1
    let y:=fun i => v (z i)
    let t:=p*(p-1)
    (-1:K)^(n.choose 2) * pairProd n (fun i j => V (y i) (y j)) / vand n y *
        recursivePf (lastEdge n (fun i j => L t (y i) (y j)) (fun _ => 1)) (r+1) (range (n+1)) =
      initialFactor (fun i : Fin n => z i) 0 * initialNumerator (fun i : Fin n => z i) p := by
  intro n y t
  let x:=deform n z
  let a:=limit n z
  let Y:=fun i => v (x i)
  let b:=fun i => v (a i)
  let q:=scalar p
  let T:=q*(q-1)
  have E:=deform_regular R
  have A3:=A3_marked_even (r+1) (by omega) x q E.nz E.xz E.dv E.cr E.dj
    (fun i => E.hm _ i.isLt) (fun i => E.hp _ i.isLt)
  have A6:=A6_even_of_marked_A3 (r+1) (by omega) x T _ E.nz E.dv E.cr E.dj E.vr A3
  have sy (i : ℕ) : Specializes (Y i) (b i) := (deform_spec n z i).v
  have sq := Specializes.scalar p
  have st : Specializes T t := sq.mul (sq.sub Specializes.one)
  obtain ⟨_,_,_,_,dj,vj⟩ := limit_regular R
  have sv := Specializes.vand (n+1) (fun i _ => sy i)
  have hv : vand (n+1) b ≠ 0 := vand_nonzero _ _ dj
  have sg := (Specializes.one.neg (K:=K)).pow ((n+1).choose 2)
  have Pv:=Specializes.pair (n+1) (fun i _ j _ _ => (sy i).V (sy j))
  have pf:=Specializes.pf (r+1) (range (n+1))
    (f:=fun i j => L T (Y i) (Y j)) (g:=fun i j => L t (b i) (b j)) (by
      intro i hi j hj ij
      exact (((sy i).sub (sy j)).mul (Specializes.one.add ((st.mul (sy i)).mul (sy j)))).div
        ((sy i).V (sy j)) (vj _ (mem_range.mp hi) _ (mem_range.mp hj) ij.ne))
  have left:=(((sg.mul Pv).div sv hv).mul pf)
  have right:= (initial_limit R).1.mul (initial_limit R).2
  have eq := left.unique (A6.symm ▸ right)
  have at0 : b=withLast n y 0 := by
    funext i; dsimp only [b,a,y,limit,withLast]
    split_ifs <;> simp [v,bar]
  rw [at0,fold_limit y t R.nz] at eq
  exact eq

end
end GogMagog.OddSpecialization
