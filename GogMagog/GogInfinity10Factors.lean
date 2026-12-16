import GogMagog.GogInfinity10Degree
import GogMagog.ConcreteAlternation

namespace GogMagog.GogInfinityDegree
open Finset RationalTowerResidue GogOriginSupport ConcreteKernels
open private pairs from GogMagog.ConcreteKernels
noncomputable section
variable {K : Type*} [Field K] {r n : ℕ}
variable {T p q : A K r} {x : Fin (n+1) → A K r}

/-- Local degree and invertibility facts for single nodes and pairs. -/
structure Inputs (T : A K r) (x : Fin (n+1) → A K r) (p q : A K r) : Prop where
  nz : T≠0
  germ : Germ T (0:K)
  node (i) : UnitDeg T (s i) (x i)
  bar (i) : UnitDeg T (s i) (1-x i)
  pm : Bound T 0 p
  qm : Bound T 0 q
  px (i) : UnitDeg T (s i) (1-p*x i)
  pb (i) : UnitDeg T (s i) (1-p*(1-x i))
  qx (i) : UnitDeg T (s i) (1-q*x i)
  qb (i) : UnitDeg T (s i) (1-q*(1-x i))
  E (i j) : i≠j → UnitDeg T (s i+s j) (Reflection.E (x i) (x j))
  D (i j) : i≠j → UnitDeg T (s i+s j) (Reflection.D (x i) (x j))
  S (i j) : i≠j → UnitDeg T (s i+s j) (Reflection.S (x i) (x j))
  diff (i j) : i≠j → UnitDeg T (s i+s j) (x j-x i)

private theorem pair_exp (n : ℕ) :
    ∑ i : Fin (n+1),∑ j ∈ Ioi i,(s i+s j)=(n:ℤ) := by
  rw [Fin.sum_univ_succ,Fin.sum_Ioi_zero]
  simp only [Fin.sum_Ioi_succ,s,Fin.succ_ne_zero,if_false,if_pos rfl,add_zero,
    zero_add,sum_const_zero,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one,if_true]

private theorem paired (H : Inputs T x p q) (f : A K r → A K r → A K r) (b : ℤ)
    (h : ∀ i j,i≠j → UnitDeg T ((s i+s j)*b) (f (x i) (x j))) :
    UnitDeg T (n*b) (pairs x f) := by
  have E := UnitDeg.finprod H.nz univ (fun i => ∏ j∈Ioi i,f (x i) (x j))
    (fun i => ∑ j ∈ Ioi i, (s i+s j)*b)
    (fun i _ => UnitDeg.finprod H.nz (Ioi i) _ _ (fun j hj => h i j (mem_Ioi.mp hj).ne))
  simpa only [←sum_mul,pair_exp,pairs] using E

private theorem product (H : Inputs T x p q) (f : Fin (n+1) → A K r) (b : ℤ)
    (h : ∀ i,UnitDeg T (s i*b) (f i)) :
    UnitDeg T b (∏ i,f i) := by
  simpa only [←sum_mul,sum_s,one_mul] using UnitDeg.finprod H.nz univ f _ (fun i _ => h i)

private theorem c (H : Inputs T x p q) (i j : Fin (n+1)) (ne : i≠j) :
    UnitDeg T ((s i+s j)*2) (ConcreteKernels.C (x i) (x j)) := by
  simpa only [ConcreteKernels.C,mul_two] using (H.E i j ne).mul H.nz (H.S i j ne)

private theorem corr (H : Inputs T x p q) (i : Fin (n+1)) :
    Bound T 0 (correction x p i) := by
  have a := (H.pm.mul H.nz (H.bar i).lower).div H.nz (H.pb i)
  have h (j) (hj : j∈univ.erase i) : Bound T 0 (Reflection.D (x i) (x j)/Reflection.S (x i) (x j)) := by
    have ne := (mem_erase.mp hj).1.symm
    simpa using (H.D i j ne).lower.div H.nz (H.S i j ne)
  simpa [correction] using a.mul H.nz (Bound.finprod H.nz _ _ (fun _ => 0) h)

private theorem factor_edge (H : Inputs T x p q) (i j : ℕ) (lt : i<j) :
    Bound T 0 (initialEdge x p i j) := by
  by_cases hi : i<n+1
  · by_cases hj : j<n+1
    · let u : Fin (n+1) := ⟨i,hi⟩
      let v : Fin (n+1) := ⟨j,hj⟩
      have ne : u≠v := fun e => lt.ne (congrArg Fin.val e)
      have ab := (H.diff u v ne).lower.div H.nz (c H u v ne)
      have deg : (s u+s v)-(s u+s v)*2 ≤ 0 := by simp [s];split_ifs <;> omega
      have h1 := ab.mono H.nz H.germ deg
      simp only [initialEdge,dif_pos hi,dif_pos hj]
      change Bound T 0 ((_ : A K r) + if Even (n+1) then correction x p u-correction x p v else 0)
      split_ifs
      · exact h1.add ((corr H u).sub (corr H v))
      · simpa using h1
    · simp only [initialEdge,dif_pos hi,dif_neg hj];split_ifs <;>
        first | exact (Bound.one T).add (corr H _) | exact Bound.zero _ _
  · have hj : ¬j<n+1 := by omega
    simp [initialEdge,hi,hj,Bound.zero]

private theorem pf_bounded (ht : T≠0) (f : ℕ → ℕ → A K r) (edge : ∀ i j,i<j → Bound T 0 (f i j))
    (l : ℕ) (t : Finset ℕ) : Bound T 0 (Schur.recursivePf f l t) := by
  induction l generalizing t with
  | zero => exact Bound.one T
  | succ l ih =>
    rw [Schur.recursivePf];split_ifs with hn
    · apply Bound.finsum;intro j hj
      have lt : t.min' hn<j := lt_of_le_of_ne (min'_le _ _ (mem_erase.mp hj).2) (mem_erase.mp hj).1.symm
      have sg : Bound T 0 (Schur.cofactorSign (t.erase (t.min' hn)) j) := by
        rw [Schur.cofactorSign]
        have B (i : ℕ) : Bound T 0 (if i<j then (-1:A K r) else 1) := by
          split_ifs
          · simpa only [zero_sub] using (Bound.zero T 0).sub (Bound.one T)
          · exact Bound.one T
        simpa using Bound.finprod ht _ _ (fun _ => 0) (fun i _ => B i)
      simpa using (sg.mul ht (edge _ _ lt)).mul ht (ih _)
    · exact Bound.zero _ _

theorem initial (H : Inputs T x p q) : Bound T ((n:ℤ)-1) (initialFactor x p) := by
  have C := paired H ConcreteKernels.C 2 (c H)
  have D := paired H (fun u v => v-u) 1 (fun i j en => by simpa using H.diff i j en)
  have P := product H (fun i => 1-p*x i) 1 (fun i => by simpa using H.px i)
  have pf := pf_bounded H.nz _ (factor_edge H) ((n+1+1)/2) (range (2*((n+1+1)/2)))
  have z := (C.lower.div H.nz (D.mul H.nz P)).mul H.nz pf
  convert z using 1
  ring

private theorem value (H : Inputs T x p q) (i : Fin (n+1)) :
    UnitDeg T (s i*2) (ConcreteWeight.v (x i)) := by
  simpa only [ConcreteWeight.v,mul_two] using (H.node i).mul H.nz (H.bar i)

private theorem body (H : Inputs T x p q) (i : Fin (n+1)) (e : ℤ) (j : ℕ)
    (b : Bool) :
    let t:=MagogDeterminant.branch (x i) b
    Bound T (s i*(e+2+j)) (ConcreteWeight.oneBody p q e t*t^j) := by
  intro t
  have A : UnitDeg T (s i) t := by cases b <;> first | exact H.node i | exact H.bar i
  have B : UnitDeg T (s i) (1-p*t) := by cases b <;> first | exact H.px i | exact H.pb i
  have C : UnitDeg T (s i) (1-q*t) := by cases b <;> first | exact H.qx i | exact H.qb i
  have out := ((((A.zpow e).mul H.nz B).mul H.nz C).lower).mul H.nz (A.lower.pow j)
  convert out using 1
  ring

theorem common (H : Inputs T x p q) (m h : ℕ) :
    Bound T (1-(m:ℤ)-2*n-2*h) (ConcreteWeight.common x p q (2-((m+n+1:ℕ):ℤ)) (n+h)) := by
  let e:ℤ := 2-((m+n+1:ℕ):ℤ)
  let Z := ConcreteWeight.altDet x (ConcreteWeight.oneBody p q e)
  have det : Bound T (e+2+n) Z := by
    have hh (i j : Fin (n+1)) :
        Bound T (s j*(e+2+n)) (ConcreteWeight.oneBody p q e (x j)*(x j)^i.val -
          ConcreteWeight.oneBody p q e (1-x j)*(1-x j)^i.val) := by
      have h0 : s j*(e+2+i.val)≤s j*(e+2+n) := by have := i.isLt;simp [s];split_ifs <;> omega
      exact ((body H j e i.val false).mono H.nz H.germ h0).sub ((body H j e i.val true).mono H.nz H.germ h0)
    simpa only [←sum_mul,sum_s,one_mul,Z,ConcreteWeight.altDet] using
      Bound.det H.nz (Matrix.of fun i j => _) (fun j => s j*(e+2+n)) hh
  have lm := product H (fun i => MagogDeterminant.lambda (x i)) (-2) (fun i => by
    simpa only [MagogDeterminant.lambda,ConcreteWeight.v,mul_neg, neg_mul] using (value H i).inv)
  have bd := product H (fun i => ConcreteWeight.boundary q (ConcreteWeight.v (x i))) 2 (fun i => by
    have eq : ConcreteWeight.boundary q (ConcreteWeight.v (x i))=(1-q*x i)*(1-q*(1-x i)) := by
      unfold ConcreteWeight.boundary ConcreteWeight.v;ring
    simpa only [eq,mul_two] using (H.qx i).mul H.nz (H.qb i))
  have out := ((lm.lower.pow (n+h)).mul H.nz det).div H.nz bd
  convert out using 1
  dsimp [e]
  push_cast
  ring

private theorem row_bound (H : Inputs T x p q) (i : Fin (n+1)) (j : ℕ) :
    Bound T (s i*(j-1:ℤ)) (OrbitRows.g (x i) j) := by
  have s0 : 0≤s i := by simp [s];split_ifs <;> omega
  have pos : Bound T 0 (OrbitRows.pos (x i)) := by
    simpa only [sub_self,OrbitRows.pos] using (H.node i).lower.div H.nz (H.bar i)
  have neg : Bound T (s i) (OrbitRows.neg (x i)) := by
    rw [OrbitRows.neg,←neg_sub (1:A K r) (x i)]
    simpa only [zero_sub] using (Bound.zero T (s i)).sub (H.bar i).lower
  have hh (j : ℕ) : Bound T (s i*j) (OrbitRows.hom (OrbitRows.pos (x i)) (OrbitRows.neg (x i)) j) := by
    induction j with
    | zero => simpa [OrbitRows.hom] using Bound.one T
    | succ j ih =>
      rw [OrbitRows.hom]
      exact ((pos.mul H.nz ih).mono H.nz H.germ (by push_cast; nlinarith)).add (neg.pow _)
  have v := (hh j).div H.nz (H.bar i)
  convert v using 1
  ring

theorem kernel (H : Inputs T x p q) :
    Bound T (-2) (gogKernel x q) := by
  let M := Matrix.of fun i j : Fin (n+1) => OrbitRows.g (x i) j.val
  have dt : Bound T ((n:ℤ)-1) M.det := by
    rw [←Matrix.det_transpose]
    have E := Bound.det H.nz M.transpose (fun i => s i*((n:ℤ)-1)) (by
      intro j i;have q:=row_bound H i j.val
      exact q.mono H.nz H.germ (by have := j.isLt;simp [s];split_ifs <;> omega))
    simpa only [←sum_mul,sum_s,one_mul] using E
  have den := paired H (fun u w => Reflection.E u w*Reflection.D u w*Reflection.D w u) 3 (by
    intro i j ne
    have h := ((H.E i j ne).mul H.nz (H.D i j ne)).mul H.nz (H.D j i ne.symm)
    convert h using 1
    ring)
  have top := product H (fun i => (ConcreteWeight.v (x i))^((n+1:ℤ)-2)*(1-q*(1-x i)))
    (2*((n+1:ℤ)-2)+1) (by
    intro i
    have z := ((value H i).zpow ((n+1:ℤ)-2)).mul H.nz (H.qb i)
    convert z using 1
    ring)
  have out := (dt.div H.nz den).mul H.nz top.lower
  convert out using 1
  ring

/-- Single-coordinate decay with its full surplus depending on m,n,h. -/
theorem density (H : Inputs T x p q) (m h : ℕ) :
    Bound T (-(m:ℤ)-n-2*h-2)
      (ConcreteWeight.common x p q (2-((m+n+1:ℕ):ℤ)) (n+h) * (initialFactor x p * gogKernel x q)) := by
  have B := (common H m h).mul H.nz ((initial H).mul H.nz (kernel H))
  convert B using 1
  ring

end
end GogMagog.GogInfinityDegree
