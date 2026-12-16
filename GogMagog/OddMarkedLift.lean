import GogMagog.OddSpecialization

/-! Transport of the even initial Pfaffian and regularized determinants
through specialization of a formal spectral variable. -/
namespace GogMagog.OddSpecialization
open Finset Schur IOTZProof Reflection EvenDeterminants ConcreteKernels
open private pairs from GogMagog.ConcreteKernels
noncomputable section
variable {K : Type*} [Field K]

namespace Specializes
theorem v {x : LaurentSeries K} {a : K} (h : Specializes x a) : Specializes (Reflection.v x) (Reflection.v a) :=
  h.mul (one.sub h)
theorem E {x y : LaurentSeries K} {a b : K} (h : Specializes x a) (g : Specializes y b) :
    Specializes (Reflection.E x y) (Reflection.E a b) := one.sub (h.mul g)
theorem S {x y : LaurentSeries K} {a b : K} (h : Specializes x a) (g : Specializes y b) :
    Specializes (Reflection.S x y) (Reflection.S a b) := (h.add g).sub (h.mul g)
theorem D {x y : LaurentSeries K} {a b : K} (h : Specializes x a) (g : Specializes y b) :
    Specializes (Reflection.D x y) (Reflection.D a b) := (one.sub h).add (h.mul g)
theorem C {x y : LaurentSeries K} {a b : K} (h : Specializes x a) (g : Specializes y b) :
    Specializes (ConcreteKernels.C x y) (ConcreteKernels.C a b) := (h.E g).mul (h.S g)
theorem V {x y : LaurentSeries K} {a b : K} (h : Specializes x a) (g : Specializes y b) :
    Specializes (Reflection.V x y) (Reflection.V a b) :=
  ((h.add g).sub (((nat 3).mul h).mul g)).add ((h.pow 2).mul (g.pow 2))
theorem pair (n : ℕ) {f : ℕ → ℕ → LaurentSeries K} {g : ℕ → ℕ → K}
    (h : ∀ i<n, ∀ j<n, i<j → Specializes (f i j) (g i j)) :
    Specializes (pairProd n f) (pairProd n g) := by
  simp only [pair_fin]
  apply prod; intro i _; apply prod; intro j hj; exact h _ i.isLt _ j.isLt (show i<j from mem_Ioi.mp hj)
theorem vand (n : ℕ) {x : ℕ → LaurentSeries K} {z : ℕ → K} (h : ∀ i<n, Specializes (x i) (z i)) :
    Specializes (EvenDeterminants.vand n x) (EvenDeterminants.vand n z) :=
  pair n (fun i hi j hj _ => (h j hj).sub (h i hi))
theorem correction {k : ℕ} {x : Fin k → LaurentSeries K} {z : Fin k → K} {p : LaurentSeries K} {q : K}
    (h : ∀ i, Specializes (x i) (z i)) (hq : Specializes p q)
    (hs : ∀ i j, i≠j → ConcreteKernels.C (z i) (z j)≠0)
    (hm : ∀ i, 1-q*(1-z i)≠0) (i : Fin k) :
    Specializes (ConcreteKernels.correction x p i) (ConcreteKernels.correction z q i) := by
  let a := hq.mul (one.sub (h i))
  apply mul (a.div (one.sub a) (hm i))
  apply prod; intro j hj
  exact ((h i).D (h j)).div ((h i).S (h j)) (right_ne_zero_of_mul (hs i j (mem_erase.mp hj).1.symm))

theorem initial {r : ℕ} {x : Fin (2*r) → LaurentSeries K} {z : Fin (2*r) → K}
    {p : LaurentSeries K} {q : K} (h : ∀ i, Specializes (x i) (z i)) (hq : Specializes p q)
    (hz : Function.Injective z) (hs : ∀ i j, i≠j → ConcreteKernels.C (z i) (z j)≠0)
    (hm : ∀ i, 1-q*(1-z i)≠0) (hp : ∀ i, 1-q*z i≠0) :
    Specializes (initialFactor x p) (initialFactor z q) := by
  have hd : MagogDeterminant.delta z≠0 := prod_ne_zero_iff.mpr (fun i _ => prod_ne_zero_iff.mpr
    (fun j hj => sub_ne_zero.mpr (hz.ne (mem_Ioi.mp hj).ne.symm)))
  have co := correction h hq hs hm
  unfold initialFactor
  apply mul
  · apply div
    · apply prod; intro i _; apply prod; intro j _; exact (h i).C (h j)
    · apply mul
      · apply prod; intro i _; apply prod; intro j _; exact (h j).sub (h i)
      · apply prod; intro i _; exact one.sub (hq.mul (h i))
    · exact mul_ne_zero hd (prod_ne_zero_iff.mpr (fun i _ => hp i))
  · rw [show (2*r+1)/2=r by omega]
    apply pf; intro i hi j hj ij
    have il := mem_range.mp hi
    have jl := mem_range.mp hj
    have ev : Even (2*r) := ⟨r,by omega⟩
    simp only [initialEdge,dif_pos il,dif_pos jl,ev,if_true]
    let a : Fin (2*r) := ⟨i,il⟩
    let b : Fin (2*r) := ⟨j,jl⟩
    exact (((h b).sub (h a)).div ((h a).C (h b)) (hs a b (fun eq => ij.ne (congrArg Fin.val eq)))).add
      ((co a).sub (co b))

theorem numerator {r : ℕ} {x : Fin (2*r) → LaurentSeries K} {z : Fin (2*r) → K}
    {p : LaurentSeries K} {q : K} (h : ∀ i, Specializes (x i) (z i)) (hq : Specializes p q)
    (hz : Function.Injective z) (hs : ∀ i j, i≠j → ConcreteKernels.C (z i) (z j)≠0)
    (hm : ∀ i, 1-q*(1-z i)≠0) (hp : ∀ i, 1-q*z i≠0) :
    Specializes (initialNumerator x p) (initialNumerator z q) := by
  apply mul (initial h hq hz hs hm hp)
  apply prod; intro i _
  exact (one.sub hq).add ((hq.pow 2).mul (h i).v)
end Specializes
end
end GogMagog.OddSpecialization
