import GogMagog.GogInfinity10Factors
import GogMagog.TW10InfinityChart

namespace GogMagog.GogInfinityPairs
open RationalTowerResidue GogOriginSupport GogInfinityDegree GogInfinityChart TowerReduction
noncomputable section
variable {n : ℕ}
private abbrev t (n : ℕ) := coord (Spectral n) 2
private abbrev y (i : Fin n) := variableAt ℚ n i

private theorem distinct (i j : Fin n) (ne : i≠j) :
    Reflection.E (y i) (y j)≠0 ∧ Reflection.D (y i) (y j)≠0 ∧ Reflection.S (y i) (y j)≠0 ∧ y j-y i≠0 := by
  let x := ConcreteWeight.z n
  have h := IOTZProof.two_nodes i j ne
  have h1 := h.2.2.2
  rw [←Reflection.reflected_denominators] at h1
  have E := left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul h1))
  have S := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul h1))
  have D := right_ne_zero_of_mul (left_ne_zero_of_mul h1)
  have dif : x j-x i≠0 := sub_ne_zero.mpr (fun e => h.1 (congrArg Reflection.v e.symm))
  let f:=MarkedRegularity.embed n
  have map {w : Spectral n} (nz : f w≠0) : w≠0 := fun h => nz (h ▸ map_zero f)
  refine ⟨map ?_,map ?_,map ?_,map ?_⟩
  · simpa only [Reflection.E,map_sub,map_mul,map_one] using E
  · simpa only [Reflection.D,map_sub,map_mul,map_one,map_add] using D
  · simpa only [Reflection.S,map_sub,map_mul,map_add] using S
  · simpa only [map_sub] using dif

private theorem one_sub_pos {K : Type*} [Field K] {r} {T v : A K r} {d : ℤ}
    (ht : T≠0) (tg : Germ T (0:K)) (h : UnitDeg T d v) (hd : 0<d) :
    UnitDeg T d (1-v) := by
  rcases h with ⟨a,ha,h⟩
  refine ⟨0-a,sub_ne_zero.mpr ha.symm,?_⟩
  exact ((Lead.one T).raise ht tg hd).sub h

private theorem larger {K : Type*} [Field K] {r} {T v w : A K r} {d e : ℤ}
    (ht : T≠0) (tg : Germ T (0:K)) (h : UnitDeg T d v) (j : Bound T e w) (lt : e<d) :
    UnitDeg T d (v-w) ∧ UnitDeg T d (w-v) := by
  rcases h with ⟨a,ha,h⟩
  have we := j.choose_spec.raise ht tg lt
  exact ⟨⟨a-0,by simpa using ha,h.sub we⟩,⟨0-a,by simpa using ha,we.sub h⟩⟩

private theorem stationary (n : ℕ) (v : Spectral n) (h : v≠0) :
    UnitDeg (t n) 0 (ground (Spectral n) 3 v) :=
  ⟨v,h,Lead.ofGerm (Germ.ground 3 v)⟩

/-- The mixed factors have nonzero leading coefficients at the joint origin.
For a pair including the pole coordinate, all three two-body factors are
linear there. Pairs entirely among the spectators are constants. -/
theorem pairs (n : ℕ) (ht : t n≠0) (node : ∀ i, UnitDeg (t n) (s i) (points n i))
    (bar : ∀ i,UnitDeg (t n) (s i) (1-points n i)) (i j : Fin (n+1)) (ne : i≠j) :
    UnitDeg (t n) (s i+s j) (Reflection.E (points n i) (points n j)) ∧
    UnitDeg (t n) (s i+s j) (Reflection.D (points n i) (points n j)) ∧
    UnitDeg (t n) (s i+s j) (Reflection.S (points n i) (points n j)) ∧
    UnitDeg (t n) (s i+s j) (points n j-points n i) := by
  have tg : Germ (t n) (0:Spectral n) := Germ.coord 2
  have md : Reflection.D (points n i) (points n j)=1-points n i*(1-points n j) := by unfold Reflection.D;ring
  have ms : Reflection.S (points n i) (points n j)=1-(1-points n i)*(1-points n j) := by unfold Reflection.S;ring
  by_cases hot : 0<s i+s j
  · refine ⟨one_sub_pos ht tg ((node i).mul ht (node j)) hot,
      md ▸ one_sub_pos ht tg ((node i).mul ht (bar j)) hot,
      ms ▸ one_sub_pos ht tg ((bar i).mul ht (bar j)) hot,?_⟩
    by_cases iz : i=0
    · have jn : j≠0 := ne.symm.trans_eq iz
      have d := (larger ht tg (node i) (node j).lower (by simp [s,iz,jn])).2
      simpa only [s,iz,jn,if_false,if_true,add_zero] using d
    · have jz : j=0 := by by_contra jn;simp [s,iz,jn] at hot
      have d := (larger ht tg (node j) (node i).lower (by simp [s,iz,jz])).1
      simpa only [s,iz,jz,if_false,if_true,zero_add] using d
  · have iz : i≠0 := by rintro rfl;by_cases h : j=0 <;> simp [s,h] at hot
    have jz : j≠0 := by rintro rfl;simp [s,iz] at hot
    obtain ⟨I,rfl⟩ := Fin.exists_succ_eq.mpr iz
    obtain ⟨J,rfl⟩ := Fin.exists_succ_eq.mpr jz
    have nz := distinct I J (fun h => ne (congrArg Fin.succ h))
    simp only [s,Fin.succ_ne_zero,if_false,add_zero]
    change UnitDeg (t n) 0 (Reflection.E (ground _ 3 (y I)) (ground _ 3 (y J))) ∧
      UnitDeg (t n) 0 (Reflection.D (ground _ 3 (y I)) (ground _ 3 (y J))) ∧
      UnitDeg (t n) 0 (Reflection.S (ground _ 3 (y I)) (ground _ 3 (y J))) ∧
      UnitDeg (t n) 0 (ground _ 3 (y J)-ground _ 3 (y I))
    exact ⟨by simpa only [Reflection.E,map_mul,map_sub,map_one] using stationary n _ nz.1,
      by simpa only [Reflection.D,map_mul,map_add,map_sub,map_one] using stationary n _ nz.2.1,
      by simpa only [Reflection.S,map_mul,map_add,map_sub] using stationary n _ nz.2.2.1,
      by simpa only [map_sub] using stationary n _ nz.2.2.2⟩

end
end GogMagog.GogInfinityPairs
