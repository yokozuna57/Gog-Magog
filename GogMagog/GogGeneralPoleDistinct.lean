import GogMagog.GogGeneralPoleSupport

/-! The three physical mixed factors per spectator have distinct roots and
nonzero leading coefficient at arbitrary width. -/
namespace GogMagog.GogGeneralPoleSupport
open GogTwoMovingPoles ConcreteWeight TowerReduction RationalTowerResidue Finset
open private variable_ne from GogMagog.MarkedRegularity
noncomputable section

private def num {R : Type*} [CommRing R] (c : Curve) (x : R) : R :=
  match c with | .reciprocal => 1 | .second => x-1 | .third => 1
private def den {R : Type*} [CommRing R] (c : Curve) (x : R) : R :=
  match c with | .reciprocal => x | .second => x | .third => 1-x

private theorem map_num {R T : Type*} [CommRing R] [CommRing T] (f : R →+* T) (c : Curve) (x : R) :
    f (num c x)=num c (f x) := by cases c <;> simp [num]
private theorem map_den {R T : Type*} [CommRing R] [CommRing T] (f : R →+* T) (c : Curve) (x : R) :
    f (den c x)=den c (f x) := by cases c <;> simp [den]

private theorem num_formula {K : Type*} [Field K] (c : Curve) (z : K) (hz : z≠0) :
    c.point z=num c z/den c z := by
  cases c <;> simp only [Curve.point,num,den,one_div]
  field_simp [hz]

private theorem den_nonzero (n : ℕ) (i : Fin n) (c : Curve) : den c (variableAt ℚ n i)≠0 := by
  have z : variableAt ℚ n i≠0 := by simpa using variable_ne i 0
  have o : variableAt ℚ n i≠1 := by simpa using variable_ne i 1
  cases c <;> simp [den,z,sub_ne_zero.mpr o.symm]

private theorem test {n : ℕ} {i j : Fin n} {c d : Curve}
    (heq : root n i c=root n j d) (w : Fin n → ℚ) :
    num c (w i)*den d (w j)=num d (w j)*den c (w i) := by
  change c.point _=d.point _ at heq
  rw [num_formula c _ (by simpa using variable_ne i 0),
    num_formula d _ (by simpa using variable_ne j 0),
    div_eq_div_iff (den_nonzero n i c) (den_nonzero n j d)] at heq
  let u (k : Fin n) := (MvPolynomial.X k : MultivariateResidue.Poly ℚ n)
  have eq : num c (u i)*den d (u j)=num d (u j)*den c (u i) := by
    apply MultivariateResidue.polyMap_injective ℚ n
    simpa only [map_mul,map_num,map_den,u,MultivariateResidue.polyMap_X] using heq
  have e:=congrArg (MvPolynomial.eval w) eq
  simpa only [map_mul,map_num,map_den,u,MvPolynomial.eval_X] using e

/-- Pairwise distinctness of the entire list of 3n candidate moving poles. -/
theorem root_injective (n : ℕ) : Function.Injective (fun z : Fin n × Curve => root n z.1 z.2) := by
  rintro ⟨i,c⟩ ⟨j,d⟩ h
  by_cases eq : i=j
  · subst j
    have s:=test h (fun _ => 3)
    cases c <;> cases d <;> norm_num [num,den] at s ⊢
  · have s:=test h (fun k => if k=i then 3 else 5)
    cases c <;> cases d <;> norm_num [num,den,Ne.symm eq] at s

/-- The constant spectator prefactor in the split denominator cannot vanish. -/
theorem spectator_ne_zero (n : ℕ) : spectator n≠0 := by
  let z:=variableAt ℚ n
  have pair (i j : Fin n) (ne : i≠j) : cross (z i) (z j)≠0 := by
    let e:=MarkedRegularity.embed n
    have vh := (IOTZProof.two_nodes i j ne).2.2.2
    have d := Reflection.reflected_denominators (ConcreteWeight.z n i) (ConcreteWeight.z n j)
    rw [←d] at vh
    have emb : e (cross (z i) (z j))=cross (ConcreteWeight.z n i) (ConcreteWeight.z n j) := by
      simp [cross,Reflection.E,Reflection.D]
      rfl
    intro h
    have h' := congrArg e h
    rw [emb,map_zero] at h'
    apply vh
    calc _ = cross (ConcreteWeight.z n i) (ConcreteWeight.z n j) * Reflection.S (ConcreteWeight.z n i) (ConcreteWeight.z n j) := by unfold cross;ring
         _ = _ := by rw [h',zero_mul]
  unfold spectator
  apply mul_ne_zero
  · unfold GogFold.pair
    exact prod_ne_zero_iff.mpr (fun i _ => prod_ne_zero_iff.mpr (fun j hj => pair i j (mem_Ioi.mp hj).ne))
  · apply prod_ne_zero_iff.mpr;intro j _
    have z0 : variableAt ℚ n j≠0 := by simpa using variable_ne j 0
    have z1 : variableAt ℚ n j≠1 := by simpa using variable_ne j 1
    exact mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr z0) (sub_ne_zero.mpr z1)) z0

end
end GogMagog.GogGeneralPoleSupport
