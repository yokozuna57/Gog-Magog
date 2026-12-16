import GogMagog.GogInfinity10Moving
import GogMagog.GogResidue10Primitive

/-! Reduce all center changes to the three moving residues with the first
spectator as partner. All permutations act on the underlying rational
function before the outer residue is taken. -/
namespace GogMagog.TW10FirstPartner
open Finset TowerReduction RationalTowerResidue GogGeneralPoleSupport
  ConcreteWeight GogTwoMovingPoles ExactMovingPole GogPhysicalPolePresentation
  GogSpectralSwap
open ConcreteKernels (kernel)
open private mixed_prod pole branch from GogMagog.GogResidue10Physical
open private regular_fraction from GogMagog.MixedPoleRegular
open private point_lift from GogMagog.ResidueShuffle
noncomputable section

abbrev W (m n h a b : ℕ) : RatFunc (Spectral n) :=
  extract (n+1) a b (weight m n h * kernel .gog (n+1))

private def under {n : ℕ} (π : Equiv.Perm (Fin n)) : Equiv.Perm (Fin (n+1)) where
  toFun := Fin.cases 0 (fun j => (π j).succ)
  invFun := Fin.cases 0 (fun j => (π.symm j).succ)
  left_inv := Fin.cases rfl (fun j => by simp)
  right_inv := Fin.cases rfl (fun j => by simp)

private theorem lift_perm {n : ℕ} (π : Equiv.Perm (Fin n)) (v : Spectral (n+1)) :
    TowerReflection.lift (perm (K:=ℚ) π).toRingHom v = perm (under π) v := by
  induction v using TowerReflection.generators ℚ (n+1) with
  | hc a =>
    rw [ground_perm]; exact (TowerReflection.lift_C _ _).trans (congrArg RatFunc.C (ground_perm π a))
  | hx i =>
    rw [variable_perm]
    refine Fin.cases (TowerReflection.lift_X _) (fun j => ?_) i
    exact (TowerReflection.lift_C _ _).trans (congrArg RatFunc.C (variable_perm π j))
  | ha f g hf hg => simp only [map_add,hf,hg]
  | hm f g hf hg => simp only [map_mul,hf,hg]
  | hi f hf => simp only [map_inv₀,hf]

theorem perm_residue {n : ℕ} (m h a b : ℕ) (π : Equiv.Perm (Fin n)) (i : Fin n) (c : Curve) :
    perm (K:=ℚ) π (Residue.atPoint (root n i c) (W m n h a b)) =
      Residue.atPoint (root n (π i) c) (W m n h a b) := by
  let φ:=(perm (K:=ℚ) π).toRingHom
  have p : φ (root n i c)=root n (π i) c := by
    cases c <;> simp [root,Curve.point,φ,variable_perm]
  have f : TowerReflection.lift φ (W m n h a b)=W m n h a b :=
    (lift_perm π _).trans (GogGeneralSymmetry.extracted m n h a b (under π))
  have nat := point_lift φ (root n i c) (W m n h a b)
  rw [p,f] at nat
  exact nat.symm

theorem all_partners (m n h a b : ℕ)
    (first : ∀ c, Exact (coordinate ℚ (n+1))
      (Residue.atPoint (root (n+1) 0 c) (W m (n+1) h a b))) (i : Fin (n+1)) (c : Curve) :
    Exact (coordinate ℚ (n+1)) (Residue.atPoint (root (n+1) i c) (W m (n+1) h a b)) := by
  have e:=GogGeneralCenters.exact_permute (Equiv.swap 0 i) (first c)
  rwa [perm_residue,Equiv.swap_apply_left] at e

/-- The outer residue is zero at every point other than the two endpoints
and the three actual denominator roots per partner. -/
theorem outside (m n h a b : ℕ) (t : Spectral n) (z : t≠0) (o : t≠1)
    (miss : ∀ i c, t≠root n i c) : Residue.atPoint t (W m n h a b)=0 := by
  classical
  obtain ⟨p,r,hp⟩:=GogSeparatedRegular.extracted m n h a b
  let q:=(GogSpectralEndpointRing.edge (Spectral n))^r
  let d:=Polynomial.C (spectator n)* ∏ i : Fin n × Fin 3, (Polynomial.X-Polynomial.C (pole n i))
  have qn : q.eval t≠0 := by
    simp only [q,GogSpectralEndpointRing.edge,Polynomial.eval_pow,Polynomial.eval_mul,Polynomial.eval_X,
      Polynomial.eval_sub,Polynomial.eval_one]
    exact pow_ne_zero _ (mul_ne_zero z (sub_ne_zero.mpr o.symm))
  have dn : d.eval t≠0 := by
    simp only [d,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_prod,Polynomial.eval_sub,Polynomial.eval_X]
    exact mul_ne_zero (spectator_ne_zero n) (prod_ne_zero_iff.mpr (fun i _ => sub_ne_zero.mpr (miss i.1 (branch i.2))))
  have den : mixedDen n=algebraMap _ (RatFunc (Spectral n)) d := mixed_prod n
  have sep : extract (n+1) a b (separated m n h) =
      algebraMap _ (RatFunc (Spectral n)) p/algebraMap _ (RatFunc (Spectral n)) q := by
    simpa only [q,map_pow] using hp
  unfold W
  rw [physical_fraction,den,sep,div_div,←map_mul (algebraMap _ (RatFunc (Spectral n))) q d]
  exact regular_fraction t p (q*d) (by rw [Polynomial.eval_mul];exact mul_ne_zero qn dn)

theorem moving_of_first (m n h a b : ℕ)
    (first : ∀ c, Exact (coordinate ℚ (n+1))
      (Residue.atPoint (root (n+1) 0 c) (W m (n+1) h a b))) :
    GogInfinityPhysical.movingCondition m (n+1) h a b := by
  classical
  have off (t : Spectral (n+1)) (z : t≠0) (o : t≠1) :
      Exact (coordinate ℚ (n+1)) (Residue.atPoint t (W m (n+1) h a b)) := by
    by_cases H : ∃ i c, t=root (n+1) i c
    · obtain ⟨i,c,rfl⟩:=H
      exact all_partners m n h a b first i c
    · push_neg at H
      rw [outside _ _ _ _ _ t z o H]
      exact exact_zero _
  intro t _ z o
  apply exact_add (off t z o) (off _ (sub_ne_zero.mpr o.symm) ?_)
  intro h
  exact z (by linear_combination -h)

end
end GogMagog.TW10FirstPartner
