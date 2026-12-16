import GogMagog.OddMarkedCoordinates

/-! The two regular specializations P=0 and P=1 have exactly the same
cleared initial numerator. A common formal deformation covers both parities,
including the removable P=1 restriction of the odd-rank A3 proof. -/
namespace GogMagog.GogInitialBoundarySymmetry
open Finset ConcreteKernels TowerReduction GogMagog.IOTZProof OddSpecialization
open private pairs from GogMagog.ConcreteKernels
noncomputable section
variable {K : Type*} [Field K]

private theorem init_spec {k : ℕ} (z : Fin k → K) (p : LaurentSeries K)
    (q : K) (hq : Specializes p q) (inj : Function.Injective z)
    (nz : ∀ i j, i≠j → C (z i) (z j)≠0) (hm : ∀ i,1-q*(1-z i)≠0) (hp : ∀ i,1-q*z i≠0) :
    Specializes (initialNumerator (fun i => scalar (z i)) p) (initialNumerator z q) := by
  let h := fun i => OddSpecialization.Specializes.scalar (z i)
  have co := OddSpecialization.Specializes.correction h hq nz hm
  have ie (i j : ℕ) (lt : i<j) :
      Specializes (initialEdge (fun i => scalar (z i)) p i j) (initialEdge z q i j) := by
    by_cases hi : i<k
    · by_cases hj : j<k
      · let a : Fin k:=⟨i,hi⟩
        let b : Fin k:=⟨j,hj⟩
        have ab : a≠b := fun e => lt.ne (congrArg Fin.val e)
        simp only [initialEdge,dif_pos hi,dif_pos hj]
        apply OddSpecialization.Specializes.add (((h b).sub (h a)).div ((h a).C (h b)) (nz a b ab))
        split
        · exact (co a).sub (co b)
        · exact OddSpecialization.Specializes.zero
      · simp only [initialEdge,dif_pos hi,dif_neg hj]
        split
        · exact OddSpecialization.Specializes.one.add (co _)
        · exact OddSpecialization.Specializes.zero
    · have hj : ¬ j<k := by omega
      simp only [initialEdge,dif_neg hi,dif_neg hj,ite_self]
      exact OddSpecialization.Specializes.zero
  apply OddSpecialization.Specializes.mul
  · unfold initialFactor
    apply OddSpecialization.Specializes.mul
    · apply OddSpecialization.Specializes.div
      · apply OddSpecialization.Specializes.prod;intro i _;apply OddSpecialization.Specializes.prod;intro j _;exact (h i).C (h j)
      · apply OddSpecialization.Specializes.mul
        · apply OddSpecialization.Specializes.prod;intro i _;apply OddSpecialization.Specializes.prod;intro j _;exact (h j).sub (h i)
        · apply OddSpecialization.Specializes.prod;intro i _;exact OddSpecialization.Specializes.one.sub (hq.mul (h i))
      · exact mul_ne_zero (prod_ne_zero_iff.mpr fun i _ => prod_ne_zero_iff.mpr fun j hj =>
          sub_ne_zero.mpr (inj.ne (mem_Ioi.mp hj).ne.symm)) (prod_ne_zero_iff.mpr fun i _ => hp i)
    · exact OddSpecialization.Specializes.pf _ _ (fun i _ j _ ij => ie i j ij)
  · apply OddSpecialization.Specializes.prod;intro i _
    exact (OddSpecialization.Specializes.one.sub hq).add ((hq.pow 2).mul (h i).v)

private theorem common {k : ℕ} [CharZero K] (pos : 0<k) (z : ℕ → K) (p q : K)
    (hp : Regular k z p) (hq : Regular k z q) (eq : p*(p-1)=q*(q-1)) :
    initialNumerator (fun i : Fin k => z i) p=initialNumerator (fun i : Fin k => z i) q := by
  rcases Nat.even_or_odd k with ⟨r,e⟩|⟨r,e⟩
  · obtain rfl : k=2*r := by omega
    rw [A3_marked_even r (by omega) z p hp.nz hp.xz hp.dv hp.cr hp.dj
      (fun i => hp.hm _ i.isLt) (fun i => hp.hp _ i.isLt),
      A3_marked_even r (by omega) z q hq.nz hq.xz hq.dv hq.cr hq.dj
      (fun i => hq.hm _ i.isLt) (fun i => hq.hp _ i.isLt),eq]
  · obtain rfl : k=2*r+1 := by omega
    rw [A3_odd hp,A3_odd hq,eq]

private theorem regular_scalar {k : ℕ} [CharZero K] {z : ℕ → K} {u : K}
    (ref : Regular k z u) (p : LaurentSeries K) (v : K) (sp : Specializes p v)
    (hm : ∀ i<k,1-v*(1-z i)≠0) (hp : ∀ i<k,1-v*z i≠0) (hn : 1-p≠0) :
    Regular k (fun i => scalar (z i)) p := by
  have mv (c : K) : Reflection.v (scalar c)=scalar (Reflection.v c) := by simp [Reflection.v,Reflection.bar]
  have mj (c : K) : EvenDeterminants.J (scalar c)=scalar (EvenDeterminants.J c) := by simp [EvenDeterminants.J]
  have spectral_map (c : K) : spectral (scalar c)=scalar (spectral c) := by
    simp only [spectral,map_add,map_sub,map_div₀,map_ofNat,map_one,map_mul,mv]
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,hn⟩
  · intro i hi;rw [mv];exact scalar.injective.ne (ref.nz i hi) |>.trans_eq (map_zero scalar)
  · intro i hi;rw [spectral_map];exact scalar.injective.ne (ref.xz i hi) |>.trans_eq (map_zero scalar)
  · intro i hi j hj ne;rw [mv,mv];exact scalar.injective.ne (ref.dv i hi j hj ne)
  · intro i hi j hj ne
    exact ((OddSpecialization.Specializes.scalar _).C (OddSpecialization.Specializes.scalar _)).nonzero (ref.cr i hi j hj ne)
  · intro i hi j hj ne; rw [mv,mv,mj,mj];exact scalar.injective.ne (ref.dj i hi j hj ne)
  · intro i hi j hj ne
    exact ((OddSpecialization.Specializes.scalar _).v.V (OddSpecialization.Specializes.scalar _).v).nonzero (ref.vr i hi j hj ne)
  · intro i hi;exact (OddSpecialization.Specializes.one.sub (sp.mul (OddSpecialization.Specializes.one.sub (OddSpecialization.Specializes.scalar _)))).nonzero (hm i hi)
  · intro i hi;exact (OddSpecialization.Specializes.one.sub (sp.mul (OddSpecialization.Specializes.scalar _))).nonzero (hp i hi)

open private regular_coordinates from GogMagog.OddMarkedCoordinates

/-- The original, normalized marked Pfaffian at P=1 compared with P=0.
No mark-dependent expression is evaluated through a total field homomorphism. -/
theorem one_mul_volume (k : ℕ) (pos : 0<k) :
    initialFactor (ConcreteWeight.z k) 1 * (∏ i,Reflection.v (ConcreteWeight.z k i)) =
      initialFactor (ConcreteWeight.z k) 0 := by
  let K := Marked k
  letI : CharZero K := charZero_of_injective_ringHom
    (((MarkedRegularity.embed k).comp (RationalTowerResidue.ground ℚ k)).injective)
  let x := ConcreteWeight.z k
  let t : LaurentSeries K := embed (PowerSeries.X : PowerSeries K)
  have ts : Specializes t (0:K) := ⟨_,rfl,PowerSeries.constantCoeff_X⟩
  have ts' : Specializes (1-t) (1:K) := by simpa using OddSpecialization.Specializes.one.sub ts
  have tn : t≠0 := (IsFractionRing.injective (PowerSeries K) (LaurentSeries K)).ne PowerSeries.X_ne_zero |>.trans_eq (map_zero embed)
  have t' : 1-t≠0 := ts'.nonzero one_ne_zero
  have reg := regular_coordinates k
  have vn (i : ℕ) (hi : i<k) : node k i≠0 := left_ne_zero_of_mul (reg.nz i hi)
  have bn (i : ℕ) (hi : i<k) : 1-node k i≠0 := right_ne_zero_of_mul (reg.nz i hi)
  have ru := regular_scalar reg t 0 ts (by simp) (by simp) t'
  have rv := regular_scalar reg (1-t) 1 ts' (by simpa using vn) (by simpa using bn) (by simpa using tn)
  have equal := common pos _ t (1-t) ru rv (by ring)
  have ind (i : Fin k) : node k i = x i := node_of_lt i.isLt
  simp only [ind] at equal
  have nodes := fun (i j : Fin k) (h : i≠j) => two_nodes i j h
  have inj : Function.Injective x := by
    intro i j e;by_contra ne;exact (nodes i j ne).1 (congrArg Reflection.v e)
  have nz := fun i j h => (nodes i j h).2.1
  have s0 := init_spec x t 0 ts inj nz (by simp) (by simp)
  have s1 := init_spec x (1-t) 1 ts' inj nz
    (fun i => by simpa using (MarkedRegularity.branch_ne_zero i false))
    (fun i => by simpa using (MarkedRegularity.branch_ne_zero i true))
  rw [equal] at s0
  have out := s1.unique s0
  simpa only [initialNumerator,Reflection.boundary,sub_self,one_pow,one_mul,zero_add,
    sub_zero,zero_pow (by decide : (2:ℕ)≠0),zero_mul,add_zero,prod_const_one,mul_one] using out
end
end GogMagog.GogInitialBoundarySymmetry
