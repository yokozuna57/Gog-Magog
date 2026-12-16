import GogMagog.ConcreteKernels

/-! Identification of the determinant defining Z with the signed mask action
in the projective reduction. The same action evaluates the two concrete kernels
on each reflected tuple. -/
namespace GogMagog.ConcreteAlternation
open MagogDeterminant ConcreteWeight ConcreteKernels TowerReduction Projection
noncomputable section
variable {K L : Type*} [Field K] [Field L] {k : ℕ}

theorem mask_z (ε : Mask k) (j : Fin k) : maskAction k ε (z k j) = branch (z k j) (ε j) := by
  have e := mask_coordinate j (z k j) (fun i => reflect_z i j) ε
  cases h : ε j <;> simpa [h, branch] using e

theorem mask_P (ε : Mask k) : maskAction k ε (P k) = P k := mask_fixed _ reflect_P ε
theorem mask_Q (ε : Mask k) : maskAction k ε (Q k) = Q k := mask_fixed _ reflect_Q ε

def seed (x : Fin k → K) (p q : K) (e : ℤ) := delta x * ∏ j, oneBody p q e (x j)

private theorem map_seed (u : K →+* L) (x : Fin k → K) (p q : K) (e : ℤ) :
    u (seed x p q e) = seed (fun j => u (x j)) (u p) (u q) e := by
  simp only [seed,delta,oneBody,map_mul,map_prod,map_sub,map_zpow₀,map_one]

private theorem mask_sign (ε : Mask k) (r : K) :
    signed (oddMask ε) r = (∏ j, (sign (ε j):K))*r := by
  have e : (∏ j, (sign (ε j):K)) =
      (-1:K)^(Finset.univ.filter (fun i => ε i=true)).card := by
    simp only [sign,← Finset.prod_filter,Finset.prod_const]
  rw [e,neg_one_pow_eq_ite]
  unfold oddMask signed
  by_cases o : Odd ((Finset.univ.filter (fun i => ε i=true)).card)
  · simp [o,Nat.not_even_iff_odd.mpr o]
  · simp [o,Nat.not_odd_iff_even.mp o]

/-- The folded Vandermonde seed in the actual marked field is exactly
the alternating determinant used in the common residue weight. -/
theorem seed_alternant (k : ℕ) (e : ℤ) :
    alternant (maskAction k) (seed (z k) (P k) (Q k) e) =
      altDet (z k) (oneBody (P k) (Q k) e) := by
  rw [altDet_expansion]
  unfold alternant
  apply Finset.sum_congr rfl
  intro ε _
  rw [mask_sign, map_seed]
  simp only [mask_z,mask_P,mask_Q,seed,mul_assoc]

private theorem pf_map (u : K →+* L) (e : ℕ → ℕ → K) (r : ℕ) (t : Finset ℕ) :
    u (Schur.recursivePf e r t) = Schur.recursivePf (fun i j => u (e i j)) r t := by
  induction r generalizing t with
  | zero => simp [Schur.recursivePf]
  | succ r ih =>
    by_cases ht : t.Nonempty
    · simp only [Schur.recursivePf,ht,dif_pos,Schur.cofactorSign,map_sum,map_mul,map_prod,
        apply_ite u,map_neg,map_one,ih]
    · simp [Schur.recursivePf,ht]

private theorem edge_map (u : K →+* L) (x : Fin k → K) (p : K) (i j : ℕ) :
    u (initialEdge x p i j) = initialEdge (fun s => u (x s)) (u p) i j := by
  simp only [initialEdge, apply_dite u,apply_ite u,C,correction,Reflection.E,Reflection.S,
    Reflection.D,map_one,map_zero,map_add,map_sub,map_neg,map_mul,map_div₀,map_prod]

open private pairs from GogMagog.ConcreteKernels

private theorem init_map (u : K →+* L) (x : Fin k → K) (p : K) :
    u (initialFactor x p) = initialFactor (fun j => u (x j)) (u p) := by
  simp only [initialFactor,pairs,C,delta,Reflection.E,Reflection.S,map_prod,map_sub,map_add,
    map_one,map_mul,map_div₀,pf_map,edge_map]

private theorem gog_map (u : K →+* L) (x : Fin k → K) (q : K) :
    u (gogKernel x q) = gogKernel (fun j => u (x j)) (u q) := by
  have hom (a b : K) (j : ℕ) : u (OrbitRows.hom a b j) = OrbitRows.hom (u a) (u b) j := by
    induction j with
    | zero => simp [OrbitRows.hom]
    | succ j ih => simp [OrbitRows.hom,ih]
  simp only [gogKernel,pairs,Reflection.E,Reflection.D,v,map_prod,map_div₀,map_sub,map_add,
    map_one,map_mul,map_zpow₀,RingHom.map_det]
  congr 2
  apply congrArg Matrix.det
  ext i j
  simp only [RingHom.mapMatrix_apply,Matrix.map_apply,Matrix.of_apply,OrbitRows.g,OrbitRows.pos,
    OrbitRows.neg,hom,map_div₀,map_sub,map_one]

theorem magog_on_mask (ε : Mask k) :
    maskAction k ε (kernel .magog k) =
      MagogDensity.magogKernel (fun j => branch (z k j) (ε j)) (P k) := by
  simp only [kernel,MagogDensity.magogKernel,delta,MagogDensity.pairE,map_div₀,map_prod,
    map_mul,map_sub,map_one,map_pow,map_inv₀,mask_z,mask_P]

end
end GogMagog.ConcreteAlternation
