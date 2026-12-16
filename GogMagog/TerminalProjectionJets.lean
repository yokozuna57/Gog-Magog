import GogMagog.GlobalTerminalProjection
import Mathlib.Topology.Algebra.Polynomial

/-! Exact finite Taylor coefficients of the convergent endpoint sum along a
spectral ray. The estimates are used only to prove polynomial divisibility. -/
namespace GogMagog.TerminalProjection
open Finset Equiv Polynomial Matrix RowBranching ConfluentCauchy OrbitRows TerminalCompletion Filter Topology
open private encodeGrid encodeAll encodeAll_inj sum_majorant norm_weight from GogMagog.ProjectionConvergence
open private total_eq_det from GogMagog.GlobalTerminalProjection
open private hom_eval from GogMagog.OrbitRows
noncomputable section

private theorem dvd_of_decay (f : ℝ[X]) (m : ℕ) (B : ℝ)
    (h : ∀ t : ℝ, 0<t → t≤1 → |f.eval t|≤B*t^m) : X^m ∣ f := by
  induction m generalizing f with
  | zero => simp
  | succ m ih =>
    let t (j : ℕ) : ℝ := 1/((j:ℝ)+1)
    have ht : Tendsto t atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    have hl : |f.eval 0| ≤ B*(0:ℝ)^(m+1) := le_of_tendsto_of_tendsto'
      ((f.continuous.tendsto 0).comp ht).abs
      ((ht.pow (m+1)).const_mul B) (fun j => h (t j) (by dsimp [t];positivity)
        (by dsimp [t];apply (div_le_one (by positivity)).mpr; linarith [show (0:ℝ)≤j by positivity]))
    have he : f.eval 0=0 := by simpa using hl
    obtain ⟨Q,eq⟩ := Polynomial.X_dvd_iff.mpr ((Polynomial.coeff_zero_eq_eval_zero f).trans he)
    have decay (x : ℝ) (hx : 0<x) (h1 : x≤1) : |Q.eval x| ≤ B*x^m := by
      have hh := h x hx h1
      rw [eq,eval_mul,eval_X,abs_mul,abs_of_pos hx,pow_succ] at hh
      apply le_of_mul_le_mul_left _ hx
      calc
        x * |Q.eval x| ≤ B*(x^m*x) := hh
        _ = _ := by ring
    obtain ⟨U,hU⟩ := ih Q decay
    exact ⟨U,by rw [eq,hU,pow_succ']; ring⟩

/-- Total exponent of a nonnegative spectral monomial. -/
def rowDegree {n : ℕ} (p : Row n) := ∑ j : Fin n, (p.val j).toNat

private theorem last_le_degree {n : ℕ} (p : Row (n+1)) : lastValue p ≤ rowDegree p :=
  single_le_sum (f:=fun j : Fin (n+1) => (p.val j).toNat) (fun _ _ => Nat.zero_le _) (mem_univ (Fin.last n))

abbrev Below (n M : ℕ) := {T : Triangle (n+1) // lastValue T.1 < M}
instance belowFinite (n M : ℕ) : Finite (Below n M) := by
  let enc (b : Below n M) : Σ j : Fin M, Fin (n+1) → Fin (n+1) → Fin (j.val+1) :=
    ⟨⟨lastValue b.val.1,b.property⟩,encodeGrid b.val.1 b.val.2⟩
  apply Finite.of_injective enc
  intro b d h
  apply Subtype.ext
  apply encodeAll_inj
  exact congrArg (fun s : Σ j : Fin M, Fin (n+1) → Fin (n+1) → Fin (j.val+1) =>
    Sigma.mk (β:=fun L : ℕ => Fin (n+1) → Fin (n+1) → Fin (L+1)) s.1.val s.2) h

noncomputable instance (n M : ℕ) : Fintype (Below n M) := Fintype.ofFinite _

private def scattering {R : Type*} [CommRing R] : (n : ℕ) → (Fin n → R) → R
  | 0,_ => 1
  | n+1,z => (∏ i : Fin n, Reflection.D (z 0) (z i.succ)) * scattering n (fun i => z i.succ)

private theorem scattering_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    {n : ℕ} (a : Fin n → R) : f (scattering n a) = scattering n (fun i => f (a i)) := by
  induction n with
  | zero => simp [scattering]
  | succ n ih => simp [scattering,Reflection.D,ih]

private theorem scattering_eq {n : ℕ} (x : Point ℝ) :
    scattering n (fun i => (x i.val:ℝ)) = scatter n x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [scattering,scatter]
    change _ * scattering n (fun i => (↑(shift x i.val):ℝ)) = _ * _
    rw [ih,←Fin.prod_univ_eq_prod_range]; rfl

/-- Polynomial Ψ_p(t a) for a nonnegative integral row p. -/
def numeratorRay {n : ℕ} (a : Fin n → ℝˣ) (p : Row n) : ℝ[X] :=
  ∑ σ : Perm (Fin n), scattering n (fun i => X*C (a (σ i):ℝ)) *
    C (((↑(Perm.sign σ):ℤ):ℝ)*RowBranching.weight n p.val (coords σ a)) * X^(rowDegree p)

private def scale {n : ℕ} (a : Fin n → ℝˣ) (t : ℝ) (ht : 0<t) : Fin n → ℝˣ :=
  fun i => Units.mk0 t ht.ne' * a i

private theorem weight_scale {n : ℕ} (a : Fin n → ℝˣ) (t : ℝ) (ht : 0<t) (σ : Perm (Fin n)) (p : Row n) :
    RowBranching.weight n p.val (coords σ (scale a t ht)) =
      RowBranching.weight n p.val (coords σ a) * t^(rowDegree p) := by
  unfold RowBranching.weight RowBranching.monomial rowDegree
  rw [←Fin.prod_univ_eq_prod_range,←Fin.prod_univ_eq_prod_range,←prod_pow_eq_pow_sum,←prod_mul_distrib]
  apply prod_congr rfl; intro i _
  simp only [coords,Fin.is_lt,dif_pos,Fin.eta,scale,Units.val_mul,Units.val_mk0,mul_zpow,
    ←zpow_natCast,Int.toNat_of_nonneg (p.property.2.1 i i.isLt)]
  ring

theorem eval_numeratorRay {n : ℕ} (a : Fin n → ℝˣ) (p : Row n) (t : ℝ) (ht : 0<t) :
    (numeratorRay a p).eval t=psi (scale a t ht) p.val := by
  unfold numeratorRay psi weightedAlt
  rw [←coe_evalRingHom,map_sum]
  apply sum_congr rfl; intro σ _
  simp only [map_mul,map_pow,scattering_map,coe_evalRingHom,eval_X,eval_C,weight_scale]
  have e : (fun i : Fin n => t*(a (σ i):ℝ)) = (fun i => (coords σ (scale a t ht) i.val:ℝ)) := by
    funext i; simp [coords,scale]
  rw [e,scattering_eq]
  ring

/-- Polynomial common denominator and determinant numerator of det[g_j(t a_i)]. -/
def rayDen {n : ℕ} (a : Fin (n+1) → ℝˣ) : ℝ[X] := ∏ i, (1-X*C (a i:ℝ))^(n+1)

def rayDet {n : ℕ} (a : Fin (n+1) → ℝˣ) : ℝ[X] :=
  (of (fun (i j : Fin (n+1)) => clearEntry n j.val (X*C (a i:ℝ)))).det

private theorem eval_rayDet {n : ℕ} (a : Fin (n+1) → ℝˣ) (t : ℝ) (h : ∀ i, 1-t*(a i:ℝ)≠0) :
    (rayDet a).eval t = (rayDen a).eval t * (of (fun (i j : Fin (n+1)) => g (t*(a i:ℝ)) j.val)).det := by
  have e : (rayDet a).eval t = (of (fun (i j : Fin (n+1)) => clearEntry n j.val (t*(a i:ℝ)))).det := by
    unfold rayDet; rw [←coe_evalRingHom,RingHom.map_det]; congr 1; ext i j
    simp [clearEntry,hom_eval,mul_comm t]
  rw [e]
  simp_rw [clearEntry_eval (Fin.is_le _) _ (h _)]
  rw [Matrix.det_mul_column]
  simp [rayDen,eval_prod,mul_comm t]; exact Or.inl rfl

private def evalBound (f : ℝ[X]) : ℝ := ∑ j ∈ range (f.natDegree+1), |f.coeff j|
private theorem abs_eval_le (f : ℝ[X]) (t : ℝ) (h0 : 0<t) (h1 : t≤1) : |f.eval t|≤evalBound f := by
  rw [eval_eq_sum_range' (Nat.lt_succ_self _)]
  apply (Finset.abs_sum_le_sum_abs ..).trans
  apply sum_le_sum; intro j _
  rw [abs_mul,abs_pow,abs_of_pos h0]
  exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ h0.le h1)

private def bound {n : ℕ} (a : Fin (n+1) → ℝˣ) : ℝ :=
  ∑ σ : Perm (Fin (n+1)), evalBound (rayDen a * scattering (n+1) (fun i => X*C (a (σ i):ℝ)))

private theorem term_bound {n M : ℕ} (a : Fin (n+1) → ℝˣ) {r t : ℝ}
    (hr : r<1) (ha : ∀ i, |(a i:ℝ)|≤r) (ht : 0<t) (h1 : t≤1)
    (p : Row (n+1)) (hm : M≤lastValue p) :
    |(rayDen a * numeratorRay a p).eval t| ≤ bound a * r^(lastValue p)*t^M := by
  unfold numeratorRay bound
  rw [mul_sum,←coe_evalRingHom,map_sum,sum_mul,sum_mul]
  apply (Finset.abs_sum_le_sum_abs ..).trans
  apply sum_le_sum; intro σ _
  let S := scattering (n+1) (fun i => X*C (a (σ i):ℝ))
  let e : ℝ := ((↑(Perm.sign σ):ℤ):ℝ)
  let W := RowBranching.weight (n+1) p.val (coords σ a)
  change |(Polynomial.evalRingHom t) (rayDen a * (S * C (e*W) * X^rowDegree p))| ≤ _
  rw [show rayDen a*(S*C (e*W)*X^(rowDegree p))=(rayDen a*S)*C (e*W)*X^(rowDegree p) by ring]
  simp only [map_mul,map_pow,coe_evalRingHom,eval_C,eval_X,abs_mul,abs_pow,abs_of_pos ht]
  have he : |e|=1 := by rcases Int.units_eq_one_or (Perm.sign σ) with h|h <;> simp [e,h]
  rw [he,one_mul,←abs_mul,←eval_mul]
  have hw : |W|≤r^(lastValue p) := norm_weight a σ p hr ha
  apply mul_le_mul
  · exact mul_le_mul (abs_eval_le _ _ ht h1) hw (abs_nonneg _) ((abs_nonneg _).trans (abs_eval_le _ _ ht h1))
  · exact pow_le_pow_of_le_one ht.le h1 (hm.trans (last_le_degree p))
  · positivity
  · exact mul_nonneg ((abs_nonneg _).trans (abs_eval_le _ _ ht h1)) ((abs_nonneg _).trans hw)

/-- Exact denominator-cleared error in the finite sum retaining top rows
with largest entry strictly smaller than M. -/
def cutoffError {n : ℕ} (a : Fin (n+1) → ℝˣ) (M : ℕ) : ℝ[X] :=
  rayDet a - rayDen a * ∑ b : Below n M, numeratorRay a b.val.1

set_option maxHeartbeats 1200000 in
theorem cutoff_divisible {n : ℕ} (a : Fin (n+1) → ℝˣ) {r : ℝ}
    (h0 : 0<r) (h1 : r<1) (ha : ∀ i, |(a i:ℝ)|≤r) (M : ℕ) :
    X^M ∣ cutoffError a M := by
  classical
  let early : Set (Triangle (n+1)) := {T | lastValue T.1<M}
  let S := ∑' b : ↑earlyᶜ, r^(lastValue b.val.1)
  apply dvd_of_decay _ _ (bound a * S)
  intro t ht ht1
  let y := scale a t ht
  have hy (i : Fin (n+1)) : |(y i:ℝ)|≤r := by
    change |t*(a i:ℝ)|≤r
    rw [abs_mul,abs_of_pos ht]
    exact (mul_le_of_le_one_left (abs_nonneg _) ht1).trans (ha i)
  let f (T : Triangle (n+1)) := (rayDen a).eval t * psi y T.1.val
  have fs : Summable f := (summable_triangles y h0 h1 hy).mul_left _
  have E : (cutoffError a M).eval t = ∑' b : ↑earlyᶜ, f b.val := by
    have full := total_eq_det y h0 h1 hy
    have hz (i : Fin (n+1)) : 1-t*(a i:ℝ)≠0 := by
      have ls : t*(a i:ℝ) ≤ r := (le_abs_self _).trans (hy i)
      linarith
    have all : (rayDet a).eval t = ∑' T, f T := by
      calc
        _ = (rayDen a).eval t * (of (fun (i j : Fin (n+1)) => g (t*(a i:ℝ)) j.val)).det := eval_rayDet a t hz
        _ = (rayDen a).eval t * total y := congrArg (fun u => (rayDen a).eval t*u) full.symm
        _ = _ := (tsum_mul_left (a:=(rayDen a).eval t) (f:=fun T : Triangle (n+1) => psi y T.1.val)).symm
    rw [cutoffError,eval_sub,eval_mul,all,←fs.tsum_subtype_add_tsum_subtype_compl early]
    suffices L : (∑' b : early, f b.val) =
        (rayDen a).eval t * eval t (∑ b : Below n M, numeratorRay a b.val.1) by rw [←L]; ring
    change (∑' b : Below n M, f b.val)=_
    rw [tsum_fintype,←coe_evalRingHom,map_sum,mul_sum]
    apply sum_congr rfl; intro b _
    rw [coe_evalRingHom,eval_numeratorRay _ _ t ht]
  rw [E]
  have major := (((sum_majorant n h0 h1).subtype earlyᶜ).mul_left (bound a)).mul_right (t^M)
  have estimate (b : ↑earlyᶜ) : ‖f b.val‖ ≤ bound a*r^(lastValue b.val.1)*t^M := by
    have le : M≤lastValue b.val.1 := Nat.le_of_not_gt b.property
    simpa only [eval_mul,eval_numeratorRay _ _ _ ht,f,y,Real.norm_eq_abs] using term_bound a h1 ha ht ht1 b.val.1 le
  calc
    _ ≤ ∑' b : ↑earlyᶜ, bound a*r^(lastValue b.val.1)*t^M := tsum_of_norm_bounded major.hasSum estimate
    _ = _ := by rw [tsum_mul_right,tsum_mul_left]

end
end GogMagog.TerminalProjection
