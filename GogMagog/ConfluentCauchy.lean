import GogMagog.BranchingRegularity
import GogMagog.TerminalWeight
import Mathlib.RingTheory.Localization.FractionRing
import GogMagog.OrbitRows

/-! Direct finite proof of the zero-confluent Cauchy determinant in (A7).
No infinite Cauchy identity is required in this specialization. -/
namespace GogMagog.ConfluentCauchy
open Equiv Finset Matrix Polynomial OrbitRows
noncomputable section
variable {R : Type*} [CommRing R]

/-- Ordered product over i<j of a_j-b_i. -/
def pairs : (n : ℕ) → (Fin n → R) → (Fin n → R) → R
  | 0,_,_ => 1
  | n+1,a,b => (∏ j : Fin n, (a j.succ - b 0)) *
      pairs n (fun j => a j.succ) (fun j => b j.succ)

def alt {n : ℕ} (a b : Fin n → R) : R :=
  ∑ σ : Perm (Fin n), ((↑(Perm.sign σ):ℤ):R) * pairs n (a ∘ σ) (b ∘ σ)

private def choose {n : ℕ} (j : Fin (n+1)) (σ : Perm (Fin n)) : Perm (Fin (n+1)) :=
  j.cycleRange⁻¹ * Perm.decomposeFin.symm (0,σ)

private theorem choose_zero {n : ℕ} (j : Fin (n+1)) (σ : Perm (Fin n)) :
    choose j σ 0 = j := by
  change j.cycleRange.symm (Perm.decomposeFin.symm (0,σ) 0)=j
  rw [Perm.decomposeFin_symm_apply_zero,Fin.cycleRange_symm_zero]

private theorem choose_succ {n : ℕ} (j : Fin (n+1)) (σ : Perm (Fin n)) (i : Fin n) :
    choose j σ i.succ = j.succAbove (σ i) := by
  change j.cycleRange.symm (Perm.decomposeFin.symm (0,σ) i.succ)=_
  rw [Perm.decomposeFin_symm_apply_succ,swap_self]; exact Fin.cycleRange_symm_succ _ _

private def chooseEquiv (n : ℕ) : Fin (n+1) × Perm (Fin n) ≃ Perm (Fin (n+1)) :=
  Equiv.ofBijective (fun e => choose e.1 e.2) <| by
    constructor
    · rintro ⟨j,σ⟩ ⟨k,τ⟩ h
      change choose j σ = choose k τ at h
      have jk : j=k := by simpa only [choose_zero] using congrArg (fun s : Perm (Fin (n+1)) => s 0) h
      subst k
      have e : Perm.decomposeFin.symm (0,σ)=Perm.decomposeFin.symm (0,τ) := mul_left_cancel h
      have e' : ((0:Fin (n+1)),σ)=(0,τ) := Perm.decomposeFin.symm.injective e
      have hστ : σ=τ := congrArg Prod.snd e'
      simp [hστ]
    · intro δ
      let j := δ 0
      let θ := j.cycleRange*δ
      obtain ⟨⟨t,σ⟩,h⟩ := Perm.decomposeFin.symm.surjective θ
      have e : t=0 := by
        have h' := congrArg (fun s : Perm (Fin (n+1)) => s 0) h
        simpa [θ,j] using h'
      subst t
      exact ⟨(j,σ),by change j.cycleRange⁻¹ * Perm.decomposeFin.symm (0,σ)=δ; rw [h]; simp [θ]⟩

private theorem choose_sign {n : ℕ} (j : Fin (n+1)) (σ : Perm (Fin n)) :
    ((↑(Perm.sign (choose j σ)):ℤ):R) = (-1:R)^j.val*((↑(Perm.sign σ):ℤ):R) := by
  simp [choose,Perm.decomposeFin.symm_sign,Fin.sign_cycleRange]

private theorem alt_succ {n : ℕ} (a b : Fin (n+1) → R) :
    alt a b = ∑ i : Fin (n+1), (-1:R)^i.val*(∏ j : Fin n, (a (i.succAbove j)-b i))*
      alt (a ∘ i.succAbove) (b ∘ i.succAbove) := by
  unfold alt
  rw [←Equiv.sum_comp (chooseEquiv n), Fintype.sum_prod_type]
  apply sum_congr rfl; intro i _
  rw [mul_sum]
  apply sum_congr rfl; intro σ _
  change ((↑(Perm.sign (choose i σ)):ℤ):R)*pairs (n+1) (a ∘ choose i σ) (b ∘ choose i σ) = _
  simp only [choose_sign,pairs,Function.comp_apply,choose_zero,choose_succ]
  rw [Equiv.prod_comp σ (fun j => a (i.succAbove j)-b i)]
  simp only [Function.comp_def]; ring

private def H {n : ℕ} (a b : Fin n → R) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j => hom (a i) (b i) j.val

/-- Coefficients of (X-a)*Q act on the complete homogeneous functions as
evaluation of Q at b. The last summand records the truncation error. -/
private theorem tel (a b : R) (Q : R[X]) (n : ℕ) :
    (∑ j ∈ range (n+1), (Q.coeff j-a*Q.coeff (j+1))*hom a b j) =
      (∑ j ∈ range (n+1), Q.coeff j*b^j) - a*Q.coeff (n+1)*hom a b n := by
  induction n with
  | zero => simp [hom]
  | succ n ih => rw [sum_range_succ,sum_range_succ (fun j => Q.coeff j*b^j),ih,hom]; ring

private theorem H_succ [Nontrivial R] {n : ℕ} (a b : Fin (n+1) → R) :
    (H a b).det = ∑ i : Fin (n+1), (-1:R)^i.val*(∏ j : Fin n, (a (i.succAbove j)-b i))*
      (H (a ∘ i.succAbove) (b ∘ i.succAbove)).det := by
  let N : R[X] := ∏ i : Fin (n+1), (X-C (a i))
  let last := Fin.last n
  let c (j : Fin (n+1)) := N.coeff (j.val+1)
  let w (i : Fin (n+1)) := ∏ j : Fin n, (b i-a (i.succAbove j))
  have cw (i : Fin (n+1)) : (∑ j : Fin (n+1), c j • H a b i j)=w i := by
    let Q : R[X] := ∏ j : Fin n, (X-C (a (i.succAbove j)))
    have hi : N=(X-C (a i))*Q := Fin.prod_univ_succAbove _ i
    have hd : Q.natDegree=n := by simp [Q]
    have ec (u : ℕ) : N.coeff (u+1)=Q.coeff u-a i*Q.coeff (u+1) := by
      rw [hi,sub_mul,coeff_sub,coeff_X_mul,coeff_C_mul]
    simp only [c,H,smul_eq_mul,Matrix.of_apply,ec]
    rw [Fin.sum_univ_eq_sum_range (fun j => (Q.coeff j-a i*Q.coeff (j+1))*hom (a i) (b i) j),
      tel,coeff_eq_zero_of_natDegree_lt (show Q.natDegree<n+1 by omega),mul_zero,zero_mul,sub_zero,
      ←eval_eq_sum_range' (show Q.natDegree<n+1 by omega)]
    simp [Q,w,eval_prod]
  have hc : c last=1 := by
    have deg : N.natDegree=n+1 := by simp [N]
    have m : N.Monic := monic_prod_of_monic _ _ (fun i _ => monic_X_sub_C _)
    change N.coeff (n+1)=1; rw [←deg]; exact m.coeff_natDegree
  let M := (H a b).updateCol last w
  have dm : M.det=(H a b).det := by
    change ((H a b).updateCol last w).det=_
    rw [show w=(fun i => ∑ j, c j • H a b i j) from funext (fun i => (cw i).symm),
      det_updateCol_sum,hc,one_smul]
  rw [←dm,det_succ_column _ last]
  apply sum_congr rfl; intro i _
  have sub : M.submatrix i.succAbove last.succAbove=H (a ∘ i.succAbove) (b ∘ i.succAbove) := by
    ext j l
    simp [M,last,H,Fin.castSucc_ne_last,Function.update_of_ne]
  rw [sub]
  have e : w i=(-1:R)^n*(∏ j : Fin n, (a (i.succAbove j)-b i)) := by
    have e' (j : Fin n) : b i-a (i.succAbove j)=(-1:R)*(a (i.succAbove j)-b i) := by ring
    change (∏ j : Fin n, (b i-a (i.succAbove j)))=_
    calc
      _ = ∏ j : Fin n, ((-1:R)*(a (i.succAbove j)-b i)) := prod_congr rfl (fun j _ => e' j)
      _ = _ := by rw [prod_mul_distrib]; simp
  change (-1:R)^(i.val+n) * (H a b).updateCol last w i last * _ = _
  rw [Matrix.updateCol_self,e,pow_add]
  have hn : (-1:R)^n * (-1)^n = 1 := by rw [←mul_pow]; simp
  linear_combination (-1:R)^i.val * (∏ j : Fin n, (a (i.succAbove j)-b i)) *
    (H (a ∘ i.succAbove) (b ∘ i.succAbove)).det * hn

/-- Finite antisymmetrization of the two-alphabet product, in every rank. -/
theorem alt_eq_det [Nontrivial R] {n : ℕ} (a b : Fin n → R) :
    alt a b = (Matrix.of (fun (i j : Fin n) => hom (a i) (b i) j.val)).det := by
  change alt a b = (H a b).det
  induction n with
  | zero => simp [alt,pairs,H,show ∀ σ : Perm (Fin 0), σ=1 from fun σ => Subsingleton.elim _ _]
  | succ n ih =>
    rw [alt_succ,H_succ]
    apply sum_congr rfl; intro i _
    rw [ih]

/-- Common translation leaves this determinant invariant. -/
theorem det_translate [Nontrivial R] {n : ℕ} (a b : Fin n → R) (u : R) :
    (H (fun i => a i+u) (fun i => b i+u)).det = (H a b).det := by
  rw [show (H (fun i => a i+u) (fun i => b i+u)).det=alt (fun i => a i+u) (fun i => b i+u) from
    (alt_eq_det _ _).symm,show (H a b).det=alt a b from (alt_eq_det _ _).symm]
  unfold alt
  have e (m : ℕ) (s t : Fin m → R) : pairs m (fun i => s i+u) (fun i => t i+u)=pairs m s t := by
    induction m with
    | zero => rfl
    | succ m ih => simp [pairs,ih]
  apply sum_congr rfl; intro σ _
  rw [show pairs n ((fun i => a i+u) ∘ σ) ((fun i => b i+u) ∘ σ)=pairs n (a ∘ σ) (b ∘ σ) from e n _ _]

section Staircase
open RowBranching
variable {K : Type*} [Field K]

def rho (j : ℕ) : ℤ := j

private theorem weight_succ_rho (n : ℕ) (x : Point K) :
    weight (n+1) rho x = (∏ i : Fin n, (x (i.val+1):K)) * weight n rho (shift x) := by
  change (∏ i ∈ range (n+1), (x i:K)^(rho i)) = _ * ∏ i ∈ range n, (↑(shift x i):K)^rho i
  rw [prod_range_succ',←Fin.prod_univ_eq_prod_range,←Fin.prod_univ_eq_prod_range,←prod_mul_distrib]
  simp only [rho,Int.ofNat_eq_natCast,zpow_natCast,pow_zero,mul_one,shift]
  apply prod_congr rfl; intro i _
  exact pow_succ' _ _

private theorem scatter_stair (n : ℕ) (x : Point K) :
    scatter n x * weight n rho x =
      (∏ i : Fin n, (x i.val:K)^(n-1)) *
        pairs n (fun i => (x i.val:K)) (fun i => 1-(x i.val:K)⁻¹) := by
  induction n generalizing x with
  | zero => simp [scatter,RowBranching.weight,RowBranching.monomial,pairs]
  | succ n ih =>
    let a (i : Fin n) : K := x (i.val+1)
    let b (i : Fin n) : K := 1-(a i)⁻¹
    have e : (∏ j ∈ range n, Reflection.D (x 0:K) (x (j+1):K)) =
      (x 0:K)^n * (∏ i : Fin n, (a i-(1-(x 0:K)⁻¹))) := by
      rw [←Fin.prod_univ_eq_prod_range]
      calc
        _ = ∏ i : Fin n, ((x 0:K)*(a i-(1-(x 0:K)⁻¹))) := by
          apply prod_congr rfl; intro i _
          simp only [a,Reflection.D]; field_simp; ring
        _ = _ := by rw [prod_mul_distrib]; simp
    have gain : (∏ i, a i) * (∏ i, a i ^ (n-1)) = ∏ i, a i ^n := by
      rw [←prod_mul_distrib]
      apply prod_congr rfl; intro i _
      rw [←pow_succ',Nat.sub_add_cancel (Nat.pos_of_ne_zero (fun h => by have := i.isLt; omega))]
    rw [weight_succ_rho,scatter,pairs,Fin.prod_univ_succ, Nat.add_sub_cancel]
    dsimp only; rw [e]
    change _ * scatter n (shift x) * ((∏ i, a i) * weight n rho (shift x)) =
      ((x 0:K)^n * (∏ i, a i^n)) * ((∏ i, (a i-(1-(x 0:K)⁻¹))) * pairs n a b)
    have I : scatter n (shift x)*weight n rho (shift x)=(∏ i, a i^(n-1))*pairs n a b :=
      ih (shift x)
    rw [←gain]
    linear_combination (x 0:K)^n * (∏ i, (a i-(1-(x 0:K)⁻¹))) * (∏ i, a i) * I

/-- Actual zero-confluent Cauchy determinant for the minimal row.
Its proof uses only finite signed sums and polynomial algebra. -/
theorem staircase_determinant {n : ℕ} (x : Fin n → Kˣ) :
    psi x rho = (∏ i : Fin n, (x i:K)^(n-1)) *
      (Matrix.of (fun (i j : Fin n) => hom (x i:K) (1-(x i:K)⁻¹) j.val)).det := by
  rw [←alt_eq_det]
  simp only [psi,weightedAlt,AddMonoidHom.coe_mk,ZeroHom.coe_mk,alt,mul_sum]
  apply sum_congr rfl; intro σ _
  rw [mul_assoc,scatter_stair]
  have e (i : Fin n) : coords σ x i.val = x (σ i) := by simp [coords]
  simp only [e]
  rw [Equiv.prod_comp σ (fun i => (x i:K)^(n-1))]
  change _ * (_ * pairs n (fun i => (x (σ i):K)) (fun i => 1-(x (σ i):K)⁻¹)) =
    _ * (_ * pairs n (fun i => (x (σ i):K)) (fun i => 1-(x (σ i):K)⁻¹))
  ring

/-- The substitution x_i=1/(1-z_i) in (A7). Cross multiplication
covers rank zero and rank one as well. -/
theorem endpoint_determinant {n : ℕ} (x : Fin n → Kˣ) (z : Fin n → K)
    (hx : ∀ i, (x i:K)*(1-z i)=1) :
    (∏ i, (x i:K)) * psi x rho =
      (∏ i, (x i:K)^(n-1)) * (Matrix.of (fun (i j : Fin n) => g (z i) j.val)).det := by
  have eqg (i : Fin n) (j : Fin n) : g (z i) j.val =
      (x i:K) * hom ((x i:K)+(-1)) ((1-(x i:K)⁻¹)+(-1)) j.val := by
    have hz : 1-z i ≠ 0 := right_ne_zero_of_mul_eq_one (hx i)
    have hz' : 1-z i = (x i:K)⁻¹ := by
      apply (mul_right_inj' (x i).ne_zero).mp; simp [hx]
    have a : pos (z i)=(x i:K)+(-1) := by
      unfold pos
      apply (div_eq_iff hz).mpr
      linear_combination -(hx i)
    have b : OrbitRows.neg (z i)=(1-(x i:K)⁻¹)+(-1) := by unfold OrbitRows.neg; rw [←hz']; ring
    rw [g,a,b,div_eq_mul_inv,hz',inv_inv,mul_comm]
  have mat : Matrix.of (fun (i j : Fin n) => g (z i) j.val) =
      Matrix.of (fun (i j : Fin n) => (x i:K) *
        H (fun i => (x i:K)+(-1)) (fun i => (1-(x i:K)⁻¹)+(-1)) i j) := by
    ext i j; exact eqg i j
  rw [mat,Matrix.det_mul_column,det_translate,staircase_determinant]
  unfold H
  ring

/-- Product of the two-body scattering factors for an ordered finite tuple. -/
def orderedD : (n : ℕ) → (Fin n → K) → K
  | 0,_ => 1
  | n+1,z => (∏ j : Fin n, Reflection.D (z 0) (z j.succ)) * orderedD n (fun j => z j.succ)

private theorem pair_endpoints {n : ℕ} (u z : Fin n → K) (hz : ∀ i, u i*(1-z i)=1) :
    pairs n u z = orderedD n z * ∏ j, (u j)^j.val := by
  induction n with
  | zero => simp [pairs,orderedD]
  | succ n ih =>
    have e (j : Fin n) : u j.succ-z 0 = u j.succ * Reflection.D (z 0) (z j.succ) := by
      unfold Reflection.D; linear_combination z 0 * hz j.succ
    rw [pairs,orderedD,Fin.prod_univ_succ]
    simp only [Fin.val_zero,pow_zero,one_mul,Fin.val_succ]
    simp_rw [e, pow_succ' (u _) (Fin.val _)]
    rw [prod_mul_distrib,prod_mul_distrib,ih _ _ (fun j => hz j.succ)]
    ring

/-- A7, directly in the z variables used by the Gog kernel. -/
theorem endpoint_antisym {n : ℕ} (z : Fin n → K) (hz : ∀ i, 1-z i ≠ 0) :
    (Matrix.of (fun (i j : Fin n) => g (z i) j.val)).det =
      ∑ σ : Perm (Fin n), ((↑(Perm.sign σ):ℤ):K) * orderedD n (z ∘ σ) *
        ∏ j : Fin n, ((1-z (σ j))⁻¹)^(j.val+1) := by
  let u (i : Fin n) : K := (1-z i)⁻¹
  let x (i : Fin n) : Kˣ := Units.mk0 (u i) (inv_ne_zero (hz i))
  have h (i : Fin n) : u i * (1-z i) = 1 := inv_mul_cancel₀ (hz i)
  have en := endpoint_determinant x z h
  rw [staircase_determinant,←alt_eq_det] at en
  have b (i : Fin n) : 1-(x i:K)⁻¹=z i := by simp [x,u]
  simp only [b] at en
  have nonzero : (∏ i : Fin n, (x i:K)^(n-1)) ≠ 0 :=
    prod_ne_zero_iff.mpr (fun i _ => pow_ne_zero _ (x i).ne_zero)
  have e : (∏ i : Fin n, (x i:K)) * alt (fun i => (x i:K)) z =
      (Matrix.of (fun (i j : Fin n) => g (z i) j.val)).det := by
    apply (mul_right_inj' nonzero).mp
    linear_combination en
  rw [←e,alt,mul_sum]
  apply sum_congr rfl; intro σ _
  rw [show pairs n ((fun i => (x i:K)) ∘ σ) (z ∘ σ) =
    orderedD n (z ∘ σ) * ∏ i : Fin n, (u (σ i))^i.val from
      pair_endpoints (u ∘ σ) (z ∘ σ) (fun i => h (σ i))]
  simp only [pow_succ' _ (Fin.val _),prod_mul_distrib]
  rw [Equiv.prod_comp σ (fun i => (1-z i)⁻¹)]
  change (∏ i, u i) * (_ * (orderedD n (z ∘ σ) * ∏ i, (u (σ i))^i.val)) =
    _ * ((∏ i, u i) * ∏ i, (u (σ i))^i.val)
  ring

end Staircase
end
end GogMagog.ConfluentCauchy
