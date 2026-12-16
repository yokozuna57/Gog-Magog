import GogMagog.GogCapDecomposition
import GogMagog.GogFaceWallFold

/-! Removal of the upper wall in the actual full signed wave. The rational
identity is proved on physically reflected spectral coordinates. -/
namespace GogMagog.GogCapFold
open Finset Equiv FH Reflection FHPhysicalCoordinates GogFaceWallFold GogCapDecomposition TowerReduction
open private pair_list from GogMagog.GogFrozenPermutation
open private arm_ne from GogMagog.FHPhysicalCoordinates
open private masks split_sign split_pre split_suf preIdx tailIdx from GogMagog.GogFaceWallFold
noncomputable section
variable {K : Type*} [Field K] {k m b N : ℕ}

/-- Zero-padded argument for a strict row with finite spectral dimension. -/
def padded (x : Fin k → K) (i : ℕ) := if h : i<k then x ⟨i,h⟩ else 0

def measure (q : K) (B : ℕ) (y : Fin k → K) :=
  (∏ i, (y i)^B)⁻¹ * tailFactor q y * FH.scatter k y

def project (ι : Fin k ↪ Fin N) (F : (Fin k → Marked N) → Marked N) :=
  ∑ ε : Projection.Mask k,GogRowTransfer.signedMask ε * FH.asym F (arm ι ε)

private theorem list_append (f : K → K → K) (l r : List K) :
    GogWaveFactors.pairs f (l++r) =
      GogWaveFactors.pairs f l * (l.map (fun a => (r.map (f a)).prod)).prod * GogWaveFactors.pairs f r := by
  induction l with
  | nil => simp [GogWaveFactors.pairs]
  | cons a l ih => simp [GogWaveFactors.pairs,ih];ring

private theorem blocks (x : Fin (m+b) → K) (f : K → K → K) :
    GogFold.pair x f = GogFold.pair (pre x) f *
      (∏ j,∏ i, f (pre x i) (suf x j)) * GogFold.pair (suf x) f := by
  rw [pair_list,pair_list,pair_list,List.ofFn_add,list_append]
  simp only [pre,suf,List.map_ofFn,List.prod_ofFn,Function.comp_apply]
  rw [prod_comm (f:=fun i j => f (x (Fin.castAdd b i)) (x (Fin.natAdd m j)))]
  rfl

private theorem scatter_pair (k : ℕ) (x : Fin k → K) : FH.scatter k x = GogFold.pair x D := by
  induction k with
  | zero => simp [FH.scatter,GogFold.pair]
  | succ k ih =>
    simp only [FH.scatter,ih,GogFold.pair,Fin.prod_univ_succ (f:=fun i => ∏ j∈Ioi i, D (x i) (x j)),
      Fin.prod_Ioi_zero,Fin.prod_Ioi_succ]

private theorem split_measure (q : K) (B : ℕ) (x : Fin (m+b) → K) :
    measure q B x = measure q B (pre x) * cross (pre x) (suf x) * measure q B (suf x) := by
  unfold measure tailFactor cross
  rw [Fin.prod_univ_add (fun i => x i^B),Fin.prod_univ_add (fun i => 1-q*x i),
    Fin.prod_univ_add (fun i => 1-x i),mul_inv_rev,blocks x E]
  simp_rw [scatter_pair]
  rw [blocks x D]
  simp only [prod_mul_distrib,pre,suf]
  ring

private theorem pre_equal (x : Fin (m+b) → K) (B : ℕ) :
    prefixWeight (padded x) m B = prefixWeight (padded (pre x)) m B := by
  unfold prefixWeight
  apply sum_congr rfl;intro p _
  apply prod_congr rfl;intro i _
  simp [padded,pre,Fin.isLt i,show i.val<m+b by have := i.isLt;omega]
  rfl

private theorem suffix_factors (x : Fin (m+b) → K) :
    tailProd (padded x) m b = ∏ j,suf x j := by
  unfold tailProd
  apply prod_congr rfl;intro i _
  simp [padded,suf,show m+i.val<m+b by have :=i.isLt;omega]
  rfl

private theorem suffix_geom (x : Fin (m+b) → K) :
    tailGeom (padded x) m b = geom b (suf x) := by
  unfold tailGeom
  apply congrArg (geom b)
  funext i;simp [padded,suf,show m+i.val<m+b by have :=i.isLt;omega]
  rfl

private def sector (k r B : ℕ) (q : K) (x : Fin k → K) :=
  measure q B x*(prefixWeight (padded x) r B*
    (tailProd (padded x) r (k-r))^B * tailGeom (padded x) r (k-r))

private def endpoint (w B : ℕ) (q : K) (x : Fin (w+1) → K) :=
  measure q B x*(prefixWeight (padded x) w B*(padded x w)^B*((1-padded x w)⁻¹-q))

private theorem sector_eq (q : K) (B : ℕ) (x : Fin (m+b) → K) (nz : ∀ i,x i≠0) :
    sector (m+b) m B q x =
      (measure q B (pre x)*prefixWeight (padded (pre x)) m B)*
      (cross (pre x) (suf x)*tailFactor q (suf x))*
      (scatter b (suf x)*geom b (suf x)) := by
  rw [sector,Nat.add_sub_cancel_left,pre_equal x B,suffix_factors,suffix_geom,split_measure,←Finset.prod_pow]
  let z:=suf x
  have zn : (∏ i,(z i)^B)≠0 := prod_ne_zero_iff.mpr (fun i _ => pow_ne_zero _ (nz _))
  change (measure q B (pre x)*cross (pre x) z*((∏ i,(z i)^B)⁻¹*tailFactor q z*scatter b z))*
    (prefixWeight (padded (pre x)) m B*(∏ i,(z i)^B)*geom b z)=_
  field_simp only [zn]
  ring

private theorem endpoint_eq (q : K) (B : ℕ) (x : Fin (m+1) → K) :
    endpoint m B q x =
      -((measure q B (pre x)*prefixWeight (padded (pre x)) m B)*
        cross (pre x) (suf x)*wallDifference B q (suf x 0)) := by
  have last : padded x m=suf x (0:Fin 1) := by simp [padded,suf];congr 1
  rw [endpoint,last,pre_equal x B,split_measure]
  have one (z : Fin 1 → K) : measure q B z =
      (z 0^B)⁻¹*((1-q*z 0)*(1-z 0)) := by
    simp [measure,tailFactor,Fin.prod_univ_one,GogFold.pair,FH.scatter]
  rw [one,wallDifference]
  ring

private theorem on_project {A C : (Fin k → Marked N) → Marked N} (ι : Fin k ↪ Fin N)
    (same : ∀ (ε : Projection.Mask k) (σ : Perm (Fin k)), A (arm ι ε ∘ σ)=C (arm ι ε ∘ σ)) :
    project ι A=project ι C := by
  unfold project FH.asym
  apply sum_congr rfl;intro ε _;congr 1
  apply sum_congr rfl;intro σ _;rw [same]

private theorem nz_tail (ι : Fin k ↪ Fin N) (ε : Projection.Mask k) (σ : Perm (Fin k)) (r : ℕ) (h : r<k) :
    1-tailProd (padded (arm ι ε ∘ σ)) r (k-r)≠0 := by
  let η := ε ∘ σ
  let e := σ.toEmbedding.trans ι
  have same : padded (arm ι ε ∘ σ)=pad e η := by
    funext i;by_cases h : i<k <;> simp [padded,pad,h,arm,η,e]
  have p := subset_product e η (Ico r k) (by intro i hi;exact mem_range.mpr (mem_Ico.mp hi).2)
    (nonempty_Ico.mpr h)
  rw [prod_Ico_eq_prod_range,←Fin.prod_univ_eq_prod_range] at p
  simpa only [same,tailProd] using p

private theorem projsum (ι : Fin k ↪ Fin N) (A : ℕ → (Fin k → Marked N) → Marked N) (u : Finset ℕ) :
    project ι (fun y => ∑ j∈u,A j y)=∑ j∈u,project ι (A j) := by
  induction u using Finset.induction_on with
  | empty => simp [project,FH.asym]
  | @insert j s hj ih =>
    simp_rw [sum_insert hj]
    have add (f g : (Fin k → Marked N) → Marked N) :
        project ι (fun x => f x+g x)=project ι f+project ι g := by
      simp only [project,FH.asym,mul_add,sum_add_distrib]
    rw [add,ih]

/-- In every positive width, the finite right-marked strict row and the
unbounded geometric series have identical complete signed wave projections. -/
theorem switch (ι : Fin (m+1) ↪ Fin N) (q : Marked N) (B : ℕ) :
    project ι (fun x => measure q B x * cap (padded x) m B q) =
      project ι (fun x => measure q B x * geom (m+1) x) := by
  have localEq (ε : Projection.Mask (m+1)) (σ : Perm (Fin (m+1))) :
      let x:=arm ι ε ∘ σ
      geom (m+1) x-cap (padded x) m B q =
        prefixWeight (padded x) m B*(padded x m)^B*((1-padded x m)⁻¹-q) +
        ∑ r∈range m,prefixWeight (padded x) r B * (tailProd (padded x) r (m+1-r))^B * tailGeom (padded x) r (m+1-r) := by
    intro x
    have h:=cap_error (padded x) m B q (nz_tail ι ε σ)
    simpa only [padded,dif_pos (Fin.isLt _),Fin.eta] using h
  have sep := on_project ι (A:=fun x => measure q B x*(geom (m+1) x-cap (padded x) m B q))
    (C:=fun x => endpoint m B q x + ∑ r∈range m,sector (m+1) r B q x) (by
      intro ε σ;dsimp only;rw [localEq ε σ,mul_add,mul_sum];rfl)
  have e0 : project ι (endpoint m B q)=0 := by
    have e:=full_one_tail ι (fun u => measure q B u*prefixWeight (padded u) m B) B q
    unfold project FH.asym at *
    simp_rw [endpoint_eq,mul_neg,sum_neg_distrib]
    simp [e]
  have long {k : ℕ} (ι' : Fin k ↪ Fin N) (r v : ℕ) (hv : 2≤v) (eq : r+v=k) :
      project ι' (sector k r B q)=0 := by
    subst k
    have h:=on_project ι' (A:=sector (r+v) r B q) (C:=fun x =>
      (measure q B (pre x)*prefixWeight (padded (pre x)) r B)*
        (cross (pre x) (suf x)*tailFactor q (suf x))*(scatter v (suf x)*geom v (suf x)))
      (fun ε σ => sector_eq q B (arm ι' ε ∘ σ) (fun i => arm_ne _ _ _))
    exact h.trans (full_long_tail ι' (fun u => measure q B u*prefixWeight (padded u) r B) q hv)
  have se : project ι (fun x => ∑ r∈range m,sector (m+1) r B q x)=0 := by
    rw [projsum]
    apply sum_eq_zero;intro r hr
    exact long ι r (m+1-r) (by have:=mem_range.mp hr;omega) (by have:=mem_range.mp hr;omega)
  have add (f g : (Fin (m+1) → Marked N) → Marked N) :
      project ι (fun x => f x+g x)=project ι f+project ι g := by
    simp only [project,FH.asym,mul_add,sum_add_distrib]
  have sub (f g : (Fin (m+1) → Marked N) → Marked N) :
      project ι (fun x => f x-g x)=project ι f-project ι g := by
    simp only [project,FH.asym,mul_sub,sum_sub_distrib]
  simp_rw [mul_sub] at sep
  rw [sub,add,e0,se,zero_add] at sep
  exact (sub_eq_zero.mp sep).symm

private theorem lift_zero (ι : Fin (m+b) ↪ Fin N) (G : (Fin m → Marked N) → Marked N)
    (T : (Fin b → Marked N) → Marked N) (zero : ∀ e : Fin b ↪ Fin N,project e T=0) :
    project ι (fun x => G (pre x)*cross (pre x) (suf x)*T (suf x))=0 := by
  letI : CharZero (Marked N) := charZero_of_injective_ringHom
    (((MarkedRegularity.embed N).comp (RationalTowerResidue.ground ℚ N)).injective)
  let H := fun (u : Fin m → Marked N) (y : Fin b → Marked N) => G u*cross u y
  have sym (u : Fin m → Marked N) (y : Fin b → Marked N) (τ : Perm (Fin b)) :
      H u (y ∘ τ)=H u y := by
    dsimp [H,cross]
    rw [Equiv.prod_comp τ (fun j => ∏ i, D (u i) (y j)*E (u i) (y j))]
  have replace (ε : Projection.Mask (m+b)) :
      (b.factorial:Marked N)*FH.asym (fun y => G (pre y)*cross (pre y) (suf y)*T (suf y)) (arm ι ε) =
        FH.asym (fun y => H (pre y) (suf y)*FH.asym T (suf y)) (arm ι ε) :=
    suffix_asym m b _ H sym T
  apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr b.factorial_ne_zero : (b.factorial:Marked N)≠0)
  rw [project,mul_zero,mul_sum]
  simp_rw [mul_left_comm (b.factorial:Marked N),replace]
  change (∑ ε, GogRowTransfer.signedMask ε*(∑ σ : Perm (Fin (m+b)),FH.sign σ*
    (H (pre (arm ι ε ∘ σ)) (suf (arm ι ε ∘ σ))*FH.asym T (suf (arm ι ε ∘ σ)))))=0
  simp_rw [mul_sum]
  rw [sum_comm]
  apply sum_eq_zero
  intro σ _
  rw [←(masks m b σ).sum_comp,Fintype.sum_prod_type]
  apply sum_eq_zero
  intro α _
  simp_rw [split_sign,split_pre,split_suf]
  let u := arm (preIdx ι σ) α
  let e := tailIdx ι σ
  let base := fun j => ConcreteWeight.z N (e j)
  have fixed (ε : Projection.Mask b) : cross u (arm e ε)=cross u base := by
    unfold cross
    apply prod_congr rfl;intro j _
    apply prod_congr rfl;intro i _
    cases h : ε j <;> simp only [arm,h,MagogDeterminant.branch,base]
    exact GogTransition.pair_right_flip _ _
  calc
    _ = (GogRowTransfer.signedMask α*FH.sign σ*G u*cross u base) * project e T := by
      rw [project,mul_sum]
      apply sum_congr rfl;intro ε _
      change (GogRowTransfer.signedMask α*GogRowTransfer.signedMask ε)*
        (FH.sign σ*((G u*cross u (arm e ε))*FH.asym T (arm e ε)))=_
      rw [fixed]
      ring
    _ = 0 := by rw [zero,mul_zero]

/-- Wall removal after any number of fixed leading coordinates, with the
full prefix–suffix scattering retained in the ambient permutation sum. -/
theorem switch_with_prefix (ι : Fin (m+(b+1)) ↪ Fin N) (G : (Fin m → Marked N) → Marked N)
    (q : Marked N) (B : ℕ) :
    project ι (fun x => G (pre x)*cross (pre x) (suf x)*
        (measure q B (suf x)*cap (padded (suf x)) b B q))=
    project ι (fun x => G (pre x)*cross (pre x) (suf x)*
        (measure q B (suf x)*geom (b+1) (suf x))) := by
  have h := lift_zero ι G (fun y => measure q B y*cap (padded y) b B q - measure q B y*geom (b+1) y) (by
    intro e
    unfold project FH.asym
    simp only [mul_sub,sum_sub_distrib]
    exact sub_eq_zero.mpr (switch e q B))
  simp only [project,FH.asym,mul_sub,sum_sub_distrib] at h ⊢
  exact sub_eq_zero.mp h

private theorem arity {l : ℕ} (h : k=l) (ι : Fin l ↪ Fin N) (F : (Fin l → Marked N) → Marked N) :
    project ((finCongr h).toEmbedding.trans ι) (fun y => F (y ∘ (finCongr h).symm))= project ι F := by
  subst l
  rfl

private theorem measure_cast {l : ℕ} (h : k=l) (q : K) (B : ℕ) (y : Fin k → K) :
    measure q B (y ∘ (finCongr h).symm) = measure q B y := by subst l;rfl

/-- The one fixed first entry case, including every one-body, pair and
scattering factor in the original physical measure. -/
theorem switch_head (n : ℕ) (ι : Fin (n+2) ↪ Fin N) (G : Marked N → Marked N)
    (q : Marked N) (B : ℕ) :
    project ι (fun y => measure q B y * (G (y 0) * cap (padded (fun j : Fin (n+1) => y j.succ)) n B q)) =
    project ι (fun y => measure q B y * (G (y 0) * geom (n+1) (fun j => y j.succ))) := by
  let h : 1+(n+1)=n+2 := by omega
  let ec := finCongr h
  let e:=ec.toEmbedding.trans ι
  let head := fun u : Fin 1 → Marked N => measure q B u * G (u 0)
  have bridge (T : (Fin (n+1) → Marked N) → Marked N) :
      project ι (fun y => measure q B y*(G (y 0)*T (fun j : Fin (n+1) => y j.succ))) =
      project e (fun z => head (pre z) * cross (pre z) (suf z) * (measure q B (suf z)*T (suf z))) := by
    rw [←arity h ι]
    apply on_project
    intro ε σ
    let z:=arm e ε ∘ σ
    change measure q B (z ∘ ec.symm) *
        (G (z (ec.symm 0))*T (fun j : Fin (n+1) => z (ec.symm j.succ))) = _
    have z0 : z (ec.symm 0)=pre z (0:Fin 1) := by
      unfold pre
      apply congrArg z
      apply Fin.ext
      rfl
    have zs : (fun j : Fin (n+1) => z (ec.symm j.succ))=suf (m:=1) z := by
      funext j
      apply congrArg z
      apply Fin.ext
      change j.val+1=1+j.val
      omega
    rw [measure_cast h,z0,zs,split_measure (m:=1) (b:=n+1) q B z]
    change _=head (pre z)*cross (pre z) (suf z)*(measure q B (suf z)*T (suf z))
    unfold head
    ring
  exact (bridge (fun v => cap (padded v) n B q)).trans
    ((switch_with_prefix e head q B).trans (bridge (geom (n+1))).symm)

end
end GogMagog.GogCapFold
