import GogMagog.FHDeletion
import GogMagog.EndpointCollapse

/-! A rational, finite decomposition of the strict-row geometric series
by the wall cutoff. It works over any field and can be applied directly
to reflected, permuted coordinates. -/
namespace GogMagog.GogCapDecomposition
open Finset EndpointCollapse
open private splitLabels keep snoc from GogMagog.EndpointCollapse
noncomputable section
variable {K : Type*} [Field K]

/-- Finite strict-row polynomial for the first r coordinates, with all
row entries in {0,...,B−1}. -/
def prefixWeight (x : ℕ → K) (r B : ℕ) : K :=
  ∑ p : Labels r B, ∏ i : Fin r, x i^(p.val i).val

theorem prefix_zero_length (x : ℕ → K) (B : ℕ) : prefixWeight x 0 B=1 := by
  letI : Unique (Labels 0 B) :=
    ⟨⟨⟨Fin.elim0,fun i => i.elim0⟩⟩,fun _ => Subtype.ext (Subsingleton.elim _ _)⟩
  simp [prefixWeight]

theorem prefix_empty (x : ℕ → K) (r : ℕ) : prefixWeight x (r+1) 0=0 := by
  letI : IsEmpty (Labels (r+1) 0) := ⟨fun p => (p.val 0).elim0⟩
  simp [prefixWeight]

/-- Separate the finite rows according to whether the final entry is B. -/
theorem prefix_succ (x : ℕ → K) (r B : ℕ) :
    prefixWeight x (r+1) (B+1) = prefixWeight x (r+1) B + prefixWeight x r B*x r^B := by
  let W := fun p : Labels (r+1) (B+1) => ∏ i : Fin (r+1), x i^(p.val i).val
  change (∑ p,W p)=_
  rw [← Equiv.sum_comp (splitLabels r B) W,Fintype.sum_sum_type]
  congr 1
  rw [prefixWeight,sum_mul]
  apply sum_congr rfl
  intro p _
  change (∏ i : Fin (r+1),x i^((snoc p).val i).val) = _
  rw [Fin.prod_univ_castSucc]
  simp only [snoc,Fin.lastCases_castSucc,Fin.lastCases_last,Fin.coe_castSucc,Fin.val_last]

/-- Product of spectral coordinates remaining after a prefix of length r. -/
def tailProd (x : ℕ → K) (r b : ℕ) := ∏ j : Fin b,x (r+j)

/-- Strict unbounded tail in the very same coordinates. -/
def tailGeom (x : ℕ → K) (r b : ℕ) := FH.geom b (fun j => x (r+j))

private theorem product_succ (x : ℕ → K) (r b : ℕ) :
    tailProd x r (b+1)=x r*tailProd x (r+1) b := by
  simp only [tailProd,Fin.prod_univ_succ,Fin.val_zero,add_zero,Fin.val_succ]
  congr 1
  apply prod_congr rfl
  intro i _
  rw [show r+(i.val+1)=r+1+i.val by omega]

private theorem geom_succ (x : ℕ → K) (r b : ℕ) (nz : 1-tailProd x r (b+1)≠0) :
    (1-tailProd x r (b+1))*tailGeom x r (b+1)=tailProd x (r+1) b*tailGeom x (r+1) b := by
  have eq (j : Fin b) : r+j.succ.val=r+1+j.val := by simp;omega
  unfold tailGeom
  rw [FH.geom]
  simp only [eq]
  change (1-tailProd x r (b+1))*(tailProd x (r+1) b/(1-tailProd x r (b+1))*_)=_
  field_simp [nz]

/-- At wall B, every increasing row splits into a strict finite prefix
below B and a translated strict tail beginning at B. The suffix factor is
the exact rational geometric sum. -/
theorem split_at_wall (x : ℕ → K) (k B : ℕ)
    (nz : ∀ r<k,1-tailProd x r (k-r)≠0) :
    FH.geom k (fun i => x i) =
      ∑ r ∈ range (k+1),prefixWeight x r B * (tailProd x r (k-r))^B * tailGeom x r (k-r) := by
  let T := fun r => tailProd x r (k-r)
  let G := fun r => tailGeom x r (k-r)
  have g0 : G 0=FH.geom k (fun i => x i) := by simp [G,tailGeom]
  have tk : T k=1 := by dsimp [T];rw [Nat.sub_self];simp [tailProd]
  have slide (r B : ℕ) (hr : r<k) :
      prefixWeight x r B * (T r)^(B+1)*G r +
      prefixWeight x r B * x r^B * (T (r+1))^(B+1) * G (r+1) =
      prefixWeight x r B * (T r)^B * G r := by
    have castB : k-r=(k-(r+1))+1 := by omega
    have t : T r=x r*T (r+1) := by unfold T;rw [castB,product_succ]
    have g : (1-T r)*G r = T (r+1)*G (r+1) := by
      change (1-tailProd x r (k-r))*tailGeom x r (k-r) = _
      rw [castB]
      exact geom_succ x r _ (castB ▸ nz r hr)
    rw [pow_succ,pow_succ]
    have p := congrArg (fun c : K => c^B) t
    simp only [mul_pow] at p
    linear_combination -(prefixWeight x r B*(T r)^B)*g -
      (prefixWeight x r B*T (r+1)*G (r+1))*p
  change _=∑ r ∈ range (k+1),prefixWeight x r B*(T r)^B*G r
  induction B with
  | zero =>
    rw [sum_range_succ']
    simp only [prefix_empty,zero_mul,sum_const_zero,zero_add,prefix_zero_length,pow_zero,one_mul,g0]
  | succ B ih =>
    rw [ih]
    let H := fun r => prefixWeight x r B*(T r)^(B+1)*G r
    let F := fun r => prefixWeight x r B*x r^B*(T (r+1))^(B+1)*G (r+1)
    have eq : (∑ r∈range (k+1),prefixWeight x r (B+1)*(T r)^(B+1)*G r) =
        (∑ r∈range (k+1),H r)+(∑ r∈range k,F r) := by
      rw [sum_range_succ',sum_range_succ' H]
      simp only [prefix_succ,add_mul,sum_add_distrib,prefix_zero_length,H,F,one_mul]
      ring
    rw [eq,sum_range_succ,sum_range_succ H]
    have cancel : (∑ r∈range k,(H r+F r)) = ∑ r∈range k,prefixWeight x r B*T r^B*G r := sum_congr rfl (fun r hr => slide r B (mem_range.mp hr))
    simp only [sum_add_distrib] at cancel
    dsimp only [H,F] at cancel ⊢
    rw [tk]
    simp only [one_pow,mul_one] at *
    linear_combination -cancel

/-- Strict finite first-row sum with the wall weight on its last entry. -/
def cap (x : ℕ → K) (w B : ℕ) (q : K) :=
  ∑ p : Labels (w+1) (B+1), (if (p.val (Fin.last w)).val=B then q else 1) *
    ∏ i : Fin (w+1),x i^(p.val i).val

theorem cap_last (x : ℕ → K) (w B : ℕ) (q : K) :
    cap x w B q=prefixWeight x (w+1) B+q*(prefixWeight x w B*x w^B) := by
  let W := fun p : Labels (w+1) (B+1) => (if (p.val (Fin.last w)).val=B then q else 1) *
    ∏ i : Fin (w+1),x i^(p.val i).val
  change (∑ p,W p)=_
  rw [←Equiv.sum_comp (splitLabels w B) W,Fintype.sum_sum_type]
  apply congrArg₂ (·+·)
  · apply sum_congr rfl
    intro p _
    change (if (p.val (Fin.last w)).val=B then q else 1)*_=_
    rw [if_neg (p.val (Fin.last w)).isLt.ne,one_mul]
    rfl
  · rw [prefixWeight,sum_mul,mul_sum]
    apply sum_congr rfl
    intro p _
    change (if ((snoc p).val (Fin.last w)).val=B then q else 1)*_=_
    rw [if_pos (by simp only [snoc,Fin.lastCases_last,Fin.val_last])]
    congr 1
    change (∏ i : Fin (w+1),x i^((snoc p).val i).val) = _
    rw [Fin.prod_univ_castSucc]
    simp [snoc]

/-- Exact errors between the finite Q-weighted cap and the unrestricted
geometric sum. The top line is the one-particle tail, every summand in the
remaining finite range has tail length at least two. -/
theorem cap_error (x : ℕ → K) (w B : ℕ) (q : K)
    (nz : ∀ r<w+1,1-tailProd x r (w+1-r)≠0) :
    FH.geom (w+1) (fun i => x i) - cap x w B q =
      prefixWeight x w B*x w^B*((1-x w)⁻¹-q) +
      ∑ r∈range w, prefixWeight x r B*(tailProd x r (w+1-r))^B*tailGeom x r (w+1-r) := by
  rw [split_at_wall x _ B nz,cap_last,sum_range_succ,sum_range_succ]
  have t0 : tailProd x (w+1) (w+1-(w+1))=1 := by rw [Nat.sub_self];simp [tailProd]
  have g0 : tailGeom x (w+1) (w+1-(w+1))=1 := by rw [Nat.sub_self];rfl
  have t1 : tailProd x w (w+1-w)=x w := by rw [show w+1-w=1 by omega];simp [tailProd]
  have g1 : tailGeom x w (w+1-w)=(1-x w)⁻¹ := by rw [show w+1-w=1 by omega];simp [tailGeom,FH.geom]
  rw [t0,g0,t1,g1]
  ring

end
end GogMagog.GogCapDecomposition
