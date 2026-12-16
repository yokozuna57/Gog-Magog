import GogMagog.GogChamberMoment
import GogMagog.GogCompletionMirror
import GogMagog.GogGeneralPoleDistinct
import GogMagog.TW10Block

/-! One actual unreflected permutation term of the terminal projector.
The complement-reverse order turns its denominator into the ordered
scattering polynomial of the endpoint determinant. -/
namespace GogMagog.GogPhysicalSingle
open Finset Equiv GogChamberMoment GogTerminalChamber GogGeneralTerminalWave
open GogReflectedRows RationalTowerResidue TowerReduction Reflection
open GogScatteringSpecialization TerminalCompletion GogSeriesRelabel GogSpectralSwap
open private pairs_perm from GogMagog.GogWaveFactors
open private pair_list from GogMagog.GogFrozenPermutation
open private pair from GogMagog.GogReflectedRows
open private scatter_map from GogMagog.GogScatteringSpecialization
open private variable_ne from GogMagog.MarkedRegularity
open private reverse_sign from GogMagog.IOTZOdd
noncomputable section
variable {F : Type*} [Field F] {k : ℕ}

private theorem box (x : Fin k → F) (f : F → F → F) :
    GogFold.pair x f = ∏ i, ∏ j, if i<j then f (x i) (x j) else 1 := by
  unfold GogFold.pair
  apply prod_congr rfl;intro i _
  rw [←prod_filter];congr 1;ext j;simp

private theorem rev (x : Fin k → F) (f : F → F → F) :
    GogFold.pair (x ∘ Fin.rev) f = GogFold.pair x (fun a b => f b a) := by
  rw [box,box]
  let w := fun i j : Fin k => if j < i then f (x i) (x j) else 1
  have e : (∏ i,∏ j,w (Fin.rev i) (Fin.rev j))=∏ i,∏ j,w i j := by
    simp_rw [show ∀ i : Fin k,(∏ j,w (Fin.rev i) (Fin.rev j))=∏ j,w (Fin.rev i) j from
      fun i => Equiv.prod_comp Fin.revPerm (w (Fin.rev i))]
    exact Equiv.prod_comp Fin.revPerm (fun i => ∏ j,w i j)
  simp only [w,Fin.rev_lt_rev] at e
  simp only [Function.comp_apply]
  rw [e,prod_comm]

private theorem scat (x : Fin k → F) : scatter 1 k x=GogFold.pair x D := by
  rw [TW10Block.scatter_box,box];simp [TW10Block.d,D]

private theorem symD (x : Fin k → F) (σ : Perm (Fin k)) :
    GogFold.pair (x ∘ σ) D * GogFold.pair ((x ∘ σ) ∘ Fin.rev) D =
      GogFold.pair x D * GogFold.pair x (fun a b => D b a) := by
  rw [rev]
  let f := fun a b : F => D a b*D b a
  have h (y : Fin k → F) :
      GogFold.pair y D*GogFold.pair y (fun a b => D b a)=GogFold.pair y f := by
    simp [GogFold.pair,f,prod_mul_distrib]
  rw [h,h,pair_list,pair_list];exact pairs_perm (fun _ _ => mul_comm ..) (σ.ofFn_comp_perm x)

private def sign (F : Type*) [Field F] {k : ℕ} (π : Perm (Fin k)) : F := ((π.sign:ℤ):F)
private def detG (x : Fin k → F) := (Matrix.of fun i j : Fin k => OrbitRows.g (x i) j.val).det

private theorem map_det (f : F →+* F) (x : Fin k → F) :
    f (detG x)=detG (f ∘ x) := by
  have hh (a b : F) (j : ℕ) : f (OrbitRows.hom a b j)=OrbitRows.hom (f a) (f b) j := by
    induction j with
    | zero => simp [OrbitRows.hom]
    | succ j ih => simp [OrbitRows.hom,ih]
  unfold detG;rw [RingHom.map_det];congr 1;ext i j
  simp [OrbitRows.g,OrbitRows.neg,OrbitRows.pos,hh]

private theorem physical_permute (n : ℕ) (π : Perm (Fin (n+1))) :
    let x:=variableAt ℚ (n+1)
    perm π (rationalTerminal n)=sign _ π * (detG x / GogFold.pair (x ∘ π) D) := by
  intro x
  let f := (perm (K:=ℚ) π).toRingHom
  change f (detG x / scatter 1 (n+1) x)=_
  have h : f ∘ x=x ∘ π := by funext j;exact variable_perm π j
  rw [map_div₀,map_det,scatter_map,map_one,h,scat]
  have det : detG (x ∘ π)=sign _ π *detG x := Matrix.det_permute π (Matrix.of fun i j : Fin (n+1) => OrbitRows.g (x i) j.val)
  rw [det];ring

private theorem cancel {k : ℕ} (x : Fin k → F) (σ : Perm (Fin k))
    (e : Fin k → ℤ) (hx : ∀ i,1-x i≠0)
    (hn : GogFold.pair x (fun u w => E u w*D u w*D w u)≠0) :
    termAt x 0 (fun _ => false) σ e (fun _ => 0) =
      (∏ i,x i^(e i)) * (detG x/GogFold.pair ((x ∘ σ) ∘ Fin.rev) D) := by
  let ep:=GogFold.pair x E
  let a:=GogFold.pair (x ∘ σ) D
  let b:=GogFold.pair ((x ∘ σ) ∘ Fin.rev) D
  let T:=∏ i,(1-x i)
  have ht : T≠0 := prod_ne_zero_iff.mpr fun i _ => hx i
  have eq : GogFold.pair x (fun u w => E u w*D u w*D w u) = ep*(a*b) := by
    rw [show a*b=_ from symD x σ]
    simp only [ep,GogFold.pair,prod_mul_distrib];ring
  rw [eq] at hn
  have he := left_ne_zero_of_mul hn
  have ha := left_ne_zero_of_mul (right_ne_zero_of_mul hn)
  have hb := right_ne_zero_of_mul (right_ne_zero_of_mul hn)
  simp only [termAt,core,MagogDeterminant.branch,zero_add,pow_one,zero_mul,sub_zero,mul_one,prod_mul_distrib]
  change a*ep*detG x/(T*GogFold.pair x (fun u w => E u w*D u w*D w u)) *
    ((∏ i,x i^(e i))*T)=_
  rw [eq]
  change a*ep*detG x/(T*(ep*(a*b)))*((∏ i,x i^(e i))*T)=(∏ i,x i^(e i))*(detG x/b)
  field_simp [ht,he,ha,hb]
  ring

/-- Unmarked projection on one physical term, including its permutation sign
and the sign of the longest permutation. Negative components of p are allowed. -/
theorem unmarked {n : ℕ} (inv : Inversion (n+1)) (L : ℤ) (p : ℕ → ℤ)
    (hs : RowStrict (n+1) p) (hl : ∀ j,j<n+1 → p j≤L) (σ : Perm (Fin (n+1))) :
    Andreief.ct ℚ (n+1) (raw (variableAt ℚ (n+1)) 0 L p (fun _ => false) σ 0) =
      ((σ.sign:ℤ):ℚ)*(-1:ℚ)^(n*(n+1)/2) * (Nat.card (Completion (n+1) p):ℚ) := by
  let k:=n+1
  let x:=variableAt ℚ k
  let π := σ * (Fin.revPerm : Perm (Fin k))
  let q := GogCompletionMirror.probe L p hs hl
  have hx (i : Fin k) : 1-x i≠0 := sub_ne_zero.mpr (by simpa [x] using (variable_ne i 1).symm)
  have hn := left_ne_zero_of_mul (GogGeneralPoleSupport.spectator_ne_zero k)
  have cc := cancel x σ (fun i => p (σ.symm i)-L) hx hn
  have cr : raw x 0 L p (fun _ => false) σ 0 = (∏ i,x i^(p (σ.symm i)-L)) *
      (detG x/GogFold.pair (x ∘ π) D) := by
    have ej : jetIndex σ 0 = fun _ => 0 := by funext i;simp [jetIndex]
    simpa only [raw,ej,Nat.cast_zero,sub_zero] using cc
  have ep (i : Fin k) : -(reindex π (index q) i : ℤ)=p (σ.symm i)-L := by
    obtain ⟨u,rfl⟩ := π.surjective i
    rw [reindex_at,GogCompletionMirror.read_probe]
    simp only [π,Equiv.Perm.mul_apply,Equiv.symm_apply_apply,Fin.revPerm_apply,neg_sub]
    rfl
  let t := GogOriginSupport.monomial k (fun i => -(reindex π (index q) i : ℤ)) * perm π (rationalTerminal n)
  have e : t = sign _ π * raw x 0 L p (fun _ => false) σ 0 := by
    rw [cr]
    simp only [t,GogOriginSupport.monomial,physical_permute,ep]
    ring
  have h := relabeled_chamber inv q π
  change Andreief.ct ℚ k t=_ at h
  rw [e] at h
  have si : sign ℚ π = ((σ.sign:ℤ):ℚ)*(-1:ℚ)^(n*(n+1)/2) := by
    simp only [sign,π,k,Equiv.Perm.sign_mul,reverse_sign,Nat.add_sub_cancel,Units.val_mul,Units.val_pow_eq_pow_val,
      Units.val_neg,Units.val_one,Int.cast_mul,Int.cast_pow,Int.cast_neg,Int.cast_one]
    rw [Nat.mul_comm n (n+1)]
  have card : Nat.card (Completion k q.val)=Nat.card (Completion k p) :=
    (Nat.card_congr (GogCompletionMirror.mirror k L p)).symm
  change Andreief.ct ℚ k _=(Nat.card (Completion k q.val):ℚ) at h
  rw [card] at h
  rw [←si]
  rcases Int.units_eq_one_or π.sign with s|s
  · simp [sign,s] at h ⊢;exact h
  · simp [sign,s] at h ⊢; linarith

end
end GogMagog.GogPhysicalSingle
