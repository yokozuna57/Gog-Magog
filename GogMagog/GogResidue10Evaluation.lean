import GogMagog.GogResidue10Physical

/-! Explicit specialization of both determinants and each one-body factor
of the actual Gog numerator. -/
namespace GogMagog.GogResidue10Evaluation
open GogResidue10Physical GogResidue10Specialization GogTaylorSubring GogSpectralEndpointRing
  ConcreteWeight TowerReduction RationalTowerResidue GogGeneralPoleSupport GeneralCollision
  Finset Matrix
open private specNum_map from GogMagog.GeneralEndpointPolynomial
open private markInv from GogMagog.GogSeparatedRegular
open private variable_ne from GogMagog.MarkedRegularity
noncomputable section
universe u
variable {F K : Type u} [Field F] [Field K]

def Rel (S : Subring F) (φ : S →+* K) (x : F) (v : K) :=
  ∃ hx : x∈S, φ ⟨x,hx⟩=v

namespace Rel
variable {S : Subring F} {φ : S →+* K} {x y : F} {v w : K}

protected theorem one : Rel S φ 1 1 := ⟨S.one_mem,map_one φ⟩
protected theorem zero : Rel S φ 0 0 := ⟨S.zero_mem,map_zero φ⟩

protected theorem mul (h : Rel S φ x v) (g : Rel S φ y w) : Rel S φ (x*y) (v*w) := by
  obtain ⟨hx,h⟩:=h;obtain ⟨hy,g⟩:=g
  exact ⟨S.mul_mem hx hy,(φ.map_mul ⟨x,hx⟩ ⟨y,hy⟩).trans (congrArg₂ (·*·) h g)⟩

protected theorem sub (h : Rel S φ x v) (g : Rel S φ y w) : Rel S φ (x-y) (v-w) := by
  obtain ⟨hx,h⟩:=h;obtain ⟨hy,g⟩:=g
  exact ⟨S.sub_mem hx hy,(map_sub φ ⟨x,hx⟩ ⟨y,hy⟩).trans (congrArg₂ (·-·) h g)⟩

protected theorem add (h : Rel S φ x v) (g : Rel S φ y w) : Rel S φ (x+y) (v+w) := by
  obtain ⟨hx,h⟩:=h;obtain ⟨hy,g⟩:=g
  exact ⟨S.add_mem hx hy,(φ.map_add ⟨x,hx⟩ ⟨y,hy⟩).trans (congrArg₂ (·+·) h g)⟩

protected theorem pow (h : Rel S φ x v) (n : ℕ) : Rel S φ (x^n) (v^n) := by
  obtain ⟨hx,h⟩:=h
  exact ⟨S.pow_mem hx n,(map_pow φ ⟨x,hx⟩ n).trans (congrArg (·^n) h)⟩

protected theorem inv (h : Rel S φ x v) (hi : x⁻¹∈S) : Rel S φ x⁻¹ v⁻¹ := by
  obtain ⟨hx,rfl⟩:=h
  refine ⟨hi,?_⟩
  by_cases xn : x=0
  · subst x
    rw [show (⟨(0:F),hx⟩:S)=0 from rfl,map_zero]
    exact ((congrArg φ (show (⟨(0:F)⁻¹,hi⟩:S)=0 from Subtype.ext _root_.inv_zero)).trans (map_zero φ)).trans _root_.inv_zero.symm
  apply eq_inv_of_mul_eq_one_left
  rw [←map_mul]
  exact (congrArg φ (Subtype.ext (inv_mul_cancel₀ xn))).trans (map_one φ)

protected theorem zpow (h : Rel S φ x v) (hi : Rel S φ x⁻¹ v⁻¹) (e : ℤ) :
    Rel S φ (x^e) (v^e) := by
  cases e with
  | ofNat a => simpa only [Int.ofNat_eq_coe,zpow_natCast] using h.pow a
  | negSucc a => simpa only [zpow_negSucc,inv_pow] using hi.pow (a+1)

protected theorem prod {ι : Type*} (I : Finset ι) (p : ι → F) (q : ι → K)
    (h : ∀ i∈I,Rel S φ (p i) (q i)) : Rel S φ (∏ i∈I,p i) (∏ i∈I,q i) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp only [prod_empty]; exact Rel.one
  | @insert i I hI ih =>
    simpa only [prod_insert hI] using (h i (mem_insert_self ..)).mul (ih fun j hj => h j (mem_insert_of_mem hj))

protected theorem det {k : ℕ} (p : Fin k → Fin k → F) (q : Fin k → Fin k → K)
    (h : ∀i j, Rel S φ (p i j) (q i j)) :
    Rel S φ (Matrix.of p).det (Matrix.of q).det := by
  choose hm he using h
  let M : Matrix (Fin k) (Fin k) S := fun i j => ⟨p i j,hm i j⟩
  have eq1 : S.subtype M.det=(Matrix.of p).det := by rw [RingHom.map_det];rfl
  have eq2 : φ M.det=(Matrix.of q).det := by
    rw [RingHom.map_det];congr 1;ext i j;exact he i j
  rw [←eq1]
  exact ⟨M.det.property,eq2⟩

protected theorem hom (h : Rel S φ x v) (g : Rel S φ y w) (d : ℕ) :
    Rel S φ (OrbitRows.hom x y d) (OrbitRows.hom v w d) := by
  induction d with
  | zero => exact Rel.one
  | succ d ih => exact (h.mul ih).add (g.pow _)

protected theorem Rv (h : Rel S φ x v) : Rel S φ (Reflection.v x) (Reflection.v v) :=
  h.mul (Rel.one.sub h)

protected theorem boundary (h : Rel S φ x v) (g : Rel S φ y w) :
    Rel S φ (Reflection.boundary x y) (Reflection.boundary v w) :=
  (Rel.one.sub h).add ((h.pow 2).mul g)

protected theorem specNum (k : ℕ) (h : Rel S φ x v) (p : ℕ → F) (q : ℕ → K)
    (g : ∀ i, Rel S φ (p i) (q i)) : Rel S φ (spectatorNum k x p) (spectatorNum k v q) := by
  choose hm he using g
  obtain ⟨hx,hv⟩:=h
  let p' : ℕ → S := fun i=>⟨p i,hm i⟩
  let x' : S := ⟨x,hx⟩
  let N:=spectatorNum k x' p'
  have e1 : S.subtype N=spectatorNum k x p := specNum_map S.subtype k x' p'
  have e2 : φ N=spectatorNum k v q := by
    rw [show φ N=_ from specNum_map φ k x' p',show φ x'=v from hv]
    congr 1;funext i;exact he i
  rw [←e1]
  exact ⟨N.property,e2⟩
end Rel

/-- The common numerator of the original mixed-pole decomposition, evaluated
over any field at a tuple of spectral coordinates and two independent marks. -/
def numerator {k : ℕ} (m n h : ℕ) (p q : F) (z : Fin k → F) :=
  let u := fun j : ℕ => if h : j<k then Reflection.v (z ⟨j,h⟩) else 0
  common z p q (2-((m+n+1:ℕ):ℤ)) (n+h) * regularInitial k p u *
    (Matrix.of fun i j : Fin k => OrbitRows.g (z i) j.val).det *
    ∏ i,ConcreteWeight.v (z i)^((k:ℤ)-2)*(1-q*(1-z i))

/-- Only the outer coordinate is replaced by the collision point. -/
def nodes (n : ℕ) (t : Spectral n) : Fin (n+1) → Marked n :=
  Fin.cases (RatFunc.C (RatFunc.C t)) (fun j=>z n j)

theorem markedValue_eq (m n h : ℕ) (t : Spectral n) (ht : t*(1-t)≠0) :
    markedValue m n h t ht=numerator m n h (P n) (Q n) (nodes n t) := by
  let k:=n+1
  let S:=reg (reg (A n))
  let s:=atNode t ht
  let f:=lift (reg (A n)) (lift (A n) s)
  let r:=Rel S f
  let x:=z k
  let y:=nodes n t
  let u:=variableAt ℚ k
  let E:=MarkedRegularity.embed k
  have scal (a : Spectral k) (ha : a∈A n) :
      r (E a) (RatFunc.C (RatFunc.C (s ⟨a,ha⟩))) := by
    refine ⟨C_mem _ (C_mem _ ha),?_⟩
    exact (lift_C _ _ ⟨_,C_mem _ ha⟩).trans (congrArg RatFunc.C (lift_C _ _ ⟨a,ha⟩))
  have coord (i : Fin k) : r (x i) (y i) := by
    induction i using Fin.cases with
    | zero =>
      have e : s ⟨u 0,node n 0⟩=t := RatFunc.eval_X _ _
      simpa only [e] using scal (u 0) (node n 0)
    | succ j =>
      have e : s ⟨u j.succ,node n j.succ⟩=variableAt ℚ n j := RatFunc.eval_C _ _
      simpa only [e] using scal (u j.succ) (node n j.succ)
  have pm : r (P k) (P n) := ⟨X_mem _,lift_X _ _⟩
  have qm : r (Q k) (Q n) := ⟨C_mem _ (X_mem _),(lift_C _ _ ⟨_,X_mem _⟩).trans (congrArg RatFunc.C (lift_X _ _))⟩
  have scalMem (a : Spectral k) (ha : a∈A n) : E a∈S := C_mem _ (C_mem _ ha)
  have eb (i : Fin k) : E (1-u i)=1-x i := by rw [map_sub,map_one];rfl
  have xi (i : Fin k) : r (x i)⁻¹ (y i)⁻¹ :=
    (coord i).inv ((map_inv₀ E (u i)) ▸ scalMem _ (node_inv n i))
  have bi (i : Fin k) : r (1-x i)⁻¹ (1-y i)⁻¹ := by
    apply (Rel.one.sub (coord i)).inv
    rw [←eb i,←map_inv₀];exact scalMem _ (node_bar_inv n i)
  have vi (i : Fin k) : r (Reflection.v (x i))⁻¹ (Reflection.v (y i))⁻¹ := by
    simp only [Reflection.v,Reflection.bar,_root_.mul_inv_rev];exact (bi i).mul (xi i)
  have bounds (i : Fin k) :
      r (Reflection.boundary (P k) (Reflection.v (x i)))⁻¹ (Reflection.boundary (P n) (Reflection.v (y i)))⁻¹ ∧
      r (Reflection.boundary (Q k) (Reflection.v (x i)))⁻¹ (Reflection.boundary (Q n) (Reflection.v (y i)))⁻¹ := by
    have a0 : u i≠0 := by simpa [u] using variable_ne i 0
    have a1 : 1-u i≠0 := sub_ne_zero.mpr (by simpa [u] using (variable_ne i 1).symm)
    have a:=markInv n (u i) (node n i) a1 (node_bar_inv n i)
    have b:=markInv n (1-u i) ((A n).sub_mem (A n).one_mem (node n i))
      (by rwa [sub_sub_cancel]) (by rw [sub_sub_cancel];exact node_inv n i)
    change (1-P k*E (u i))⁻¹∈S ∧ (1-Q k*E (u i))⁻¹∈S at a
    change (1-P k*E (1-u i))⁻¹∈S ∧ (1-Q k*E (1-u i))⁻¹∈S at b
    rw [eb] at b
    constructor
    · apply (pm.boundary (coord i).Rv).inv
      simp only [Reflection.boundary_factor,Reflection.bar,_root_.mul_inv_rev];exact S.mul_mem b.1 a.1
    · apply (qm.boundary (coord i).Rv).inv
      simp only [Reflection.boundary_factor,Reflection.bar,_root_.mul_inv_rev];exact S.mul_mem b.2 a.2
  let e:ℤ:=2-((m+n+1:ℕ):ℤ)
  have body {w W} (hw : r w W) (hi : r w⁻¹ W⁻¹) :
      r (oneBody (P k) (Q k) e w) (oneBody (P n) (Q n) e W) :=
    ((hw.zpow hi e).mul (Rel.one.sub (pm.mul hw))).mul (Rel.one.sub (qm.mul hw))
  have com : r (weight m n h) (common y (P n) (Q n) e (n+h)) := by
    have det := Rel.det (φ:=f) _ _ (fun (i j : Fin k) =>
      ((body (coord j) (xi j)).mul ((coord j).pow i.val)).sub
      ((body (Rel.one.sub (coord j)) (bi j)).mul ((Rel.one.sub (coord j)).pow i.val)))
    change r (((∏ i, (Reflection.v (x i))⁻¹)^(n+h)*_/∏ i,Reflection.boundary _ (Reflection.v (x i))))
      (((∏ i, (Reflection.v (y i))⁻¹)^(n+h)*_/∏ i,Reflection.boundary _ (Reflection.v (y i))))
    simp only [div_eq_mul_inv,←prod_inv_distrib]
    exact ((((Rel.prod _ _ _ (fun i _=>vi i)).pow _).mul det).mul (Rel.prod _ _ _ (fun i _=>(bounds i).2)))
  let U (i : ℕ):=Reflection.v (IOTZProof.node k i)
  let V (i : ℕ):=if hi : i<k then Reflection.v (y ⟨i,hi⟩) else 0
  have UV (i : ℕ) : r (U i) (V i) := by
    by_cases hi : i<k
    · simpa [U,V,hi,IOTZProof.node_of_lt] using (coord ⟨i,hi⟩).Rv
    · simpa [U,V,IOTZProof.node,hi,Reflection.v] using (Rel.zero (S:=S) (φ:=f))
  have init : r (regularInitial k (P k) U) (regularInitial k (P n) V) := by
    change r (spectatorNum k _ U / ∏ i∈range k, U i^(k+2)*Reflection.boundary _ (U i))
      (spectatorNum k _ V / ∏ i∈range k, V i^(k+2)*Reflection.boundary _ (V i))
    simp only [div_eq_mul_inv,←prod_inv_distrib,_root_.mul_inv_rev,←inv_pow]
    apply (Rel.specNum k pm U V UV).mul
    apply Rel.prod;intro i hi
    have j : i<k := mem_range.mp hi
    simp only [U,V,j,dif_pos,IOTZProof.node_of_lt j]
    exact ((bounds ⟨i,j⟩).1).mul ((vi ⟨i,j⟩).pow _)
  have det := Rel.det (φ:=f) _ _ (fun (i j : Fin k) =>
    ((((coord i).mul (bi i)).hom ((coord i).sub Rel.one) j.val).mul (bi i)))
  have det' : r ((Matrix.of (fun i j : Fin k=>OrbitRows.g (x i) j.val)).det)
      ((Matrix.of (fun i j : Fin k=>OrbitRows.g (y i) j.val)).det) := by
    simpa only [OrbitRows.g,OrbitRows.pos,OrbitRows.neg,div_eq_mul_inv] using det
  have last := Rel.prod (φ:=f) univ _ _ (fun i _ => by
    exact ((coord i).Rv.zpow (vi i) ((k:ℤ)-2)).mul (Rel.one.sub (qm.mul (Rel.one.sub (coord i)))))
  exact ((((com.mul init).mul det').mul last).choose_spec)

/-- All moving branches of the original iterated residue, with the two
physical marks still present in the explicit determinant numerator. -/
theorem kernel_first (m n h a b : ℕ) (i : Fin n) (c : GogTwoMovingPoles.Curve) :
    Residue.atPoint (root n i c)
      (extract (n+1) a b (weight m n h*ConcreteKernels.kernel .gog (n+1))) =
      extract n a b (numerator m n h (P n) (Q n) (nodes n (root n i c))) / normalizer n i c := by
  rw [physical_first_residue,markedValue_eq]

end
end GogMagog.GogResidue10Evaluation
