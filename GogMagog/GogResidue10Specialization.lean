import GogMagog.GogSeparatedRegular
import GogMagog.GogRecenterMarks

/-! Specialization of a Taylor-regular marking variable over a partially
specialized coefficient ring, at the original marking center one. -/
namespace GogMagog.GogResidue10Specialization
open Polynomial ParameterCoefficient GogJointTaylor GogTaylorSubring
noncomputable section
universe u
variable {F K : Type u} [Field F] [Field K]

private theorem mark_injective (S : Subring F) :
    Function.Injective (markHom S.subtype) := by
  exact (IsFractionRing.injective _ _).comp (Polynomial.map_injective S.subtype S.subtype_injective)

private theorem mark_nz {A : Type u} [CommRing A] (f : A →+* K) (q : A[X])
    (h : IsUnit (q.coeff 0)) : markHom f q≠0 := by
  apply RatFunc.algebraMap_ne_zero
  intro eq
  have z:=congrArg (fun p : K[X] => p.coeff 0) eq
  exact (h.map f).ne_zero (by simpa only [coe_mapRingHom,coeff_map,coeff_zero] using z)

private def fraction {A : Type u} [CommRing A] (f : A →+* K) (p q : A[X]) :=
  RatFunc.laurent (-1:K) (markHom f p / markHom f q)

private theorem change_rep (S : Subring F) (f : S →+* K) (p q r d : S[X])
    (hq : IsUnit (q.coeff 0)) (hd : IsUnit (d.coeff 0))
    (eq : markHom S.subtype p / markHom S.subtype q =
      markHom S.subtype r / markHom S.subtype d) :
    fraction f p q=fraction f r d := by
  have cross := (div_eq_div_iff (mark_nz S.subtype q hq) (mark_nz S.subtype d hd)).mp eq
  have canc : p*d=r*q := mark_injective S (by simpa only [map_mul] using cross)
  apply congrArg (RatFunc.laurent (-1:K))
  apply (div_eq_div_iff (mark_nz f q hq) (mark_nz f d hd)).mpr
  simpa only [map_mul] using congrArg (markHom f) canc

private def rep (S : Subring F) (z : reg S) :
    {pq : S[X] × S[X] // IsUnit (pq.2.coeff 0) ∧
      RatFunc.laurent 1 z.val=markHom S.subtype pq.1/markHom S.subtype pq.2} :=
  Classical.choice (by
    obtain ⟨p,q,u,eq⟩:= z.property
    exact ⟨⟨(p,q),u,eq⟩⟩)

private def value (S : Subring F) (f : S →+* K) (z : reg S) :=
  fraction f (rep S z).val.1 (rep S z).val.2

private theorem value_eq (S : Subring F) (f : S →+* K) (z : reg S)
    (p q : S[X]) (hq : IsUnit (q.coeff 0))
    (eq : RatFunc.laurent 1 z.val=markHom S.subtype p/markHom S.subtype q) :
    value S f z=fraction f p q :=
  change_rep S f _ _ p q (rep S z).property.1 hq ((rep S z).property.2.symm.trans eq)

/-- Maps a regular marking expression by specializing its coefficient ring
and leaving the actual marking variable fixed. -/
def lift (S : Subring F) (f : S →+* K) : reg S →+* RatFunc K where
  toFun := value S f
  map_one' := by rw [value_eq S f 1 1 1 (by simp) (by simp)];simp [fraction]
  map_zero' := by rw [value_eq S f 0 0 1 (by simp) (by simp)];simp [fraction]
  map_mul' := by
    intro z w
    obtain ⟨⟨p,q⟩,hq,eq⟩:=rep S z
    obtain ⟨⟨r,d⟩,hd,ed⟩:=rep S w
    have unit : IsUnit ((q*d).coeff 0) := by simpa only [mul_coeff_zero] using hq.mul hd
    rw [value_eq S f z p q hq eq,value_eq S f w r d hd ed,
      value_eq S f (z*w) (p*r) (q*d) unit (by
        change RatFunc.laurent 1 (z.val*w.val)=_
        rw [map_mul,eq,ed,map_mul,map_mul];ring)]
    simp only [fraction,map_div₀,map_mul];ring
  map_add' := by
    intro z w
    obtain ⟨⟨p,q⟩,hq,eq⟩:=rep S z
    obtain ⟨⟨r,d⟩,hd,ed⟩:=rep S w
    have unit : IsUnit ((q*d).coeff 0) := by simpa only [mul_coeff_zero] using hq.mul hd
    rw [value_eq S f z p q hq eq,value_eq S f w r d hd ed,
      value_eq S f (z+w) (p*d+r*q) (q*d) unit (by
        change RatFunc.laurent 1 (z.val+w.val)=_
        rw [map_add,eq,ed,map_add,map_mul,map_mul,map_mul]
        field_simp [mark_nz S.subtype q hq,mark_nz S.subtype d hd])]
    unfold fraction
    rw [←map_add]
    congr 1
    simp only [map_add,map_mul]
    field_simp [mark_nz f q hq,mark_nz f d hd]

theorem lift_C (S : Subring F) (f : S →+* K) (z : S) :
    lift S f ⟨RatFunc.C z.val,C_mem S z.property⟩=RatFunc.C (f z) := by
  change value _ _ _=_
  rw [value_eq S f _ (C z) 1 (by simp) (by simp [markHom])]
  simp [fraction,markHom]

theorem lift_X (S : Subring F) (f : S →+* K) :
    lift S f ⟨RatFunc.X,X_mem S⟩=RatFunc.X := by
  change value _ _ _=_
  rw [value_eq S f _ (X+1) 1 (by simp) (by simp [markHom])]
  simp [fraction,markHom]

/-- A Taylor coefficient at the unshifted physical mark commutes with lift. -/
theorem lift_coeff (S : Subring F) (f : S →+* K) (z : reg S) (a : ℕ) :
    f ⟨atCoeff 1 (a:ℤ) z.val,coeff_mem S z.property a⟩ =
      atCoeff 1 (a:ℤ) (lift S f z) := by
  obtain ⟨⟨p,q⟩,hq,eq⟩:=rep S z
  obtain ⟨v,l,H⟩:=jet_fraction.{u,u} p q a
  let d:=q.coeff 0
  obtain ⟨u,hu⟩:=(show IsUnit (q.coeff 0) from hq)
  let base : S := v*(↑(u⁻¹):S)^l
  have form (T : Type u) [Field T] (s : S →+* T) :
      atCoeff 0 (a:ℤ) (markHom s p /markHom s q)=s base := by
    change atCoeff 0 (a:ℤ) (GogPoleInterchange.marked s p / GogPoleInterchange.marked s q) = _
    rw [H s (hq.map s).ne_zero]
    have inv : s (↑u⁻¹ : S) = (s (u:S))⁻¹ := by
      apply eq_inv_of_mul_eq_one_left
      rw [←map_mul,Units.inv_mul,map_one]
    simp only [base,map_mul,map_pow,inv,hu,div_eq_mul_inv,inv_pow]
  have key := form F S.subtype
  change atCoeff 0 (a:ℤ) _ = (base:F) at key
  rw [←eq,←GogRecenterMarks.recenter] at key
  have dval : (⟨atCoeff 1 (a:ℤ) z.val,coeff_mem S z.property a⟩:S)=base := Subtype.ext key
  rw [dval,GogRecenterMarks.recenter,show lift S f z=fraction f p q from value_eq S f z p q hq eq]
  simp only [fraction,RatFunc.laurent_laurent,add_neg_cancel,RatFunc.laurent_at_zero]
  exact (form K f).symm

end
end GogMagog.GogResidue10Specialization
