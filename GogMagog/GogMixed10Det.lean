import GogMagog.GogResidue10Chart

/-! Simultaneous removal, in the spectator subring, of the repeated
mixed pole at *every* spectator. No field of spectator denominators
is used for the quotient. -/
namespace GogMagog.GogMixed10Det
open Finset Matrix Polynomial OrbitRows GeneralEndpointScalars GogTwoMovingPoles
open private hom_map from GogMagog.FormalTerminalProjection
open private det_closed from GogMagog.GogSeparatedRegular
noncomputable section
variable {F : Type*} [Field F]

private theorem clear_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (k j : ℕ) (s : R) :
    φ (clearEntry k j s)=clearEntry k j (φ s) := by simp [clearEntry,hom_map]

/-- A divided difference of two actual terminal entries belongs to the same
subring as the two nodes and the inverses of their one-body denominators. -/
theorem slope (B : Subring F) (s w : F) (hs : s∈B) (hw : w∈B)
    (ns : 1-s≠0) (nw : 1-w≠0) (us : (1-s)⁻¹∈B) (uw : (1-w)⁻¹∈B) (j : ℕ) :
    ∃ q∈B, g s j-g w j=(s-w)*q := by
  let a : B:=⟨s,hs⟩
  let b : B:=⟨w,hw⟩
  let P : B[X] := clearEntry j j X * C ((1-b)^(j+1)) - C (clearEntry j j b)*(1-X)^(j+1)
  obtain ⟨d,hd⟩ := sub_dvd_eval_sub a b P
  have eval (u:B) : P.eval u=clearEntry j j u * (1-b)^(j+1) - clearEntry j j b*(1-u)^(j+1) := by
    change (evalRingHom u) P=_
    simp only [P,map_sub,map_mul,map_pow,map_one,clear_map,coe_evalRingHom,eval_X,eval_C]
  rw [eval a,eval b,sub_self,sub_zero] at hd
  have ee := congrArg B.subtype hd
  simp only [map_sub,map_mul,map_pow,map_one,clear_map] at ee
  change clearEntry j j s*(1-w)^(j+1)-clearEntry j j w*(1-s)^(j+1)=(s-w)*(d:F) at ee
  rw [clearEntry_eval le_rfl _ ns,clearEntry_eval le_rfl _ nw] at ee
  refine ⟨(d:F)*((1-s)⁻¹)^(j+1)*((1-w)⁻¹)^(j+1),B.mul_mem (B.mul_mem d.property (B.pow_mem us _)) (B.pow_mem uw _),?_⟩
  rw [inv_pow,inv_pow];field_simp [ns,nw]
  linear_combination ee

def regularNode (B : Subring F) (s : F) := s∈B ∧ 1-s≠0 ∧ (1-s)⁻¹∈B

theorem entry_mem (B : Subring F) {s : F} (h : regularNode B s) (j : ℕ) : g s j∈B := by
  let t:B:=⟨s,h.1⟩
  have hc : clearEntry j j s∈B := (clear_map B.subtype j j t) ▸ (clearEntry j j t).property
  have eq : g s j=((1-s)⁻¹)^(j+1)*clearEntry j j s := by
    rw [clearEntry_eval le_rfl _ h.2.1,inv_pow,←mul_assoc,inv_mul_cancel₀ (pow_ne_zero _ h.2.1),one_mul]
  rw [eq];exact B.mul_mem (B.pow_mem h.2.2 _) hc

/-- The last two designated rows span the row at w. Subtracting that row
from all other rows at once supplies one copy of (z_i-w) per spectator. -/
theorem simultaneous {k : ℕ} (B : Subring F) (z : Fin k → F) (s t : Fin k) (w : F)
    (hz : ∀ i,regularNode B (z i)) (hw : regularNode B w)
    (spanRow : ∃ a b : F, ∀ j : Fin k,g w j.val=a*g (z s) j.val+b*g (z t) j.val) :
    ∃ d∈B, (of (fun i j : Fin k=>g (z i) j.val)).det =
      (∏ i : Fin k,(if i=s ∨ i=t then 1 else z i-w))*d := by
  classical
  obtain ⟨a,b,rel⟩:=spanRow
  choose q hq eq using fun (i j : Fin k) => slope B (z i) w (hz i).1 hw.1
    (hz i).2.1 hw.2.1 (hz i).2.2 hw.2.2 j.val
  let head (i : Fin k) := i=s ∨ i=t
  let C : Matrix (Fin k) (Fin k) F := of fun i j => if head i then g (z i) j.val else q i j
  let f (i:Fin k) : F:=if head i then 1 else z i-w
  let U : Matrix (Fin k) (Fin k) F := of fun i j=>f i*C i j
  let V : Matrix (Fin k) (Fin k) F := of fun i j=>U i j+(if head i then 0 else b)*U t j
  let W : Matrix (Fin k) (Fin k) F := of fun i j=>g (z i) j.val
  have hs : head s := Or.inl rfl
  have ht : head t := Or.inr rfl
  have dV : V.det=U.det := det_eq_of_forall_row_eq_smul_add_const (fun i=>if head i then 0 else b) t
    (if_pos ht) (fun _ _=>rfl)
  have dW : W.det=V.det := by
    apply det_eq_of_forall_row_eq_smul_add_const (fun i=>if head i then 0 else a) s (if_pos hs)
    intro i j
    by_cases hi : head i
    · simp [W,V,U,C,f,hi,hs]
    · simp only [W,V,U,C,f,Matrix.of_apply,hi,hs,ht,if_true,if_false,one_mul,zero_mul,add_zero]
      linear_combination eq i j + rel j
  refine ⟨C.det,det_closed B _ (fun i j=>by by_cases hi:head i <;> simp only [C,of_apply,hi,if_true,if_false]
                                            · exact entry_mem B (hz i) _
                                            · exact hq i j),?_⟩
  exact dW.trans (dV.trans (det_mul_column f C))

/-- On both nonreciprocal branches the missing third row is in the span
of the two colliding rows. -/
theorem orbit_span {k : ℕ} (y : F) (hy : y≠0) (hs : 1-y≠0) (h : weight (third y)≠0) :
    ∃ a b : F,∀ j : Fin k,g (third y) j.val = a*g y j.val+b*g (second y) j.val := by
  refine ⟨-weight y/weight (third y),-weight (second y)/weight (third y),?_⟩
  intro j
  simp only [div_eq_mul_inv]
  apply (mul_right_cancel₀ h)
  calc
    _ = -(weight y*g y j.val)-weight (second y)*g (second y) j.val := by
      linear_combination orbit_sum y hy hs j.val
    _ = _ := by
      have eq := inv_mul_cancel₀ h
      linear_combination (weight y*g y j.val+weight (second y)*g (second y) j.val)*eq

theorem other_span {k : ℕ} (y : F) (hy : y≠0) (hs : 1-y≠0) (h : weight (second y)≠0) :
    ∃ a b : F,∀ j : Fin k,g (second y) j.val = a*g y j.val+b*g (third y) j.val := by
  refine ⟨-weight y/weight (second y),-weight (third y)/weight (second y),?_⟩
  intro j
  simp only [div_eq_mul_inv]
  apply (mul_right_cancel₀ h)
  calc
    _ = -(weight y*g y j.val)-weight (third y)*g (third y) j.val := by
      linear_combination orbit_sum y hy hs j.val
    _ = _ := by
      have eq := inv_mul_cancel₀ h
      linear_combination (weight y*g y j.val+weight (third y)*g (third y) j.val)*eq

end
end GogMagog.GogMixed10Det
