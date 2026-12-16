import GogMagog.GogMixed10Det

/-! Cancellation of the six mixed scattering factors for every spectator
simultaneously on each of the three residue curves. -/
namespace GogMagog.GogMixed10Factors
open Finset Matrix Reflection GogTwoMovingPoles OrbitRows
open GeneralEndpointScalars GogMixed10Det
open private det_closed from GogMagog.GogSeparatedRegular
noncomputable section
variable {F : Type*} [Field F]

def triple (x y z : F) := (v z-v x)*(v z-v y)*(v z-(v x*v y)⁻¹)
def extra (c : Curve) (y z : F) := match c with
  | .reciprocal => 1 | .second => z-third y | .third => z-second y
def reduced (c : Curve) (y z : F) := match c with
  | .reciprocal => y/(y-1)^2
  | .second => y*(y+z-1)/(y-1)^3
  | .third => (y-1)*(y*z-y-z)/y^3

set_option maxHeartbeats 4800000 in
theorem cancel_one (c : Curve) (y z : F) (hy : y≠0) (hu : 1-y≠0) :
    extra c y z * triple (c.point y) y z = cross (c.point y) z * cross y z * reduced c y z := by
  have hy1 : y-1≠0 := by intro e;apply hu;linear_combination -e
  have V : v (c.point y)*v y=match c with
    | .reciprocal => -(y-1)^2/y
    | .second => -(y-1)^2/y
    | .third => -y^2/(1-y) := by
    cases c <;> simp only [Curve.point,v,bar] <;> field_simp [hy,hu] <;> ring
  have I : (v (c.point y)*v y)⁻¹=match c with
    | .reciprocal => -y/(y-1)^2
    | .second => -y/(y-1)^2
    | .third => -(1-y)/y^2 := by
    rw [V];cases c <;> simp only [neg_div,inv_neg,inv_div]
  rw [triple,I]
  cases c <;> simp only [Curve.point,extra,reduced,cross,D,E,v,bar,third,second,one_div] <;>
    field_simp [hy,hu,hy1] <;> first
    | ring1
    | apply (eq_div_iff (by repeat' first | apply mul_ne_zero | apply pow_ne_zero | exact hu | exact hy)).mpr
      ring

theorem reduced_mem (B : Subring F) (c : Curve) {y z : F} (hy : y∈B) (hz : z∈B)
    (hi : y⁻¹∈B) (hb : (1-y)⁻¹∈B) : reduced c y z∈B := by
  have h : (y-1)⁻¹∈B := by rw [←neg_sub 1 y,inv_neg];exact B.neg_mem hb
  cases c <;> simp only [reduced,div_eq_mul_inv,←inv_pow] <;>
    repeat' first | apply B.mul_mem | apply B.pow_mem | apply B.sub_mem | apply B.add_mem | assumption | exact B.one_mem

private def Y (n : ℕ) : Fin (n+2) := (Fin.last n).castSucc
private def X (n : ℕ) : Fin (n+2) := Fin.last (n+1)

private theorem all_extra (n : ℕ) (z : ℕ → F) (w : F) :
    (∏ i : Fin (n+2),if i=Y n ∨ i=X n then 1 else z i-w) = ∏ i : Fin n,(z i-w) := by
  rw [Fin.prod_univ_castSucc,Fin.prod_univ_castSucc]
  simp [Y,X, Fin.castSucc_inj]

theorem determinant_extra (B : Subring F) (c : Curve) (n : ℕ) (z : ℕ → F)
    (hx : z (n+1)=c.point (z n))
    (hz : ∀ i : Fin (n+2),regularNode B (z i)) (hy : z n≠0)
    (hc : ∀ w : F, (w=second (z n) ∨ w=third (z n)) → regularNode B w ∧ weight w≠0) :
    ∃ d ∈ B, (of fun i j : Fin (n+2) =>g (z i) j.val).det = (∏i : Fin n,extra c (z n) (z i))*d := by
  classical
  let y:=z n
  have hy1 := (hz (Y n)).2.1
  change 1-y≠0 at hy1
  have ht := hc (third y) (Or.inr rfl)
  have hs := hc (second y) (Or.inl rfl)
  cases c with
  | reciprocal =>
    refine ⟨(of fun i j : Fin (n+2)=>g (z i) j.val).det,det_closed B _ (fun i j =>entry_mem B (hz i) j.val),?_⟩
    simp [extra]
  | second =>
    have span := orbit_span (k:=n+2) y hy hy1 ht.2
    have rel : z (X n)=second y := by simpa only [X,Fin.val_last,y,Curve.point,second,one_div] using hx
    change ∃ a b : F,∀ j : Fin (n+2),g (third y) j.val=a*g (z (Y n)) j.val+b*g (second y) j.val at span
    rw [←rel] at span
    obtain ⟨d,hd,e⟩ := simultaneous B _ (Y n) (X n) (third y) hz ht.1 span
    refine ⟨d,hd,?_⟩
    rw [all_extra n z (third y)] at e
    exact e
  | third =>
    have span := other_span (k:=n+2) y hy hy1 hs.2
    have rel : z (X n)=third y := by simpa only [X,Fin.val_last,y,Curve.point,third,one_div] using hx
    change ∃ a b : F,∀ j : Fin (n+2),g (second y) j.val=a*g (z (Y n)) j.val+b*g (third y) j.val at span
    rw [←rel] at span
    obtain ⟨d,hd,e⟩ := simultaneous B _ (Y n) (X n) (second y) hz hs.1 span
    refine ⟨d,hd,?_⟩
    rw [all_extra n z (second y)] at e
    exact e

theorem cancellation (B : Subring F) (c : Curve) (n : ℕ) (z : ℕ → F)
    (hx : z (n+1)=c.point (z n)) (hz : ∀ i : Fin (n+2),regularNode B (z i)) (hy : z n≠0)
    (hi : (z n)⁻¹∈B)
    (hc : ∀ w : F, (w=second (z n) ∨ w=third (z n)) → regularNode B w ∧ weight w≠0)
    (hn : ∀i : Fin n,cross (z (n+1)) (z i)*cross (z n) (z i)≠0) :
    (of fun i j : Fin (n+2) =>g (z i) j.val).det *
    (∏i : Fin n,triple (z (n+1)) (z n) (z i)) /
    (∏i : Fin n,cross (z (n+1)) (z i)*cross (z n) (z i)) ∈ B := by
  classical
  obtain ⟨d,hd,eq⟩ := determinant_extra B c n z hx hz hy hc
  let Z := fun i : Fin n=>cross (z (n+1)) (z i)*cross (z n) (z i)
  have nz : (∏i,Z i)≠0 := prod_ne_zero_iff.mpr (fun i _=>hn i)
  rw [eq,mul_comm _ d,mul_assoc,←prod_mul_distrib]
  have one (i : Fin n) : extra c (z n) (z i)*triple (z (n+1)) (z n) (z i) =
      Z i*reduced c (z n) (z i) := by
    dsimp only [Z];rw [hx];exact cancel_one _ _ _ hy (hz (Y n)).2.1
  rw [prod_congr rfl (fun i _=>one i),prod_mul_distrib]
  change d*((∏i,Z i)*_) / (∏i,Z i)∈B
  rw [mul_left_comm,mul_div_cancel_left₀ _ nz]
  exact B.mul_mem hd (B.prod_mem (fun i _ => reduced_mem B c (hz (Y n)).1 (hz i.castSucc.castSucc).1 hi (hz (Y n)).2.2))

end
end GogMagog.GogMixed10Factors
