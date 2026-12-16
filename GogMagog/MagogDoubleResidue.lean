import GogMagog.MagogCollisionResidue

/-! The actual successive Laurent residues at a moving Schur edge, followed
by any finite center in its partner, vanish in the required marked range. -/
namespace GogMagog.MagogCollision
open Polynomial
noncomputable section
variable {F : Type*} [Field F]

private def numerator (u v : ℤ) : F[X] :=
  X^u.toNat*(1-X)^v.toNat

private theorem split_pow (u : ℤ) (x : F) (_hx : x≠0) :
    x^u=x^u.toNat / x^(-u).toNat := by
  cases u with
  | ofNat n => simp
  | negSucc n =>
    simp only [Int.toNat_negSucc,Int.neg_negSucc,Int.toNat_natCast,pow_zero,one_div]
    rw [zpow_negSucc]

private theorem mono_split (T u : ℤ) (y : F) (hy : y≠0) (h1 : 1-y≠0) :
    mono T u y=(numerator u (T-u)).eval y/(numerator (-u) (-(T-u))).eval y := by
  simp only [mono,numerator,eval_mul,eval_pow,eval_X,eval_sub,eval_one]
  rw [split_pow u y hy,split_pow (T-u) (1-y) h1];ring

open private one_sub_X closed_monomial from GogMagog.MagogCollisionResidue

def schurEdge (y : F) : RatFunc F :=
  (RatFunc.C y-RatFunc.X)/(1-RatFunc.X*RatFunc.C y)

/-- The x-residue of a row monomial multiplied by the true Schur edge. -/
theorem mono_schur_edge (T u : ℤ) (y : F) (hy : y≠0) (h1 : 1-y⁻¹≠0) :
    Residue.atPoint (y⁻¹) (mono T u RatFunc.X * schurEdge y) =
      (1-y^2)/y^2 * mono T u y⁻¹ := by
  let v:=T-u
  let p : F[X]:=numerator u v
  let q : F[X]:=numerator (-u) (-v)
  let a:=y⁻¹
  have unit : q.eval a≠0 := by
    simp only [q,numerator,eval_mul,eval_pow,eval_X,eval_sub,eval_one]
    exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero hy)) (pow_ne_zero _ h1)
  have H (s t : ℤ) : algebraMap F[X] (RatFunc F) (numerator s t) =
      (RatFunc.X : RatFunc F)^s.toNat*(1-RatFunc.X)^t.toNat := by
    simp [numerator]
  have raw : mono T u (RatFunc.X : RatFunc F)=algebraMap _ (RatFunc F) p/algebraMap _ (RatFunc F) q := by
    rw [H,H];unfold mono; rw [split_pow u RatFunc.X RatFunc.X_ne_zero,split_pow (T-u) (1-RatFunc.X) one_sub_X];dsimp [v];ring
  have ny : RatFunc.C y≠0 := by simpa only [map_zero] using RatFunc.C.injective.ne hy
  have wall : (1-RatFunc.X*RatFunc.C y)=RatFunc.C (-y)*(RatFunc.X-RatFunc.C a) := by
    dsimp [a];rw [map_neg,map_inv₀];field_simp [ny];ring
  have f : mono T u RatFunc.X * schurEdge y =
      (algebraMap F[X] (RatFunc F) (p*(C y-X)) / algebraMap _ _ (q*C (-y))) /
        (RatFunc.X-RatFunc.C a) := by
    rw [raw,schurEdge,wall]
    simp only [map_mul,map_sub,RatFunc.algebraMap_C,RatFunc.algebraMap_X,div_eq_mul_inv,mul_inv_rev]
    ring
  rw [f,Residue.simple_pole a _ _ (by simpa using mul_ne_zero unit (neg_ne_zero.mpr hy))]
  simp only [eval_mul,eval_sub,eval_C,eval_X]
  rw [mono_split T u _ (inv_ne_zero hy) h1]
  change p.eval y⁻¹*(y-y⁻¹)/(q.eval y⁻¹*(-y))=(1-y^2)/y^2*(p.eval y⁻¹/q.eval y⁻¹)
  field_simp [hy,unit];ring

/-- At the moving pole x=1/y, take its genuine Laurent residue over F(y),
then the Laurent residue in y. All distribution orders of P are allowed. -/
theorem iterated_edge_zero (m w h a₁ a₂ b₁ b₂ : ℕ) (i j : Fin (w+1))
    (hb₁ : b₁≤h) (hb₂ : b₂≤h) (c : F) :
    let y : RatFunc F:=RatFunc.X
    Residue.atPoint c
      (Residue.atPoint y⁻¹ (jet m w h b₁ a₁ i RatFunc.X * schurEdge y)*
       jet m w h b₂ a₂ j y)=0 := by
  dsimp only
  let Y:RatFunc F:=RatFunc.X
  have iy : 1-Y⁻¹≠0 := by
    intro e;have eq : Y⁻¹=1 := (sub_eq_zero.mp e).symm
    exact one_sub_X (sub_eq_zero.mpr (inv_eq_one.mp eq).symm)
  have hu:=jet_mem m w h b₁ a₁ i (RatFunc.X : RatFunc (RatFunc F)) RatFunc.X_ne_zero one_sub_X
  have hv:=jet_mem m w h b₂ a₂ j (RatFunc.X : RatFunc F) RatFunc.X_ne_zero one_sub_X
  generalize jet m w h b₁ a₁ i (RatFunc.X : RatFunc (RatFunc F))=p at hu ⊢
  generalize jet m w h b₂ a₂ j (RatFunc.X : RatFunc F)=q at hv ⊢
  induction hu using AddSubgroup.closure_induction with
  | mem x ext =>
    obtain ⟨u,lu,rfl⟩:=ext
    rw [mono_schur_edge _ _ RatFunc.X RatFunc.X_ne_zero iy]
    induction hv using AddSubgroup.closure_induction with
    | mem x ext =>
      obtain ⟨v,lv,rfl⟩:=ext
      apply closed_monomial
      · have := j.isLt;omega
      · have := i.isLt;omega
    | one => simp
    | mul x y _ _ hx hy => simp only [mul_add,map_add,hx,hy,zero_add]
    | inv x _ hx => simp only [mul_neg,map_neg,hx,neg_zero]
  | one => simp
  | mul x y _ _ hx hy => simp only [add_mul,map_add,hx,hy,zero_add]
  | inv x _ hx => simp only [neg_mul,map_neg,hx,neg_zero]

end
end GogMagog.MagogCollision
