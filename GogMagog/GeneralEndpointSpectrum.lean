import GogMagog.GeneralEndpointJets

/-! The polynomial certificates use only spectator data: changing either
of the two moving coordinates has no effect on their coefficients. -/
namespace GogMagog.GeneralEndpointPolynomial
open Polynomial Finset Matrix GeneralR5 GeneralCollision GeneralMovingEndpoint
open GeneralZEndpoint GeneralAlternantFactor GogTwoMovingPoles GeneralEndpointScalars
open private xn yn from GogMagog.GeneralR5
open private rowA rowB from GogMagog.GeneralGEndpoint
open private big little from GogMagog.GeneralGLeftEndpoint
noncomputable section
variable {K L : Type*} [Field K] [Field L]

private theorem is_spect {n : ℕ} (i : Fin (n+2)) (hx : i≠xn n) (hy : i≠yn n) : i.val<n := by
  have h := i.isLt
  have a : i.val≠n+1 := fun he => hx (Fin.ext he)
  have b : i.val≠n := fun he => hy (Fin.ext he)
  omega

private theorem hom_g (φ : K →+* L) (z : K) (j : ℕ) :
    φ (OrbitRows.g z j)=OrbitRows.g (φ z) j := by
  have hom (a b : K) (n : ℕ) : φ (OrbitRows.hom a b n)=OrbitRows.hom (φ a) (φ b) n := by
    induction n with
    | zero => simp [OrbitRows.hom]
    | succ n ih => simp [OrbitRows.hom,ih]
  simp [OrbitRows.g,hom,OrbitRows.pos,OrbitRows.neg]

private theorem numerator_rows (φ : K →+* L) (c : Curve) (n : ℕ) (z : ℕ → K) (y : ℕ → L)
    (hr : ∀ i<n, y i=φ (z i)) :
    (gNum c (xn n) (yn n) (fun i => z i.val)).map φ =
      gNum c (xn n) (yn n) (fun i => y i.val) := by
  change (mapRingHom φ) _=_
  cases c <;> unfold gNum GeneralGEndpoint.leftNumerator GeneralGEndpoint.numerator <;>
    rw [RingHom.map_det] <;> apply congrArg Matrix.det <;> apply Matrix.ext <;> intro i j <;>
    by_cases h : i=xn n <;> by_cases g : i=yn n <;>
    simp only [RingHom.mapMatrix_apply,Matrix.map_apply,of_apply,h,g,if_true,if_false] <;>
    first | solve | simp [rowA,rowB,big,little,xn,yn]
                  | simp [hr _ (is_spect i h g),hom_g]

private theorem arms_map (φ : K →+* L) (p q : L) (m j : ℕ) (t : K) :
    arm (RingHom.id L) p q m j (φ t)=arm φ p q m j t := by
  simp [arm]

private theorem A_rows (φ : K →+* L) (n m : ℕ) (s t : Bool) (p q e : L)
    (z : ℕ → K) (y : ℕ → L) (hr : ∀ i<n, y i=φ (z i)) :
    localNum (RingHom.id L) n m s t p q e y=localNum φ n m s t p q e z := by
  let u := fun i => ConcreteWeight.v (y i)
  let v := fun i => φ (ConcreteWeight.v (z i))
  have uv (i : ℕ) (hi : i<n) : u i=v i := by simp [u,v,ConcreteWeight.v,hr _ hi]
  have fin : (fun i : Fin n => u i.val)=(fun i : Fin n => v i.val) :=
    funext fun i => uv _ i.isLt
  have E : endNum n p e u=endNum n p e v := by
    unfold endNum; congr 1; exact prod_congr rfl (fun i hi => by rw [uv i (mem_range.mp hi)])
  have N : spectatorNum n p u=spectatorNum n p v := by unfold spectatorNum; rw [fin]
  unfold localNum
  simp only [RingHom.id_apply]
  change endNum n p e u * spectatorNum n p u * _ = endNum n p e v * spectatorNum n p v * _
  rw [E,N]; congr 1
  unfold numerator
  apply congrArg Matrix.det;ext i j
  by_cases h : i=xn n <;> by_cases g : i=yn n <;> simp only [of_apply,h,g,if_true,if_false]
  rw [hr _ (is_spect i h g),←map_one φ,←map_sub,arms_map,arms_map]

private theorem D_rows (c : Curve) (n m h : ℕ) (p e d : L) (v w : ℕ → L)
    (vw : ∀ i<n, v i=w i) : chartDen c n m h p e d v=chartDen c n m h p e d w := by
  have f : (fun i : Fin n => v i.val)=(fun i : Fin n => w i.val) := funext fun i => vw _ i.isLt
  have us : spectatorDen n p (fun i => v i*(1-v i))=spectatorDen n p (fun i => w i*(1-w i)) :=
    prod_congr rfl (fun i hi => by dsimp only; rw [vw i (mem_range.mp hi)])
  unfold chartDen localDen; rw [us,f]

/-- The normalized moving-edge expression as the value of two fixed
polynomials over the spectator field under arbitrary regular evaluation. -/
theorem finite_chart (F : Chart K →+* L) (c : Curve) (n m h : ℕ) (z : ℕ → K)
    (y : ℕ → L) (spect : ∀ i<n, y i=F (base (z i)))
    (he : F ep≠0) (hs : 1-F ep≠0) (hc : 1-F ep+(F ep)^2≠0)
    (hx : y (n+1)=top c (F ep)/(F ep)) (hy : y n=bottom c (F ep))
    (nz : ∀ i<n+2, ConcreteWeight.v (y i)≠0)
    (ab : ConcreteWeight.v (y n)≠ConcreteWeight.v (y (n+1)))
    (outside : ∀ i<n, ConcreteWeight.v (y i)≠ConcreteWeight.v (y n) ∧
      ConcreteWeight.v (y i)≠ConcreteWeight.v (y (n+1)))
    (vd : EvenDeterminants.vand n (fun i => ConcreteWeight.v (y i))≠0)
    (hp : 1-F mkP*F ep≠0) (hb : Reflection.boundary (F mkP) (F ep*(1-F ep))≠0) :
    (afterEdge c n m h (F mkP) (1+F ep*F mkD) y)^2 =
      ((F ep)^h * F (numer c n m z) / F (denom c n m h z))^2 := by
  let φ := F.comp base
  have h0 := normal_form c n m h (F mkP) (F ep) (F mkD) y he hs hc hx hy nz ab outside vd hp hb
  dsimp only at h0
  rw [h0,(evaluate F c n m h z).1,(evaluate F c n m h z).2]
  rw [A_rows φ n m (flipX c) (flipY c) _ _ _ z y spect,D_rows c n m h _ _ _ y _ spect]
  rw [←Polynomial.eval_map, numerator_rows φ c n z y spect]
  rfl

end
end GogMagog.GeneralEndpointPolynomial
