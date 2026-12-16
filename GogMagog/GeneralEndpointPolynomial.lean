import GogMagog.GeneralMovingEndpoint
import GogMagog.GogUnscaleRegular

/-! Polynomial nature of the endpoint numerator and denominator; naturality
of division by the monic node polynomial under arbitrary coefficient maps. -/
namespace GogMagog.GeneralEndpointPolynomial
open Polynomial Finset Matrix GeneralR5 GeneralCollision GeneralMovingEndpoint
open GeneralZEndpoint GeneralAlternantFactor GogTwoOrbitZeros GogTwoMovingPoles
open private powerDiff mon from GogMagog.GogTwoOrbitZeros
open private nodes from GogMagog.GeneralAlternantFactor
open private xn yn from GogMagog.GeneralR5
open private cyc from GogMagog.GeneralGEndpoint
noncomputable section
variable {K R S : Type*} [Field K] [CommRing R] [CommRing S]

private theorem power_map (f : R →+* S) (n : ℕ) : (powerDiff R n).map f = powerDiff S n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [powerDiff]
  | one => simp [powerDiff]
  | more n ih ih' => simp [powerDiff,ih,ih']

private theorem mon_map (f : R →+* S) (m j : ℕ) : (mon R m j).map f = mon S m j := by
  induction m generalizing j with
  | zero => simp [mon,power_map]
  | succ m ih => cases j <;> simp [mon,power_map,ih]

private theorem small_map (f : R →+* S) (p q e : R) (m j : ℕ) :
    f (small p q e m j)=small (f p) (f q) (f e) m j := by
  simp only [small,map_mul,map_sub,map_one,hom_eval₂, RingHom.comp_id]
  rw [←eval₂_hom,←eval_map]
  simp only [map_mul,map_sub,map_one]
  simp [GogTwoOrbitZeros.row, mon_map]

theorem cofactor_map (φ : R →+* S) {k : ℕ} (u : Fin k → R) (f : Fin k → R[X]) :
    φ (cofactor u f)=cofactor (φ ∘ u) (fun j => (f j).map φ) := by
  unfold cofactor; rw [RingHom.map_det]; apply congrArg Matrix.det
  ext i j
  have m : (nodes u).Monic := monic_prod_of_monic _ _ (fun i _ => monic_X_sub_C _)
  simp only [RingHom.mapMatrix_apply,Matrix.map_apply,of_apply,←coeff_map,
    map_modByMonic φ m]
  have nd : (nodes u).map φ=nodes (φ ∘ u) := by
    change (mapRingHom φ) (∏ i, (X-C (u i)))=_
    rw [map_prod]; simp [nodes,Function.comp_def]
  rw [nd]

private theorem specNum_map (φ : R →+* S) (n : ℕ) (p : R) (u : ℕ → R) :
    φ (spectatorNum n p u) = spectatorNum n (φ p) (φ ∘ u) := by
  simp only [spectatorNum,map_mul,map_pow,map_neg,map_one,cofactor_map]
  congr 1
  apply congrArg (cofactor _)
  funext j
  by_cases hj : j.val<n/2 <;> simp [OrbitInitial.clearH,hj]

theorem localNum_map (φ : R →+* S) (ι : K →+* R) (n m : ℕ) (s t : Bool) (p q e : R) (z : ℕ → K) :
    φ (localNum ι n m s t p q e z)=localNum (φ.comp ι) n m s t (φ p) (φ q) (φ e) z := by
  simp only [localNum,map_mul,specNum_map,endNum,map_pow,map_add,map_sub,map_one,
    map_neg,map_prod,Function.comp_def,RingHom.comp_apply]
  congr 1
  unfold GeneralZEndpoint.numerator
  rw [RingHom.map_det]
  apply congrArg Matrix.det; ext i j
  simp only [RingHom.mapMatrix_apply,Matrix.map_apply,of_apply,apply_ite φ,switched,chart,
    small_map,arm,map_neg,map_sub,map_mul,map_pow,map_one,RingHom.comp_apply]

theorem chartDen_map (φ : R →+* S) (c : Curve) (n m h : ℕ) (p e d : R) (z : ℕ → R) :
    φ (chartDen c n m h p e d z)=chartDen c n m h (φ p) (φ e) (φ d) (φ ∘ z) := by
  cases c <;>
    simp [chartDen,GeneralEndpointScalars.den,GeneralEndpointScalars.localEdge,
      GeneralEndpointScalars.mix,GeneralEndpointScalars.cross,GeneralEndpointScalars.top,
      GeneralEndpointScalars.bottom,gDen,cyc,fixedDen,localDen,spectatorDen,endDen,
      Reflection.boundary,Reflection.E,Reflection.D,flipY,Function.comp_def,map_ofNat]

abbrev Chart (K : Type*) [Field K] := K[X][X][X]
def base : K →+* Chart K := C.comp (C.comp C)
def ep : Chart K := C (C (X:K[X]))
def mkP : Chart K := 1+X
def mkD : Chart K := C (X:K[X][X])

def numer (c : Curve) (n m : ℕ) (z : ℕ → K) : Chart K :=
  localNum base n m (flipX c) (flipY c) mkP (1+ep*mkD) ep z *
    (gNum c (xn n) (yn n) (fun i => z i.val)).eval₂ base ep

def denom (c : Curve) (n m h : ℕ) (z : ℕ → K) : Chart K :=
  chartDen c n m h mkP ep mkD (fun i => base (z i))

/-- The same finite polynomials work at every regular mark, not just after
a pointwise specialization of the determinants. -/
theorem evaluate (φ : Chart K →+* S) (c : Curve) (n m h : ℕ) (z : ℕ → K) :
    φ (numer c n m z) = localNum (φ.comp base) n m (flipX c) (flipY c) (φ mkP)
      (1+φ ep*φ mkD) (φ ep) z * (gNum c (xn n) (yn n) (fun i => z i.val)).eval₂ (φ.comp base) (φ ep)
    ∧ φ (denom c n m h z)=chartDen c n m h (φ mkP) (φ ep) (φ mkD) (fun i => φ (base (z i))) := by
  constructor
  · simp only [numer,map_mul,hom_eval₂]
    rw [localNum_map (R:=Chart K) (S:=S) φ]
    simp only [map_add,map_mul,map_one]
  · exact chartDen_map (R:=Chart K) (S:=S) φ _ _ _ _ _ _ _ _

end
end GogMagog.GeneralEndpointPolynomial
