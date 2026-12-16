import GogMagog.MagogEdgeOrbit
import GogMagog.CenterComparison

/-! Exact distribution of both parameter Taylor coefficients of the full
Magog density into finite sums of fixed row assignments on the actual tower. -/
namespace GogMagog.MagogCollision
open Finset Matrix ParameterCoefficient RationalTowerResidue TowerReduction
  MagogExtraction MagogDeterminant MagogDensity MagogFloorJet MarkedAndreief
noncomputable section

open private raw_extract from GogMagog.MagogAllOrders
open private spectral_map from GogMagog.MagogExtraction
open private front_map bare_map from GogMagog.MagogRowOrder

private theorem row_eq' {F : Type*} [Field F] (m w h b : ℕ) (i : Fin (w+1)) (p x : F) :
    MagogQRows.row m w h b i p x=WallMomentExchange.row m w h b i p x := by
  exact (WallMomentExchange.row_eq ..).symm

private theorem reg {F : Type*} [Field F] (m w h b : ℕ) (i : Fin (w+1)) (x : F) :
    regular (1:F) (MagogQRows.row m w h b i RatFunc.X (RatFunc.C x)) := by
  rw [row_eq']
  intro l hl
  let j:=if i.val<w then 0 else b
  let A:=w+h-i.val
  let D:=m+w+h+i.val
  let U:=x*(1-x)⁻¹
  have eq : WallMomentExchange.row m w h b i RatFunc.X (RatFunc.C x) =
      RatFunc.C (WallMomentExchange.front A D j x) +
      RatFunc.C (WallMomentExchange.bare A (D+1+j) j x)*MagogPJet.wall RatFunc.X (RatFunc.C U) := by
    unfold WallMomentExchange.row;dsimp only [j,A,D,U]
    simp only [front_map,bare_map,map_mul,map_inv₀,map_sub,map_one]
  rw [eq,map_add,WallMomentExchange.coeff_C,if_neg (ne_of_lt hl),zero_add,atCoeff_C_mul]
  have e : atCoeff (1:F) l (MagogPJet.wall RatFunc.X (RatFunc.C U))=0 := by
    change (RationalResidueDerivative.expand 1 _).coeff l=0
    rw [MagogPJet.wall_series,PowerSeries.coeff_coe,if_pos hl]
  rw [e,mul_zero]

def block (m w h b : ℕ) (d : Fin (w+1) → ℕ) (σ : Equiv.Perm (Fin (w+1))) : Spectral (w+1) :=
  let x:=variableAt ℚ (w+1)
  (delta x/pairE x)* ∏ j,jet m w h b (d j) (σ j) (x j)

theorem density_blocks (m w h a b : ℕ) :
    extract (w+1) a b (density (ConcreteWeight.z _) (ConcreteWeight.P _) (ConcreteWeight.Q _)
      (1-(m:ℤ)) h) =
      ∑ t∈finsuppAntidiag (univ : Finset (Fin (w+1))) a,
        ∑ σ : Equiv.Perm (Fin (w+1)),((σ.sign:ℤ):Spectral (w+1))*block m w h b (fun j => t (σ j)) σ := by
  let x:=variableAt ℚ (w+1)
  have mp : spectralFactor (fun j => RatFunc.C (x j))=RatFunc.C (spectralFactor x) :=
    (spectral_map RatFunc.C x).symm
  let M:=Matrix.of (fun i j : Fin (w+1) => MagogQRows.row m w h b i RatFunc.X (RatFunc.C (x j)))
  rw [raw_extract,mp,atCoeff_C_mul]
  change spectralFactor x * atCoeff 1 (a:ℤ) M.det=_
  rw [det_coeff 1 a M (fun i j => reg m w h b i (x j)),mul_sum]
  apply sum_congr rfl;intro t _
  rw [det_apply',mul_sum]
  apply sum_congr rfl;intro σ _
  unfold block spectralFactor jet
  simp only [M,Matrix.of_apply,row_eq',div_eq_mul_inv,prod_mul_distrib]
  dsimp only [x]
  ring

end
end GogMagog.MagogCollision
