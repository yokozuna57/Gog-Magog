import GogMagog.GogTerminal10Partial
import GogMagog.GogLastSeries

/-! Strict-chamber vanishing of a general, nonempty free suffix of the
time-zero Bethe projector. The denominator is handled in the original
formal expansion at the origin. -/
namespace GogMagog.GogTerminalPartial
open Finset Matrix GogScatteringSpecialization
noncomputable section
variable {R : Type*} [CommRing R]

/-- The two-body ratio contributed by placing the largest spectral label
before each of the spectral nodes z. -/
def ratio {n : ℕ} (c : R) (z u : Fin n → R) : PowerSeries R :=
  ((upper c z : Polynomial R) : PowerSeries R) * ∏ i, reciprocal c (z i) (u i)

/-- Two cases of the block extraction. The input H may be an arbitrary
multiple in the spectator series ring; in the scattering application it
is the signed suffix alternant times its regular prefactors. -/
theorem block_zero {n b : ℕ} (c : Series n R) (ι : Fin (b+1) → Fin n)
    (p d : ℕ) (e : Fin n →₀ ℕ) (bound : ∀ i,e (ι i)<d)
    (u : Fin (b+1) → Series n R)
    (hu : ∀ i, (1-MvPowerSeries.X (ι i))*u i=1)
    (H : Series n R)
    (divides : (∏ i, (MvPowerSeries.X (ι i) : Series n R)^(p+1)) *
        (vandermonde (fun i => (MvPowerSeries.X (ι i) : Series n R))).det ∣ H) :
    MvPowerSeries.coeff R e (PowerSeries.coeff _ d
      ((PowerSeries.X : PowerSeries (Series n R))^p *
        (PowerSeries.C _ H * ratio c (fun i => MvPowerSeries.X (ι i)) u)))=0 := by
  let z (i : Fin (b+1)) : Series n R := MvPowerSeries.X (ι i)
  let F := ∏ i, z i^(p+1)
  let V := (vandermonde z).det
  obtain ⟨t, ht⟩ := divides
  change H=F*V*t at ht
  have fdiv (i : Fin (b+1)) : z i^(p+1) ∣ F :=
    dvd_prod_of_mem (fun j => z j^(p+1)) (mem_univ i)
  rw [PowerSeries.coeff_X_pow_mul']
  split_ifs with hd
  · by_cases eq : d=p
    · rw [eq,Nat.sub_self,PowerSeries.coeff_C_mul]
      apply (MvPowerSeries.X_pow_dvd_iff (s:=ι 0) (n:=p+1)).mp _ e (by have := bound 0;omega)
      rw [ht]
      exact ((fdiv 0).mul_right V |>.mul_right t).mul_right _
    · obtain ⟨a,ha⟩ : ∃ a,d-p=a+1 := ⟨d-p-1,by omega⟩
      have rep := positive_coefficient c z u hu a
      obtain ⟨B,hB⟩ := rep
      have fac : PowerSeries.C _ H * ratio c z u =
          PowerSeries.C _ (F*t) * (PowerSeries.C _ V *
            ((upper c z : Polynomial _) : PowerSeries _) * ∏ i, reciprocal c (z i) (u i)) := by
        rw [ht]
        simp only [map_mul,ratio]
        ring
      change MvPowerSeries.coeff R e (PowerSeries.coeff _ (d-p) (PowerSeries.C _ H * ratio c z u))=0
      rw [ha,fac,PowerSeries.coeff_C_mul,hB,mul_sum,map_sum]
      apply sum_eq_zero;intro i _
      apply (MvPowerSeries.X_pow_dvd_iff (s:=ι i) (n:=d)).mp _ e (bound i)
      obtain ⟨w,hw⟩ := fdiv i
      rw [hw]
      have he : d=p+1+a := by omega
      exact ⟨w*t*B i,by change _=(z i)^d*_;rw [he,pow_add];ring⟩
  · simp

end
end GogMagog.GogTerminalPartial
