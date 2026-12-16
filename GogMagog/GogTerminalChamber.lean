import GogMagog.GogLastSeries
import GogMagog.GogGeneralTerminalUnmarked

/-! Exact use of the time-zero inversion in the confluent endpoint determinant.
The finite cutoff in the determinant expansion remains valid after division
by the physical ordered scattering polynomial. -/
namespace GogMagog.GogTerminalChamber
open Finset MvPowerSeries TerminalProjection GogScatteringSpecialization TerminalCompletion
open private wave_map from GogMagog.FormalTerminalProjection
noncomputable section

def index {k : ℕ} (p : Row k) : Fin k →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun i => (p.val i).toNat

theorem index_strict {n : ℕ} (p : Row (n+1)) : StrictMono (index p) := by
  apply Fin.strictMono_iff_lt_succ.mpr
  intro j
  change (p.val j.val).toNat < (p.val (j.val+1)).toNat
  have h := p.property.1 j.val (by omega)
  have hn := p.property.2.1 j.val (by omega)
  omega

theorem index_injective (n : ℕ) : Function.Injective (@index n) := by
  intro p q h;apply Subtype.ext;funext i
  by_cases hi : i<n
  · have e := DFunLike.congr_fun h ⟨i,hi⟩
    change (p.val i).toNat=(q.val i).toNat at e
    have := p.property.2.1 i hi
    have := q.property.2.1 i hi
    omega
  · rw [p.property.2.2 i (by omega),q.property.2.2 i (by omega)]

/-- This is precisely the translated strict chamber in (4) at the rate used
in the manuscript. -/
def Inversion (k : ℕ) : Prop := ∀ (p : Fin k → ℕ) (y : Fin k →₀ ℕ),
    StrictMono p → StrictMono y →
    coeff ℚ y (wave (1:ℚ) p)=if (y:Fin k → ℕ)=p then 1 else 0

def normalized (n : ℕ) : Series (n+1) ℚ :=
  terminalSeries n * (denominator (n+1) (1:ℚ)).invOfUnit 1

set_option maxHeartbeats 500000 in
/-- Coefficient expansion of det[g]/D in time-zero waves, for any sufficient
finite cutoff. All summands are indexed by actual completed triangles. -/
theorem normalized_coeff {n : ℕ} (y : Fin (n+1) →₀ ℕ) (M : ℕ) (h : totalExponent y<M) :
    coeff ℚ y (normalized n) =
      ∑ T : Below n M, coeff ℚ y (wave (1:ℚ) (index T.val.1)) := by
  classical
  let D := (denominator (n+1) (1:ℚ)).invOfUnit 1
  have lower (j : Fin (n+1) →₀ ℕ) (hj : j ≤ y) :
      coeff ℚ j (terminalSeries n)=∑ T : Below n M, coeff ℚ j (numerator (1:ℚ) (index T.val.1)) := by
    have e := terminal_series_coeff j M ((sum_le_sum (fun i _ => hj i)).trans_lt h)
    rw [e]
    apply sum_congr rfl;intro t _
    rw [show numerator (1:ℚ) (index t.val.1)=wavePoly (fun i => (X i : Series (n+1) ℚ)) t.val.1 from at_one t.val.1]
    let f : MvPolynomial (Fin (n+1)) ℚ →+* Series (n+1) ℚ := MvPolynomial.coeToMvPowerSeries.ringHom
    have eq : f (wavePoly MvPolynomial.X t.val.1) = wavePoly (fun i => (X i : Series (n+1) ℚ)) t.val.1 := by
      have ee := wave_map (R:=MvPolynomial (Fin (n+1)) ℚ) (S:=Series (n+1) ℚ) f (MvPolynomial.X : Fin (n+1) → _) t.val.1
      refine ee.trans (congrArg (fun v => wavePoly v t.val.1) ?_)
      funext i
      exact MvPolynomial.coe_X i
    rw [←eq];rfl
  change coeff ℚ y (terminalSeries n*D) = ∑ T : Below n M, coeff ℚ y (numerator (1:ℚ) (index T.val.1)*D)
  rw [←map_sum,←sum_mul,coeff_mul,coeff_mul]
  apply sum_congr rfl;intro ij hij
  have e := mem_antidiagonal.mp hij
  rw [lower ij.1 (e ▸ le_add_right le_rfl),map_sum]

private def fibre {n M : ℕ} (p : Row (n+1)) (hp : lastValue p < M) :
    {T : Below n M // T.val.1=p} ≃ Completion (n+1) p.val where
  toFun u := u.property ▸ u.val.val.2
  invFun B := ⟨⟨⟨p,B⟩,hp⟩,rfl⟩
  left_inv := by rintro ⟨⟨⟨q,B⟩,h⟩,rfl⟩;rfl
  right_inv := by intro B;rfl

/-- Applying (4) to the whole ordered quotient selects exactly the triangles
with the specified top row. -/
theorem normalized_chamber {n : ℕ} (inv : Inversion (n+1)) (p : Row (n+1)) :
    coeff ℚ (index p) (normalized n) = (Nat.card (Completion (n+1) p.val) : ℚ) := by
  classical
  let M := totalExponent (index p) + lastValue p + 1
  have hp : lastValue p<M := by dsimp [M];omega
  rw [normalized_coeff _ M (by dsimp [M];omega)]
  have one (T : Below n M) :
      coeff ℚ (index p) (wave (1:ℚ) (index T.val.1))=if T.val.1=p then 1 else 0 := by
    rw [inv _ _ (index_strict _) (index_strict _)]
    congr 1
    apply propext;constructor
    · intro h;exact (index_injective _ (DFunLike.coe_injective h)).symm
    · rintro e;rw [e]
  simp only [one,sum_boole]
  have eq := Nat.card_congr (fibre p hp)
  rw [Nat.card_eq_fintype_card,Fintype.card_subtype] at eq
  exact_mod_cast eq

end
end GogMagog.GogTerminalChamber
