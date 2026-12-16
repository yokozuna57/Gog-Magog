import GogMagog.TW10Prefix
import GogMagog.GogTerminal10Partial

/-! Cancellation of all the interactions between the last spectral label
and the fixed prefix in the *original* normalized scattering block. -/
namespace GogMagog.TW10Block
open Finset Equiv GogScatteringSpecialization GogTerminalPartial PowerSeries
open private scatter_map from GogMagog.GogScatteringSpecialization
noncomputable section
variable {R : Type*} [CommRing R]

theorem scatter_snoc {a : ℕ} (c : R) (u : Fin a → R) (x : R) :
    scatter c (a+1) (Fin.snoc u x) = scatter c a u * ∏ i, d c (u i) x := by
  simp only [scatter_box]
  rw [Fin.prod_univ_castSucc]
  have hlt (i : Fin a) : i.castSucc < Fin.last a := Fin.castSucc_lt_last i
  have hn (i : Fin (a+1)) : ¬ Fin.last a < i := not_lt_of_ge (Fin.le_last i)
  simp only [Fin.prod_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last,hn,ite_false,ite_true,hlt,
    Fin.castSucc_lt_castSucc_iff,prod_mul_distrib,prod_const_one,mul_one]

theorem term_snoc {a : ℕ} (c : R) (u : Fin a → R) (x : R) (p : Fin a → ℕ) (j : ℕ) :
    term c (Fin.snoc u x) (Fin.snoc p j) =
      term c u p * (∏ i, d c (u i) x) * x^j := by
  simp only [term,scatter_snoc,Fin.prod_univ_castSucc,Fin.snoc_castSucc,Fin.snoc_last]
  ring

theorem term_map {S : Type*} [CommRing S] (φ : R →+* S) {a : ℕ} (c : R)
    (u : Fin a → R) (p : Fin a → ℕ) :
    φ (term c u p)=term (φ c) (φ ∘ u) p := by
  simp [term,scatter_map,Function.comp_def]

theorem alt_map {S : Type*} [CommRing S] (φ : R →+* S) {a : ℕ} (c : R)
    (u : Fin a → R) (p : Fin a → ℕ) :
    φ (alt c u p)=alt (φ c) (φ ∘ u) p := by
  simp [alt,term_map,Function.comp_assoc]

local notation "Cₛ" => PowerSeries.C R
local notation "Xₛ" => (PowerSeries.X : PowerSeries R)

private theorem d_lower (z : R) : d 1 (Cₛ z) Xₛ = lower 1 z := by
  simp [d,lower];ring

private theorem d_upper {b : ℕ} (z : Fin b → R) :
    (∏ i, d 1 Xₛ (Cₛ (z i))) = ((upper 1 z : Polynomial R) : PowerSeries R) := by
  rw [upper,show ((↑):Polynomial R → PowerSeries R) = Polynomial.coeToPowerSeries.ringHom from rfl, map_prod]
  simp only [Polynomial.coeToPowerSeries.ringHom_apply,Polynomial.coe_sub,Polynomial.coe_one,
    Polynomial.coe_mul,Polynomial.coe_C,Polynomial.coe_X]
  apply prod_congr rfl;intro i _
  simp [d];ring

private theorem d_map (s t : R) : d 1 (Cₛ s) (Cₛ t)=Cₛ (d 1 s t) := by simp [d]

/-- Before normalization, all the dependence on the eliminated variable is
in its spectral power and the correctly oriented two-body scattering factors. -/
theorem prefix_X {a b : ℕ} (u : Fin a → R) (v : Fin b → R) (p : Fin a → ℕ)
    (q : Fin b → ℕ) (s : ℕ) :
    fixedPrefix 1 (Fin.snoc (Cₛ ∘ u) Xₛ) (Cₛ ∘ v) (Fin.snoc p s) q =
        Cₛ (term 1 u p * (∏ i, ∏ j, d 1 (u i) (v j)) * alt 1 v q)
        * Xₛ^s * (∏ i, lower 1 (u i)) * ((upper 1 v : Polynomial R) : PowerSeries R) := by
  rw [fixedPrefix_eq,term_snoc,Fin.prod_univ_castSucc]
  simp only [Function.comp_apply,Fin.snoc_castSucc,Fin.snoc_last]
  rw [d_upper]
  simp only [d_map,d_lower,map_mul,map_prod,term_map,alt_map,map_one]
  ring

/-- Cancellation in the original prefixed block divided by the full ordered
scattering denominator. The coordinates other than the eliminated one may
be in any order, as specified by the permutation e. -/
theorem normalized_prefix {a b n : ℕ} (u : Fin a → R) (v : Fin b → R)
    (z : Fin n → R) (e : Fin (a+b) ≃ Fin n) (he : Fin.append u v=z ∘ e)
    (p : Fin a → ℕ) (q : Fin b → ℕ) (s : ℕ)
    (w : Fin b → R) (hw : ∀ i,(1-v i)*w i=1)
    (U : R) (hU : scatter 1 n z * U=1)
    (V : PowerSeries R) (hV : scatter 1 (n+1) (Fin.snoc (Cₛ ∘ z) Xₛ) * V=1) :
    fixedPrefix 1 (Fin.snoc (Cₛ ∘ u) Xₛ) (Cₛ ∘ v) (Fin.snoc p s) q * V =
      Cₛ (term 1 u p * (∏ i, ∏ j, d 1 (u i) (v j)) * U) * Xₛ^s *
      Cₛ (alt 1 v q) * ((upper 1 v : Polynomial R) : PowerSeries R) *
      ∏ i, reciprocal 1 (v i) (w i) := by
  have reorder : (∏ i, lower 1 (z i)) =
      (∏ i, lower 1 (u i))*(∏ j, lower 1 (v j)) := by
    rw [←Equiv.prod_comp e (fun i => lower 1 (z i))]
    change (∏ i, lower 1 ((z ∘ e) i))=_
    rw [←he,Fin.prod_univ_add]
    simp only [Fin.append_left,Fin.append_right]
  have scatterC : scatter 1 n (Cₛ ∘ z) = Cₛ (scatter 1 n z) := by
    rw [scatter_map,map_one]
  rw [scatter_snoc,scatterC] at hV
  simp only [Function.comp_apply,d_lower,reorder] at hV
  let A := term 1 u p * (∏ i, ∏ j, d 1 (u i) (v j))
  let H := alt 1 v q
  let L := ∏ i, lower 1 (u i)
  let M := ∏ j, lower 1 (v j)
  let N := ∏ j, reciprocal 1 (v j) (w j)
  let T := ((upper 1 v : Polynomial R) : PowerSeries R)
  let D := Cₛ (scatter 1 n z)
  have inv : D*Cₛ U = 1 := by simp only [D,←map_mul,hU,map_one]
  have mn : M*N=1 := by dsimp [M,N]; rw [←prod_mul_distrib];simp [reciprocal_spec,hw]
  change D*(L*M)*V=1 at hV
  rw [prefix_X]
  change Cₛ (A*H)*Xₛ^s*L*T*V=Cₛ (A*U)*Xₛ^s*Cₛ H*T*N
  simp only [map_mul]
  calc
    _ = Cₛ A * Xₛ^s * Cₛ H * T * L*V*(D*Cₛ U)*(M*N) := by rw [inv,mn];ring
    _ = Cₛ A*Cₛ U *Xₛ^s*Cₛ H*T*N*(D*(L*M)*V) := by ring
    _ = _ := by rw [hV,mul_one]

end
end GogMagog.TW10Block
