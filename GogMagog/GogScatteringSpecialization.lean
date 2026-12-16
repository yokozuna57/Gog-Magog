import GogMagog.FormalTerminalProjection
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Order.Interval.Set.Infinite

/-! The rate-specialization step in manuscript (4), in independent formal
variables of arbitrary rank. Every coefficient of the entire quotient is
a polynomial in the scattering parameter. -/
namespace GogMagog.GogScatteringSpecialization
open Finset Equiv MvPowerSeries
open private scattering from GogMagog.TerminalProjectionJets
noncomputable section
variable {R S : Type*} [CommRing R] [CommRing S]

/-- Ordered scattering product with the free rate parameter. -/
def scatter (c : R) : (n : ℕ) → (Fin n → R) → R
  | 0,_ => 1
  | n+1,z => (∏ i : Fin n,(1-z 0+c*z 0*z i.succ)) * scatter c n (fun i => z i.succ)

private theorem scatter_map (f : R →+* S) (c : R) {n : ℕ} (z : Fin n → R) :
    f (scatter c n z) = scatter (f c) n (f ∘ z) := by
  induction n with
  | zero => simp [scatter]
  | succ n ih => simp [scatter,ih,Function.comp_def]

theorem scatter_one {n : ℕ} (z : Fin n → R) : scatter 1 n z = scattering n z := by
  induction n with
  | zero => rfl
  | succ n ih => simp [scatter,scattering,Reflection.D,ih]

private theorem scatter_zero (c : R) (n : ℕ) : scatter c n (fun _ => 0) = 1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [scatter,ih]

abbrev Series (n : ℕ) (R : Type*) [CommRing R] := MvPowerSeries (Fin n) R

def denominator (n : ℕ) (c : R) : Series n R :=
  scatter (C _ _ c) n (fun i => X i)

/-- Numerator of the permutation sum in (4) with translated nonnegative input. -/
def numerator {n : ℕ} (c : R) (p : Fin n → ℕ) : Series n R :=
  ∑ σ : Perm (Fin n), ((↑(Perm.sign σ):ℤ):Series n R) *
    scatter (C _ _ c) n (fun i => X (σ i)) * ∏ i, (X (σ i))^(p i)

private theorem denominator_zero (n : ℕ) (c : R) : constantCoeff _ _ (denominator n c)=1 := by
  rw [denominator,scatter_map]
  simp [Function.comp_def,scatter_zero]

/-- Expansion at the simultaneous spectral origin. The denominator has
constant coefficient one over every coefficient ring, including R[T]. -/
def wave {n : ℕ} (c : R) (p : Fin n → ℕ) : Series n R :=
  numerator c p * (denominator n c).invOfUnit 1

theorem at_one {n : ℕ} (p : TerminalProjection.Row n) :
    numerator (1:R) (fun i => (p.val i).toNat) =
      TerminalProjection.wavePoly (fun i : Fin n => (X i : Series n R)) p := by
  simp [numerator,TerminalProjection.wavePoly,scatter_one,Function.comp_def]

end
end GogMagog.GogScatteringSpecialization
