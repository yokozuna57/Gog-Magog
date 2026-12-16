import GogMagog.GogRowTransfer

/-! The h-step transfer over genuine capped, fixed-width interlacing histories. -/
namespace GogMagog.GogHistories
open Finset RowBranching GogMarkedRows TerminalCompletion GogRowTransfer
noncomputable section
variable {K : Type*} [Field K]

/-- All full-width rows after a given start; the initial row is not repeated. -/
def History (k : ℕ) : ℕ → ℤ → Row → Type
  | 0,_,_ => PUnit
  | d+1,B,p => Σ q : NextRow k (cap k p (B+1)), History k d (B+1) q.val

instance historyFinite (k d : ℕ) (B : ℤ) (p : Row) : Finite (History k d B p) := by
  induction d generalizing B p with
  | zero => change Finite PUnit; infer_instance
  | succ d ih => letI := fun (q : NextRow k (cap k p (B+1))) => ih (B+1) q.val
                 dsimp only [History]; infer_instance
instance histFintype (k d : ℕ) (B : ℤ) (p : Row) : Fintype (History k d B p) := Fintype.ofFinite _

def last (k : ℕ) : (d : ℕ) → (B : ℤ) → (p : Row) → History k d B p → Row
  | 0,_,p,_ => p
  | d+1,B,_,s => last k d (B+1) s.1.val s.2

/-- Weights of the new rows only. The moving right wall rises at each step. -/
def pathWeight (P Q : K) (w : ℕ) : (d : ℕ) → (B : ℤ) → (p : Row) → History (w+1) d B p → K
  | 0,_,_,_ => 1
  | d+1,B,_,s => (leftMark P s.1.val * rightMark Q (s.1.val w) (B+1)) *
      pathWeight P Q w d (B+1) s.1.val s.2

/-- Finite history sum with an arbitrary terminal function. -/
def scan (P Q : K) (w d : ℕ) (B : ℤ) (p : Row) (f : Row → K) : K :=
  ∑ H : History (w+1) d B p, pathWeight P Q w d B p H * f (last (w+1) d B p H)

theorem scan_zero (P Q : K) (w : ℕ) (B : ℤ) (p : Row) (f : Row → K) : scan P Q w 0 B p f=f p := by
  unfold scan
  rw [show (histFintype (w+1) 0 B p : Fintype PUnit) = PUnit.fintype from Subsingleton.elim _ _]
  simp [pathWeight,last,History]

theorem scan_succ (P Q : K) (w d : ℕ) (B : ℤ) (p : Row) (f : Row → K) :
    scan P Q w (d+1) B p f =
      ∑ q : NextRow (w+1) (cap (w+1) p (B+1)), (leftMark P q.val * rightMark Q (q.val w) (B+1)) *
        scan P Q w d (B+1) q.val f := by
  unfold scan
  let T := NextRow (w+1) (cap (w+1) p (B+1))
  let β (q : T) := History (w+1) d (B+1) q.val
  let e : History (w+1) (d+1) B p ≃ Σ q : T, β q := Equiv.refl _
  let G := fun (s : Σ q : T, β q) => (leftMark P s.1.val * rightMark Q (s.1.val w) (B+1)) *
    (pathWeight P Q w d (B+1) s.1.val s.2*f (last (w+1) d (B+1) s.1.val s.2))
  calc
    _ = ∑ s, G s := Fintype.sum_equiv e _ _ (fun q => by
      rcases q with ⟨q,t⟩
      change (_*pathWeight P Q w d (B+1) q.val t)*f (last (w+1) d (B+1) q.val t) = _*(_*_)
      exact mul_assoc _ _ _)
    _ = _ := by rw [Fintype.sum_sigma];simp only [G,mul_sum];rfl

theorem scan_wave (P Q : K) (n d : ℕ) (z : Fin (n+2) → K) (hz : regular z)
    (mark : ∀ i b,1-P*(1-MagogDeterminant.branch (z i) b)≠0) (B : ℤ) (p : Row)
    (sp : RowStrict (n+2) p) (hp : 1≤p 0) (hb : p (n+1)≤B) :
    scan P Q (n+1) d B p (Phi P Q (B+d) z hz) = lambda z^d * Phi P Q B z hz p := by
  induction d generalizing B p with
  | zero => simp [scan_zero]
  | succ d ih =>
    rw [scan_succ]
    have e (q : NextRow (n+2) (cap (n+2) p (B+1))) :
        scan P Q (n+1) d (B+1) q.val (Phi P Q (B+↑(d+1)) z hz) =
          lambda z^d * Phi P Q (B+1) z hz q.val := by
      rw [show B+↑(d+1)=(B+1)+(d:ℤ) by push_cast;ring]
      apply ih _ _ q.property.1
      · have u := (q.property.2.1 0 (by omega)).1; simpa [cap] using hp.trans (by simpa [cap] using u)
      · have u := (q.property.2.1 (n+1) (by omega)).2; simpa [cap] using u
    simp_rw [e]
    simp_rw [show ∀ a b c : K,(a*b)*(lambda z^d*c)=lambda z^d*((a*b)*c) from fun a b c => by ring]
    rw [←mul_sum,transition P Q z hz mark p (B+1) sp hp (by omega)]
    simp [pow_succ,mul_assoc]

end
end GogMagog.GogHistories
