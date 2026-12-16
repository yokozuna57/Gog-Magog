import GogMagog.StripLGV
import GogMagog.LayerInverse

namespace GogMagog.StripHistories
open StripLGV LayerInverse
open scoped BigOperators

variable {R : Type*} [CommRing R] {k : Nat}

/-- Product encoding of finitely many simultaneous north/east direction bits. -/
def Hist (k : Nat) : Nat → Type
  | 0 => Unit
  | n+1 => (Fin k → Bool) × Hist k n

noncomputable instance (k n : Nat) : Fintype (Hist k n) :=
  match n with
  | 0 => inferInstanceAs (Fintype Unit)
  | n+1 => @instFintypeProd _ _ inferInstance (instFintypeHist k n)

def loc (a : Fin k → Nat) : (n : Nat) → Hist k n → Nat → Fin k → Nat
  | 0, _, _ => a
  | n+1, p, d => match d with
    | 0 => a
    | q+1 => loc (next a p.1) n p.2 q

def move : (n : Nat) → Hist k n → Nat → Fin k → Bool
  | 0, _, _ => fun _ => false
  | n+1, p, d => match d with
    | 0 => p.1
    | q+1 => move n p.2 q

@[simp] theorem loc_zero (a : Fin k → Nat) (n : Nat) (p : Hist k n) : loc a n p 0=a := by
  cases n <;> rfl

theorem loc_step (a : Fin k → Nat) (n : Nat) (p : Hist k n) (d : Nat) (hd : d<n) :
    loc a n p (d+1)=next (loc a n p d) (move n p d) := by
  induction n generalizing a d with
  | zero => omega
  | succ n ih =>
    cases d with
    | zero => simp [loc,move]
    | succ d => exact ih _ _ _ (by omega)

def write (X : Nat → Fin k → Nat) (d : Nat) : (n : Nat) → Hist k n
  | 0 => ()
  | n+1 => (fun j => decide (X d j < X (d+1) j), write X (d+1) n)

theorem write_read (a : Fin k → Nat) (n : Nat) (p : Hist k n) :
    write (loc a n p) 0 n=p := by
  let ext (p q : Hist k n) (e : ∀ d, d<n → move n p d=move n q d) : p=q := by
    induction n with
    | zero => exact @Subsingleton.elim Unit _ p q
    | succ n ih =>
      apply Prod.ext (e 0 (by omega))
      apply ih p.2
      intro d hd
      exact e (d+1) (by omega)
  have bit (X : Nat → Fin k → Nat) (t n d : Nat) (hd : d<n) :
      move n (write X t n) d = fun j => decide (X (t+d) j < X (t+d+1) j) := by
    induction n generalizing t d with
    | zero => omega
    | succ n ih =>
      cases d with
      | zero => rfl
      | succ d => simpa [move,write,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using ih (t+1) d (by omega)
  apply ext
  intro d hd
  funext j
  rw [bit _ _ _ _ hd]
  simp only [Nat.zero_add,loc_step _ _ _ _ hd,next]
  cases e : move n p d j <;> simp [e]

theorem read_write {X : Fin k → Nat → Nat} (T : Nat)
    (st : ∀ j d, d<T → X j d ≤ X j (d+1) ∧ X j (d+1) ≤ X j d+1) :
    ∀ d, d≤T → loc (fun j => X j 0) T (write (fun d j => X j d) 0 T) d =
      fun j => X j d := by
  have aux (t n : Nat) (hn : t+n≤T) (d : Nat) (hd : d≤n) :
      loc (fun j => X j t) n (write (fun q j => X j q) t n) d = fun j => X j (t+d) := by
    induction n generalizing t d with
    | zero => have e : d=0 := by omega
              simp [loc,e]
    | succ n ih =>
      cases d with
      | zero => simp
      | succ d =>
        have e : next (fun j => X j t) (fun j => decide (X j t<X j (t+1))) =
            fun j => X j (t+1) := by
          funext j
          have s := st j t (by omega)
          unfold next
          by_cases h : X j t<X j (t+1) <;> simp [h] <;> omega
        simp only [write,loc,e]
        simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using ih (t+1) (by omega) d (by omega)
  intro d hd
  simpa using aux 0 T (by omega) d hd

noncomputable def evalHist (W : EdgeWeight R) (t : Nat) (a b : Fin k → Nat) :
    (n : Nat) → Hist k n → R
  | 0, _ => if a=b then 1 else 0
  | n+1, p => by
    classical
    exact if StrictMono (next a p.1) then
      (∏ i, W t (a i) (p.1 i)) * evalHist W (t+1) (next a p.1) b n p.2 else 0

theorem many_sum (W : EdgeWeight R) (t n : Nat) (a b : Fin k → Nat) :
    many W t n a b = ∑ p : Hist k n, evalHist W t a b n p := by
  classical
  induction n generalizing t a with
  | zero => change _ = ∑ _p : Unit, _; simp [many,evalHist]
  | succ n ih =>
    change _ = ∑ p : (Fin k→Bool) × Hist k n, _
    rw [Fintype.sum_prod_type,many]
    apply Finset.sum_congr rfl
    intro v _
    by_cases h : StrictMono (next a v)
    · simp only [evalHist,if_pos h,ih,Finset.mul_sum]
    · simp [evalHist,h]

/-- A nonzero summand has the prescribed endpoint, strictly ordered intermediate
positions, and no zero-weight edge. This implication needs no domain assumption. -/
theorem support (W : EdgeWeight R) (t n : Nat) (a b : Fin k → Nat) (A : StrictMono a)
    (p : Hist k n) (value : evalHist W t a b n p ≠ 0) :
    loc a n p n=b ∧ (∀ d, d≤n → StrictMono (loc a n p d)) ∧
      ∀ d, d<n → ∀ j, W (t+d) (loc a n p d j) (move n p d j) ≠ 0 := by
  classical
  induction n generalizing t a with
  | zero =>
    have e : a=b := by by_contra bad; simp [evalHist,bad] at value
    exact ⟨e, fun _ _ => A, fun d hd => by omega⟩
  | succ n ih =>
    let y := next a p.1
    have sy : StrictMono y := by by_contra bad; simp [evalHist,show ¬StrictMono (next a p.1) from bad] at value
    change (if StrictMono y then (∏ i, W t (a i) (p.1 i)) *
      evalHist W (t+1) y b n p.2 else 0) ≠0 at value
    rw [if_pos sy] at value
    have tail : evalHist W (t+1) y b n p.2 ≠ 0 := fun e => value (by rw [e,mul_zero])
    obtain ⟨ends,ord,edge⟩ := ih (t+1) y sy p.2 tail
    refine ⟨ends,?_,?_⟩
    · intro d hd
      cases d with
      | zero => simpa using A
      | succ d => exact ord _ (by omega)
    · intro d hd j
      cases d with
      | zero =>
        intro z
        have e : W t (a j) (p.1 j)=0 := z
        exact value (by rw [Finset.prod_eq_zero (Finset.mem_univ j) e,zero_mul])
      | succ d => simpa [loc, move, Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using edge d (by omega) j

/-- Reading a history as a time-indexed x-coordinate function. -/
def X {k n : Nat} (p : Hist k n) (j : Fin k) (d : Nat) := loc (fun j => j.val) n p d j

theorem strip_support {m w h n : Nat} (P Q : R) (b : Fin (w+1) → Nat)
    (out : ∀ j, w+h+1 ≤ b j) (p : Hist (w+1) n)
    (value : evalHist (stripWeight m (w+1) (w+h+1) P Q) (w+1)
      Fin.val b n p ≠ 0) : Itinerary m w h n (X p) ∧ (fun j => X p j n)=b := by
  have ⟨ends,ord,nonzero⟩ := support _ _ _ _ _ Fin.val_strictMono p value
  refine ⟨?_,ends⟩
  constructor
  · intro j; simp [X]
  · intro j d hd
    simp only [X,loc_step _ _ _ _ hd,next]
    have := Bool.toNat_le (move n p d j)
    omega
  · intro j; simpa [X,ends] using out j
  · intro j d hd ex
    have valid := nonzero d hd j
    change w+h+1 ≤ loc _ n p d j at ex
    simp only [stripWeight,if_pos ex] at valid
    simp only [X,loc_step _ _ _ _ hd,next]
    cases e : move n p d j <;> simp [e] at valid ⊢
  · intro j d hd inside east
    change loc _ n p d j < w+h+1 at inside
    simp only [X,loc_step _ _ _ _ hd,next] at east
    have bit : move n p d j=true := by cases e : move n p d j <;> simp [e] at east ⊢
    let x := loc (fun j : Fin (w+1) => j.val) n p d j
    have val := nonzero d hd j
    change stripWeight m (w+1) (w+h+1) P Q (w+1+d) x (move n p d j) ≠ 0 at val
    change ((w+1+d:Nat):Int)-x ≤ (x:Int)+m+w+1
    change x < _ at inside
    simp only [stripWeight,if_neg (Nat.not_le.mpr inside),bit] at val
    split at val
    · exact (val rfl).elim
    · rename_i leg; push_neg at leg; omega
  · exact ord

theorem eval_product (W : EdgeWeight R) (t n : Nat) (a b : Fin k → Nat)
    (p : Hist k n) (endp : loc a n p n=b) (order : ∀ d, d≤n → StrictMono (loc a n p d)) :
    evalHist W t a b n p = ∏ d : Fin n, ∏ j, W (t+d.val) (loc a n p d.val j) (move n p d.val j) := by
  classical
  induction n generalizing t a with
  | zero => change a=b at endp; simp [evalHist,endp]
  | succ n ih =>
    have step : StrictMono (next a p.1) := by simpa only [loc,loc_zero] using order 1 (by omega)
    have ord (d : Nat) (h : d≤n) : StrictMono (loc (next a p.1) n p.2 d) := order (d+1) (by omega)
    rw [Fin.prod_univ_succ]
    simp only [evalHist,if_pos step,ih _ _ _ endp ord,Fin.val_zero,Nat.add_zero,
      Fin.val_succ,loc,move]
    congr 1
    apply Finset.prod_congr rfl
    intro i _
    rw [show t+(i.val+1)=t+1+i.val by omega]

theorem move_bit (a : Fin k → Nat) (n : Nat) (p : Hist k n) (d : Nat) (hd : d<n) (j : Fin k) :
    move n p d j = decide (loc a n p d j < loc a n p (d+1) j) := by
  rw [loc_step _ _ _ _ hd]
  simp only [next]
  exact (show ∀ (v : Bool) (x : Nat), v=decide (x<x+v.toNat) from fun v x => by cases v <;> simp) _ _

end GogMagog.StripHistories
