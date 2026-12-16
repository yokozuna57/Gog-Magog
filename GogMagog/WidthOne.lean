import Std

/-! A constructive width-one Gog–Magog symmetry.

In the walk encoding, `true` is an up step, `false` a down step. A row entry is
one plus the number of down steps before its corresponding up step. -/
namespace GogMagog.WidthOne

abbrev Word := List Bool

inductive Good : Nat → Word → Prop
  | nil : Good 0 []
  | up {h w} : Good (h+1) w → Good h (true :: w)
  | down {h w} : Good h w → Good (h+1) (false :: w)

def entries : Word → List Nat
  | [] => []
  | true :: w => 1 :: entries w
  | false :: w => (entries w).map Nat.succ

/-- Successive entries stay above the previous one and below an increasing cap. -/
def Valid (lo cap : Nat) : List Nat → Prop
  | [] => True
  | x :: xs => lo ≤ x ∧ x ≤ cap ∧ Valid x (cap+1) xs

theorem valid_shift (l : List Nat) (lo cap : Nat) :
    Valid (lo+1) (cap+1) (l.map Nat.succ) ↔ Valid lo cap l := by
  induction l generalizing lo cap with
  | nil => simp [Valid]
  | cons x xs ih => simp [Valid, ih]

theorem valid_weaken {lo hi cap : Nat} {l : List Nat} (h : lo ≤ hi)
    (v : Valid hi cap l) : Valid lo cap l := by
  cases l with
  | nil => trivial
  | cons a l => exact ⟨Nat.le_trans h v.1, v.2⟩

theorem valid_entries {h w} (v : Good h w) : Valid 1 (h+1) (entries w) := by
  induction v with
  | nil => trivial
  | up v ih => exact ⟨by omega, by omega, ih⟩
  | down v ih => exact valid_weaken (by decide : 1 ≤ 2) ((valid_shift _ _ _).mpr ih)

theorem good_empty (h : Nat) : Good h (List.replicate h false) := by
  induction h with
  | zero => exact .nil
  | succ h ih => simpa [List.replicate_succ] using Good.down ih

theorem entries_empty (h : Nat) : entries (List.replicate h false) = [] := by
  induction h with
  | zero => rfl
  | succ h ih => simp [List.replicate_succ, entries, ih]

theorem raise_pred {lo cap : Nat} {l : List Nat} (v : Valid (lo+1) (cap+1) l) :
    Valid lo cap (l.map Nat.pred) ∧ (l.map Nat.pred).map Nat.succ = l := by
  induction l generalizing lo cap with
  | nil => exact ⟨trivial, rfl⟩
  | cons a l ih =>
    obtain ⟨aa, bb, cc⟩ := v
    cases a with
    | zero => omega
    | succ a =>
      obtain ⟨dd, ee⟩ := ih cc
      exact ⟨⟨by simpa using aa, by simpa using bb, dd⟩, by simpa using ee⟩

/-- Encode a bounded weakly increasing row. After an up step the remaining
entries keep their values. A down step subtracts one from every remaining entry. -/
def encodeRow (h : Nat) (l : List Nat) : Word :=
  match l with
  | [] => List.replicate h false
  | a :: xs =>
    if a = 1 then true :: encodeRow (h+1) xs
    else match h with
    | 0 => []
    | j+1 => false :: encodeRow j ((a::xs).map Nat.pred)
termination_by h + 2*l.length
decreasing_by all_goals simp_all <;> omega

theorem row_roundtrip (h : Nat) (l : List Nat) (v : Valid 1 (h+1) l) :
    Good h (encodeRow h l) ∧ entries (encodeRow h l) = l := by
  cases l with
  | nil => simpa [encodeRow] using And.intro (good_empty h) (entries_empty h)
  | cons a as =>
    by_cases ha : a = 1
    · subst a
      obtain ⟨hw, ew⟩ := row_roundtrip (h+1) as v.2.2
      rw [encodeRow.eq_def]
      simp [entries, ew, hw.up]
    · have low : 1 ≤ a := v.1
      have high : a ≤ h+1 := v.2.1
      cases h with
      | zero => omega
      | succ h =>
        have stronger : Valid (1+1) ((h+1)+1) (a::as) :=
          ⟨by omega, v.2⟩
        obtain ⟨vd, ed⟩ := raise_pred stronger
        obtain ⟨hw, ew⟩ := row_roundtrip h _ vd
        simpa only [encodeRow, if_neg ha, entries, ew, ed, and_true] using Good.down hw
termination_by h + 2*l.length
decreasing_by all_goals simp_all <;> omega

private theorem no_equal (xs ys : List Nat) (cap : Nat) (v : Valid 1 cap ys) :
    1 :: xs ≠ ys.map Nat.succ := by
  cases ys with
  | nil => simp
  | cons b bs =>
    have hb : 1 ≤ b := v.1
    simp only [List.map_cons, ne_eq, List.cons.injEq]
    omega

theorem unique_rep {h w z} (a : Good h w) (b : Good h z)
    (e : entries w = entries z) : w = z := by
  induction a generalizing z with
  | nil =>
    cases b with
    | nil => rfl
    | up _ => simp [entries] at e
  | @up h w a ih =>
    cases b with
    | nil => simp [entries] at e
    | up bz =>
      have eq' := List.cons.inj e
      simp [ih bz eq'.2]
    | down bz => exact False.elim (no_equal _ _ _ (valid_entries bz) e)
  | @down h w a ih =>
    cases b with
    | up bz => exact False.elim (no_equal _ _ _ (valid_entries a) e.symm)
    | down bz =>
      have q := congrArg (List.map Nat.pred) e
      simp [entries, List.map_map, Function.comp_def] at q
      simp [ih bz q]

inductive Tree
  | leaf
  | node (left right : Tree)
  deriving DecidableEq, Repr

def treeWord : Tree → Word
  | .leaf => []
  | .node l r => [true] ++ treeWord l ++ [false] ++ treeWord r

def forestWord : List Tree → Word
  | [] => []
  | t :: ts => treeWord t ++ ts.flatMap (fun x => false :: treeWord x)

def decode : Word → List Tree
  | [] => [.leaf]
  | false :: w => .leaf :: decode w
  | true :: w =>
     match decode w with
     | a :: b :: ts => .node a b :: ts
     | _ => []

theorem decode_tree (t : Tree) (s : Word) (ts : List Tree)
    (h : decode s = .leaf :: ts) :
    decode (treeWord t ++ s) = t :: ts := by
  induction t generalizing s ts with
  | leaf => simpa [treeWord] using h
  | node a b ia ib =>
    have hb := ib s ts h
    have ha := ia (false :: (treeWord b ++ s)) (b :: ts) (by simp [decode, hb])
    simp [treeWord, List.append_assoc, decode, ha]

theorem decode_tail (ts : List Tree) :
    decode (ts.flatMap (fun x => false :: treeWord x)) = .leaf :: ts := by
  induction ts with
  | nil => rfl
  | cons a ts ih =>
    simp [decode, decode_tree a _ _ ih]

theorem decode_forest (t : Tree) (ts : List Tree) :
    decode (forestWord (t::ts)) = t::ts :=
  decode_tree t _ _ (decode_tail ts)

theorem encode_valid (t : Tree) (h : Nat) {s : Word} (v : Good h s) :
    Good h (treeWord t ++ s) := by
  induction t generalizing h s with
  | leaf => simpa [treeWord] using v
  | node a b ia ib =>
    simpa [treeWord, List.append_assoc] using Good.up (ia _ (Good.down (ib _ v)))

theorem tail_valid (ts : List Tree) :
    Good ts.length (ts.flatMap (fun x => false :: treeWord x)) := by
  induction ts with
  | nil => exact .nil
  | cons a ts ih => simpa using Good.down (encode_valid a _ ih)

theorem forest_valid (t : Tree) (ts : List Tree) :
    Good ts.length (forestWord (t::ts)) := encode_valid t _ (tail_valid ts)

theorem good_decode {h w} (v : Good h w) :
    (decode w).length = h+1 ∧ forestWord (decode w) = w := by
  induction v with
  | nil => exact ⟨rfl, rfl⟩
  | @up h w v ih =>
    obtain ⟨len, ww⟩ := ih
    cases e : decode w with
    | nil => simp [e] at len
    | cons t ts =>
      cases ts with
      | nil => simp [e] at len
      | cons q qs =>
        rw [e] at len ww
        simp [decode, e, treeWord, forestWord, List.append_assoc] at *
        exact ⟨len, ww⟩
  | @down h w v ih =>
    obtain ⟨len, ww⟩ := ih
    cases e : decode w with
    | nil => simp [e] at len
    | cons t ts =>
      rw [e] at len ww
      simp [decode, e, treeWord, forestWord, List.append_assoc] at *
      exact ⟨len, ww⟩

/-- The two statistics on the actual integer array. -/
def maxima (cap : Nat) : List Nat → Nat
  | [] => 0
  | a :: xs => (if a = cap then 1 else 0) + maxima (cap+1) xs

def firstRun : Word → Nat
  | true :: w => firstRun w + 1
  | _ => 0

def returns (h : Nat) : Word → Nat
  | [] => 0
  | true :: w => (if h = 0 then 1 else 0) + returns (h+1) w
  | false :: w => returns (h-1) w

theorem no_zero (w : Word) : 0 ∉ entries w := by
  induction w with
  | nil => simp [entries]
  | cons b w ih => cases b <;> simp [entries, ih]

theorem minima_word (w : Word) : (entries w).count 1 = firstRun w := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    cases b with
    | true => simp [entries, firstRun, ih]
    | false =>
      apply List.count_eq_zero.mpr
      simpa [entries] using no_zero w

theorem max_shift (l : List Nat) (c : Nat) :
    maxima (c+1) (l.map Nat.succ) = maxima c l := by
  induction l generalizing c with
  | nil => rfl
  | cons a as ih => simp [maxima, ih]

theorem maxima_word {h w} (v : Good h w) : maxima (h+1) (entries w) = returns h w := by
  induction v with
  | nil => rfl
  | up v ih => simp [entries, maxima, returns, ih]
  | down v ih => simp [entries, max_shift, returns, ih]

def lsp : Tree → Nat
  | .leaf => 0
  | .node l _ => lsp l + 1

def rsp : Tree → Nat
  | .leaf => 0
  | .node _ r => rsp r + 1

def nodes : Tree → Nat
  | .leaf => 0
  | .node l r => nodes l + nodes r + 1

theorem first_tree (t : Tree) (w : Word) (hw : firstRun w = 0) :
    firstRun (treeWord t ++ w) = lsp t := by
  induction t generalizing w with
  | leaf => simpa [treeWord, lsp] using hw
  | node a b ia ib =>
    simp [treeWord, lsp, List.append_assoc, firstRun]
    exact ia _ rfl

theorem return_tree (t : Tree) (h : Nat) (w : Word) :
    returns h (treeWord t ++ w) = (if h = 0 then rsp t else 0) + returns h w := by
  induction t generalizing h w with
  | leaf => simp [treeWord, rsp]
  | node a b ia ib =>
    simp [treeWord, rsp, List.append_assoc, returns, ia, ib]
    split <;> omega

theorem length_entries (w : Word) : (entries w).length = w.count true := by
  induction w with
  | nil => rfl
  | cons b w ih => cases b <;> simp [entries, ih]

theorem count_tree (t : Tree) : (treeWord t).count true = nodes t := by
  induction t with
  | leaf => rfl
  | node a b ia ib => simp [treeWord, nodes, List.count_append, ia, ib]

def mass : List Tree → Nat
  | [] => 0
  | t :: ts => nodes t + mass ts

def leftStat (ts : List Tree) := lsp (ts.head?.getD .leaf)
def rightStat (ts : List Tree) := rsp (ts.getLast?.getD .leaf)

theorem forest_min (t : Tree) (ts : List Tree) :
    firstRun (forestWord (t :: ts)) = leftStat (t::ts) := by
  apply first_tree
  cases ts <;> rfl

theorem forest_max (t : Tree) (ts : List Tree) :
    returns ts.length (forestWord (t :: ts)) = rightStat (t::ts) := by
  induction ts generalizing t with
  | nil => simpa [rightStat, forestWord, returns] using return_tree t 0 []
  | cons a ts ih =>
    have e := ih a
    simpa [forestWord, return_tree, returns, rightStat] using e

theorem forest_size (t : Tree) (ts : List Tree) :
    (forestWord (t :: ts)).count true = mass (t::ts) := by
  induction ts generalizing t with
  | nil => simp [forestWord, count_tree, mass]
  | cons a ts ih =>
    have e := ih a
    simp [forestWord, List.count_append, count_tree, mass] at e ⊢
    omega

def mirror : Tree → Tree
  | .leaf => .leaf
  | .node a b => .node (mirror b) (mirror a)

@[simp] theorem mirror_mirror (t : Tree) : mirror (mirror t) = t := by
  induction t <;> simp [mirror, *]

@[simp] theorem nodes_mirror (t : Tree) : nodes (mirror t) = nodes t := by
  induction t <;> simp [mirror, nodes, *] <;> omega

@[simp] theorem lsp_mirror (t : Tree) : lsp (mirror t) = rsp t := by
  induction t <;> simp [mirror, lsp, rsp, *]

def flip (ts : List Tree) := ts.reverse.map mirror

@[simp] theorem flip_flip (ts : List Tree) : flip (flip ts) = ts := by
  simp [flip, ← List.map_reverse, List.map_map, Function.comp_def]

theorem mass_append (xs ys : List Tree) : mass (xs ++ ys) = mass xs + mass ys := by
  induction xs <;> simp [mass, *, Nat.add_assoc]

@[simp] theorem flip_mass (ts : List Tree) : mass (flip ts) = mass ts := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    simp [flip, List.reverse_cons, mass_append, mass] at ih ⊢
    omega

@[simp] theorem flip_len (ts : List Tree) : (flip ts).length = ts.length := by
  simp [flip]

@[simp] theorem flip_left (ts : List Tree) : leftStat (flip ts) = rightStat ts := by
  simp [leftStat, rightStat, flip, List.head?_map]
  cases ts.getLast? <;> simp [mirror, lsp, rsp]

@[simp] theorem flip_right (ts : List Tree) : rightStat (flip ts) = leftStat ts := by
  rw [← flip_left, flip_flip]

def toForest (h : Nat) (xs : List Nat) := decode (encodeRow h xs)
def fromForest (ts : List Tree) := entries (forestWord ts)

theorem to_from (t : Tree) (ts : List Tree) :
    toForest ts.length (fromForest (t::ts)) = t::ts := by
  have h := forest_valid t ts
  obtain ⟨v,e⟩ := row_roundtrip _ _ (valid_entries h)
  exact (congrArg decode (unique_rep v h e)).trans (decode_forest _ _)

theorem from_to {h xs} (v : Valid 1 (h+1) xs) :
    (toForest h xs).length = h+1 ∧ fromForest (toForest h xs) = xs := by
  obtain ⟨hw, ew⟩ := row_roundtrip _ _ v
  obtain ⟨len, w⟩ := good_decode hw
  exact ⟨len, (congrArg entries w).trans ew⟩

theorem forest_stats (t : Tree) (ts : List Tree) :
    let xs := fromForest (t::ts)
    Valid 1 (ts.length+1) xs ∧ xs.length = mass (t::ts) ∧
    xs.count 1 = leftStat (t::ts) ∧ maxima (ts.length+1) xs = rightStat (t::ts) :=
  ⟨valid_entries (forest_valid t ts), (length_entries _).trans (forest_size t ts),
   (minima_word _).trans (forest_min t ts),
   (maxima_word (forest_valid t ts)).trans (forest_max t ts)⟩

/-- Explicit algorithm on usual rows with one-based entries. -/
def swap (m : Nat) (a : List Nat) : List Nat := fromForest (flip (toForest m a))

/-- In arbitrary height and arbitrary ceiling offset, the actual row involution
preserves length and exchanges entries equal to 1 with entries on their upper bound. -/
theorem swap_spec {m a} (va : Valid 1 (m+1) a) :
    Valid 1 (m+1) (swap m a) ∧
    (swap m a).length = a.length ∧
    (swap m a).count 1 = maxima (m+1) a ∧
    maxima (m+1) (swap m a) = a.count 1 ∧
    swap m (swap m a) = a := by
  obtain ⟨len,xs⟩ := from_to va
  cases ha : toForest m a with
  | nil => simp [ha] at len
  | cons t ts =>
    rw [ha] at len xs
    have mh : ts.length = m := by simpa using len
    have statsA := forest_stats t ts
    rw [mh, xs] at statsA
    have lenB : (flip (t::ts)).length = m+1 := by simpa using len
    cases hb : flip (t::ts) with
    | nil => simp [hb] at lenB
    | cons u us =>
      rw [hb] at lenB
      have nh : us.length = m := by simpa using lenB
      have newrow : swap m a = fromForest (u::us) := by simp [swap, ha, hb]
      have statsB := forest_stats u us
      rw [nh, ← newrow, ← hb, flip_mass, flip_left, flip_right] at statsB
      obtain ⟨_, na, la, ra⟩ := statsA
      obtain ⟨vb, nb, lb, rb⟩ := statsB
      refine ⟨vb, nb.trans na.symm, lb.trans ra.symm, rb.trans la.symm, ?_⟩
      have rt := to_from u us
      rw [nh, ← newrow] at rt
      change fromForest (flip (toForest m (swap m a))) = a
      rw [rt, ← hb, flip_flip, xs]

end GogMagog.WidthOne
