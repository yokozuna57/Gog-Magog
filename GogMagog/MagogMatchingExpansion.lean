import GogMagog.MagogMatchingResidue
import GogMagog.SchurLastBorder

/-! Expansion into genuine disjoint one- and two-coordinate factors.
The order of the list of remaining labels is the original residue order. -/
namespace GogMagog.MagogMatchingResidue
open Finset ResidueShuffle Schur IOTZProof
noncomputable section
variable {K : Type*} [Field K] {m w h : ℕ}

private theorem cut (p : ℕ → Bool) (l : List ℕ) :
    ∃ (u v : List ℕ) (s : Shuffle u.length v.length l.length),
      u=l.filter p ∧ v=l.filter (fun i => !(p i)) ∧
      (∀ i,l.get (s.leftIndex i)=u.get i) ∧ (∀ i,l.get (s.rightIndex i)=v.get i) := by
  induction l with
  | nil => exact ⟨[],[],.nil,rfl,rfl,(fun i => i.elim0),(fun i => i.elim0)⟩
  | cons a l ih =>
    obtain ⟨u,v,s,hu,hv,lu,lv⟩:=ih
    cases e:p a
    · refine ⟨u,a::v,.right s,by simp [e,hu],by simp [e,hv],?_,?_⟩
      · exact lu
      · intro i;exact Fin.cases rfl (fun j => lv j) i
    · refine ⟨a::u,v,.left s,by simp [e,hu],by simp [e,hv],?_,?_⟩
      · intro i;exact Fin.cases rfl (fun j => lu j) i
      · exact lv

def matchingSpace (m w h : ℕ) (l : List ℕ) (z : ℕ → K) : AddSubgroup K :=
  AddSubgroup.closure {f | ∃ p : Matching m w h l.length, f=p.value (fun i => z (l.get i))}

private theorem join_mem {l u v : List ℕ} (s : Shuffle u.length v.length l.length)
    (lu : ∀ i,l.get (s.leftIndex i)=u.get i) (lv : ∀ i,l.get (s.rightIndex i)=v.get i)
    {z : ℕ → K} {f g : K} (hf : f∈matchingSpace m w h u z) (hg : g∈matchingSpace m w h v z) :
    f*g∈matchingSpace m w h l z := by
  induction hf using AddSubgroup.closure_induction with
  | mem f e =>
    obtain ⟨P,rfl⟩:=e
    induction hg using AddSubgroup.closure_induction with
    | mem g e =>
      obtain ⟨Q,rfl⟩:=e
      apply AddSubgroup.subset_closure
      refine ⟨.join s P Q,?_⟩
      simp only [Matching.value,Function.comp_apply,Function.comp_def,lu,lv]
    | one => simp only [mul_zero,zero_mul];exact AddSubgroup.zero_mem _
    | mul _ _ _ _ a b => rw [mul_add];exact add_mem a b
    | inv _ _ a => rw [mul_neg];exact neg_mem a
  | one => simp only [mul_zero,zero_mul];exact AddSubgroup.zero_mem _
  | mul _ _ _ _ a b => rw [add_mul];exact add_mem a b
  | inv _ _ a => rw [neg_mul];exact neg_mem a

private theorem sign_mem (s : AddSubgroup K) (u : Finset ℕ) (j : ℕ) {f : K} (hf : f∈s) :
    cofactorSign u j*f∈s := by
  unfold cofactorSign
  generalize u.erase j=t
  induction t using Finset.induction_on with
  | empty => simpa using hf
  | insert a t h ih =>
    rw [prod_insert h,mul_assoc];split_ifs <;> simp [ih,neg_mem_iff]

private def row {w : ℕ} (m h b : ℕ) (A : ℕ → ℕ) (I : ℕ → Fin (w+1)) (z : ℕ → K) (i : ℕ) :=
  MagogCollision.jet m w h b (A i) (I i) (z i)

private theorem pair_mem (b : ℕ) (hb : b≤h) (A : ℕ → ℕ) (I : ℕ → Fin (w+1)) (z : ℕ → K)
    (a j : ℕ) (ne : a≠j) (u : List ℕ) (hn : u.Nodup) (hs : u.toFinset={a,j}) :
    row m h b A I z a * kernel (z a) (z j) * row m h b A I z j ∈ matchingSpace m w h u z := by
  have length : u.length=2 := by rw [←List.toFinset_card_of_nodup hn,hs];simp [ne]
  obtain ⟨x,y,eq⟩:=List.length_eq_two.mp length
  subst u
  have ha : a=x ∨ a=y := by simpa using (show a∈[x,y].toFinset from hs ▸ mem_insert_self ..)
  have hj : j=x ∨ j=y := by simpa using (show j∈[x,y].toFinset from hs ▸ mem_insert_of_mem (mem_singleton_self j))
  rcases ha with rfl|rfl <;> rcases hj with rfl|rfl
  · exact (ne rfl).elim
  · exact AddSubgroup.subset_closure ⟨.pair (I a) (I j) b (A a) b (A j) hb hb,rfl⟩
  · apply (matchingSpace m w h [j,a] z).neg_mem_iff.mp
    apply AddSubgroup.subset_closure
    refine ⟨.pair (I j) (I a) b (A j) b (A a) hb hb,?_⟩
    change -(row m h b A I z a*kernel (z a) (z j)*row m h b A I z j) =
      row m h b A I z j*kernel (z j) (z a)*row m h b A I z a
    unfold kernel;rw [mul_comm (z j) (z a)];ring
  · exact (ne rfl).elim

private theorem single_mem (b : ℕ) (A : ℕ → ℕ) (I : ℕ → Fin (w+1)) (z : ℕ → K)
    (a : ℕ) (u : List ℕ) (hn : u.Nodup) (hs : u.toFinset={a}) :
    row m h b A I z a∈matchingSpace m w h u z := by
  have le : u.length=1 := by rw [←List.toFinset_card_of_nodup hn,hs,card_singleton]
  obtain ⟨x,eq⟩:=List.length_eq_one_iff.mp le
  subst u;have e:x=a := by simpa using hs
  subst x
  exact AddSubgroup.subset_closure ⟨.single (I a) b (A a),rfl⟩

private theorem partitionLabels (l : List ℕ) (hn : l.Nodup) (t : Finset ℕ) (ht : t⊆l.toFinset) :
    ∃ (u v : List ℕ) (s : Shuffle u.length v.length l.length),
      u.Nodup ∧ v.Nodup ∧ u.toFinset=t ∧ v.toFinset=l.toFinset\t ∧
      (∀ i,l.get (s.leftIndex i)=u.get i) ∧ (∀ i,l.get (s.rightIndex i)=v.get i) := by
  obtain ⟨u,v,s,hu,hv,lu,lv⟩:=cut (fun i => decide (i∈t)) l
  subst u;subst v
  refine ⟨_,_,s,hn.filter _,hn.filter _,?_,?_,lu,lv⟩
  · ext i;simp only [List.mem_toFinset,List.mem_filter,decide_eq_true_eq]
    exact ⟨And.right,fun h => ⟨List.mem_toFinset.mp (ht h),h⟩⟩
  · ext i;simp

private theorem even_space (b : ℕ) (hb : b≤h) (A : ℕ → ℕ) (I : ℕ → Fin (w+1)) (z : ℕ → K)
    (r : ℕ) (t : Finset ℕ) (size : t.card=2*r) (l : List ℕ) (hn : l.Nodup) (hl : l.toFinset=t) :
    (∏ i∈t,row m h b A I z i)*recursivePf (fun i j => kernel (z i) (z j)) r t ∈ matchingSpace m w h l z := by
  let J:=row m h b A I z
  let E:=fun i j => kernel (z i) (z j)
  induction r generalizing t l with
  | zero =>
    have ht:t=∅:=card_eq_zero.mp (by omega)
    have ll:l=[]:=by apply List.length_eq_zero_iff.mp;rw [←List.toFinset_card_of_nodup hn,hl,ht,card_empty]
    subst t;subst l
    exact AddSubgroup.subset_closure ⟨.empty,by simp [Matching.value,recursivePf]⟩
  | succ r ih =>
    have nt : t.Nonempty:=card_pos.mp (by omega)
    let a:=t.min' nt
    let u:=t.erase a
    have ha : a∈t := min'_mem _ _
    change (∏ i∈t,J i)*recursivePf E (r+1) t ∈_
    rw [recursivePf,dif_pos nt,mul_sum]
    apply AddSubgroup.sum_mem;intro j hj
    change j∈u at hj
    have ja:=mem_erase.mp hj
    have sub : ({a,j}:Finset ℕ)⊆l.toFinset := by rw [hl]; exact insert_subset ha (singleton_subset_iff.mpr ja.2)
    obtain ⟨p,q,s,hp,hq,ps,qs,lp,lq⟩:=partitionLabels l hn {a,j} sub
    have qt : q.toFinset=u.erase j := by
      rw [qs,hl];ext v; simp [u];tauto
    have size' : (u.erase j).card=2*r := by
      rw [card_erase_of_mem hj];dsimp [u];rw [card_erase_of_mem ha];omega
    have hpair:=pair_mem (m:=m) b hb A I z a j ja.1.symm p hp ps
    have hrest:=ih (u.erase j) size' q hq qt
    have he:=sign_mem (matchingSpace m w h l z) u j (join_mem s lp lq hpair hrest)
    have pp : (∏ i∈t,J i)=J a*(J j*∏ i∈u.erase j,J i) := by
      rw [←mul_prod_erase t J ha,←mul_prod_erase u J hj]
    rw [pp]
    convert he using 1
    dsimp only [E,J,u,a]
    ring

theorem odd_space (b : ℕ) (hb : b≤h) (A : ℕ → ℕ) (I : ℕ → Fin (w+1)) (z : ℕ → K)
    (r : ℕ) (t : Finset ℕ) (size : t.card=2*r+1) (l : List ℕ) (hn : l.Nodup) (hl : l.toFinset=t)
    (k : ℕ) (max : ∀ i∈t,i<k) :
    (∏ i∈t,row m h b A I z i)*
      recursivePf (lastEdge k (fun i j => kernel (z i) (z j)) (fun _ => 1)) (r+1) (insert k t) ∈
      matchingSpace m w h l z := by
  rw [last_column r t size k max,del,mul_sum]
  apply AddSubgroup.sum_mem;intro i hi
  have sub : ({i}:Finset ℕ)⊆l.toFinset := by simp [hl,hi]
  obtain ⟨p,q,s,hp,hq,ps,qs,lp,lq⟩:=partitionLabels l hn {i} sub
  have qt : q.toFinset=t.erase i := by rw [qs,hl];ext v;simp;tauto
  have size' : (t.erase i).card=2*r :=by rw [card_erase_of_mem hi];omega
  have hm:=single_mem (m:=m) (h:=h) b A I z i p hp ps
  have hr:=even_space (m:=m) b hb A I z r (t.erase i) size' q hq qt
  have he:=sign_mem (matchingSpace m w h l z) t i (join_mem s lp lq hm hr)
  rw [←mul_prod_erase _ (row m h b A I z) hi]
  convert he using 1
  ring

end
end GogMagog.MagogMatchingResidue
