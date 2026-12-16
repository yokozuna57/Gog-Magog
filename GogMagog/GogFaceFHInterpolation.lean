import GogMagog.LittlewoodRecurrence

/-! Scalar interpolation identities in the Fischer–Höngesberg deletion proof. -/
namespace GogMagog.GogFaceFHInterpolation
open Finset
noncomputable section
variable {K : Type*} [Field K] {I : Type*} [DecidableEq I]

/-- The column weights in Lemma 4.1 of Fischer–Höngesberg. -/
def coeff (t : Finset I) (x : I → K) (j : I) :=
  (1+x j)/x j * ∏ i ∈ t.erase j, (1-x j*x i)/(x j-x i)

/-- First interpolation identity of Fischer–Höngesberg, Lemma 4.1(i).
The set is arbitrary and the field has arbitrary characteristic. -/
theorem column_sum (t : Finset I) (x : I → K) (hd : Set.InjOn x t)
    (h0 : ∀ i ∈ t, x i≠0) (h1 : ∀ i ∈ t, 1-x i≠0) :
    ∑ j ∈ t, coeff t x j + (-1:K)^t.card * (∏ i ∈ t, x i)⁻¹ = 1 := by
  let z := fun i => -x i
  let T := ∏ i ∈ t, z i
  have nz : T≠0 := prod_ne_zero_iff.mpr (fun i hi => neg_ne_zero.mpr (h0 i hi))
  have hi : Set.InjOn z t := fun i hi j hj e => hd hi hj (neg_inj.mp e)
  have it := LittlewoodRecurrence.interpolation t z hi (fun i hi => by simpa [z,sub_eq_add_neg] using h1 i hi)
  have fc (j : I) (hj : j∈t) :
      (1-z j)*(∏ i ∈ t.erase j, z i*(1-z i*z j)/(z i-z j)) = -T*coeff t x j := by
    have scales (i : I) :
        z i*(1-z i*z j)/(z i-z j) = z i*((1-x j*x i)/(x j-x i)) := by
      dsimp [z]
      rw [show -x i- -x j=x j-x i by ring,show -x i* -x j=x j*x i by ring,mul_div_assoc]
    have all : T=z j*∏ i ∈ t.erase j,z i := (mul_prod_erase t z hj).symm
    rw [all,coeff]
    simp_rw [scales,prod_mul_distrib]
    simp only [z,sub_neg_eq_add,neg_mul,neg_neg]
    generalize (∏ i ∈ t.erase j,-x i)=A
    generalize (∏ i ∈ t.erase j,(1-x j*x i)/(x j-x i))=B
    field_simp [h0 j hj]
    ring
  rw [sum_congr rfl fc,←mul_sum] at it
  have norm : T⁻¹=(-1:K)^t.card*(∏ i ∈ t,x i)⁻¹ := by
    dsimp [T,z]
    simp_rw [←neg_one_mul (x _),prod_mul_distrib]
    simp [←inv_pow,mul_comm]
  rw [←norm]
  apply (mul_right_inj' nz).mp
  rw [mul_add,mul_inv_cancel₀ nz,mul_one]
  change 1 - T = -T * _ at it
  linear_combination it

/-- The barycentric column sum after insertion of an auxiliary node r.
This is the same interpolation formula with its newly inserted summand
separated from the old summands. -/
private theorem insert_column [DecidableEq K] (s : Finset K) (r : K) (nr : r∉s)
    (h0 : ∀ u∈s,u≠0) (h1 : ∀ u∈s,1-u≠0) (r0 : r≠0) (r1 : 1-r≠0) :
    (∑ u∈s, coeff s id u * ((1-u*r)/(u-r))) +
      ((1+r)/r * ∏ u∈s, (1-r*u)/(r-u)) -
      (-1:K)^s.card * (∏ u∈s,u)⁻¹/r = 1 := by
  have idinj : Set.InjOn id (↑(insert r s) : Set K) := fun _ _ _ _ h => h
  have h := column_sum (insert r s) id idinj (fun i hi => by rcases mem_insert.mp hi with rfl|hi; exact r0; exact h0 _ hi)
    (fun i hi => by rcases mem_insert.mp hi with rfl|hi; exact r1; exact h1 _ hi)
  have ins (u : K) (hu : u∈s) : coeff (insert r s) id u = coeff s id u*((1-u*r)/(u-r)) := by
    rw [coeff,coeff,erase_insert_of_ne (ne_of_mem_of_not_mem hu nr).symm,prod_insert (fun h => nr (mem_of_mem_erase h))]
    dsimp only [id];ring
  have root : coeff (insert r s) id r=(1+r)/r*∏ u∈s, (1-r*u)/(r-u) := by
    simp [coeff,nr]
  rw [sum_insert nr,root,sum_congr rfl ins,card_insert_of_not_mem nr,prod_insert nr] at h
  dsimp only [id] at h
  rw [pow_succ,mul_inv_rev] at h
  rw [div_eq_mul_inv ((-1:K)^_ * _)]
  linear_combination h

/-- The contraction appearing in the second column operation, with the distinguished
node a already deleted. No Pfaffian identity is assumed. -/
theorem column_resolvent [DecidableEq K] (s : Finset K) (a : K)
    (h0 : ∀ u∈s,u≠0) (h1 : ∀ u∈s,1-u≠0)
    (a0 : a≠0) (a1 : 1-a≠0) (ac : 1-2*a≠0)
    (hs : ∀ u∈s,a+u-a*u≠0) :
    (∑ u∈s, coeff s id u/(a+u-a*u)) =
      1 - (-1:K)^s.card * (∏ u∈s,u)⁻¹/a +
        (-1:K)^s.card * (1-a)/a * ∏ u∈s, (1-a+a*u)/(a+u-a*u) := by
  let r := -a/(1-a)
  have r0 : r≠0 := div_ne_zero (neg_ne_zero.mpr a0) a1
  have r1 : 1-r≠0 := by
    rw [show 1-r=(1-a)⁻¹ by dsimp [r];field_simp]
    exact inv_ne_zero a1
  have ns (u : K) (hu : u∈s) : u-r ≠ 0 := by
    apply sub_ne_zero.mpr
    intro e
    apply hs u hu
    rw [e]
    dsimp [r]
    field_simp
    ring
  have nr : r∉s := fun h => ns r h (sub_self _)
  have aux := insert_column s r nr h0 h1 r0 r1
  have old := column_sum s id (fun _ _ _ _ h => h) h0 h1
  let c := (-1:K)^s.card
  let p := (∏ u∈s,u)⁻¹
  let F := ∏ u∈s,(1-a+a*u)/(a+u-a*u)
  let Z := ∑ u∈s, coeff s id u/(a+u-a*u)
  have entry (u : K) (hu : u∈s) :
      coeff s id u*((1-u*r)/(u-r)) =
        a/(1-a)*coeff s id u + (1-2*a)/(1-a)*(coeff s id u/(a+u-a*u)) := by
    generalize coeff s id u=W
    have den : u-r=(a+u-a*u)/(1-a) := by dsimp [r];field_simp;ring
    rw [den]
    dsimp [r]
    field_simp [hs u hu,a1]
    ring
  have ratio (u : K) (hu : u∈s) :
      (1-r*u)/(r-u) = (-1)*((1-a+a*u)/(a+u-a*u)) := by
    have den : r-u= -(a+u-a*u)/(1-a) := by dsimp [r];field_simp;ring
    have uneg : -(a+u-a*u)/(1-a)≠0 := div_ne_zero (neg_ne_zero.mpr (hs u hu)) a1
    apply (div_eq_iff (show r-u≠0 by rw [den];exact uneg)).mpr
    rw [den]
    dsimp [r]
    field_simp [a1,hs u hu]
    ring
  rw [sum_congr rfl entry,sum_add_distrib,←mul_sum,←mul_sum,prod_congr rfl ratio,prod_mul_distrib,
    prod_const] at aux
  change _ + c*p=1 at old
  rw [show (∑ u∈s,coeff s id u)=1-c*p by linear_combination old] at aux
  change a/(1-a)*(1-c*p) + (1-2*a)/(1-a)*Z + (1+r)/r*(c*F) - c*p/r=1 at aux
  change Z = 1-c*p/a+c*(1-a)/a*F
  dsimp only [r] at aux
  clear_value c p F Z
  field_simp [a1,a0] at aux
  have main : a*Z = a-c*p+c*(1-a)*F := by
    apply mul_left_cancel₀ (mul_ne_zero a0 ac)
    linear_combination -aux
  field_simp [a0]
  linear_combination main

/-- Full second column identity at the scattering parameter w=−1, on a
generic set of spectral nodes. This is Lemma 4.1(ii) in the Pfaffian induction. -/
theorem kernel_column [DecidableEq K] (t : Finset K) (a : K) (ha : a∈t)
    (h0 : ∀ u∈t,u≠0) (h1 : ∀ u∈t,1-u≠0) (ac : 1-2*a≠0)
    (hs : ∀ u∈t.erase a,a+u-a*u≠0) (he : ∀ u∈t.erase a,1-a*u≠0) :
    (-1:K)^t.card * (∑ u∈t, (u-a)/((a+u-a*u)*(1-a*u)) * coeff t id u) +
      (1-a)/a * ∏ u∈t.erase a, (1-a+a*u)/(a+u-a*u) =
      (-1:K)^t.card + (∏ u∈t,u)⁻¹ := by
  let s := t.erase a
  have absent : a∉s := not_mem_erase _ _
  have extend : insert a s=t := insert_erase ha
  have reduced := column_resolvent s a (fun u hu => h0 u (mem_of_mem_erase hu))
    (fun u hu => h1 u (mem_of_mem_erase hu)) (h0 a ha) (h1 a ha) ac hs
  have rowEq (u : K) (hu : u∈s) :
      (u-a)/((a+u-a*u)*(1-a*u)) * coeff t id u = coeff s id u/(a+u-a*u) := by
    have un : u≠a := (mem_erase.mp hu).1
    have dif := sub_ne_zero.mpr un
    have eq : coeff t id u=coeff s id u*((1-a*u)/(u-a)) := by
      conv_lhs => rw [←extend]
      rw [coeff,coeff,erase_insert_of_ne un.symm,prod_insert (fun h => absent (mem_of_mem_erase h))]
      simp only [id_eq,mul_comm u a]
      ring
    rw [eq]
    generalize coeff s id u=v
    field_simp [he u hu,hs u hu,dif]
    ring
  have summ : (∑ u∈t,(u-a)/((a+u-a*u)*(1-a*u))*coeff t id u) =
      ∑ u∈s,coeff s id u/(a+u-a*u) := by
    rw [←add_sum_erase t _ ha]
    simp only [sub_self,zero_div,zero_mul,zero_add]
    exact sum_congr rfl rowEq
  rw [summ,reduced]
  have pc : t.card = s.card+1 := (card_erase_add_one ha).symm
  rw [pc,pow_succ,←mul_prod_erase t (fun u => u) ha]
  let c:=(-1:K)^s.card
  have cc : c*c=1 := by dsimp [c];rw [←mul_pow];simp
  change c*(-1)*(1-c*(∏ u∈s,u)⁻¹/a +
    c*(1-a)/a*(∏ u∈s,(1-a+a*u)/(a+u-a*u))) +
    (1-a)/a*(∏ u∈s,(1-a+a*u)/(a+u-a*u)) =
      c*(-1)+(a*(∏ u∈s,u))⁻¹
  rw [mul_inv_rev]
  generalize (∏ u∈s,u)⁻¹=p
  generalize (∏ u∈s,(1-a+a*u)/(a+u-a*u))=F
  clear_value c
  linear_combination (p/a - (1-a)/a*F)*cc

end
end GogMagog.GogFaceFHInterpolation
