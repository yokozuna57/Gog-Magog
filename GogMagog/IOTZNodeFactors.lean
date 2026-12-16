import GogMagog.IOTZDeleteLabel

/-! Scalar cancellation in each singular marked Pfaffian value. -/
namespace GogMagog.IOTZProof
open Finset Schur Reflection EvenDeterminants
noncomputable section
variable {K : Type*} [Field K]

theorem marked_node_reduction [CharZero K] (r : ℕ) (z : ℕ → K) (i : Fin (2*(r+1)))
    (nz : 1-z i≠0)
    (diff : ∀ j<2*(r+1), ∀ l<2*(r+1),j≠l → z j≠z l)
    (cr : ∀ j<2*(r+1), ∀ l<2*(r+1), j≠l → ConcreteKernels.C (z j) (z l)≠0) :
    let n := 2*r+1
    let p := (1-z i)⁻¹
    let s := skipLabel i.val
    (numeratorPolynomial (r+1) (fun j => z j)).eval p =
      ConcreteKernels.initialFactor (fun j : Fin n => z (s j)) 0 *
        ∏ j ∈ range n,(1+(z i/(1-z i)^2)*v (z i)*v (z (s j))) := by
  intro n p s
  let k := n+1
  let t := range k
  let u := t.erase i.val
  let a := z i.val
  let g := fun j => 1+(a/(1-a)^2)*v a*v (z j)
  let C := fun j l => ConcreteKernels.C (z j) (z l)
  let d := fun j l => z l-z j
  let P := recursivePf (lastEdge k (fun j l => d j l/C j l) (fun _ => 1)) (r+1) (insert k u)
  let D := ∏ j ∈ u,(z j-a)
  let V := pairsProduct u d
  let W := pairsProduct u C
  let Sg : K := cofactorSign t i.val
  have it : i.val∈t := mem_range.mpr i.isLt
  have zeroD : D≠0 := prod_ne_zero_iff.mpr (fun j hj => sub_ne_zero.mpr
    (diff j (mem_range.mp (mem_of_mem_erase hj)) i i.isLt (mem_erase.mp hj).1))
  have zeroV : V≠0 := prod_ne_zero_iff.mpr (fun j hj => prod_ne_zero_iff.mpr (fun l hl => by
    by_cases lt : j<l
    · exact (show directed d j l=d j l from if_pos lt) ▸ sub_ne_zero.mpr
        (diff _ (mem_range.mp (mem_of_mem_erase hl)) _ (mem_range.mp (mem_of_mem_erase hj)) lt.ne.symm)
    · simp [directed,lt]))
  have small := deleted_initial r z i
  change ConcreteKernels.initialFactor (fun j : Fin n => z (s j)) 0 = W/V*P at small
  have mapped : (range n).map s.toEmbedding=u := skip_range (Nat.le_of_lt_succ i.isLt)
  have prodG : (∏ j ∈ range n, g (s j)) = ∏ j ∈ u,g j := by rw [←mapped,prod_map];rfl
  have cc : pairsProduct t C=(∏ j ∈ u,C i.val j)*W := by
    rw [pairs_delete t C i it]
    congr 1; apply prod_congr rfl; intro j hj
    have neq := (mem_erase.mp hj).1
    by_cases lt : i.val<j
    · simp [directed,lt, Nat.not_lt.mpr lt.le]
    · have jl : j < i.val := by omega
      simp [directed,lt,jl,C,ConcreteKernels.C,E,S];ring
  have vd := vand_delete z t i.val it
  change Sg*pairsProduct t d=D*V at vd
  have zd : pairsProduct t d≠0 := vand_nonzero k z diff
  have fac : factor (fun j : Fin k => z j) = pairsProduct t C /pairsProduct t d := by
    change _=pairProd k C/pairProd k d
    rw [pair_fin,pair_fin];rfl
  let b := fun j => Reflection.D a (z j)/Reflection.S a (z j)
  let w := fun j => 1-p*(1-z j)
  have br : tailProduct (fun j : Fin k => z j) i=∏ j ∈ u,b j := by
    have he : (univ.erase i).map Fin.valEmbedding = u := by
      rw [map_erase,Fin.map_valEmbedding_univ]; ext j; simp [u,t,k,n]; omega
    rw [←he,prod_map];rfl
  have hi := numerator_at_node r (fun j : Fin k => z j) i nz
  dsimp only at hi
  let x := extend (fun j : Fin k => z j)
  have extl (j : ℕ) (hj : j<k) : x j=z j := dif_pos hj
  have pf : recursivePf (lastEdge k (fun j l => (x l-x j)/ConcreteKernels.C (x j) (x l)) (fun _ => 1))
      (r+1) (insert k u) = P := by
    apply rec_congr; intro j hj l hl jl
    by_cases lk : l=k
    · simp [lastEdge,lk]
    · have lh : l<k := mem_range.mp (mem_of_mem_erase ((mem_insert.mp hl).resolve_left lk))
      have jh : j<k := jl.trans lh
      simp [lastEdge,lk,extl j jh,extl l lh,d,C]
  have old : (∏ j ∈ u, (1-p*(1-x j)))= ∏ j ∈ u,w j := by
    apply prod_congr rfl; intro j hj; rw [extl _ (mem_range.mp (mem_of_mem_erase hj))]
  change (numeratorPolynomial (r+1) (fun j => z j)).eval p =
    factor (fun j : Fin k => z j) * (Sg*tailProduct (fun j : Fin k => z j) i*(∏ j ∈ u, (1-p*(1-x j)))*
      recursivePf (lastEdge k (fun j l => (x l-x j)/ConcreteKernels.C (x j) (x l)) (fun _ => 1))
        (r+1) (insert k u)) at hi
  rw [pf,old,br,fac,cc] at hi
  have adj (j) (hj : j∈u) : C i.val j*b j*w j=(z j-a)*g j := by
    have ns : Reflection.S a (z j) ≠ 0 := right_ne_zero_of_mul
      (cr _ i.isLt _ (mem_range.mp (mem_of_mem_erase hj)) (mem_erase.mp hj).1.symm)
    have na : 1-a≠0 := nz
    change (Reflection.E a (z j)*Reflection.S a (z j))*(Reflection.D a (z j)/Reflection.S a (z j))*
      (1-(1-a)⁻¹*(1-z j))=(z j-a)*(1+a/(1-a)^2*v a*v (z j))
    field_simp [ns,na]
    unfold E S Reflection.D v bar; ring
  have all := prod_congr rfl adj
  simp only [prod_mul_distrib] at all
  change (∏ j ∈ u,C i.val j)*(∏ j ∈ u,b j)*(∏ j ∈ u,w j) = D * ∏ j ∈ u,g j at all
  rw [small,hi]
  change _ = W/V*P*(∏ j ∈ range n,g (s j))
  rw [prodG]
  field_simp [zd,zeroV]
  calc
    _ = W*P*(Sg*V)*((∏ j ∈ u,C i.val j)*(∏ j ∈ u,b j)*(∏ j ∈ u,w j)) := by ring
    _ = _ := by
      rw [all]
      have ss : Sg*Sg=1 := by
        dsimp [Sg,cofactorSign]; rw [←prod_mul_distrib]
        apply prod_eq_one; intro j _;split_ifs <;> simp
      have ex : Sg*(D*V)=pairsProduct t d := by rw [←vd,←mul_assoc,ss,one_mul]
      linear_combination W*P*(∏ j ∈ u,g j)*ex
end
end GogMagog.IOTZProof
