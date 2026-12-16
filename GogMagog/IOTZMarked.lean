import GogMagog.IOTZNodeFactors

/-! Complete even marked (A3) via the cleared Pfaffian polynomial, the
odd determinant cofactor, and the k+1 regular or confluent values. -/
namespace GogMagog.IOTZProof
open Finset Schur Reflection EvenDeterminants
noncomputable section
variable {K : Type*} [Field K]

theorem A3_marked_even [CharZero K] (r : ℕ) (hr : 0<r) (z : ℕ → K) (p : K)
    (nz : ∀ i<2*r, v (z i)≠0) (xz : ∀ i<2*r,spectral (z i)≠0)
    (dv : ∀ i<2*r, ∀ j<2*r, i≠j → v (z i)≠v (z j))
    (cr : ∀ i<2*r, ∀ j<2*r, i≠j → ConcreteKernels.C (z i) (z j)≠0)
    (dj : ∀ i<2*r, ∀ j<2*r, i≠j → J (v (z i))≠J (v (z j)))
    (hm : ∀ i : Fin (2*r),1-p*(1-z i)≠0) (hp : ∀ i : Fin (2*r),1-p*z i≠0) :
    let y := fun i => v (z i)
    initialNumerator (fun i : Fin (2*r) => z i) p =
      (-1:K)^(r*(r-1)/2)*(∏ i ∈ range (2*r),y i)^(2*r-2) / vand (2*r) y * H r (p*(p-1)) y := by
  cases r with
  | zero => omega
  | succ r =>
    intro y
    apply marked_A3_of_nodes (r+1) hr z nz dv cr dj _ p hm hp
    intro i
    let n := 2*r+1
    let k := 2*(r+1)
    let a := z i.val
    let t := a/(1-a)^2
    let s := skipLabel i.val
    let zs := fun j => z (s j)
    let ys := fun j => y (s j)
    let π : Equiv.Perm (Fin k) := moveLabel (n:=n) i
    let Y := permuteNodes π y
    have ha : a≠0 := left_ne_zero_of_mul (nz _ i.isLt)
    have hu : 1-a≠0 := right_ne_zero_of_mul (nz _ i.isLt)
    have par : (1-a)⁻¹*((1-a)⁻¹-1)=t := by
      change (1-a)⁻¹*((1-a)⁻¹-1)=a/(1-a)^2
      field_simp [hu]
      ring_nf
      simp
    have inrng (j : ℕ) (hj : j<n) : s j<k := by
      change (if j < i.val then j else j+1)<2*(r+1)
      dsimp [n] at hj; split_ifs <;> omega
    have odd := A3_zero_odd r zs (fun j hj => nz _ (inrng j hj)) (fun j hj => xz _ (inrng j hj))
      (fun j hj l hl ne => dv _ (inrng j hj) _ (inrng l hl) (s.injective.ne ne))
      (fun j hj l hl ne => cr _ (inrng j hj) _ (inrng l hl) (s.injective.ne ne))
      (fun j hj l hl ne => dj _ (inrng j hj) _ (inrng l hl) (s.injective.ne ne))
    let O := oddUnmarked r (fun q => ys (oddIndex r q).val)
    let F := (-1:K)^(r*(r-1)/2)*(∏ j ∈ range n,ys j)^(2*r) /
        ((∏ j ∈ range n,ys j)*vand n ys) * O
    change ConcreteKernels.initialFactor (fun j : Fin n => zs j) 0=F at odd
    have ev := marked_node_reduction r z i hu (fun j hj l hl ne h => dv j hj l hl ne (congrArg v h)) cr
    let G := ∏ j ∈ range n, (1+t*v a*ys j)
    change (numeratorPolynomial (r+1) (fun j => z j)).eval (1-a)⁻¹ =
      ConcreteKernels.initialFactor (fun j : Fin n => zs j) 0 * G at ev
    rw [odd] at ev
    have ac (j : ℕ) (hj : j<k) : Y j=y (π ⟨j,hj⟩) := dif_pos hj
    have h0 : Y 0=v a := by rw [ac _ (by dsimp [k]; omega)]; exact congrArg y (congrArg Fin.val (move_first i))
    have z' : ∀ j<k,Y j≠0 := by intro j hj; rw [ac _ hj]; exact nz _ (π _).isLt
    have d' : ∀ j<k, ∀ l<k, j≠l → Y j≠Y l := by
      intro j hj l hl ne; rw [ac _ hj,ac _ hl]; apply dv _ (π _).isLt _ (π _).isLt
      exact fun h => ne (congrArg Fin.val (π.injective (Fin.ext h)))
    have tail (j : ℕ) (hj : j<n) : Y (j+1)=ys j := by
      change permuteNodes π y (j+1) = _
      rw [show permuteNodes π y (j+1) = y (π (Fin.succ (⟨j,hj⟩ : Fin n))) from dif_pos (by dsimp [k,n] at *; omega)]
      exact congrArg y (move_other i (⟨j,hj⟩ : Fin n))
    have h := normalized_H_at_node r Y a ha hu h0 z' d'
    dsimp only at h
    have pp := normalized_permute (r+1) π y t
    change (∏ j ∈ range k,Y j)^(k-2) / vand k Y * H (r+1) t Y = _ at pp
    have sz : k=n+1 := by dsimp [k,n];omega
    have ex : k-2=2*r := by dsimp [k];omega
    let sg := (-1:K)^((r+1)*r/2)
    have sh : (∏ j ∈ range n,Y (j+1))=∏ j ∈ range n,ys j := prod_congr rfl (fun j hj => tail j (mem_range.mp hj))
    have sv : vand n (fun j => Y (j+1))=vand n ys := by
      unfold vand pairProd
      refine pairs_congr _ ?_; intro j hj l hl _; dsimp only; rw [tail j (mem_range.mp hj),tail l (mem_range.mp hl)]
    have so : (fun q : OddCol r => Y ((oddIndex r q).val+1)) = fun q => ys (oddIndex r q).val := by
      funext q; exact tail _ (oddIndex r q).isLt
    have g : (∏ j ∈ range n,(1+t*v a*Y (j+1)))=G := by
      apply prod_congr rfl; intro j hj; rw [tail j (mem_range.mp hj)]
    change sg*(∏ j ∈ range (n+1),Y j)^(2*r)/vand (n+1) Y*H (r+1) t Y = _ at h
    rw [sh,sv,so] at h
    change _ = F*(∏ j ∈ range n,(1+t*v a*Y (j+1))) at h
    rw [g,←sz,←ex] at h
    change (numeratorPolynomial (r+1) (fun j => z j)).eval (1-a)⁻¹ =
      (-1:K)^((r+1)*(r+1-1)/2)*(∏ j ∈ range k,y j)^(k-2)/vand k y *
        H (r+1) ((1-a)⁻¹*((1-a)⁻¹-1)) y
    rw [ev,←h,par,Nat.add_sub_cancel]
    change sg*_/_*_ = sg*_/_*_
    linear_combination sg*pp
end
end GogMagog.IOTZProof
