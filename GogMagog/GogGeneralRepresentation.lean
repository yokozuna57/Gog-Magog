import GogMagog.GogSpectralPropagation
import GogMagog.MagogSpectralCT
import GogMagog.OddMarkedCoordinates

/-! Rank-uniform reduction of the actual marked Gog moment (R1) to (3)
and the terminal-row identity at the one final wall. The terminal identity
has no auxiliary powers of either mark. -/
namespace GogMagog.GogGeneralRepresentation
open Finset ConcreteWeight ConcreteKernels TowerReduction RationalTowerResidue
open GogMarkedRows GogRowTransfer GogPhysicalTransfer GogPhysicalSplit
open GogSpectralPropagation GogPhysicalEnumeration GogHistories
open ConcreteAlternation MagogDeterminant Projection ParameterCoefficient
open private initial_eq from GogMagog.GogPhysicalTransfer
open private pairs from GogMagog.ConcreteKernels
open private expand_variable from GogMagog.ParameterCoefficient
noncomputable section

/-- The function inside the reflection alternation in manuscript (3). -/
def initialTerm {k : ℕ} {F : Type*} [Field F] (x : Fin k → F) (p q : F) (e : ℤ) : F :=
  (∏ i, x i^e*(1-q*x i)) * pairs x ConcreteKernels.C *
    Schur.recursivePf (initialEdge x p) ((k+1)/2) (range (2*((k+1)/2)))

theorem initialTerm_factor {F : Type*} [Field F] {k : ℕ} (x : Fin k → F) (p q : F) (e : ℤ)
    (nd : delta x ≠ 0) (np : ∀ i, 1-p*x i ≠ 0) :
    initialTerm x p q e = initialFactor x p * seed x p q e := by
  have reg : (∏ i,(1-p*x i)) ≠ 0 := prod_ne_zero_iff.mpr fun i _ => np i
  have one : (∏ j,oneBody p q e (x j)) = (∏ j,(1-p*x j))*(∏ j,x j^e*(1-q*x j)) := by
    rw [←prod_mul_distrib]
    exact prod_congr rfl fun i _ => by unfold oneBody; ring
  rw [initialTerm,initialFactor,seed,one]
  field_simp [nd,reg]
  ring

private theorem initialTerm_eq (k : ℕ) (e : ℤ) :
    initialTerm (z k) (P k) (Q k) e = initialFactor (z k) (P k) * seed (z k) (P k) (Q k) e :=
  initialTerm_factor _ _ _ _ (prod_ne_zero_iff.mpr fun i _ => prod_ne_zero_iff.mpr fun j hj =>
    sub_ne_zero.mpr fun eq => (IOTZProof.two_nodes i j (mem_Ioi.mp hj).ne).1 (congrArg Reflection.v eq.symm))
    MarkedRegularity.P_denominator

/-- Exact arbitrary-rank conversion of the manuscript Pfaffian alternation into
the initial factor and alternating determinant in the concrete rational kernel. -/
theorem initial_alternant (k : ℕ) (hk : 0<k) (e : ℤ) :
    alternant (maskAction k) (initialTerm (z k) (P k) (Q k) e) =
      initialFactor (z k) (P k) * altDet (z k) (oneBody (P k) (Q k) e) := by
  rw [initialTerm_eq,←seed_alternant,alternant,alternant,mul_sum]
  apply sum_congr rfl
  intro ε _
  rw [map_mul,IOTZProof.mask_initialFactor_all k hk ε]
  cases oddMask ε <;> simp [signed]

/-- Spectral volume in the terminal projection (7), after converting
residues to constant terms. -/
def volume {k : ℕ} {F : Type*} [Field F] (x : Fin k → F) (q : F) : F :=
  (Matrix.of fun (i j : Fin k) => OrbitRows.g (x i) j.val).det /
    ((∏ i,(1-x i)*(1-q*x i)) *
     pairs x (fun u v => Reflection.E u v * Reflection.D u v * Reflection.D v u))

private theorem volume_identity (m n h : ℕ) :
    let k := n+2
    let x := z k
    let p := P k
    let q := Q k
    weight m (n+1) h * kernel .gog k =
      MarkedRegularity.embed k (∏ i,(variableAt ℚ k i)⁻¹) *
      (volume x q * (GogRowTransfer.lambda x^h *
      (initialFactor x p * altDet x (oneBody p q (2-wall m (n+1)))))) := by
  intro k x p q
  let u := fun i => ConcreteWeight.v (x i)
  let r := fun i => 1-q*x i
  let s := fun i => 1-q*(1-x i)
  let c := fun i => 1-x i
  have un (i) : u i≠0 := mul_ne_zero (actual_regular _ i false) (actual_regular _ i true)
  have sn (i) : s i≠0 := by
    have e:=MarkedRegularity.Q_denominator (k:=k) i false
    change 1-q+q*x i≠0 at e
    convert e using 1; dsimp [s]; ring
  have bound (i) : boundary q (ConcreteWeight.v (x i)) = r i*s i := by
    dsimp [boundary,ConcreteWeight.v,r,s]; ring
  have E : 2-((m+(n+1)+1:ℕ):ℤ)=2-wall m (n+1) := by simp [wall]
  have D : (k:ℤ)-2=(n:ℤ) := by dsimp [k];omega
  have lift : MarkedRegularity.embed k (∏ i,(variableAt ℚ k i)⁻¹) = (∏ i,x i)⁻¹ := by
    simp only [MarkedRegularity.embed,RingHom.comp_apply,map_prod,map_inv₀,prod_inv_distrib]
    rfl
  have up : (∏ i,u i) = (∏ i,x i)*(∏ i,c i) := prod_mul_distrib
  have uns : (∏ i,u i)≠0 := prod_ne_zero_iff.mpr fun i _ => un i
  have sns : (∏ i,s i)≠0 := prod_ne_zero_iff.mpr fun i _ => sn i
  let A := altDet x (oneBody p q (2-wall m (n+1)))
  let I := initialFactor x p
  let G := (Matrix.of fun (i j : Fin k) => OrbitRows.g (x i) j.val).det
  let d := pairs x (fun a b => Reflection.E a b * Reflection.D a b * Reflection.D b a)
  change common x p q (2-((m+(n+1)+1:ℕ):ℤ)) (n+1+h) * (I*gogKernel x q) = _
  rw [common,gogKernel,E,D,lift,volume]
  simp only [bound,MagogDeterminant.lambda,GogRowTransfer.lambda,zpow_natCast,prod_mul_distrib,
    prod_inv_distrib,Finset.prod_pow]
  rw [←up]
  change (∏ i,u i)⁻¹^(n+1+h)*A/((∏ i,r i)*(∏ i,s i)) *
      (I*(G/d*((∏ i,u i)^n*(∏ i,s i)))) =
    (∏ i,x i)⁻¹*(G/(((∏ i,c i)*(∏ i,r i))*d)*((∏ i,u i)⁻¹^h*(I*A)))
  have cancel : ((∏ i,u i)⁻¹)^n*(∏ i,u i)^n=1 := by rw [←mul_pow,inv_mul_cancel₀ uns,one_pow]
  have cs : (∏ i,s i)⁻¹*(∏ i,s i)=1 := inv_mul_cancel₀ sns
  have invu : (∏ i,u i)⁻¹=(∏ i,x i)⁻¹*(∏ i,c i)⁻¹ := by rw [up,mul_inv_rev,mul_comm]
  simp only [pow_add,pow_one,div_eq_mul_inv,mul_inv_rev]
  calc
    _ = (((∏ i,u i)⁻¹)^n*(∏ i,u i)^n)*((∏ i,s i)⁻¹*(∏ i,s i))*
      ((∏ i,u i)⁻¹*((∏ i,u i)⁻¹)^h*A*(∏ i,r i)⁻¹*I*G*d⁻¹) := by ring
    _ = _ := by rw [cancel,cs]; nth_rw 1 [invu]; ring

private def coeff (k : ℕ) (a b : ℤ) : Marked k →+ Spectral k :=
  (atCoeff 1 b).comp (atCoeff 1 a)

private theorem at_one_X_mul {F : Type*} [Field F] (a : ℤ) (f : RatFunc F) :
    atCoeff 1 a (RatFunc.X*f) = atCoeff 1 a f + atCoeff 1 (a-1) f := by
  change ((RationalResidueDerivative.expand 1) (_*_)).coeff a = _ + _
  rw [map_mul,expand_variable,add_mul,HahnSeries.coeff_add,HahnSeries.coeff_single_zero_mul,one_mul,add_comm]
  congr 1
  have e := HahnSeries.coeff_single_mul_add (r:=(1:F)) (x:=RationalResidueDerivative.expand 1 f) (a:=a-1) (b:=1)
  simpa only [sub_add_cancel,one_mul] using e

private theorem coeff_P_mul (k : ℕ) (a b : ℤ) (f : Marked k) :
    coeff k a b (P k*f) = coeff k a b f + coeff k (a-1) b f := by
  simp only [coeff,AddMonoidHom.comp_apply,P,at_one_X_mul,map_add]

private theorem coeff_Q_mul (k : ℕ) (a b : ℤ) (f : Marked k) :
    coeff k a b (Q k*f) = coeff k a b f + coeff k a (b-1) f := by
  simp only [coeff,AddMonoidHom.comp_apply,Q,MagogFloorJet.atCoeff_C_mul,at_one_X_mul]

/-- Equality of the unshifted jets survives an arbitrary history of left
and right boundary visits. This uses the specified P-then-Q coefficient order,
including coefficients in the principal part. -/
private theorem shifts {k : ℕ} (f : Marked k) (g : Marked 0) (c : ℚ)
    (base : ∀ a b : ℤ, Andreief.ct ℚ k (coeff k a b f) = c*(show ℚ from coeff 0 a b g))
    (s t : ℕ) (a b : ℤ) :
    Andreief.ct ℚ k (coeff k a b ((P k)^s*(Q k)^t*f)) =
      c*(show ℚ from coeff 0 a b ((P 0)^s*(Q 0)^t*g)) := by
  induction s generalizing a b with
  | zero =>
    simp only [pow_zero,one_mul]
    induction t generalizing a b with
    | zero => simpa using base a b
    | succ t ih =>
      simp only [pow_succ',mul_assoc,coeff_Q_mul,map_add,mul_add,ih]
  | succ s ih =>
    simp only [pow_succ',mul_assoc,coeff_P_mul,map_add,mul_add]
    simpa only [mul_assoc] using congrArg₂ (· + ·) (ih a b) (ih (a-1) b)

private def project (k a b s t : ℕ) (f : Marked k) : ℚ :=
  Andreief.ct ℚ k (extract k a b ((P k)^s*(Q k)^t*volume (z k) (Q k)*f))
private def physical (w a b s t : ℕ) (f : Marked 0) : ℚ :=
  residueScale w*(show ℚ from extract 0 a b ((P 0)^s*(Q 0)^t*f))

private theorem project_sum (k a b s t : ℕ) {ι : Type*} [Fintype ι] (f : ι → Marked k) :
    project k a b s t (∑ i,f i)=∑ i,project k a b s t (f i) := by
  simp only [project,mul_sum,map_sum]
private theorem physical_sum (w a b s t : ℕ) {ι : Type*} [Fintype ι] (f : ι → Marked 0) :
    physical w a b s t (∑ i,f i)=∑ i,physical w a b s t (f i) := by
  simp only [physical,mul_sum,map_sum]

private theorem next_project (w a b s t : ℕ) (B : ℤ) (p : GogMarkedRows.Row) (f : Marked (w+1)) :
    project (w+1) a b s t (initialWeight (P _) (Q _) w B p*f) =
      project (w+1) a b (s+if p 0=1 then 1 else 0) (t+if p w=B then 1 else 0) f := by
  unfold project
  rw [initial_eq,pow_add,pow_add]
  congr 2
  ring
private theorem next_physical (w a b s t : ℕ) (B : ℤ) (p : GogMarkedRows.Row) (f : Marked 0) :
    physical w a b s t (initialWeight (P 0) (Q 0) w B p*f) =
      physical w a b (s+if p 0=1 then 1 else 0) (t+if p w=B then 1 else 0) f := by
  unfold physical
  rw [initial_eq,pow_add,pow_add]
  congr 2
  ring

/-- Unshifted terminal identity required in precisely one final row. -/
def TerminalAt (n : ℕ) (L : ℤ) (p : GogMarkedRows.Row) : Prop :=
  ∀ a b : ℤ, Andreief.ct ℚ (n+2) (coeff (n+2) a b
    (volume (z (n+2)) (Q (n+2)) * Phi (P _) (Q _) L (z _) (actual_regular _) p)) =
  residueScale (n+1)*(show ℚ from coeff 0 a b (terminal (P 0) (n+1) p))

private theorem scan_eq (n a b d : ℕ) (B : ℤ) (p : GogMarkedRows.Row) (gp : Good (n+1) B p)
    (row_ok : ∀ r, Good (n+1) (B+d) r → TerminalAt n (B+d) r) (s t : ℕ) :
    project (n+2) a b s t (scan (P _) (Q _) (n+1) d B p (Phi (P _) (Q _) (B+d) (z _) (actual_regular _))) =
      physical (n+1) a b s t (scan (P 0) (Q 0) (n+1) d B p (terminal (P 0) (n+1))) := by
  induction d generalizing B p s t with
  | zero =>
    simp only [scan_zero,Nat.cast_zero,add_zero] at row_ok ⊢
    have eq := shifts _ _ _ (row_ok p gp) s t (a:ℤ) (b:ℤ)
    simpa only [project,physical,mul_assoc,extract,coeff] using eq
  | succ d ih =>
    rw [scan_succ,scan_succ,project_sum,physical_sum]
    apply sum_congr rfl
    intro r _
    change project (n+2) a b s t (initialWeight (P _) (Q _) (n+1) (B+1) r.val * _) =
      physical (n+1) a b s t (initialWeight (P 0) (Q 0) (n+1) (B+1) r.val * _)
    rw [next_project,next_physical]
    rw [show B+((d+1:ℕ):ℤ)=B+1+(d:ℤ) by omega] at *
    exact ih (B+1) r.val (next_good (n+1) B p gp r) row_ok _ _

/-- Equation (7) for the genuine finite physical initial wave follows from the
one unshifted terminal-row identity, at arbitrary height, marks and width. -/
theorem projected_initial (m n h a b : ℕ)
    (row_ok : ∀ r, Good (n+1) (wall m (n+1)+h) r → TerminalAt n (wall m (n+1)+h) r) :
    let k := n+2
    let B := wall m (n+1)
    Andreief.ct ℚ k (extract k a b (volume (z k) (Q k) *
      (GogRowTransfer.lambda (z k)^h * initialWave (P _) (Q _) n B (z k) (actual_regular _)))) =
      residueScale (n+1)*(markedCoeff .gog m (n+1) h a b : ℚ) := by
  intro k B
  have main : project k a b 0 0
      (GogRowTransfer.lambda (z k)^h * initialWave (P _) (Q _) n B (z k) (actual_regular _)) =
      physical (n+1) a b 0 0 (MagogFiniteCT.eval (P 0) (Q 0) (series .gog m (n+1) h)) := by
    rw [actual_propagation n h B,polynomial_scan,project_sum,physical_sum]
    apply sum_congr rfl
    intro p _
    rw [next_project,next_physical]
    exact scan_eq n a b h B p.val p.property row_ok _ _
  simpa only [project,physical,pow_zero,mul_one,one_mul,PhysicalMoments.extract_eval,markedCoeff] using main

/-- Remaining finite first-row assertion, in the literal form of (3). -/
def InitialAt (m n : ℕ) : Prop :=
  let k:=n+2
  let B:=wall m (n+1)
  initialWave (P k) (Q k) n B (z k) (actual_regular k) =
    alternant (maskAction k) (initialTerm (z k) (P k) (Q k) (2-B))

/-- General R1 with all finite-height propagation, residue normalization, and
both parameter multiplications eliminated from its hypotheses. -/
theorem r1_of_initial_terminal (m n h a b : ℕ) (hinit : InitialAt m n)
    (hterm : ∀ r, Good (n+1) (wall m (n+1)+h) r → TerminalAt n (wall m (n+1)+h) r) :
    moment (n+2) a b (weight m (n+1) h*kernel .gog (n+2)) =
      residueScale (n+1)*(markedCoeff .gog m (n+1) h a b : ℚ) := by
  let k:=n+2
  have hi := hinit
  unfold InitialAt at hi
  dsimp only at hi
  rw [initial_alternant _ (by omega)] at hi
  rw [volume_identity,←hi]
  unfold moment
  rw [AddMonoidHom.comp_apply]
  have em (c : Spectral k) (f : Marked k) :
      extract k a b (MarkedRegularity.embed k c*f)=c*extract k a b f := by
    simp only [extract,AddMonoidHom.comp_apply,MarkedRegularity.embed,RingHom.comp_apply,MagogFloorJet.atCoeff_C_mul]
  rw [em,MagogSpectralCT.residue_eq_ct]
  exact projected_initial m n h a b hterm

end
end GogMagog.GogGeneralRepresentation
