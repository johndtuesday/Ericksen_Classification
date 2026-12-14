import Ericksen.PolarizedFrameRows

namespace Ericksen.Plane
noncomputable section
open Frame Local Compatibility MvPolynomial
variable {A : Type*} [CommRing A] [Algebra ℝ A]

omit [Algebra ℝ A] in
private theorem coeff_zero_values (i j k : Fin 3) : Frame.coeff (0 : Fin 9 → A) i j k=0 := by
  fin_cases i <;> fin_cases j <;> simp [Frame.coeff]
private theorem gamma_zero_values (w : V) (i j k : Fin 3) : gamma w (0 : Fin 9 → A) i j k=0 := by
  simp [gamma,coeff_zero_values]
omit [Algebra ℝ A] in
private theorem force_zero_values (a : Fin 2) (i : Fin 3) : Frame.force (0 : Fin 9 → A) a i=0 := by
  fin_cases a <;> fin_cases i <;> simp [Frame.force]
private theorem row_zero_values {n : ℕ} (a : Row n) : row a (fun _ => (0:A))=0 := by
  induction a with
  | nil => rfl
  | cons h a ih => obtain ⟨i,c⟩:=h; simp [row,ih]

omit [Algebra ℝ A] in
private theorem order_zero (d : V) (s : Fin 21) :
    orderRows d (fun _ => (0:A)) (fun _ _ _ _ _ => 0) (fun _ _ _ => 0) s=0 := by
  induction s using @Fin.addCases 3 18 with
  | left s => simp only [orderRows,Fin.append_left]
  | right s =>
    induction s using @Fin.addCases 6 12 with
    | left s => simp only [orderRows,Fin.append_left,Fin.append_right]
    | right s => induction s using @Fin.addCases 6 6 <;> simp only [orderRows,Fin.append_left,Fin.append_right]

@[simp] theorem first_pair_zero_left (d : V) (y : Fin 9 → A) (s : Fin 27) : firstPair d 0 y s=0 := by
  simp [firstPair,framePair,coeff_zero_values,gamma_zero_values,order_zero,row_zero_values]
  convert row_zero_values (A:=A) (aRight d s) using 2
  funext j; exact order_zero d j
@[simp] theorem first_pair_zero_right (d : V) (x : Fin 9 → A) (s : Fin 27) : firstPair d x 0 s=0 := by
  simp [firstPair,framePair,coeff_zero_values,gamma_zero_values,force_zero_values,order_zero,row_zero_values]
  convert row_zero_values (A:=A) (aRight d s) using 2
  funext j; exact order_zero d j

/-- Velocity of the nine brackets at zero brackets and given free q
coordinates. These are the actual 27 rows of the first kernel matrix. -/
def centralVelocity (r : ℝ) (q : Fin 6 → A) (i : Fin 3) (j : Fin 9) := row (nRow r (idx i j)) q

/-- On the zero-bracket fiber the reconstructed first field is exactly Nq. -/
theorem fibre_y_central (d : V) (x : Fin 15 → A) (br : x ∘ into15=0) (i : Fin 3) (j : Fin 9) :
    fibreY d x (idx i j)=centralVelocity (ratio d) (x ∘ qIndex) i j := by
  simp [fibreY,br,fibre_first_diagonal,centralVelocity]

private theorem yJetFst (d : V) (x : Fin 15 → FibreJet A) (s : Fin 27) :
    (fibreY d x s).fst=fibreY d (fun k => (x k).fst) s := by
  simp [fibreY,fibre_first_diagonal,(first_pair_jet ..).1,(jet_row ..).1,Function.comp_def]

/-- The only surviving terms of the 99 third right-hand sides when the
nine bracket coordinates vanish. The last 18 entries vanish and every
other entry is quadratic in q. -/
def centralK (d : V) (q : Fin 6 → A) : Fin 99 → A :=
  Fin.append (fun a : Fin 81 =>
    let uv:=unpack (m:=3) (n:=27) a
    let pk:=unpack (m:=3) (n:=9) uv.2
    let Y:=centralVelocity (ratio d) q
    firstPolar d (Y uv.1) (Y (lo pk.1)) (idx (hi pk.1) pk.2)-
    firstPolar d (Y uv.1) (Y (hi pk.1)) (idx (lo pk.1) pk.2)-
      ∑ m : Fin 3,Y uv.1 (idx pk.1 m)*Y m pk.2)
    (fun _ : Fin 18 => 0)

private theorem rJetCentral (d : V) (u : Fin 15 → FibreJet A)
    (br : (fun j : Fin 9 => (u (into15 j)).fst)=0) (s : Fin 27) :
    (fibreR d u s).snd=
    let pk:=unpack (m:=3) (n:=9) s
    let v:=fun j : Fin 9 => (u (into15 j)).snd
    let Y:=centralVelocity (ratio d) (fun j => (u (qIndex j)).fst)
    firstPolar d v (Y (lo pk.1)) (idx (hi pk.1) pk.2)-
      firstPolar d v (Y (hi pk.1)) (idx (lo pk.1) pk.2)-
      ∑ m : Fin 3,v (idx pk.1 m)*Y m pk.2 := by
  have h (j : Fin 9) : (u (into15 j)).fst=0 := congrFun br j
  simp only [fibre_r_polar,firstPolar,TrivSqZeroExt.snd_add,TrivSqZeroExt.snd_sub,
    (first_pair_jet ..).2,Function.comp_apply,br,first_pair_zero_left,first_pair_zero_right,
    add_zero,zero_add,yJetFst,TrivSqZeroExt.snd_sum,TrivSqZeroExt.snd_mul,h,zero_smul,
    op_smul_eq_smul,smul_eq_mul,fibre_y_central d (fun k => (u k).fst) br]
  have zl (y : Fin 9 → A) (i : Fin 27) := first_pair_zero_left d y i
  have zr (y : Fin 9 → A) (i : Fin 27) := first_pair_zero_right d y i
  change ∀ y i, firstPair d (fun _ => 0) y i=0 at zl
  change ∀ y i, firstPair d y (fun _ => 0) i=0 at zr
  simp only [Function.comp_def,zl,zr,zero_add,add_zero]; simp_rw [mul_comm]; try ring

/-- Derives the complete central third right-hand side from the ambient
circuit, without restricting the polynomial before differentiation. -/
theorem fibre_k_central (d : V) (x : Fin 17 → A) (br : (x ∘ into17) ∘ into15=0) (s : Fin 99) :
    fibreK d x s=centralK d ((x ∘ into17) ∘ qIndex) s := by
  have h (j : Fin 9) : x (into17 (into15 j))=0 := congrFun br j
  induction s using @Fin.addCases 81 18 with
  | left j =>
    simp only [fibreK,centralK,Fin.append_left,rJetCentral d (fun n => fibreJet (x (into17 n)) (fibreLow d x (unpack (m:=3) (n:=27) j).1 n)) br]
    simp only [TrivSqZeroExt.fst,TrivSqZeroExt.snd,fibreJet,fibreLow,into15,Fin.append_left]
    have Y (i : Fin 3) (k : Fin 9) : fibreY d (fun a => x (into17 a)) (idx i k)=_ := fibre_y_central d (x ∘ into17) br i k
    simp only [Y,Function.comp_def]
  | right j => simp only [fibreK,centralK,Fin.append_right,h,zero_mul,Finset.sum_const_zero]

/-- The 45 central residuals, as explicit quadratic functions of only
the six free derivative coordinates. -/
def centralResidual (d : V) (q : Fin 6 → A) (j : Fin 45) :=
  let K:=centralK d q
  K (thirdComplement j)-thirdRows (ratio d) (thirdSolve (ratio d) K) (thirdComplement j)

/-- All 45 residuals are independent of both tau coordinates on the
zero-bracket fiber, for every real coefficient triple and complex state. -/
theorem central_residual_correct {d : V} {x : Fin 17 → ℂ} (br : complexBrackets x=0) (j : Fin 45) :
    complexSliceReading d x [] j=centralResidual d (complexQ x) j := by
  change aeval x (thirdDebt d (geometricRhs d) (thirdComplement j))=_
  rw [fibre_debt_correct]
  have h : fibreK d x=centralK d (complexQ x) := funext (fibre_k_central d x br)
  simp [fibreDebt,centralResidual,h]

/-- Every compatible complex point on the central fiber satisfies the
45 explicitly reconstructed quadratic equations in q. -/
theorem central_quadrics_zero {d : V} {x : Fin 17 → ℂ} (hx : x∈zeroLocus (paperIdeal d))
    (br : complexBrackets x=0) (j : Fin 45) : centralResidual d (complexQ x) j=0 := by
  rw [←central_residual_correct br]; exact complex_slice_reading_zero hx [] j

end
end Ericksen.Plane
