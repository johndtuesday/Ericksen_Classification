import Ericksen.ResidualJetEvaluation

namespace Ericksen.Plane
noncomputable section
open Frame Local Compatibility MvPolynomial
variable {A : Type*} [CommRing A] [Algebra ℝ A]

/-- Evaluate the 21 geometric quadrics directly with values in a real algebra. -/
def fibreGeometry (d : V) (x : Fin 9 → A) : Fin 21 → A :=
  let b:=Frame.coeff x
  let g:=fun w => Frame.gamma w x
  let f:=Frame.force x
  Frame.orderRows d (fun l => -∑ m,(b 1 2 m*b 0 m l+b 2 0 m*b 1 m l+b 0 1 m*b 2 m l))
    (fun w i j k l => -∑ m,(g w j k m*g w i m l-g w i k m*g w j m l-b i j m*g w m k l))
    (fun a i j => ∑ m,b i j m*f a m)

private theorem read_coeff (x : Fin 9 → A) (i j k : Fin 3) :
    aeval x (Frame.coeff (X : Fin 9 → Poly 9) i j k)=Frame.coeff x i j k := by
  fin_cases i <;> fin_cases j <;> simp [Frame.coeff]

private theorem read_gamma (x : Fin 9 → A) (w : V) (i j k : Fin 3) :
    aeval x (Frame.gamma w (X : Fin 9 → Poly 9) i j k)=Frame.gamma w x i j k := by
  simp [Frame.gamma,read_coeff]

private theorem read_force (x : Fin 9 → A) (a : Fin 2) (j : Fin 3) :
    aeval x (Frame.force (X : Fin 9 → Poly 9) a j)=Frame.force x a j := by
  fin_cases a <;> fin_cases j <;> simp [Frame.force]

/-- Algebraic evaluation of the original Jacobi, curvature and pressure
polynomials agrees with the 21 directly evaluated right-hand sides. -/
theorem fibre_geometry_correct (d : V) (x : Fin 9 → A) (s : Fin 21) :
    aeval x (geometricRhs d s)=fibreGeometry d x s := by
  induction s using @Fin.addCases 3 18 with
  | left s => simp [fibreGeometry,geometricRhs,orderRows,read_coeff]
  | right s =>
    induction s using @Fin.addCases 6 12 with
    | left s => simp [fibreGeometry,geometricRhs,orderRows,read_coeff,read_gamma]
    | right s =>
      induction s using @Fin.addCases 6 6 with
      | left s => simp [fibreGeometry,geometricRhs,orderRows,read_coeff,read_gamma]
      | right s => simp only [fibreGeometry,geometricRhs,orderRows,Fin.append_right,map_sum,map_mul,read_coeff,read_force]

/-- The particular quadratic part of the reconstructed first jet. -/
def fibreFirst (d : V) (x : Fin 9 → A) (s : Fin 27) := row (aRight d s) (fibreGeometry d x)

/-- The full first jet at given bracket and free readings. -/
def fibreY (d : V) (x : Fin 15 → A) (s : Fin 27) :=
  fibreFirst d (x ∘ into15) s+row (nRow (ratio d) s) (x ∘ qIndex)

/-- The commutator right-hand sides before the second reconstruction. -/
def fibreR (d : V) (x : Fin 15 → A) (s : Fin 27) :=
  let pk:=unpack (m:=3) (n:=9) s
  let D (a b : Fin 3):=(fibreFirst d (fun j => fibreJet (x (into15 j)) (fibreY d x (idx a j))) (idx b pk.2)).snd
  D (lo pk.1) (hi pk.1)-D (hi pk.1) (lo pk.1)-∑ m : Fin 3,x (into15 (idx pk.1 m))*fibreY d x (idx m pk.2)

/-- The second jet includes the two free higher readings. -/
def fibreE (d : V) (x : Fin 17 → A) (s : Fin 18) :=
  row (tRight (ratio d) s) (fibreR d (x ∘ into17))+row (zRow (ratio d) s) (x ∘ tIndex)

def fibreLow (d : V) (x : Fin 17 → A) (i : Fin 3) : Fin 15 → A :=
  Fin.append (fun j : Fin 9 => fibreY d (x ∘ into17) (idx i j)) (fun j : Fin 6 => fibreE d x (idx i j))

/-- The 99 third-stage equations evaluated by taking ambient first jets
of the 27 second-stage right-hand sides. -/
def fibreK (d : V) (x : Fin 17 → A) : Fin 99 → A :=
  Fin.append (fun a : Fin 81 =>
    let ij:=unpack (m:=3) (n:=27) a
    (fibreR d (fun j => fibreJet (x (into17 j)) (fibreLow d x ij.1 j)) ij.2).snd)
    (fun a : Fin 18 =>
      let pj:=unpack (m:=3) (n:=6) a
      ∑ m : Fin 3,x (into17 (into15 (idx pj.1 m)))*fibreE d x (idx m pj.2))

theorem fibre_first_correct (d : V) (x : Fin 9 → A) (s : Fin 27) :
    aeval x (firstPart d (geometricRhs d) s)=fibreFirst d x s := by
  simp [fibreFirst,firstPart,fibre_eval_row,fibre_geometry_correct]

theorem fibre_y_correct (d : V) (x : Fin 15 → A) (s : Fin 27) :
    aeval x (Ypoly d (geometricRhs d) s)=fibreY d x s := by
  simp [Ypoly,fibreY,aeval_rename,fibre_first_correct,fibre_eval_row,Function.comp_def]

theorem fibre_r_correct (d : V) (x : Fin 15 → A) (s : Fin 27) :
    aeval x (Rpoly d (geometricRhs d) s)=fibreR d x s := by
  simp [Rpoly,fibreR,fibre_jet_push,fibre_first_correct,fibre_y_correct]

theorem fibre_e_correct (d : V) (x : Fin 17 → A) (s : Fin 18) :
    aeval x (Epoly d (geometricRhs d) s)=fibreE d x s := by
  simp [Epoly,fibreE,aeval_rename,fibre_eval_row,fibre_r_correct,Function.comp_def]

theorem fibre_low_correct (d : V) (x : Fin 17 → A) (i : Fin 3) (s : Fin 15) :
    aeval x (lowField d (geometricRhs d) i s)=fibreLow d x i s := by
  induction s using @Fin.addCases 9 6 <;> simp [lowField,fibreLow,fibre_y_correct,fibre_e_correct,aeval_rename]

theorem fibre_k_correct (d : V) (x : Fin 17 → A) (s : Fin 99) :
    aeval x (Kpoly d (geometricRhs d) s)=fibreK d x s := by
  induction s using @Fin.addCases 81 18 <;> simp [Kpoly,fibreK,fibre_jet_push,fibre_r_correct,fibre_low_correct,fibre_e_correct]

private theorem applySecondRows {n : ℕ} (x : Fin n → A) (r : ℝ) (p : Fin 18 → Poly n) (s : Fin 27) :
    aeval x (secondRows r p s)=secondRows r (fun k => aeval x (p k)) s := by
  simp [secondRows,fibre_eval_row]

private theorem applyThirdRows {n : ℕ} (x : Fin n → A) (r : ℝ) (p : Fin 54 → Poly n) (s : Fin 99) :
    aeval x (thirdRows r p s)=thirdRows r (fun k => aeval x (p k)) s := by
  induction s using @Fin.addCases 81 18 <;> simp [thirdRows,applySecondRows]

/-- The retained third residual before prolongation. -/
def fibreDebt (d : V) (x : Fin 17 → A) (j : Fin 45) :=
  let K:=fibreK d x
  let k:=thirdComplement j
  K k-thirdRows (ratio d) (thirdSolve (ratio d) K) k

/-- The direct evaluation equals the actual complementary polynomial, for
arbitrary state values in any commutative real algebra. -/
theorem fibre_debt_correct (d : V) (x : Fin 17 → A) (s : Fin 45) :
    aeval x (thirdDebt d (geometricRhs d) (thirdComplement s))=fibreDebt d x s := by
  simp [thirdDebt,fibreDebt,fibre_k_correct,applyThirdRows,thirdSolve,fibre_eval_row]; rfl

end
end Ericksen.Plane
