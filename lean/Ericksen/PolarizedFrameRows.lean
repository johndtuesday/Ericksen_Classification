import Ericksen.ResidualCircuitValues

namespace Ericksen.Plane
noncomputable section
open Set Frame Local Compatibility MvPolynomial
variable {A : Type*} [CommRing A] [Algebra ℝ A]

/-- Bilinear polarization of the 21 right-hand sides, with the original
order of factors in each term. Its diagonal is the quadratic geometry. -/
def framePair (d : V) (x y : Fin 9 → A) : Fin 21 → A :=
  let b:=Frame.coeff x
  let c:=Frame.coeff y
  let g:=fun w => Frame.gamma w x
  let h:=fun w => Frame.gamma w y
  Frame.orderRows d (fun l => -∑ m,(b 1 2 m*c 0 m l+b 2 0 m*c 1 m l+b 0 1 m*c 2 m l))
    (fun w i j k l => -∑ m,(g w j k m*h w i m l-g w i k m*h w j m l-b i j m*h w m k l))
    (fun a i j => ∑ m,b i j m*Frame.force y a m)

/-- The reconstructed quadratic coefficients, with distinct arguments. -/
def firstPair (d : V) (x y : Fin 9 → A) (s : Fin 27) := row (aRight d s) (framePair d x y)

/-- The symmetric polar form of the particular first reconstruction. -/
def firstPolar (d : V) (x y : Fin 9 → A) (s : Fin 27) := firstPair d x y s+firstPair d y x s

theorem fibre_first_diagonal (d : V) (x : Fin 9 → A) (s : Fin 27) :
    fibreFirst d x s=firstPair d x x s := rfl

omit [Algebra ℝ A] in
@[simp] theorem jet_coeff (u : Fin 9 → FibreJet A) (i j k : Fin 3) :
    (Frame.coeff u i j k).fst=Frame.coeff (fun n => (u n).fst) i j k ∧
    (Frame.coeff u i j k).snd=Frame.coeff (fun n => (u n).snd) i j k := by
  fin_cases i <;> fin_cases j <;> simp [Frame.coeff]

@[simp] theorem jet_gamma (u : Fin 9 → FibreJet A) (w : V) (i j k : Fin 3) :
    (gamma w u i j k).fst=gamma w (fun n => (u n).fst) i j k ∧
    (gamma w u i j k).snd=gamma w (fun n => (u n).snd) i j k := by
  simp [gamma,(jet_coeff ..).1,(jet_coeff ..).2]

omit [Algebra ℝ A] in
@[simp] theorem jet_force (u : Fin 9 → FibreJet A) (a : Fin 2) (i : Fin 3) :
    (Frame.force u a i).fst=Frame.force (fun n => (u n).fst) a i ∧
    (Frame.force u a i).snd=Frame.force (fun n => (u n).snd) a i := by
  fin_cases a <;> fin_cases i <;> simp [Frame.force]

theorem jet_row {n : ℕ} (a : Row n) (u : Fin n → FibreJet A) :
    (row a u).fst=row a (fun j => (u j).fst) ∧ (row a u).snd=row a (fun j => (u j).snd) := by
  induction a with
  | nil => simp [row]
  | cons h t ih => obtain ⟨j,w⟩:=h; simp [row,ih.1,ih.2]

private theorem row_add_values {n : ℕ} (a : Row n) (x y : Fin n → A) :
    row a (fun j => x j+y j)=row a x+row a y := by
  induction a with
  | nil => simp [row]
  | cons h t ih => obtain ⟨j,w⟩:=h; simp [row,smul_add,ih]; abel

private theorem pairProj (u v : Fin 9 → FibreJet A) (d : V) (s : Fin 21) :
    (framePair d u v s).fst=framePair d (fun j => (u j).fst) (fun j => (v j).fst) s ∧
    (framePair d u v s).snd=framePair d (fun j => (u j).snd) (fun j => (v j).fst) s+
      framePair d (fun j => (u j).fst) (fun j => (v j).snd) s := by
  have go {a b c : Fin 3 → A} (h : ∀ m,a m=b m+c m) : ∑ m,a m=(∑ m,b m)+∑ m,c m := by simp [h,Finset.sum_add_distrib]
  induction s using @Fin.addCases 3 18 with
  | left s =>
    simp only [framePair,orderRows,Fin.append_left,TrivSqZeroExt.fst_neg,TrivSqZeroExt.snd_neg,
      TrivSqZeroExt.fst_sum,TrivSqZeroExt.snd_sum,TrivSqZeroExt.fst_add,TrivSqZeroExt.snd_add,
      TrivSqZeroExt.fst_mul,TrivSqZeroExt.snd_mul,(jet_coeff ..).1,(jet_coeff ..).2,
      op_smul_eq_smul,smul_eq_mul,true_and,←neg_add]
    congr 1; apply go; intro m; ring
  | right s =>
    induction s using @Fin.addCases 6 12 with
    | left s =>
      simp only [framePair,orderRows,Fin.append_right,Fin.append_left,TrivSqZeroExt.fst_neg,TrivSqZeroExt.snd_neg,
        TrivSqZeroExt.fst_sum,TrivSqZeroExt.snd_sum,TrivSqZeroExt.fst_sub,TrivSqZeroExt.snd_sub,
        TrivSqZeroExt.fst_mul,TrivSqZeroExt.snd_mul,(jet_coeff ..).1,(jet_coeff ..).2,
        (jet_gamma ..).1,(jet_gamma ..).2,op_smul_eq_smul,smul_eq_mul,true_and,←neg_add]
      congr 1; apply go; intro m; ring
    | right s =>
      induction s using @Fin.addCases 6 6 with
      | left s =>
        simp only [framePair,orderRows,Fin.append_right,Fin.append_left,TrivSqZeroExt.fst_neg,TrivSqZeroExt.snd_neg,
          TrivSqZeroExt.fst_sum,TrivSqZeroExt.snd_sum,TrivSqZeroExt.fst_sub,TrivSqZeroExt.snd_sub,
          TrivSqZeroExt.fst_mul,TrivSqZeroExt.snd_mul,(jet_coeff ..).1,(jet_coeff ..).2,
          (jet_gamma ..).1,(jet_gamma ..).2,op_smul_eq_smul,smul_eq_mul,true_and,←neg_add]
        congr 1; apply go; intro m; ring
      | right s =>
        simp only [framePair,orderRows,Fin.append_right,TrivSqZeroExt.fst_sum,TrivSqZeroExt.snd_sum,
          TrivSqZeroExt.fst_mul,TrivSqZeroExt.snd_mul,(jet_coeff ..).1,(jet_coeff ..).2,
          (jet_force ..).1,(jet_force ..).2,op_smul_eq_smul,smul_eq_mul,true_and]
        apply go; intro m; ring

/-- Taking the first jet of a reconstructed bilinear row differentiates
each argument separately. This also holds inside nested jet algebras. -/
theorem first_pair_jet (d : V) (u v : Fin 9 → FibreJet A) (s : Fin 27) :
    (firstPair d u v s).fst=firstPair d (fun j => (u j).fst) (fun j => (v j).fst) s ∧
    (firstPair d u v s).snd=firstPair d (fun j => (u j).snd) (fun j => (v j).fst) s+
      firstPair d (fun j => (u j).fst) (fun j => (v j).snd) s := by
  simp only [firstPair,(jet_row ..).1,(jet_row ..).2,(pairProj ..).1,(pairProj ..).2,row_add_values,and_self]

/-- An evaluated commutator row uses the explicit symmetric polar form
and the actual first jet. No formal derivative remains on the right. -/
theorem fibre_r_polar (d : V) (x : Fin 15 → A) (s : Fin 27) :
    fibreR d x s=
    let pk:=unpack (m:=3) (n:=9) s
    let X:=x ∘ into15
    let Y (a : Fin 3):=fun j : Fin 9 => fibreY d x (idx a j)
    firstPolar d X (Y (lo pk.1)) (idx (hi pk.1) pk.2)-
    firstPolar d X (Y (hi pk.1)) (idx (lo pk.1) pk.2)-
      ∑ m : Fin 3,X (idx pk.1 m)*Y m pk.2 := by
  simp only [fibreR,fibre_first_diagonal,(first_pair_jet ..).2,firstPolar]
  dsimp [fibreJet,Function.comp_def]
  ring

end
end Ericksen.Plane
