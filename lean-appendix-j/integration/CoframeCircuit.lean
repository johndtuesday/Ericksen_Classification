import CoframeRecovery
import AppendixJ.ScalePolynomial

set_option maxHeartbeats 1000000
namespace Ericksen.AppendixJ.Integration
open Frame MvPolynomial Compatibility
noncomputable section

local notation "P" => MvPolynomial (Fin 17) ℂ

/-- The columns are exactly the original circuit, with complex coefficients. -/
def circuitColumns (d : Vec 3) : Matrix (Fin 17) (Fin 3) P :=
  fun k i => MvPolynomial.map Complex.ofRealHom (circuit d (geometricRhs d) i k)

def firstNine {α : Type*} (v : Fin 17 → α) : Fin 9 → α := fun j => v (into17 (into15 j))

def qSix (v : Fin 17 → ℂ) : Fin 6 → ℂ := fun j => v (into17 (qIndex j))

def jetColumn (F : Matrix (Fin 17) (Fin 3) ℂ) (k : Fin 27) : ℂ :=
  let ij := unpack (m := 3) (n := 9) k
  firstNine (F.col ij.1) ij.2

theorem circuit_evaluation (d : Vec 3) (x : Fin 17 → ℂ) (k i) :
    ((circuitColumns d).map (eval x)) k i = aeval x (circuit d (geometricRhs d) i k) := by
  simp only [Matrix.map_apply,circuitColumns,eval_map,aeval_def]
  rfl

theorem row_evaluation {n m : ℕ} (x : Fin n → ℂ) (a : Row m) (v : Fin m → Poly n) :
    aeval x (row a v) = row a (aeval x ∘ v) :=
  transport_row (aeval (R := ℝ) x).toLinearMap _ _

/-- Read off the entire derivative array, in direction-major order. -/
theorem circuit_first (d : Vec 3) (x : Fin 17 → ℂ) :
    jetColumn ((circuitColumns d).map (eval x)) =
      firstSolve d (aeval (firstNine x) ∘ geometricRhs d) (qSix x) := by
  funext k
  let ij := unpack (m := 3) (n := 9) k
  change ((circuitColumns d).map (eval x)) (into17 (into15 ij.2)) ij.1 = _
  rw [circuit_evaluation]
  simp only [ij,circuit,into17,into15,Fin.append_left,lowField,idx_unpack,Ypoly,
    firstPart,aeval_rename,map_add,row_evaluation,Function.comp_def,aeval_X]
  rfl

theorem circuit_last (d : Vec 3) (x : Fin 17 → ℂ) (j : Fin 2) :
    ((circuitColumns d).map (eval x)) (into17 (qIndex (unpack (m := 3) (n := 6) (tSlot j)).2))
      (unpack (m := 3) (n := 6) (tSlot j)).1 = x (tIndex j) := by
  rw [circuit_evaluation]
  simp only [circuit,into17,qIndex,Fin.append_left,lowField,Fin.append_right,idx_unpack,Epoly]
  have h : tRight (ratio d) (tSlot j) = [] := by fin_cases j <;> rfl
  have z : zRow (ratio d) (tSlot j) = [(j,1)] := by fin_cases j <;> rfl
  simp [h,z,row]

theorem circuit_selected (d : Vec 3) (spec : Spectrum d) (x : Fin 17 → ℂ) :
    SelectedDerivatives x ((circuitColumns d).map (eval x)) := by
  have q : ∀ j, jetColumn ((circuitColumns d).map (eval x)) (qSlot j) = qSix x j := by
    rw [circuit_first]
    exact (complex_reading_solve d spec _ _).2
  exact ⟨(q 0).symm,(q 1).symm,(q 2).symm,(q 3).symm,(q 4).symm,(q 5).symm,
    (circuit_last d x 0).symm,(circuit_last d x 1).symm⟩

/-- No compatibility, rank, reality, or differential assumptions on x. -/
theorem circuit_equations (d : Vec 3) (spec : Spectrum d) (x : Fin 17 → ℂ) :
    jetRows d (jetColumn ((circuitColumns d).map (eval x))) =
      aeval (firstNine x) ∘ geometricRhs d := by
  rw [circuit_first]
  exact (complex_reading_solve d spec _ _).1

theorem circuit_bracket (i j k : Fin 3) :
    MvPolynomial.map Complex.ofRealHom (bracketPoly i j k) = bracketRow X i j k := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    simp only [bracketPoly,Frame.coeff,bracketRow,Fin.zero_eta,Fin.mk_one,
      map_neg,map_zero,rename_X,map_X] <;> rfl

end
end Ericksen.AppendixJ.Integration
