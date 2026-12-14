import AppendixJ.SweepEliminate
import AppendixJ.SweepFactor
import AppendixJ.SweepIdentify0
import AppendixJ.SweepIdentify3
import AppendixJ.SweepIdentify6
import AppendixJ.SweepIdentify9
import AppendixJ.SweepIdentify12

namespace Ericksen.AppendixJ.Sweep
open Matrix Balance
noncomputable section
set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 240000
local notation "P" => MvPolynomial (Fin 17) ℂ

/-- All 196 entries with their actual row and column labels. -/
theorem match_matrix (u : ℝ) :
    array u = (matrixOn u).submatrix arrange arrange := by
  ext i j
  fin_cases i
  · exact identify0 u j
  · exact identify1 u j
  · exact identify2 u j
  · exact identify3 u j
  · exact identify4 u j
  · exact identify5 u j
  · exact identify6 u j
  · exact identify7 u j
  · exact identify8 u j
  · exact identify9 u j
  · exact identify10 u j
  · exact identify11 u j
  · exact identify12 u j
  · exact identify13 u j

theorem compare_det {n : ℕ} {B D : Matrix (Fin n) (Fin n) ℝ} (e : Equiv.Perm (Fin n))
    (h : B = D.submatrix e e) : D.det = B.det := by
  subst B
  exact (Matrix.det_submatrix_equiv_self e D).symm

attribute [local irreducible] matrixOn array arrange
/-- The cleared Heisenberg determinant on the geometric progression.
The identity holds at every real argument, including roots of
individual pivot polynomials. -/
theorem progression (u : ℝ) :
    (matrixOn u).det = -103079215104*u^12*(u+1)^16*Jet.shifted (u-1) := by
  have h := (specialize u).trans (answer_value u)
  exact (compare_det (D := matrixOn u) (B := array u) arrange (match_matrix u)).trans h

theorem progression_negative {u : ℝ} (hu : 1 < u) : (matrixOn u).det < 0 := by
  have k := Jet.shifted_pos (sub_pos.mpr hu)
  have p : 0 < u := zero_lt_one.trans hu
  rw [progression]
  exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos
    (mul_neg_of_neg_of_pos (by norm_num) (by positivity)) (by positivity)) k

end
end Ericksen.AppendixJ.Sweep
