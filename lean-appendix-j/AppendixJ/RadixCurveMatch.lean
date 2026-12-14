import AppendixJ.RadixCurveTable
import AppendixJ.BalanceMatrixOn

namespace Ericksen.AppendixJ.Radix
noncomputable section
set_option maxHeartbeats 6400000
set_option maxRecDepth 14000

theorem curve_agree0 (h u : ℝ) (j : Fin 14) :
    Form.read h u (curve0 j) = Balance.rowOn0 u j := by
  fin_cases j <;> first | rfl | simp [curve0,Form.read,Balance.rowOn0]

theorem curve_agree1 (h u : ℝ) (j : Fin 14) :
    Form.read h u (curve1 j) = Balance.rowOn1 u j := by
  fin_cases j <;> first | rfl | simp [curve1,Form.read,Balance.rowOn1]

theorem curve_agree2 (h u : ℝ) (j : Fin 14) :
    Form.read h u (curve2 j) = Balance.rowOn2 u j := by
  fin_cases j <;> first | rfl | simp [curve2,Form.read,Balance.rowOn2]

theorem curve_agree3 (h u : ℝ) (j : Fin 14) :
    Form.read h u (curve3 j) = Balance.rowOn3 u j := by
  fin_cases j <;> rfl

theorem curve_agree4 (h u : ℝ) (j : Fin 14) :
    Form.read h u (curve4 j) = Balance.rowOn4 u j := by
  fin_cases j <;> first | rfl | simp [curve4,Form.read,Balance.rowOn4]

theorem curve_agree5 (h u : ℝ) (j : Fin 14) :
    Form.read h u (curve5 j) = Balance.rowOn5 u j := by
  fin_cases j <;> rfl

theorem curve_agree6 (h u : ℝ) (j : Fin 14) :
    Form.read h u (curve6 j) = Balance.rowOn6 u j := by
  fin_cases j <;> first | rfl | simp [curve6,Form.read,Balance.rowOn6]

theorem curve_agree7 (h u : ℝ) (j : Fin 14) :
    Form.read h u (curve7 j) = Balance.rowOn7 u j := by
  fin_cases j <;> first | rfl | simp [curve7,Form.read,Balance.rowOn7]

theorem curve_agree8 (h u : ℝ) (j : Fin 14) :
    Form.read h u (curve8 j) = Balance.rowOn8 u j := by
  fin_cases j <;> first | rfl | simp [curve8,Form.read,Balance.rowOn8]

theorem curve_agree9 (h u : ℝ) (j : Fin 14) :
    Form.read h u (curve9 j) = Balance.rowOn9 u j := by
  fin_cases j <;> first | rfl | simp [curve9,Form.read,Balance.rowOn9]

theorem curve_agree10 (h u : ℝ) (j : Fin 14) :
    Form.read h u (curve10 j) = Balance.rowOn10 u j := by
  fin_cases j <;> first | rfl | simp [curve10,Form.read,Balance.rowOn10]

theorem curve_agree11 (h u : ℝ) (j : Fin 14) :
    Form.read h u (curve11 j) = Balance.rowOn11 u j := by
  fin_cases j <;> rfl

theorem curve_agree12 (h u : ℝ) (j : Fin 14) :
    Form.read h u (curve12 j) = Balance.rowOn12 u j := by
  fin_cases j <;> first | rfl | simp [curve12,Form.read,Balance.rowOn12]

theorem curve_agree13 (h u : ℝ) (j : Fin 14) :
    Form.read h u (curve13 j) = Balance.rowOn13 u j := by
  fin_cases j <;> rfl

theorem curve_entry (h u : ℝ) (i j : Fin 14) :
    Form.read h u (curveEntry i j) = Balance.matrixOn u i j := by
  fin_cases i
  · exact curve_agree0 h u j
  · exact curve_agree1 h u j
  · exact curve_agree2 h u j
  · exact curve_agree3 h u j
  · exact curve_agree4 h u j
  · exact curve_agree5 h u j
  · exact curve_agree6 h u j
  · exact curve_agree7 h u j
  · exact curve_agree8 h u j
  · exact curve_agree9 h u j
  · exact curve_agree10 h u j
  · exact curve_agree11 h u j
  · exact curve_agree12 h u j
  · exact curve_agree13 h u j

end
end Ericksen.AppendixJ.Radix
