import AppendixJ.RadixRows0
import AppendixJ.BalanceMatrixOff

namespace Ericksen.AppendixJ.Radix
noncomputable section
set_option maxHeartbeats 6400000
set_option maxRecDepth 14000

theorem agree0 (x y : ℝ) (j : Fin 14) :
    Form.read x y (row0 j) = Balance.rowOff0 x y j := by
  fin_cases j <;> rfl

theorem agree1 (x y : ℝ) (j : Fin 14) :
    Form.read x y (row1 j) = Balance.rowOff1 x y j := by
  fin_cases j <;> first | rfl | simp [row1,Form.read,Balance.rowOff1]

theorem agree2 (x y : ℝ) (j : Fin 14) :
    Form.read x y (row2 j) = Balance.rowOff2 x y j := by
  fin_cases j <;> first | rfl | simp [row2,Form.read,Balance.rowOff2]

theorem agree3 (x y : ℝ) (j : Fin 14) :
    Form.read x y (row3 j) = Balance.rowOff3 x y j := by
  fin_cases j <;> first | rfl | simp [row3,Form.read,Balance.rowOff3]

end
end Ericksen.AppendixJ.Radix
