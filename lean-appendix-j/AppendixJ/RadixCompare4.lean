import AppendixJ.RadixRows4
import AppendixJ.BalanceMatrixOff

namespace Ericksen.AppendixJ.Radix
noncomputable section
set_option maxHeartbeats 6400000
set_option maxRecDepth 14000

theorem agree4 (x y : ℝ) (j : Fin 14) :
    Form.read x y (row4 j) = Balance.rowOff4 x y j := by
  fin_cases j <;> first | rfl | simp [row4,Form.read,Balance.rowOff4]

theorem agree5 (x y : ℝ) (j : Fin 14) :
    Form.read x y (row5 j) = Balance.rowOff5 x y j := by
  fin_cases j <;> rfl

theorem agree6 (x y : ℝ) (j : Fin 14) :
    Form.read x y (row6 j) = Balance.rowOff6 x y j := by
  fin_cases j <;> first | rfl | simp [row6,Form.read,Balance.rowOff6]

theorem agree7 (x y : ℝ) (j : Fin 14) :
    Form.read x y (row7 j) = Balance.rowOff7 x y j := by
  fin_cases j <;> rfl

end
end Ericksen.AppendixJ.Radix
