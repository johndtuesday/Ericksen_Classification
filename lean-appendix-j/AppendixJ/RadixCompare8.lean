import AppendixJ.RadixRows8
import AppendixJ.BalanceMatrixOff

namespace Ericksen.AppendixJ.Radix
noncomputable section
set_option maxHeartbeats 6400000
set_option maxRecDepth 14000

theorem agree8 (x y : ℝ) (j : Fin 14) :
    Form.read x y (row8 j) = Balance.rowOff8 x y j := by
  fin_cases j <;> first | rfl | simp [row8,Form.read,Balance.rowOff8]

theorem agree9 (x y : ℝ) (j : Fin 14) :
    Form.read x y (row9 j) = Balance.rowOff9 x y j := by
  fin_cases j <;> first | rfl | simp [row9,Form.read,Balance.rowOff9]

theorem agree10 (x y : ℝ) (j : Fin 14) :
    Form.read x y (row10 j) = Balance.rowOff10 x y j := by
  fin_cases j <;> first | rfl | simp [row10,Form.read,Balance.rowOff10]

end
end Ericksen.AppendixJ.Radix
