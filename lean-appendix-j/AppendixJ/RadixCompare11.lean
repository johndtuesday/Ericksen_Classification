import AppendixJ.RadixRows11
import AppendixJ.BalanceMatrixOff

namespace Ericksen.AppendixJ.Radix
noncomputable section
set_option maxHeartbeats 6400000
set_option maxRecDepth 14000

theorem agree11 (x y : ℝ) (j : Fin 14) :
    Form.read x y (row11 j) = Balance.rowOff11 x y j := by
  fin_cases j <;> rfl

theorem agree12 (x y : ℝ) (j : Fin 14) :
    Form.read x y (row12 j) = Balance.rowOff12 x y j := by
  fin_cases j <;> first | rfl | simp [row12,Form.read,Balance.rowOff12]

theorem agree13 (x y : ℝ) (j : Fin 14) :
    Form.read x y (row13 j) = Balance.rowOff13 x y j := by
  fin_cases j <;> first | rfl | simp [row13,Form.read,Balance.rowOff13]

end
end Ericksen.AppendixJ.Radix
