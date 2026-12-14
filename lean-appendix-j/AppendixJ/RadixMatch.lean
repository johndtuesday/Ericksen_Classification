import AppendixJ.RadixTable
import AppendixJ.RadixCompare0
import AppendixJ.RadixCompare4
import AppendixJ.RadixCompare8
import AppendixJ.RadixCompare11

namespace Ericksen.AppendixJ.Radix
noncomputable section
set_option maxHeartbeats 6400000
set_option maxRecDepth 14000

theorem real_entry (x y : ℝ) (i j : Fin 14) :
    Form.read x y (entry i j) = Balance.matrixOff x y i j := by
  fin_cases i
  · exact agree0 x y j
  · exact agree1 x y j
  · exact agree2 x y j
  · exact agree3 x y j
  · exact agree4 x y j
  · exact agree5 x y j
  · exact agree6 x y j
  · exact agree7 x y j
  · exact agree8 x y j
  · exact agree9 x y j
  · exact agree10 x y j
  · exact agree11 x y j
  · exact agree12 x y j
  · exact agree13 x y j

theorem specialize :
    Balance.matrixOff base outer = (Int.castRingHom ℝ).mapMatrix numbers := by
  ext i j
  rw [← real_entry]
  exact (Form.cast base outer (entry i j)).symm

end
end Ericksen.AppendixJ.Radix
