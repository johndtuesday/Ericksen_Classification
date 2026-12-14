import AppendixJ.RadixRows0
import AppendixJ.RadixRows4
import AppendixJ.RadixRows8
import AppendixJ.RadixRows11

namespace Ericksen.AppendixJ.Radix
noncomputable section
set_option maxHeartbeats 6400000
set_option maxRecDepth 14000

/-- Entry order is the one in Balance.matrixOff. -/
def entry : Fin 14 → Fin 14 → Form :=
  ![row0, row1, row2, row3, row4, row5, row6, row7, row8, row9, row10, row11, row12, row13]

def budgets : Fin 14 → ℕ := ![6, 3, 1, 4, 5, 4, 4, 6, 2, 5, 3, 8, 5, 5]

theorem entry_bounds : ∀ i j : Fin 14,
    (entry i j).mass ≤ 4096 ∧ (entry i j).degree ≤ budgets i := by
  decide +kernel

theorem total_budget : ∑ i, budgets i = 61 := by
  norm_num [Fin.sum_univ_succ,budgets]

def numbers : Matrix (Fin 14) (Fin 14) ℤ :=
  Matrix.of (fun i j => Form.read base outer (entry i j))

end
end Ericksen.AppendixJ.Radix
