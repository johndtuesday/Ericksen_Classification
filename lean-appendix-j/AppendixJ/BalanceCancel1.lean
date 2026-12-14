import AppendixJ.BalanceWeights
import AppendixJ.BalanceTable
import AppendixJ.PolarSeparation

namespace Ericksen.AppendixJ.Balance
noncomputable section
set_option maxHeartbeats 16500000
set_option maxRecDepth 12000

theorem cancel1 (m p a : ℂ) (hr : a^2*p-1 ≠ 0) :
    Polar.pairing (weights m p a) (column1 m p a) = 0 := by
  simp [Polar.pairing_eq,Fin.sum_univ_succ,weights,column1]
  field_simp [hr]
  simp only [b113, b192]
  ring

end
end Ericksen.AppendixJ.Balance
