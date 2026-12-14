import AppendixJ.BalanceWeights
import AppendixJ.BalanceTable
import AppendixJ.PolarSeparation

namespace Ericksen.AppendixJ.Balance
noncomputable section
set_option maxHeartbeats 16500000
set_option maxRecDepth 12000

theorem cancel2 (m p a : ℂ) (hm : m ≠ 0) (ha : a ≠ 0) (hr : a^2*p-1 ≠ 0) :
    Polar.pairing (weights m p a) (column2 m p a) = 0 := by
  simp [Polar.pairing_eq,Fin.sum_univ_succ,weights,column2]
  field_simp [hm,ha,hr]
  simp only [b32, b35, b53, b113, b192]
  ring

end
end Ericksen.AppendixJ.Balance
